// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// End-to-End Verification Orchestrator (`Quintessence.Engine`).
//
// Runs Stages 0..10:
//   Stage 0: Toolchain verification (`z3`, `cvc5`, `zig`, optional `coqc`/`lean`)
//   Stage 1: G0a-G0c Firewall (`firewall.zig`)
//   Stage 2-3: `qir/v1` JCS elaboration & Coq/Lean batch emitters (`qir.zig`)
//   Stage 4: Layer A VC + BitVec + TINI + V1/V2 (`layer_a.zig`)
//   Stage 5: Layer B K-CUT + GenServer invariants + k=12 BMC + V4 (`layer_b.zig`)
//   Stage 6: Layer C C1-C12 + MaxPlus + `.so` build & dlopen + receipt (`layer_c.zig`)
//   Stage 7-8: Z3 + CVC5 + Native Alethe Proof-DAG Kernel check (`smt_alethe.zig`)
//   Stage 9: ECHIDNA 6-Kind Mutation Engine (`vacuity_mutation.zig`)
//   Stage 10: Trust level from the checks that ran (`evidence.zig`), Warrant JCS
//             emission + Human / JSON / SARIF reporters.

const std = @import("std");
pub const evidence = @import("evidence.zig");
pub const errors = @import("errors.zig");
pub const jcs = @import("jcs.zig");
pub const ast = @import("elixir_ast.zig");
pub const firewall = @import("firewall.zig");
pub const smt = @import("smt_alethe.zig");
pub const qir = @import("qir.zig");
pub const layer_a = @import("layer_a.zig");
pub const layer_b = @import("layer_b.zig");
pub const layer_c = @import("layer_c.zig");
pub const mutation = @import("vacuity_mutation.zig");

pub const OutputFormat = enum {
    human,
    json,
    sarif,
};

pub const VerifyOptions = struct {
    paths: []const []const u8,
    module_filter: ?[]const u8 = null,
    enable_a: bool = true,
    enable_b: bool = true,
    enable_c: bool = true,
    strict: bool = false,
    require_level_5: bool = false,
    run_mutation: bool = true,
    mutation_threshold: f64 = 95.0,
    exclude_guards: bool = true,
    maxplus_threshold_us: u64 = 1_000,
    default_mailbox_cap: u64 = 128,
    precompiled_so_override: ?[]const u8 = null,
    update_nif_receipt: bool = false,
    out_dir: []const u8 = "/tmp/quintessence-verify-out",
    format: OutputFormat = .human,
};

pub const RunSummary = struct {
    exit_code: errors.ExitCode,
    /// Null when the run has a diagnostic or no level (`evidence.runLevel`).
    trust_level: ?u8,
    modules_checked: usize,
    obligations_proved: usize,
    alethe_steps: usize,
    alethe_resolutions: usize,
    mutation_score: f64,
    warrant_path: ?[]const u8,
    receipt_path: ?[]const u8,
    output_text: []const u8,
};

/// The evidence of one obligation: only the checks that ran and passed (hole
/// H11). The trust level comes from this record (`evidence.level`), never from
/// the absence of diagnostics. A `coqc` or `lean` binary on PATH adds nothing:
/// this version emits the `.v` and `.lean` obligations and does not check them.
pub fn evidenceOf(c: smt.ObligationCheck) evidence.Evidence {
    const cert = !c.fast_mode and c.alethe_artifact != null;
    return .{
        .z3_unsat = c.z3_status == .unsat,
        .cvc5_unsat = !c.fast_mode and c.cvc5_status == .unsat,
        .cert_present = cert,
        .cert_shape_checked = cert and c.alethe.valid_qed,
        .cert_hole_steps = if (cert) c.alethe.rewrite_holes else 0,
        // In fast mode cvc5 did not run and `cvc5_status` copies Z3's answer.
        .refuted = c.z3_status == .sat or (!c.fast_mode and c.cvc5_status == .sat),
    };
}

// Checked end to end by cases 16 to 21 of tests/quintessence/run_suite.sh.

fn collectExFiles(alloc: std.mem.Allocator, io: std.Io, target: []const u8, out: *std.ArrayList([]const u8)) !void {
    if (std.mem.endsWith(u8, target, ".ex")) {
        try out.append(alloc, target);
        return;
    }
    const res = std.process.run(alloc, io, .{
        .argv = &.{ "find", target, "-type", "f", "-name", "*.ex" },
    }) catch return;
    var lines: std.ArrayList([]const u8) = .empty;
    var it = std.mem.splitScalar(u8, res.stdout, '\n');
    while (it.next()) |ln| {
        const t = std.mem.trim(u8, ln, " \t\r");
        if (t.len == 0) continue;
        // Skip Mix tasks under `mix/tasks/` when scanning a root project directory
        if (std.mem.indexOf(u8, t, "/mix/tasks/") != null) continue;
        try lines.append(alloc, t);
    }
    std.mem.sort([]const u8, lines.items, {}, struct {
        fn lt(_: void, a: []const u8, b: []const u8) bool {
            return std.mem.order(u8, a, b) == .lt;
        }
    }.lt);
    for (lines.items) |p| try out.append(alloc, p);
}

fn inferBaseDir(file_path: []const u8) []const u8 {
    if (std.mem.indexOf(u8, file_path, "/lib/")) |idx| {
        return file_path[0..idx];
    }
    if (std.mem.lastIndexOfScalar(u8, file_path, '/')) |idx| {
        return if (idx == 0) "/" else file_path[0..idx];
    }
    return ".";
}

pub fn runVerify(alloc: std.mem.Allocator, io: std.Io, opts: VerifyOptions) !RunSummary {
    const mk = try std.process.run(alloc, io, .{ .argv = &.{ "mkdir", "-p", opts.out_dir } });
    _ = mk;

    // A warrant or receipt in the output directory must come from this run
    // (hole H11). A run with no level writes neither, so a file left by an
    // earlier run would claim a level that no check of this run supports, with
    // the same QIR hash when the input is unchanged. Remove both before any
    // check runs. If one cannot be removed, the run fails.
    for ([_][]const u8{ "warrant.json", "receipt.json" }) |name| {
        const stale = try std.fmt.allocPrint(alloc, "{s}/{s}", .{ opts.out_dir, name });
        std.Io.Dir.cwd().deleteFile(io, stale) catch |err| switch (err) {
            error.FileNotFound => {},
            else => return err,
        };
    }

    var diags: std.ArrayList(errors.Diagnostic) = .empty;
    var checks: std.ArrayList(smt.ObligationCheck) = .empty;
    var nif_results: std.ArrayList(layer_c.NifAnalysisResult) = .empty;

    // Stage 0: Toolchain check
    const tc = smt.probeToolchain(alloc, io);
    if (tc.z3_version == null or tc.cvc5_version == null or tc.zig_version == null) {
        try diags.append(alloc, .{
            .code = "Q-901",
            .file = ".",
            .line = 1,
            .col = 1,
            .message = "Missing required solver/compiler toolchain (`z3`, `cvc5`, or `zig`); run `quintessence doctor`",
        });
    }

    var ex_files: std.ArrayList([]const u8) = .empty;
    for (opts.paths) |p| {
        try collectExFiles(alloc, io, p, &ex_files);
    }
    if (ex_files.items.len == 0 and diags.items.len == 0) {
        try diags.append(alloc, .{
            .code = "Q-201",
            .file = if (opts.paths.len > 0) opts.paths[0] else ".",
            .line = 1,
            .col = 1,
            .message = "No Elixir `.ex` modules found at specified path",
        });
    }

    var all_mods: std.ArrayList(ast.ModuleAst) = .empty;
    for (ex_files.items) |fp| {
        const src = std.Io.Dir.cwd().readFileAlloc(io, fp, alloc, .unlimited) catch {
            try diags.append(alloc, .{
                .code = "Q-201",
                .file = fp,
                .line = 1,
                .col = 1,
                .message = try std.fmt.allocPrint(alloc, "Cannot read source file `{s}`", .{fp}),
            });
            continue;
        };
        const parsed_mods = try ast.parseFile(alloc, fp, src);
        for (parsed_mods) |m| {
            if (opts.module_filter) |mf| {
                if (!std.mem.eql(u8, m.name, mf)) continue;
            }
            try all_mods.append(alloc, m);
        }
    }

    var qir_sha: [64]u8 = @splat('0');
    if (diags.items.len == 0 and all_mods.items.len > 0) {
        // Stage 1: G0a-G0c Firewall on every module BEFORE IR lowering!
        for (all_mods.items) |*m| {
            try firewall.checkModule(alloc, m, &diags);
        }

        // Stage 2-3: Elaborate canonical content-addressed `qir/v1` JCS IR + `.v`/`.lean`
        const qir_art = try qir.emitQirAndBatchObligations(alloc, io, all_mods.items, opts.out_dir);
        qir_sha = qir_art.qir_sha256;

        // Stage 4-8: Layer A, Layer B, Layer C Verification + Z3/CVC5/Alethe Kernel
        if (diags.items.len == 0) {
            for (all_mods.items) |*m| {
                const layer_str = m.layer orelse "";
                if (opts.enable_a and std.mem.eql(u8, layer_str, "a")) {
                    try layer_a.verifyLayerAModule(alloc, io, m, opts.out_dir, &checks, &diags);
                } else if (opts.enable_b and std.mem.eql(u8, layer_str, "b")) {
                    try layer_b.verifyLayerBModule(alloc, io, m, opts.default_mailbox_cap, opts.out_dir, &checks, &diags);
                } else if (opts.enable_c and m.is_nif_stub) {
                    const bdir = inferBaseDir(m.file);
                    const nr = try layer_c.verifyLayerCNif(
                        alloc,
                        io,
                        m,
                        bdir,
                        opts.maxplus_threshold_us,
                        opts.precompiled_so_override,
                        opts.update_nif_receipt,
                        opts.out_dir,
                        &checks,
                        &diags,
                    );
                    if (nr) |res| try nif_results.append(alloc, res);
                }
            }
        }
    }

    // Stage 9: ECHIDNA 6-Kind Mutation Engine (runs only when proofs succeeded so far!)
    var mut_report = mutation.MutationReport{
        .total = 0,
        .excluded = 0,
        .caught = 0,
        .survived = 0,
        .score_pct = 100.0,
        .threshold_pct = opts.mutation_threshold,
        .records = &.{},
    };
    if (diags.items.len == 0 and opts.run_mutation and all_mods.items.len > 0) {
        mut_report = try mutation.runMutationSuite(
            alloc,
            io,
            all_mods.items,
            opts.mutation_threshold,
            opts.exclude_guards,
            opts.out_dir,
            &diags,
        );
    }

    // Stage 10: the trust level comes only from the checks that ran (H11).
    const records = try alloc.alloc(evidence.Evidence, checks.items.len);
    for (checks.items, records) |c, *r| r.* = evidenceOf(c);
    const computed_level = evidence.runLevel(records);
    const ref_file: []const u8 = if (all_mods.items.len > 0)
        all_mods.items[0].file
    else if (opts.paths.len > 0)
        opts.paths[0]
    else
        ".";

    // A run with no level fails, even where no layer raised a diagnostic.
    if (diags.items.len == 0 and computed_level == null) {
        var bare: ?smt.ObligationCheck = null;
        var bare_refuted = false;
        for (checks.items, records) |c, r| {
            if (evidence.level(r) == null) {
                bare = c;
                bare_refuted = r.refuted;
                break;
            }
        }
        if (bare != null and bare_refuted) {
            const c = bare.?;
            try diags.append(alloc, .{
                .code = "Q-503",
                .file = ref_file,
                .line = 1,
                .col = 1,
                .message = try std.fmt.allocPrint(alloc, "Solvers disagree on `{s}`: z3 answered `{s}` and cvc5 answered `{s}`. An answer of `sat` is a counterexample, so the run has no trust level", .{ c.id, @tagName(c.z3_status), @tagName(c.cvc5_status) }),
            });
        } else {
            try diags.append(alloc, .{
                .code = "Q-505",
                .file = ref_file,
                .line = 1,
                .col = 1,
                .message = if (bare) |c|
                    try std.fmt.allocPrint(alloc, "Obligation `{s}` has no passed check (no solver answered `unsat`), so the run has no trust level", .{c.id})
                else
                    "The run checked no obligation, so it has no trust level",
            });
        }
    }

    if (diags.items.len == 0 and opts.require_level_5) {
        if (computed_level) |lvl| {
            if (lvl < 5) {
                try diags.append(alloc, .{
                    .code = "Q-504",
                    .file = ref_file,
                    .line = 1,
                    .col = 1,
                    .message = try std.fmt.allocPrint(alloc, "This run reached trust level {d}; `--require-level-5` needs Coq and Lean 4 kernel checks of the emitted `.v` and `.lean` obligations, and this version does not run them", .{lvl}),
                });
            }
        }
    }

    const trust_level: ?u8 = if (diags.items.len == 0) computed_level else null;

    var total_steps: usize = 0;
    var total_resolutions: usize = 0;
    for (checks.items) |c| {
        total_steps += c.alethe.steps;
        total_resolutions += c.alethe.resolutions;
    }

    var warrant_path: ?[]const u8 = null;
    // A Receipt is a batch-checked Warrant (QUINTESSENCE-EVIDENCE.adoc, "Two
    // objects, one ladder"). This version runs no batch kernel check, so it
    // writes no receipt (H11). The Warrant records the level and the evidence.
    const receipt_path: ?[]const u8 = null;

    if (trust_level) |lvl| {
        // Emit JCS `quintessence.warrant/v1`
        var wraw: std.ArrayList(u8) = .empty;
        try wraw.appendSlice(alloc, "{\"schema\":\"quintessence.warrant/v1\",\"qir_sha256\":");
        try jcs.writeString(alloc, &wraw, &qir_sha);
        try wraw.appendSlice(alloc, try std.fmt.allocPrint(
            alloc,
            ",\"trust_level\":{d},\"status\":\"{s}\",\"alethe_steps\":{d},\"alethe_resolutions\":{d},\"mutation_score\":",
            .{ lvl, evidence.warrantStatus(lvl), total_steps, total_resolutions },
        ));
        try writeMutationScore(alloc, &wraw, mut_report);
        try wraw.appendSlice(alloc, ",\"tools\":{\"cvc5\":");
        try jcs.writeString(alloc, &wraw, tc.cvc5_version orelse "unknown");
        try wraw.appendSlice(alloc, ",\"z3\":");
        try jcs.writeString(alloc, &wraw, tc.z3_version orelse "unknown");
        try wraw.appendSlice(alloc, "},\"obligations\":[");
        for (checks.items, records, 0..) |c, r, ci| {
            // A run with a level has a level for every obligation.
            const ol = evidence.level(r).?;
            if (ci > 0) try wraw.append(alloc, ',');
            try wraw.appendSlice(alloc, "{\"id\":");
            try jcs.writeString(alloc, &wraw, c.id);
            try wraw.appendSlice(alloc, ",\"kind\":");
            try jcs.writeString(alloc, &wraw, c.kind);
            try wraw.appendSlice(alloc, ",\"smt_sha256\":");
            try jcs.writeString(alloc, &wraw, &c.smt_sha256);
            try wraw.appendSlice(alloc, ",\"alethe_sha256\":");
            try jcs.writeString(alloc, &wraw, &c.alethe.proof_sha256);
            try wraw.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                ",\"alethe_steps\":{d},\"rewrite_holes\":{d},\"trust_level\":{d},\"status\":\"{s}\",\"evidence\":",
                .{ c.alethe.steps, c.alethe.rewrite_holes, ol, evidence.warrantStatus(ol) },
            ));
            try writeEvidence(alloc, &wraw, r);
            try wraw.append(alloc, '}');
        }
        try wraw.appendSlice(alloc, "]}");
        const wcanon = try jcs.canonicalizeJsonText(alloc, wraw.items);
        const wp = try std.fmt.allocPrint(alloc, "{s}/warrant.json", .{opts.out_dir});
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = wp, .data = wcanon });
        warrant_path = wp;
    }

    const exit_code = errors.worstExitCode(diags.items);
    const formatted = switch (opts.format) {
        .human => try renderHuman(alloc, all_mods.items, checks.items, records, nif_results.items, mut_report, diags.items, trust_level, warrant_path, exit_code),
        .json => try renderJson(alloc, all_mods.items, checks.items, nif_results.items, mut_report, diags.items, trust_level, &qir_sha, warrant_path, receipt_path, exit_code),
        .sarif => try renderSarif(alloc, diags.items),
    };

    return .{
        .exit_code = exit_code,
        .trust_level = trust_level,
        .modules_checked = all_mods.items.len,
        .obligations_proved = checks.items.len,
        .alethe_steps = total_steps,
        .alethe_resolutions = total_resolutions,
        .mutation_score = mut_report.score_pct,
        .warrant_path = warrant_path,
        .receipt_path = receipt_path,
        .output_text = formatted,
    };
}

fn boolText(x: bool) []const u8 {
    return if (x) "true" else "false";
}

/// True when no proof-relevant mutant ran, so a mutation score would be vacuous.
fn mutationVacuous(m: mutation.MutationReport) bool {
    return m.total == m.excluded;
}

fn writeMutationScore(alloc: std.mem.Allocator, out: *std.ArrayList(u8), m: mutation.MutationReport) !void {
    if (mutationVacuous(m)) {
        try out.appendSlice(alloc, "null");
    } else {
        try out.appendSlice(alloc, try std.fmt.allocPrint(alloc, "{d:.2}", .{m.score_pct}));
    }
}

fn writeEvidence(alloc: std.mem.Allocator, out: *std.ArrayList(u8), e: evidence.Evidence) !void {
    try out.appendSlice(alloc, try std.fmt.allocPrint(
        alloc,
        "{{\"cert_hole_steps\":{d},\"cert_kernel_checked\":{s},\"cert_present\":{s},\"cert_rules_checked\":{s},\"cert_shape_checked\":{s},\"cvc5_unsat\":{s},\"kernel_coq\":{s},\"kernel_lean\":{s},\"refuted\":{s},\"z3_unsat\":{s}}}",
        .{
            e.cert_hole_steps,
            boolText(e.cert_kernel_checked),
            boolText(e.cert_present),
            boolText(e.cert_rules_checked),
            boolText(e.cert_shape_checked),
            boolText(e.cvc5_unsat),
            boolText(e.kernel_coq),
            boolText(e.kernel_lean),
            boolText(e.refuted),
            boolText(e.z3_unsat),
        },
    ));
}

fn renderHuman(
    alloc: std.mem.Allocator,
    mods: []const ast.ModuleAst,
    checks: []const smt.ObligationCheck,
    records: []const evidence.Evidence,
    nifs: []const layer_c.NifAnalysisResult,
    mut: mutation.MutationReport,
    diags: []const errors.Diagnostic,
    trust_level: ?u8,
    warrant_path: ?[]const u8,
    exit_code: errors.ExitCode,
) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    try out.appendSlice(alloc, "Quintessence Verification Suite v0.1.0\n");
    try out.appendSlice(alloc, "------------------------------------------------------------\n");
    for (mods) |m| {
        try out.appendSlice(alloc, try std.fmt.allocPrint(
            alloc,
            "  Module   {s} (layer :{s})  [{s}]\n",
            .{ m.name, m.layer orelse "?", m.file },
        ));
    }
    if (checks.len > 0) {
        try out.appendSlice(alloc, "\nObligations (trust level from the checks that ran; certificate = structural Alethe check):\n");
        for (checks, records) |c, r| {
            const tag = if (evidence.level(r)) |l|
                try std.fmt.allocPrint(alloc, "L{d}", .{l})
            else
                "--";
            const cert: []const u8 = if (!r.cert_present)
                "absent"
            else if (r.cert_shape_checked)
                "shape-ok"
            else
                "shape-failed";
            try out.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "  [{s}] {s}  z3={s}  cvc5={s}  certificate={s} ({d} steps, {d} res, {d} hole)\n",
                .{
                    tag,
                    c.id,
                    @tagName(c.z3_status),
                    @tagName(c.cvc5_status),
                    cert,
                    c.alethe.steps,
                    c.alethe.resolutions,
                    c.alethe.rewrite_holes,
                },
            ));
        }
    }
    if (nifs.len > 0) {
        try out.appendSlice(alloc, "\nLayer C Native NIF Verification:\n");
        for (nifs) |n| {
            try out.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "  [OK] {s} -> {s}\n       MaxPlus={s} => {d} us <= 1000 us (`schedule: {s}`)\n       dlopen ABI symbols={d}, unit_tests=PASS, sha256={s}...\n",
                .{ n.zig_source_path, n.compiled_so_path, n.maxplus_expr, n.maxplus_bound_us, n.required_schedule, n.dlopen_symbols_verified, n.binary_sha256[0..16] },
            ));
        }
    }
    if (mut.total > 0) {
        try out.appendSlice(alloc, try std.fmt.allocPrint(
            alloc,
            "\nECHIDNA 6-Kind Mutation Report:\n  Caught {d}/{d} proof-relevant mutants ({d} guard mutant(s) excluded) -> Score: {d:.2}% (gate >= {d:.2}%)\n",
            .{ mut.caught, mut.total - mut.excluded, mut.excluded, mut.score_pct, mut.threshold_pct },
        ));
        for (mut.records) |mr| {
            if (std.mem.eql(u8, mr.status, "survived")) {
                try out.appendSlice(alloc, try std.fmt.allocPrint(
                    alloc,
                    "    [SURVIVED] {s} ({s}) on `{s}`\n",
                    .{ mr.id, mr.kind, mr.target },
                ));
            }
        }
    }
    if (diags.len > 0) {
        try out.appendSlice(alloc, "\nDiagnostics:\n");
        for (diags) |d| {
            try out.appendSlice(alloc, try std.fmt.allocPrint(
                alloc,
                "  ERROR [{s}] {s}:{d}:{d}: {s}\n",
                .{ d.code, d.file, d.line, d.col, d.message },
            ));
            if (d.counterexample) |cx| {
                try out.appendSlice(alloc, try std.fmt.allocPrint(alloc, "    Counterexample / Witness:\n    {s}\n", .{cx}));
            }
            if (errors.lookup(d.code)) |spec| {
                try out.appendSlice(alloc, try std.fmt.allocPrint(alloc, "    Rule: {s}\n    Remedy: {s}\n", .{ spec.rule, spec.remedy }));
            }
        }
    }
    try out.appendSlice(alloc, "------------------------------------------------------------\n");
    if (trust_level) |lvl| {
        var n_z3: usize = 0;
        var n_cvc5: usize = 0;
        var n_shape: usize = 0;
        var n_rules: usize = 0;
        var n_coq: usize = 0;
        var n_lean: usize = 0;
        var holes: usize = 0;
        for (records) |r| {
            if (r.z3_unsat) n_z3 += 1;
            if (r.cvc5_unsat) n_cvc5 += 1;
            if (r.cert_shape_checked) n_shape += 1;
            if (r.cert_rules_checked) n_rules += 1;
            if (r.kernel_coq) n_coq += 1;
            if (r.kernel_lean) n_lean += 1;
            holes += r.cert_hole_steps;
        }
        const n = records.len;
        const score = if (mutationVacuous(mut))
            "n/a"
        else
            try std.fmt.allocPrint(alloc, "{d:.2}%", .{mut.score_pct});
        try out.appendSlice(alloc, try std.fmt.allocPrint(
            alloc,
            "{s}  TrustLevel={d}  Obligations={d}  MutationScore={s}  Exit=0\n" ++
                "  Evidence: z3 unsat {d}/{d}, cvc5 unsat {d}/{d}, certificate shape-ok {d}/{d} ({d} hole steps), rules checked {d}/{d}, Coq {d}/{d}, Lean {d}/{d}\n" ++
                "  Warrant: {s} (status {s})\n" ++
                "  Receipt: none (a receipt needs the batch Coq and Lean 4 kernel checks)\n",
            .{
                evidence.headline(lvl), lvl,                     checks.len,                  score,
                n_z3,                   n,                       n_cvc5,                      n,
                n_shape,                n,                       holes,                       n_rules,
                n,                      n_coq,                   n,                           n_lean,
                n,                      warrant_path orelse "-", evidence.warrantStatus(lvl),
            },
        ));
    } else {
        try out.appendSlice(alloc, try std.fmt.allocPrint(
            alloc,
            "FAILED    Diagnostics={d}  Exit={d}\n",
            .{ diags.len, @backingInt(exit_code) },
        ));
    }
    return out.toOwnedSlice(alloc);
}

fn renderJson(
    alloc: std.mem.Allocator,
    mods: []const ast.ModuleAst,
    checks: []const smt.ObligationCheck,
    nifs: []const layer_c.NifAnalysisResult,
    mut: mutation.MutationReport,
    diags: []const errors.Diagnostic,
    trust_level: ?u8,
    qir_sha: *const [64]u8,
    warrant_path: ?[]const u8,
    receipt_path: ?[]const u8,
    exit_code: errors.ExitCode,
) ![]const u8 {
    _ = nifs;
    var raw: std.ArrayList(u8) = .empty;
    try raw.appendSlice(alloc, "{\"schema\":\"quintessence.report/v1\",\"status\":");
    try jcs.writeString(alloc, &raw, evidence.reportStatus(trust_level));
    try raw.appendSlice(alloc, ",\"qir_sha256\":");
    try jcs.writeString(alloc, &raw, qir_sha);
    try raw.appendSlice(alloc, try std.fmt.allocPrint(alloc, ",\"exit_code\":{d},\"trust_level\":", .{@backingInt(exit_code)}));
    if (trust_level) |lvl| {
        try raw.appendSlice(alloc, try std.fmt.allocPrint(alloc, "{d}", .{lvl}));
    } else {
        try raw.appendSlice(alloc, "null");
    }
    try raw.appendSlice(alloc, try std.fmt.allocPrint(
        alloc,
        ",\"modules_checked\":{d},\"obligations_proved\":{d},\"mutation\":{{\"caught\":{d},\"excluded\":{d},\"score\":",
        .{ mods.len, checks.len, mut.caught, mut.excluded },
    ));
    try writeMutationScore(alloc, &raw, mut);
    try raw.appendSlice(alloc, try std.fmt.allocPrint(
        alloc,
        ",\"survived\":{d},\"total\":{d}}},\"warrant_path\":",
        .{ mut.survived, mut.total },
    ));
    if (warrant_path) |wp| try jcs.writeString(alloc, &raw, wp) else try raw.appendSlice(alloc, "null");
    try raw.appendSlice(alloc, ",\"receipt_path\":");
    if (receipt_path) |rp| try jcs.writeString(alloc, &raw, rp) else try raw.appendSlice(alloc, "null");
    try raw.appendSlice(alloc, ",\"diagnostics\":[");
    for (diags, 0..) |d, i| {
        if (i > 0) try raw.append(alloc, ',');
        try raw.appendSlice(alloc, "{\"code\":");
        try jcs.writeString(alloc, &raw, d.code);
        try raw.appendSlice(alloc, ",\"file\":");
        try jcs.writeString(alloc, &raw, d.file);
        try raw.appendSlice(alloc, try std.fmt.allocPrint(alloc, ",\"line\":{d},\"col\":{d},\"message\":", .{ d.line, d.col }));
        try jcs.writeString(alloc, &raw, d.message);
        try raw.append(alloc, '}');
    }
    try raw.appendSlice(alloc, "]}");
    return jcs.canonicalizeJsonText(alloc, raw.items);
}

fn renderSarif(alloc: std.mem.Allocator, diags: []const errors.Diagnostic) ![]const u8 {
    var raw: std.ArrayList(u8) = .empty;
    try raw.appendSlice(alloc, "{\"$schema\":\"https://json.schemastore.org/sarif-2.1.0.json\",\"version\":\"2.1.0\",\"runs\":[{\"tool\":{\"driver\":{\"name\":\"Quintessence\",\"version\":\"0.1.0\"}},\"results\":[");
    for (diags, 0..) |d, i| {
        if (i > 0) try raw.append(alloc, ',');
        try raw.appendSlice(alloc, "{\"ruleId\":");
        try jcs.writeString(alloc, &raw, d.code);
        try raw.appendSlice(alloc, ",\"level\":\"error\",\"message\":{\"text\":");
        try jcs.writeString(alloc, &raw, d.message);
        try raw.appendSlice(alloc, "},\"locations\":[{\"physicalLocation\":{\"artifactLocation\":{\"uri\":");
        try jcs.writeString(alloc, &raw, d.file);
        try raw.appendSlice(alloc, try std.fmt.allocPrint(alloc, "}},\"region\":{{\"startLine\":{d},\"startColumn\":{d}}}}}]}}", .{ d.line, d.col }));
    }
    try raw.appendSlice(alloc, "]}]}");
    return jcs.canonicalizeJsonText(alloc, raw.items);
}
