// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// Quintessence FFI & Verifier Core Integration Tests.
//
// Exercises:
//   1. Linear handle lifecycle & null safety across the C-ABI boundary
//   2. Native Alethe S-expression Proof-DAG Kernel checker (accepts valid QED
//      refutation trees, rejects forward/undefined premises, unclosed anchors,
//      and non-empty root clauses)
//   3. Stage 1 G0a-G0c Firewall (`Q-101`, `Q-102`, `Q-105`, `Q-206`)
//   4. Layer C `MaxPlus` WCET static analyzer & C1 null-guard enforcement

const std = @import("std");
const ffi = @import("quintessence_ffi");
const core = @import("quintessence_core");

test "FFI handle lifecycle, version, and null safety" {
    const handle = ffi.quintessence_init() orelse return error.InitFailed;
    defer ffi.quintessence_free(handle);

    try std.testing.expectEqual(ffi.Result.ok, ffi.quintessence_process(handle, 42));
    const s = ffi.quintessence_get_string(handle) orelse return error.NullStr;
    defer ffi.quintessence_free_string(s);
    try std.testing.expectEqualStrings("0.1.0", std.mem.span(s));
}

test "Alethe proof kernel accepts valid QED proof and rejects malformed proofs" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const valid_proof =
        \\(
        \\(assume a0 (> x 10))
        \\(assume a1 (<= x 5))
        \\(anchor :step t1)
        \\(assume t1.a0 (> x 10))
        \\(step t1 (cl false) :rule subproof :discharge (t1.a0))
        \\(step t2 (cl) :rule resolution :premises (a0 a1 t1))
        \\)
    ;
    const ok_stats = try core.smt.checkAletheProof(alloc, valid_proof);
    try std.testing.expect(ok_stats.valid_qed);
    try std.testing.expectEqual(@as(usize, 2), ok_stats.steps);
    try std.testing.expectEqual(@as(usize, 1), ok_stats.resolutions);
    try std.testing.expectEqual(@as(usize, 1), ok_stats.subproofs);

    // Reject proof whose premise `t99` has not been proved yet (cycle / forward ref)
    const bad_premise =
        \\(
        \\(assume a0 (> x 10))
        \\(step t2 (cl) :rule resolution :premises (a0 t99))
        \\)
    ;
    const bad1 = try core.smt.checkAletheProof(alloc, bad_premise);
    try std.testing.expect(!bad1.valid_qed);

    // Reject proof that ends on a non-empty clause instead of `(cl)`
    const non_empty =
        \\(
        \\(assume a0 (> x 10))
        \\(step t1 (cl (> x 0)) :rule resolution :premises (a0))
        \\)
    ;
    const bad2 = try core.smt.checkAletheProof(alloc, non_empty);
    try std.testing.expect(!bad2.valid_qed);
}

test "Firewall rejects Code.eval_string (Q-101), dynamic apply/3 (Q-102), and exfiltration caps (Q-206)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const bad_ex =
        \\defmodule BadMod do
        \\  use Quintessence.Face, layer: :a
        \\  @cap [:fs_read, :net_send]
        \\  def run(src, m, f) do
        \\    _ = Code.eval_string(src)
        \\    apply(m, f, [])
        \\  end
        \\end
    ;
    const mods = try core.ast.parseFile(alloc, "bad_mod.ex", bad_ex);
    try std.testing.expectEqual(@as(usize, 1), mods.len);
    var diags: std.ArrayList(core.errors.Diagnostic) = .empty;
    try core.firewall.checkModule(alloc, &mods[0], &diags);
    try std.testing.expectEqual(@as(usize, 3), diags.items.len);
    try std.testing.expectEqualStrings("Q-206", diags.items[0].code);
    try std.testing.expectEqualStrings("Q-101", diags.items[1].code);
    try std.testing.expectEqualStrings("Q-102", diags.items[2].code);
}

fn findFunc(m: core.ast.ModuleAst, name: []const u8) ?core.ast.FuncDecl {
    for (m.funcs) |f| {
        if (std.mem.eql(u8, f.name, name)) return f;
    }
    return null;
}

test "Parse ledger records each construct the parser does not read exactly (hole H6)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Each function but `clean` holds one construct that the parser misread at
    // b676f61; tests/quintessence/falsifiers has the end-to-end cases.
    const src =
        \\defmodule Ledger do
        \\  use Quintessence.Face, layer: :a
        \\  def bang(x), do: !(x > 0)
        \\  def amp(x), do: x > 0 && true
        \\  def bar(x), do: x > 0 || false
        \\  def sub(l, m), do: l -- m
        \\  def big(x), do: x + 18446744073709551616
        \\  def lead(x) do
        \\    x
        \\    - 1
        \\  end
        \\  def call(x) do
        \\    abs x
        \\  end
        \\  def clean(x), do: x + 1
        \\end
    ;
    const mods = try core.ast.parseFile(alloc, "ledger.ex", src);
    try std.testing.expectEqual(@as(usize, 1), mods.len);
    const Want = struct { name: []const u8, what: []const u8 };
    const want = [_]Want{
        .{ .name = "bang", .what = "the character `!`" },
        .{ .name = "amp", .what = "the character `&`" },
        .{ .name = "bar", .what = "the operator `||`" },
        .{ .name = "sub", .what = "the operator `--`" },
        .{ .name = "big", .what = "the integer `18446744073709551616`, which does not fit in 64 bits" },
        .{ .name = "lead", .what = "a line that starts with `-` (Elixir reads it as a new expression)" },
        .{ .name = "call", .what = "a second expression on the same line as the one before (a call without parentheses?)" },
    };
    for (want) |w| {
        const f = findFunc(mods[0], w.name) orelse return error.MissingFunction;
        const l = f.lossy orelse return error.InexactReadNotRecorded;
        try std.testing.expectEqualStrings(w.what, l.what);
    }
    const clean = findFunc(mods[0], "clean") orelse return error.MissingFunction;
    try std.testing.expect(clean.lossy == null);
    try std.testing.expect(mods[0].lossy == null);

    // A contract with no function after it belongs to no function: the whole
    // module is marked, and Layer A refuses every function in it.
    const dangling =
        \\defmodule Dangling do
        \\  use Quintessence.Face, layer: :a
        \\  def f(x), do: x
        \\  @post spec(result == 0)
        \\end
    ;
    const dmods = try core.ast.parseFile(alloc, "dangling.ex", dangling);
    try std.testing.expectEqual(@as(usize, 1), dmods.len);
    const ml = dmods[0].lossy orelse return error.InexactReadNotRecorded;
    try std.testing.expectEqualStrings("a contract with no function after it", ml.what);
}

test "Parser keeps its place after a misread and reads attributes where they are used (hole H6)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Each of semi to shift was misread at b676f61; the parser now notes it
    // and goes on from the closer that matches, so `clean` is read in place.
    const src =
        \\defmodule Resync do
        \\  use Quintessence.Face, layer: :a
        \\  def semi(x), do: (x;
        \\    x + 1)
        \\  def cnd(x) do
        \\    cond do
        \\      true -> x
        \\    end
        \\  end
        \\  def rsc(x) do
        \\    x
        \\  rescue
        \\    _ -> 0
        \\  end
        \\  def shift(x), do: x <<< 1
        \\  @k 5
        \\  def k5(x), do: @k
        \\  @k 6
        \\  def k6(x), do: @k
        \\  def clean(x), do: x + 1
        \\end
    ;
    const mods = try core.ast.parseFile(alloc, "resync.ex", src);
    try std.testing.expectEqual(@as(usize, 1), mods.len);
    const Want = struct { name: []const u8, what: []const u8 };
    const want = [_]Want{
        .{ .name = "semi", .what = "`x` where `)` should be" },
        .{ .name = "cnd", .what = "`do` where `end` should be" },
        .{ .name = "rsc", .what = "`rescue` where `end` should be" },
        .{ .name = "shift", .what = "the operator `<<<`" },
    };
    for (want) |w| {
        const f = findFunc(mods[0], w.name) orelse return error.MissingFunction;
        const l = f.lossy orelse return error.InexactReadNotRecorded;
        try std.testing.expectEqualStrings(w.what, l.what);
    }
    const clean = findFunc(mods[0], "clean") orelse return error.MissingFunction;
    try std.testing.expect(clean.lossy == null);
    try std.testing.expect(mods[0].lossy == null);
    // `@k` holds 5 where k5 is defined and 6 where k6 is.
    const k5 = findFunc(mods[0], "k5") orelse return error.MissingFunction;
    const k6 = findFunc(mods[0], "k6") orelse return error.MissingFunction;
    try std.testing.expectEqual(@as(i64, 5), k5.clauses[0].body.int_val);
    try std.testing.expectEqual(@as(i64, 6), k6.clauses[0].body.int_val);

    // A block at module level that the parser does not read marks the whole
    // module, and its `end` no longer ends the module: g is still read.
    const nested =
        \\defmodule Outer do
        \\  use Quintessence.Face, layer: :a
        \\  defmodule Inner do
        \\    def h(x), do: x
        \\  end
        \\  def g(x), do: x
        \\end
    ;
    const nmods = try core.ast.parseFile(alloc, "nested.ex", nested);
    try std.testing.expectEqual(@as(usize, 1), nmods.len);
    const nl = nmods[0].lossy orelse return error.InexactReadNotRecorded;
    try std.testing.expectEqualStrings("module-level code (`defmodule`)", nl.what);
    try std.testing.expect(findFunc(nmods[0], "g") != null);
    try std.testing.expect(findFunc(nmods[0], "h") == null);
}

test "parseIntExact reads 64-bit integers and refuses the rest (hole H6)" {
    try std.testing.expectEqual(@as(?i64, 1_048_576), core.ast.parseIntExact("1_048_576"));
    try std.testing.expectEqual(@as(?i64, 9_223_372_036_854_775_807), core.ast.parseIntExact("9223372036854775807"));
    try std.testing.expectEqual(@as(?i64, null), core.ast.parseIntExact("9223372036854775808"));
    try std.testing.expectEqual(@as(?i64, null), core.ast.parseIntExact("18446744073709551616"));
}
