// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// Layer A Verifier: Pure Sequential Elixir Subset -> SMT-LIB 2.6 VCs + BitVec
// Lemmas + TINI Non-Interference + Vacuity Probes (V1, V2).

const std = @import("std");
const ast = @import("elixir_ast.zig");
const errors = @import("errors.zig");
const smt = @import("smt_alethe.zig");

pub const RecCall = struct {
    /// Every argument of the call, lowered: the measure and the `@pre` are
    /// evaluated at all of them, not at the first one only.
    args_smt: []const []const u8,
    guard_smt: []const u8,
};

/// `(let ((p0 a0) (p1 a1) ...) body)`. SMT-LIB binds a `let` in parallel, so
/// this is the simultaneous substitution of every parameter.
fn letAll(alloc: std.mem.Allocator, params: []const []const u8, args: []const []const u8, body: []const u8) ![]const u8 {
    if (params.len == 0) return body;
    var buf: std.ArrayList(u8) = .empty;
    try buf.appendSlice(alloc, "(let (");
    for (params, args) |p, a| {
        try buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, "({s} {s})", .{ p, a }));
    }
    try buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, ") {s})", .{body}));
    return buf.toOwnedSlice(alloc);
}

/// Elixir `div/2` truncates toward zero; SMT-LIB `div` is Euclidean, and the
/// two differ when the dividend is negative (`div(-7, 2)` is -3, not -4).
fn truncDiv(alloc: std.mem.Allocator, a: []const u8, b: []const u8) ![]const u8 {
    return std.fmt.allocPrint(alloc, "(ite (>= {s} 0) (div {s} {s}) (- (div (- {s}) {s})))", .{ a, a, b, a, b });
}

/// `b` is the expression `a - 1`, with `a` a variable: the `band(n, n - 1)`
/// shape, and no other mask.
fn isPredecessorOf(b: *const ast.Expr, a: *const ast.Expr) bool {
    if (a.* != .var_ref or b.* != .bin_op) return false;
    const op = b.bin_op;
    return std.mem.eql(u8, op.op, "-") and
        op.lhs.* == .var_ref and std.mem.eql(u8, op.lhs.var_ref, a.var_ref) and
        op.rhs.* == .int_val and op.rhs.int_val == 1;
}

/// The one `case` shape with an exact encoding: `[] -> ...` and then
/// `[_ | tail] -> ...`, no guards, an ignored head and a variable tail.
fn isListRecursionShape(arms: []const ast.CaseArm) bool {
    if (arms.len != 2) return false;
    const nil = arms[0];
    const cons = arms[1];
    if (nil.guard != null or cons.guard != null) return false;
    if (nil.pattern.* != .list_lit or nil.pattern.list_lit.len != 0) return false;
    if (cons.pattern.* != .list_cons) return false;
    const head = cons.pattern.list_cons.head;
    const tail = cons.pattern.list_cons.tail;
    return head.* == .var_ref and std.mem.startsWith(u8, head.var_ref, "_") and tail.* == .var_ref;
}

const ExprSort = enum { int_sort, bool_sort };

fn inferSort(e: *const ast.Expr) ExprSort {
    return switch (e.*) {
        .bool_val, .unary_not => .bool_sort,
        .var_ref => |v| if (std.mem.endsWith(u8, v, "?")) .bool_sort else .int_sort,
        .bin_op => |b| if (std.mem.eql(u8, b.op, "+") or std.mem.eql(u8, b.op, "-") or std.mem.eql(u8, b.op, "*") or std.mem.eql(u8, b.op, "/"))
            .int_sort
        else
            .bool_sort,
        .call => |c| if (std.mem.endsWith(u8, c.func, "?")) .bool_sort else .int_sort,
        .if_expr => |ie| inferSort(ie.then_br),
        .let_bind => |lb| inferSort(lb.body),
        .case_expr => |ce| if (ce.arms.len > 0) inferSort(ce.arms[0].body) else .int_sort,
        else => .int_sort,
    };
}

pub const SmtLowerCtx = struct {
    alloc: std.mem.Allocator,
    mod: *const ast.ModuleAst,
    fn_name: []const u8,
    uses_band_n_minus_1: bool = false,
    rec_calls: std.ArrayList(RecCall) = .empty,
    pat_binds: std.ArrayList(struct { name: []const u8, val: []const u8 }) = .empty,
    /// Number of parameters of the function under check. A call with the same
    /// name and another arity is a different function, not a recursive call.
    arity: usize = 0,
    /// The first construct this version cannot translate exactly. A function
    /// with a refusal gets no obligation at all: it is refused (`Q-207`), not
    /// approximated (H6 in `docs/plan/ULTRAPLAN.adoc`).
    refusal: ?[]const u8 = null,
    /// The `=` bindings in scope, outermost first, each under a fresh name.
    let_stack: std.ArrayList(struct { name: []const u8, val: []const u8 }) = .empty,
    let_count: usize = 0,

    /// Wrap `term` in every `=` binding in scope. A recursive call's arguments
    /// and the conditions that guard it are stated at the top of an obligation,
    /// outside the scope they were written in; they used to read a rebound name
    /// as the parameter it shadows (falsifier f30).
    fn close(self: *SmtLowerCtx, term: []const u8) ![]const u8 {
        var t = term;
        var i: usize = self.let_stack.items.len;
        while (i > 0) {
            i -= 1;
            const b = self.let_stack.items[i];
            t = try std.fmt.allocPrint(self.alloc, "(let (({s} {s})) {s})", .{ b.name, b.val, t });
        }
        return t;
    }

    /// Record why the function cannot be encoded and return a placeholder.
    /// The placeholder never reaches a solver: the caller checks `refusal`
    /// before it builds any obligation.
    fn refuse(self: *SmtLowerCtx, comptime fmt: []const u8, args: anytype) ![]const u8 {
        if (self.refusal == null) self.refusal = try std.fmt.allocPrint(self.alloc, fmt, args);
        return "0";
    }

    pub fn lower(self: *SmtLowerCtx, e: *const ast.Expr, active_guard: []const u8) anyerror![]const u8 {
        switch (e.*) {
            .int_val => |n| {
                if (n < 0) return std.fmt.allocPrint(self.alloc, "(- {d})", .{-n});
                return std.fmt.allocPrint(self.alloc, "{d}", .{n});
            },
            .bool_val => |b| return if (b) "true" else "false",
            .bin_zeros => |nbytes| return std.fmt.allocPrint(self.alloc, "(mk_bin_len {d})", .{nbytes}),
            // An atom used to become an integer hash. An integer argument then
            // compared equal to an atom, and `x == :ok` "held" for the integer
            // 698159 (falsifier f26). Atoms have no exact encoding yet.
            .atom_val => |a| return self.refuse("the atom `:{s}`", .{a}),
            .var_ref => |v| {
                const sv = try sanitizeIdent(self.alloc, v);
                var bi: usize = self.pat_binds.items.len;
                while (bi > 0) {
                    bi -= 1;
                    if (std.mem.eql(u8, self.pat_binds.items[bi].name, sv)) {
                        return self.pat_binds.items[bi].val;
                    }
                }
                return sv;
            },
            .attr_ref => |aname| {
                // The parser replaces `@k` by the integer it holds where it is
                // used. What is left has no integer literal value there: it
                // used to read as 0 (falsifier f24), or as a value given to
                // `@k` only below the use.
                return self.refuse("the module attribute `@{s}`, which has no integer literal value where it is used", .{aname});
            },
            // A field access used to become a constant named after the variable,
            // which was never declared and names two values when the variable
            // is rebound (falsifier f29).
            .field_access => |fa| return self.refuse("the field access `.{s}`", .{fa.field}),
            .unary_not => |u| return std.fmt.allocPrint(self.alloc, "(not {s})", .{try self.lower(u, active_guard)}),
            .unary_neg => |u| return std.fmt.allocPrint(self.alloc, "(- {s})", .{try self.lower(u, active_guard)}),
            .bin_op => |b| {
                // Only operators whose SMT-LIB meaning is their Elixir meaning on
                // integers and booleans. `/` is float division in Elixir.
                const same_meaning = [_][]const u8{ "+", "-", "*", "<", ">", "<=", ">=", "and", "or" };
                const is_eq = std.mem.eql(u8, b.op, "==");
                const is_ne = std.mem.eql(u8, b.op, "!=");
                var encoded = is_eq or is_ne;
                for (same_meaning) |op| {
                    if (std.mem.eql(u8, b.op, op)) encoded = true;
                }
                if (!encoded) return self.refuse("the operator `{s}`", .{b.op});
                const l = try self.lower(b.lhs, active_guard);
                const r = try self.lower(b.rhs, active_guard);
                if (is_eq) return std.fmt.allocPrint(self.alloc, "(= {s} {s})", .{ l, r });
                if (is_ne) return std.fmt.allocPrint(self.alloc, "(not (= {s} {s}))", .{ l, r });
                return std.fmt.allocPrint(self.alloc, "({s} {s} {s})", .{ b.op, l, r });
            },
            .let_bind => |lb| {
                // The parser keeps the name of a plain variable only. Any other
                // pattern on the left of `=` arrives as `_`, and the names it
                // binds kept the values they had before (falsifier f31).
                if (std.mem.eql(u8, lb.name, "_")) {
                    return self.refuse("a pattern on the left of `=` (only `variable = expression` is encoded)", .{});
                }
                const v = try self.lower(lb.val, active_guard);
                const src_name = try sanitizeIdent(self.alloc, lb.name);
                // A fresh name for every binding: `.` never occurs in a
                // sanitized Elixir name, so it cannot capture a parameter or
                // another binding.
                self.let_count += 1;
                const nm = try std.fmt.allocPrint(self.alloc, "{s}.{d}", .{ src_name, self.let_count });
                try self.pat_binds.append(self.alloc, .{ .name = src_name, .val = nm });
                try self.let_stack.append(self.alloc, .{ .name = nm, .val = v });
                const body = try self.lower(lb.body, active_guard);
                _ = self.let_stack.pop();
                _ = self.pat_binds.pop();
                return std.fmt.allocPrint(self.alloc, "(let (({s} {s})) {s})", .{ nm, v, body });
            },
            .if_expr => |ie| {
                const c = try self.lower(ie.cond, active_guard);
                const closed_c = try self.close(c);
                const g_then = try std.fmt.allocPrint(self.alloc, "(and {s} {s})", .{ active_guard, closed_c });
                const g_else = try std.fmt.allocPrint(self.alloc, "(and {s} (not {s}))", .{ active_guard, closed_c });
                const th = try self.lower(ie.then_br, g_then);
                const el = try self.lower(ie.else_br, g_else);
                return std.fmt.allocPrint(self.alloc, "(ite {s} {s} {s})", .{ c, th, el });
            },
            .case_expr => |ce| {
                // Only `[] -> ...` followed by `[_ | tail] -> ...` is encoded. Any
                // other `case` used to be read as its first arm, whatever the
                // scrutinee (falsifiers f18 and f20).
                if (!isListRecursionShape(ce.arms)) {
                    return self.refuse("this `case` expression (only `[] -> ...` followed by `[_ | tail] -> ...`, without guards, is encoded)", .{});
                }
                const scrut = try self.lower(ce.scrutinee, active_guard);
                {
                    const tail_name = try sanitizeIdent(self.alloc, ce.arms[1].pattern.list_cons.tail.var_ref);
                    const closed_scrut = try self.close(scrut);
                    const g_nil = try std.fmt.allocPrint(self.alloc, "(and {s} (= (list_len {s}) 0))", .{ active_guard, closed_scrut });
                    const g_cons = try std.fmt.allocPrint(self.alloc, "(and {s} (> (list_len {s}) 0))", .{ active_guard, closed_scrut });
                    const b_nil = try self.lower(ce.arms[0].body, g_nil);
                    const tail_term = try std.fmt.allocPrint(self.alloc, "(tail_of {s})", .{scrut});
                    try self.pat_binds.append(self.alloc, .{ .name = tail_name, .val = tail_term });
                    const b_cons = try self.lower(ce.arms[1].body, g_cons);
                    _ = self.pat_binds.pop();
                    return std.fmt.allocPrint(
                        self.alloc,
                        "(ite (= (list_len {s}) 0) {s} {s})",
                        .{ scrut, b_nil, b_cons },
                    );
                }
            },
            .call => |c| {
                if (c.target_mod == null) {
                    // A recursive call: same name, same arity. The symbol is
                    // uninterpreted, with no fact about its result. A fact the
                    // user never wrote, `f(...) >= 0`, used to make a false
                    // `@post` provable (falsifier f10). WP-28's call rule will
                    // assume the callee's `@post` here, justified by `@measure`.
                    if (std.mem.eql(u8, c.func, self.fn_name) and c.args.len == self.arity) {
                        var args: std.ArrayList([]const u8) = .empty;
                        var closed_args: std.ArrayList([]const u8) = .empty;
                        for (c.args) |a| {
                            const la = try self.lower(a, active_guard);
                            try args.append(self.alloc, la);
                            try closed_args.append(self.alloc, try self.close(la));
                        }
                        const args_smt = try args.toOwnedSlice(self.alloc);
                        try self.rec_calls.append(self.alloc, .{ .args_smt = try closed_args.toOwnedSlice(self.alloc), .guard_smt = active_guard });
                        const fn_sym = try sanitizeIdent(self.alloc, c.func);
                        if (args_smt.len == 0) return fn_sym;
                        return std.fmt.allocPrint(self.alloc, "({s} {s})", .{ fn_sym, try std.mem.join(self.alloc, " ", args_smt) });
                    }
                    if (std.mem.eql(u8, c.func, "byte_size") and c.args.len == 1) {
                        return std.fmt.allocPrint(self.alloc, "(byte_size {s})", .{try self.lower(c.args[0], active_guard)});
                    }
                    if (std.mem.eql(u8, c.func, "length") and c.args.len == 1) {
                        return std.fmt.allocPrint(self.alloc, "(list_len {s})", .{try self.lower(c.args[0], active_guard)});
                    }
                    if (std.mem.eql(u8, c.func, "abs") and c.args.len == 1) {
                        return std.fmt.allocPrint(self.alloc, "(abs {s})", .{try self.lower(c.args[0], active_guard)});
                    }
                    // Elixir `div` and `rem` truncate; SMT-LIB `div` and `mod` are
                    // Euclidean (falsifiers f15 and f16). A zero divisor raises in
                    // Elixir and is an unspecified value here: that only adds runs.
                    if (std.mem.eql(u8, c.func, "div") and c.args.len == 2) {
                        return truncDiv(self.alloc, try self.lower(c.args[0], active_guard), try self.lower(c.args[1], active_guard));
                    }
                    if (std.mem.eql(u8, c.func, "rem") and c.args.len == 2) {
                        const a = try self.lower(c.args[0], active_guard);
                        const b = try self.lower(c.args[1], active_guard);
                        return std.fmt.allocPrint(self.alloc, "(- {s} (* {s} {s}))", .{ a, b, try truncDiv(self.alloc, a, b) });
                    }
                    // `band(n, n - 1)` clears the lowest set bit. Every other mask
                    // used to be read the same way (falsifier f12).
                    if (std.mem.eql(u8, c.func, "band") and c.args.len == 2 and isPredecessorOf(c.args[1], c.args[0])) {
                        self.uses_band_n_minus_1 = true;
                        return std.fmt.allocPrint(self.alloc, "(kernighan_clear {s})", .{try self.lower(c.args[0], active_guard)});
                    }
                    return self.refuse("the call `{s}/{d}`", .{ c.func, c.args.len });
                }
                const tm = c.target_mod.?;
                // SHA-256 only: every algorithm used to give a 32-byte digest (falsifier f13).
                if (std.mem.eql(u8, tm, ":crypto") and std.mem.eql(u8, c.func, "hash") and c.args.len == 2 and
                    c.args[0].* == .atom_val and std.mem.eql(u8, c.args[0].atom_val, "sha256"))
                {
                    return std.fmt.allocPrint(self.alloc, "(sha256_digest {s})", .{try self.lower(c.args[1], active_guard)});
                }
                if (std.mem.eql(u8, tm, "Enum") and std.mem.eql(u8, c.func, "zip") and c.args.len == 2) {
                    return std.fmt.allocPrint(self.alloc, "(zip_bytes {s} {s})", .{ try self.lower(c.args[0], active_guard), try self.lower(c.args[1], active_guard) });
                }
                // A list of bytes, not the binary itself: it used to be read as
                // the identity, so `:binary.bin_to_list(x) == x` held (falsifier f33).
                if (std.mem.eql(u8, tm, ":binary") and std.mem.eql(u8, c.func, "bin_to_list") and c.args.len == 1) {
                    return std.fmt.allocPrint(self.alloc, "(bin_to_list {s})", .{try self.lower(c.args[0], active_guard)});
                }
                // Every other remote call is refused. That includes `Enum.reduce`,
                // whose reducer was ignored and read as an XOR popcount
                // (falsifier f22), and the worked example's own functions, which
                // were translated by module name.
                return self.refuse("the call `{s}.{s}/{d}`", .{ tm, c.func, c.args.len });
            },
            // Every other kind of expression used to read as 0 (falsifier f23).
            else => return self.refuse("this kind of expression", .{}),
        }
    }
};

pub fn sanitizeIdent(alloc: std.mem.Allocator, raw: []const u8) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    for (raw) |c| {
        if (c == '?') {
            try out.appendSlice(alloc, "_p");
        } else if (c == '!') {
            try out.appendSlice(alloc, "_bang");
        } else if (c == '.') {
            try out.append(alloc, '_');
        } else {
            try out.append(alloc, c);
        }
    }
    return out.toOwnedSlice(alloc);
}

const DOMAIN_DECLS =
    \\(declare-fun byte_size (Int) Int)
    \\(declare-fun list_len (Int) Int)
    \\(declare-fun tail_of (Int) Int)
    \\(declare-fun sha256_digest (Int) Int)
    \\(declare-fun mk_bin_len (Int) Int)
    \\(declare-fun zip_bytes (Int Int) Int)
    \\(declare-fun bin_to_list (Int) Int)
    \\(declare-fun kernighan_clear (Int) Int)
;

fn emitGroundDomainFacts(alloc: std.mem.Allocator, out: *std.ArrayList(u8), param_names: []const []const u8) !void {
    try out.appendSlice(alloc, "(assert (= (byte_size (mk_bin_len 32)) 32))\n");
    for (param_names) |pn| {
        try out.appendSlice(alloc, try std.fmt.allocPrint(
            alloc,
            \\(assert (>= (byte_size {s}) 0))
            \\(assert (>= (list_len {s}) 0))
            \\(assert (=> (> (list_len {s}) 0) (= (list_len (tail_of {s})) (- (list_len {s}) 1))))
            \\(assert (= (byte_size (sha256_digest {s})) 32))
            \\(assert (=> (> {s} 0) (and (>= (kernighan_clear {s}) 0) (< (kernighan_clear {s}) {s}))))
            \\
        ,
            .{ pn, pn, pn, pn, pn, pn, pn, pn, pn, pn },
        ));
    }
}

pub fn verifyLayerAModule(
    alloc: std.mem.Allocator,
    io: std.Io,
    mod: *const ast.ModuleAst,
    out_dir: []const u8,
    checks: *std.ArrayList(smt.ObligationCheck),
    diags: *std.ArrayList(errors.Diagnostic),
) !void {
    for (mod.funcs) |fn_decl| {
        if (fn_decl.clauses.len == 0) continue;

        // Collect canonical parameter names from the most general (last) clause
        const canon_clause = fn_decl.clauses[fn_decl.clauses.len - 1];
        var param_names: std.ArrayList([]const u8) = .empty;
        for (canon_clause.params, 0..) |pe, pidx| {
            if (pe.* == .var_ref) {
                try param_names.append(alloc, try sanitizeIdent(alloc, pe.var_ref));
            } else {
                try param_names.append(alloc, try std.fmt.allocPrint(alloc, "arg_{d}", .{pidx}));
            }
        }

        var ctx = SmtLowerCtx{ .alloc = alloc, .mod = mod, .fn_name = fn_decl.name, .arity = param_names.items.len };

        // Elixir runs every clause of a name and arity as one function, even
        // when another definition or a contract stands between them. The
        // parser starts a new declaration there, and a contract used to be
        // proved against the clauses after it alone (falsifier f43).
        var same_fn: usize = 0;
        for (mod.funcs) |other| {
            if (std.mem.eql(u8, other.name, fn_decl.name) and other.arity == fn_decl.arity) same_fn += 1;
        }
        if (same_fn > 1) {
            _ = try ctx.refuse("clauses split by another definition or by a contract (Elixir runs them as one function; keep the clauses together, with the contracts before the first)", .{});
        }
        // Text the parser did not read exactly. Proving a contract about what
        // the parser made of it proved nothing about the source (falsifiers
        // f34 to f42).
        // The function's own misread is named first; the module's, if any,
        // refuses every function in it.
        if (fn_decl.lossy) |l| {
            _ = try ctx.refuse("{s} (line {d}, column {d}), which the parser does not read exactly", .{ l.what, l.pos.line, l.pos.col });
        }
        if (mod.lossy) |l| {
            _ = try ctx.refuse("{s} (line {d}, column {d}), which the parser does not read exactly", .{ l.what, l.pos.line, l.pos.col });
        }
        // A parameter that is not a variable binds names the encoding does not
        // see. The first clause of the two-clause shape below is the exception.
        for (canon_clause.params, 0..) |pe, pidx| {
            if (pe.* != .var_ref) _ = try ctx.refuse("the pattern in parameter {d} (only variables are encoded)", .{pidx + 1});
        }

        // Lower the body. One clause is encoded as it is. Two clauses are
        // encoded when the first takes one integer literal and has no guard,
        // as in `defp popcount(0), do: 0; defp popcount(n), do: ...`: the
        // second clause then runs for every other value, so its guard is
        // `n != 0`, not `n > 0` (falsifier f25). Any other list of clauses used
        // to be read as its last clause (falsifier f19) and is refused.
        var body_smt: []const u8 = undefined;
        if (fn_decl.clauses.len == 1) {
            body_smt = try ctx.lower(canon_clause.body, "true");
        } else if (fn_decl.clauses.len == 2 and
            fn_decl.clauses[0].params.len == 1 and
            fn_decl.clauses[0].params[0].* == .int_val and
            fn_decl.clauses[0].guard == null and
            param_names.items.len == 1)
        {
            const lit_v = fn_decl.clauses[0].params[0].int_val;
            const p0 = param_names.items[0];
            const g0 = try std.fmt.allocPrint(alloc, "(= {s} {d})", .{ p0, lit_v });
            const g1 = try std.fmt.allocPrint(alloc, "(not (= {s} {d}))", .{ p0, lit_v });
            const b0 = try ctx.lower(fn_decl.clauses[0].body, g0);
            const b1 = try ctx.lower(fn_decl.clauses[1].body, g1);
            body_smt = try std.fmt.allocPrint(alloc, "(ite (= {s} {d}) {s} {s})", .{ p0, lit_v, b0, b1 });
        } else {
            body_smt = try ctx.refuse("a function of {d} clauses (only one clause, or `f(<integer>)` without a guard followed by `f(<variable>)`, is encoded)", .{fn_decl.clauses.len});
        }
        const body_rec_calls = ctx.rec_calls.items.len;

        // Lower every contract before any obligation is built, so that one
        // construct without an exact encoding refuses the whole function. No
        // `@pre` means `true`: an invented `n >= 0` used to stand in for a
        // missing one when the body used `band` (falsifier f14).
        var pre_conj: std.ArrayList(u8) = .empty;
        if (fn_decl.pres.len == 0) {
            try pre_conj.appendSlice(alloc, "true");
        } else if (fn_decl.pres.len == 1) {
            try pre_conj.appendSlice(alloc, try ctx.lower(fn_decl.pres[0], "true"));
        } else {
            try pre_conj.appendSlice(alloc, "(and");
            for (fn_decl.pres) |pr| {
                try pre_conj.append(alloc, ' ');
                try pre_conj.appendSlice(alloc, try ctx.lower(pr, "true"));
            }
            try pre_conj.append(alloc, ')');
        }
        const pre_smt = try pre_conj.toOwnedSlice(alloc);
        const meas_head: ?[]const u8 = if (fn_decl.measure != null and body_rec_calls > 0) try ctx.lower(fn_decl.measure.?, "true") else null;
        var post_smts: std.ArrayList([]const u8) = .empty;
        for (fn_decl.posts) |post_expr| try post_smts.append(alloc, try ctx.lower(post_expr, "true"));
        if (ctx.rec_calls.items.len != body_rec_calls) {
            _ = try ctx.refuse("a contract that calls `{s}` itself", .{fn_decl.name});
        }
        if (ctx.refusal) |why| {
            try diags.append(alloc, .{
                .code = "Q-207",
                .file = mod.file,
                .line = fn_decl.line,
                .col = fn_decl.col,
                .message = try std.fmt.allocPrint(alloc, "`{s}.{s}/{d}` is refused, not approximated: this version has no exact encoding of {s}", .{ mod.name, fn_decl.name, fn_decl.arity, why }),
            });
            continue;
        }

        // If `band(n, n - 1)` was used, discharge the exact 32-bit QF_BV lemma in Z3 + CVC5 + Alethe first!
        if (ctx.uses_band_n_minus_1) {
            const bv_id = try std.fmt.allocPrint(alloc, "{s}_{s}_bv_kernighan_lemma", .{ mod.name, try sanitizeIdent(alloc, fn_decl.name) });
            const bv_script =
                \\(declare-const bv_n (_ BitVec 32))
                \\(assert (bvugt bv_n #x00000000))
                \\(assert (not (bvult (bvand bv_n (bvsub bv_n #x00000001)) bv_n)))
            ;
            const bv_chk = try smt.dischargeObligation(alloc, io, bv_id, "bv_lemma", "QF_BV", bv_script, out_dir);
            try checks.append(alloc, bv_chk);
        }

        const fn_sym = try sanitizeIdent(alloc, fn_decl.name);
        const ret_sort = if (fn_decl.posts.len > 0 and inferSort(canon_clause.body) == .bool_sort) "Bool" else "Int";

        var decls: std.ArrayList(u8) = .empty;
        try decls.appendSlice(alloc, DOMAIN_DECLS);
        try decls.append(alloc, '\n');
        for (param_names.items) |pn| {
            try decls.appendSlice(alloc, try std.fmt.allocPrint(alloc, "(declare-const {s} Int)\n", .{pn}));
        }
        try decls.appendSlice(alloc, try std.fmt.allocPrint(alloc, "(declare-const result {s})\n", .{ret_sort}));
        try emitGroundDomainFacts(alloc, &decls, param_names.items);

        // Declare the recursive function symbol, uninterpreted. Nothing is
        // assumed about its result (falsifier f10).
        if (ctx.rec_calls.items.len > 0) {
            try decls.appendSlice(alloc, try std.fmt.allocPrint(alloc, "(declare-fun {s} (", .{fn_sym}));
            for (param_names.items, 0..) |_, i| {
                if (i > 0) try decls.append(alloc, ' ');
                try decls.appendSlice(alloc, "Int");
            }
            try decls.appendSlice(alloc, try std.fmt.allocPrint(alloc, ") {s})\n", .{ret_sort}));
        }

        // ── Vacuity Probe V1: Is `@pre` satisfiable? ──────────────────────────
        if (fn_decl.pres.len > 0) {
            const v1_smt = try std.fmt.allocPrint(
                alloc,
                "(set-logic ALL)\n{s}\n(assert {s})\n(check-sat)\n",
                .{ decls.items, pre_smt },
            );
            const v1_file = try std.fmt.allocPrint(alloc, "{s}/{s}_{s}_v1_pre_sat.smt2", .{ out_dir, mod.name, fn_sym });
            const v1 = try smt.runZ3Query(alloc, io, v1_smt, v1_file);
            if (v1.status == .unsat) {
                try diags.append(alloc, .{
                    .code = "Q-601",
                    .file = mod.file,
                    .line = fn_decl.line,
                    .col = fn_decl.col,
                    .message = try std.fmt.allocPrint(alloc, "Vacuous contract on `{s}.{s}/{d}`: `@pre` is unsatisfiable (`false`)", .{ mod.name, fn_decl.name, fn_decl.arity }),
                });
                continue;
            }
        }

        // ── `@pre` at every recursive call (`VC-CALLPRE`) ────────────────────
        // The termination check below assumes `@pre` of the caller. That is
        // justified only if every call passes arguments that satisfy `@pre`;
        // without this check a call could leave `@pre` and never stop
        // (falsifier f27). WP-28's call rule makes the same check.
        if (fn_decl.pres.len > 0) {
            for (ctx.rec_calls.items, 0..) |rc, ridx| {
                const cp_id = try std.fmt.allocPrint(alloc, "{s}_{s}_vc_callpre_{d}", .{ mod.name, fn_sym, ridx });
                const cp_script = try std.fmt.allocPrint(
                    alloc,
                    "{s}\n(assert {s})\n(assert {s})\n(assert (not {s}))",
                    .{ decls.items, pre_smt, rc.guard_smt, try letAll(alloc, param_names.items, rc.args_smt, pre_smt) },
                );
                const cp_chk = try smt.dischargeObligation(alloc, io, cp_id, "vc_precondition_at_call", "ALL", cp_script, out_dir);
                try checks.append(alloc, cp_chk);
                if (cp_chk.z3_status != .unsat) {
                    try diags.append(alloc, .{
                        .code = "Q-501",
                        .file = mod.file,
                        .line = fn_decl.line,
                        .col = fn_decl.col,
                        .message = try std.fmt.allocPrint(alloc, "Contract `@pre` refuted at a recursive call in `{s}.{s}/{d}`: the call's arguments may not satisfy it", .{ mod.name, fn_decl.name, fn_decl.arity }),
                        .counterexample = cp_chk.counterexample,
                    });
                } else if (cp_chk.cvc5_status != .unsat or !cp_chk.alethe.valid_qed) {
                    try diags.append(alloc, .{
                        .code = "Q-503",
                        .file = mod.file,
                        .line = fn_decl.line,
                        .col = fn_decl.col,
                        .message = try std.fmt.allocPrint(alloc, "cvc5 or the structural Alethe check failed on `{s}`: {s}", .{ cp_id, cp_chk.alethe.error_reason orelse "solver mismatch" }),
                    });
                }
            }
        }

        // ── Termination Check (`VC-TERM`) on recursive functions ──────────────
        if (ctx.rec_calls.items.len > 0) {
            if (fn_decl.measure == null) {
                try diags.append(alloc, .{
                    .code = "Q-203",
                    .file = mod.file,
                    .line = fn_decl.line,
                    .col = fn_decl.col,
                    .message = try std.fmt.allocPrint(alloc, "Recursive function `{s}.{s}/{d}` is missing a termination `@measure` attribute", .{ mod.name, fn_decl.name, fn_decl.arity }),
                });
            } else {
                const m_head = meas_head.?;
                for (ctx.rec_calls.items, 0..) |rc, ridx| {
                    // The measure at the call: every parameter replaced by the
                    // call's argument, at once. Only the first parameter used
                    // to be replaced (falsifier f28).
                    const meas_rec = try letAll(alloc, param_names.items, rc.args_smt, m_head);
                    const term_id = try std.fmt.allocPrint(alloc, "{s}_{s}_vc_term_{d}", .{ mod.name, fn_sym, ridx });
                    const term_script = try std.fmt.allocPrint(
                        alloc,
                        "{s}\n(assert {s})\n(assert {s})\n(assert (not (and (>= {s} 0) (< {s} {s}))))",
                        .{ decls.items, pre_smt, rc.guard_smt, m_head, meas_rec, m_head },
                    );
                    const term_chk = try smt.dischargeObligation(alloc, io, term_id, "vc_termination", "ALL", term_script, out_dir);
                    try checks.append(alloc, term_chk);
                    if (term_chk.z3_status != .unsat) {
                        try diags.append(alloc, .{
                            .code = "Q-203",
                            .file = mod.file,
                            .line = fn_decl.line,
                            .col = fn_decl.col,
                            .message = try std.fmt.allocPrint(alloc, "Termination measure failed for `{s}.{s}/{d}`: recursive call does not strictly decrease `@measure`", .{ mod.name, fn_decl.name, fn_decl.arity }),
                            .counterexample = term_chk.counterexample,
                        });
                    } else if (term_chk.cvc5_status != .unsat or !term_chk.alethe.valid_qed) {
                        try diags.append(alloc, .{
                            .code = "Q-503",
                            .file = mod.file,
                            .line = fn_decl.line,
                            .col = fn_decl.col,
                            .message = try std.fmt.allocPrint(alloc, "cvc5 or the structural Alethe check failed on `{s}`: {s}", .{ term_id, term_chk.alethe.error_reason orelse "solver mismatch" }),
                        });
                    }
                }
            }
        }

        // ── Postcondition Check (`VC-POST`) + Vacuity Probe V2 ────────────────
        for (post_smts.items, 0..) |post_smt, pidx| {

            // Probe V2: can an unconstrained `result` falsify `@post` under `@pre`?
            const v2_smt = try std.fmt.allocPrint(
                alloc,
                "(set-logic ALL)\n{s}\n(assert {s})\n(assert (not {s}))\n(check-sat)\n",
                .{ decls.items, pre_smt, post_smt },
            );
            const v2_file = try std.fmt.allocPrint(alloc, "{s}/{s}_{s}_v2_post_nontrivial_{d}.smt2", .{ out_dir, mod.name, fn_sym, pidx });
            const v2 = try smt.runZ3Query(alloc, io, v2_smt, v2_file);
            if (v2.status == .unsat) {
                try diags.append(alloc, .{
                    .code = "Q-602",
                    .file = mod.file,
                    .line = fn_decl.line,
                    .col = fn_decl.col,
                    .message = try std.fmt.allocPrint(alloc, "Trivial `@post` on `{s}.{s}/{d}`: postcondition holds identically for arbitrary return values", .{ mod.name, fn_decl.name, fn_decl.arity }),
                });
                continue;
            }

            // Discharge VC-POST in Z3 + CVC5 + Alethe proof DAG kernel!
            const vc_id = try std.fmt.allocPrint(alloc, "{s}_{s}_vc_post_{d}", .{ mod.name, fn_sym, pidx });
            const vc_script = try std.fmt.allocPrint(
                alloc,
                "{s}\n(assert {s})\n(assert (= result {s}))\n(assert (not {s}))",
                .{ decls.items, pre_smt, body_smt, post_smt },
            );
            const vc_chk = try smt.dischargeObligation(alloc, io, vc_id, "vc_postcondition", "ALL", vc_script, out_dir);
            try checks.append(alloc, vc_chk);

            if (vc_chk.z3_status == .missing_binary or vc_chk.cvc5_status == .missing_binary) {
                try diags.append(alloc, .{
                    .code = "Q-901",
                    .file = mod.file,
                    .line = fn_decl.line,
                    .col = fn_decl.col,
                    .message = "Required solver binary (`z3` or `cvc5`) missing from PATH",
                });
                return;
            }
            if (vc_chk.z3_status != .unsat) {
                try diags.append(alloc, .{
                    .code = "Q-501",
                    .file = mod.file,
                    .line = fn_decl.line,
                    .col = fn_decl.col,
                    .message = try std.fmt.allocPrint(alloc, "Contract `@post` refuted on `{s}.{s}/{d}`", .{ mod.name, fn_decl.name, fn_decl.arity }),
                    .counterexample = vc_chk.counterexample,
                });
            } else if (vc_chk.cvc5_status != .unsat or !vc_chk.alethe.valid_qed) {
                try diags.append(alloc, .{
                    .code = "Q-503",
                    .file = mod.file,
                    .line = fn_decl.line,
                    .col = fn_decl.col,
                    .message = try std.fmt.allocPrint(alloc, "cvc5 or the structural Alethe check failed on `{s}`: {s}", .{ vc_id, vc_chk.alethe.error_reason orelse "solver mismatch" }),
                });
            }
        }

        // ── TINI 2-Safety Relational Check (`VC-TINI`) when `@secret` present ──
        if (mod.secrets.count() > 0 and param_names.items.len > 0) {
            // Every confidential parameter that is not declassified differs
            // between the two runs. Only the last one used to (falsifier f21).
            var varied: std.ArrayList([]const u8) = .empty;
            for (param_names.items) |pn| {
                const cls = mod.secrets.get(pn) orelse continue;
                if (std.mem.eql(u8, cls, "public")) continue;
                var is_declass = false;
                for (mod.declassifications) |df| {
                    if (std.mem.eql(u8, df, pn)) is_declass = true;
                }
                if (!is_declass) try varied.append(alloc, pn);
            }
            if (varied.items.len > 0) {
                // 2-safety: the same public parameters, the confidential ones
                // free in each run; the results must be equal.
                const tini_id = try std.fmt.allocPrint(alloc, "{s}_{s}_vc_tini", .{ mod.name, fn_sym });
                var tini_buf: std.ArrayList(u8) = .empty;
                try tini_buf.appendSlice(alloc, DOMAIN_DECLS);
                try tini_buf.append(alloc, '\n');
                var run1_args: std.ArrayList([]const u8) = .empty;
                var run2_args: std.ArrayList([]const u8) = .empty;
                for (param_names.items) |pn| {
                    var is_varied = false;
                    for (varied.items) |vn| {
                        if (std.mem.eql(u8, vn, pn)) is_varied = true;
                    }
                    if (is_varied) {
                        try tini_buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, "(declare-const {s}_1 Int)\n(declare-const {s}_2 Int)\n", .{ pn, pn }));
                        try run1_args.append(alloc, try std.fmt.allocPrint(alloc, "{s}_1", .{pn}));
                        try run2_args.append(alloc, try std.fmt.allocPrint(alloc, "{s}_2", .{pn}));
                    } else {
                        try tini_buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, "(declare-const {s} Int)\n", .{pn}));
                        try run1_args.append(alloc, pn);
                        try run2_args.append(alloc, pn);
                    }
                }
                if (ctx.rec_calls.items.len > 0) {
                    try tini_buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, "(declare-fun {s} (", .{fn_sym}));
                    for (param_names.items, 0..) |_, i| {
                        if (i > 0) try tini_buf.append(alloc, ' ');
                        try tini_buf.appendSlice(alloc, "Int");
                    }
                    try tini_buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, ") {s})\n", .{ret_sort}));
                }
                const run1 = try letAll(alloc, param_names.items, run1_args.items, body_smt);
                const run2 = try letAll(alloc, param_names.items, run2_args.items, body_smt);
                try tini_buf.appendSlice(alloc, try std.fmt.allocPrint(alloc, "(assert (not (= {s} {s})))", .{ run1, run2 }));
                const tini_chk = try smt.dischargeObligation(alloc, io, tini_id, "vc_tini_noninterference", "ALL", tini_buf.items, out_dir);
                try checks.append(alloc, tini_chk);
                if (tini_chk.z3_status != .unsat) {
                    try diags.append(alloc, .{
                        .code = "Q-206",
                        .file = mod.file,
                        .line = fn_decl.line,
                        .col = fn_decl.col,
                        .message = if (varied.items.len == 1)
                            try std.fmt.allocPrint(alloc, "TINI non-interference violated in `{s}.{s}/{d}`: confidential parameter `{s}` flows directly to public return without `@declassify`", .{ mod.name, fn_decl.name, fn_decl.arity, varied.items[0] })
                        else
                            try std.fmt.allocPrint(alloc, "TINI non-interference violated in `{s}.{s}/{d}`: confidential parameters `{s}` flow to public return without `@declassify`", .{ mod.name, fn_decl.name, fn_decl.arity, try std.mem.join(alloc, "`, `", varied.items) }),
                        .counterexample = tini_chk.counterexample,
                    });
                }
            }
        }
    }
}
