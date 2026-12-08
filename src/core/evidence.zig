// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// Evidence records and the trust level (hole H11; owner ruling of 2026-12-07,
// docs/plan/ULTRAPLAN.adoc, section "Scope of v1.0.0: owner steer and rulings").
//
// Each obligation records the checks that ran and passed. Its trust level is a
// total, monotone function of that record: adding a passed check never lowers
// the level, and removing one never raises it. The level of a run is the
// lowest level of its obligations. A run with no obligations has no level.
// A failed check is not evidence: the layer that ran it raises a diagnostic,
// and a run with a diagnostic reports no level. A refutation (a solver that
// ran answered `sat`, so it found a counterexample) is also recorded. An
// obligation with a refutation has no level, whatever else passed, so the run
// fails even where the layer that ran the check raised no diagnostic.
//
// The levels are ECHIDNA's TrustLevel, as in
// docs/architecture/QUINTESSENCE-EVIDENCE.adoc:
//   2  one or more SMT solvers answered `unsat`
//   3  a certificate checker validated every rule application, with no `hole` step
//   4  a small kernel checked the certificate (with no `hole` step), or one
//      small kernel checked the emitted obligation
//   5  two small kernels, Coq and Lean 4, checked the emitted obligation
//
// This version runs Z3 and cvc5 and checks only the shape of the Alethe
// certificate, so it can award level 2 at most (`max_reachable_level`). No code
// in this version sets `cert_rules_checked`, `cert_kernel_checked`,
// `kernel_coq` or `kernel_lean`. Stages Q1 and Q5 of the plan add those checks.

const std = @import("std");

/// The checks that ran and passed for one obligation.
pub const Evidence = struct {
    /// Z3 ran and answered `unsat`.
    z3_unsat: bool = false,
    /// cvc5 ran and answered `unsat`.
    cvc5_unsat: bool = false,
    /// cvc5 returned a non-empty Alethe certificate. Gives no level by itself.
    cert_present: bool = false,
    /// The structural check passed: proof shape, premise order and a final
    /// empty clause. It does not validate rule applications, so it gives no
    /// level by itself.
    cert_shape_checked: bool = false,
    /// Steps of the certificate with `:rule hole` or `:rule trust`. No checker
    /// validated these steps.
    cert_hole_steps: usize = 0,
    /// A certificate checker validated every rule application (stage Q1).
    cert_rules_checked: bool = false,
    /// A small kernel re-checked the certificate (stage Q1).
    cert_kernel_checked: bool = false,
    /// The Coq kernel checked the emitted `.v` obligation (stage Q5).
    kernel_coq: bool = false,
    /// The Lean 4 kernel checked the emitted `.lean` obligation (stage Q5).
    kernel_lean: bool = false,
    /// A solver that ran answered `sat`: it found a model of the negated goal,
    /// a counterexample. Not a passed check. When another solver answered
    /// `unsat`, the solvers disagree.
    refuted: bool = false,
};

/// Trust level of one obligation, or null when the obligation is refuted or
/// no passed check supports any level. Total, and monotone in the passed
/// checks.
pub fn level(e: Evidence) ?u8 {
    if (e.refuted) return null;
    if (e.kernel_coq and e.kernel_lean) return 5;
    if (e.kernel_coq or e.kernel_lean) return 4;
    const clean_cert = e.cert_present and e.cert_hole_steps == 0;
    if (e.cert_kernel_checked and clean_cert) return 4;
    if (e.cert_rules_checked and clean_cert) return 3;
    if (e.z3_unsat or e.cvc5_unsat) return 2;
    return null;
}

/// Trust level of a run: the lowest level of its obligations. Null when the
/// run has no obligation, or when one obligation has no level.
pub fn runLevel(records: []const Evidence) ?u8 {
    if (records.len == 0) return null;
    var lowest: u8 = 5;
    for (records) |e| {
        const l = level(e) orelse return null;
        lowest = @min(lowest, l);
    }
    return lowest;
}

/// Warrant status for a level, in the status vocabulary of the evidence
/// design. At level 2 a solver answered `unsat` and no check of the
/// certificate ran, so the warrant is `unchecked`.
pub fn warrantStatus(lvl: u8) []const u8 {
    return switch (lvl) {
        5 => "complete",
        3, 4 => "incomplete",
        else => "unchecked",
    };
}

/// The first level at which the evidence design lets a Layer A result ship.
pub const ship_level: u8 = 4;

/// Headline word of the human report. `VERIFIED` needs `ship_level`.
pub fn headline(lvl: ?u8) []const u8 {
    const l = lvl orelse return "FAILED";
    return if (l >= ship_level) "VERIFIED" else "ADVISORY";
}

/// `status` of the JSON report: the headline word in lower case.
pub fn reportStatus(lvl: ?u8) []const u8 {
    const l = lvl orelse return "failed";
    return if (l >= ship_level) "verified" else "advisory";
}

/// The strongest evidence that this version can produce for one obligation.
pub const producible: Evidence = .{
    .z3_unsat = true,
    .cvc5_unsat = true,
    .cert_present = true,
    .cert_shape_checked = true,
};

/// The highest level that this version can award. `quintessence doctor`
/// reports it.
pub const max_reachable_level: u8 = level(producible).?;

// ── Tests ────────────────────────────────────────────────────────────────────

const check_count = 8;

/// Evidence with the passed checks given by the bits of `mask` and the given
/// number of `hole` steps.
fn fromMask(mask: u8, holes: usize) Evidence {
    return fromMaskRefuted(mask, holes, false);
}

fn fromMaskRefuted(mask: u8, holes: usize, refuted: bool) Evidence {
    return .{
        .z3_unsat = mask & 1 != 0,
        .cvc5_unsat = mask & 2 != 0,
        .cert_present = mask & 4 != 0,
        .cert_shape_checked = mask & 8 != 0,
        .cert_rules_checked = mask & 16 != 0,
        .cert_kernel_checked = mask & 32 != 0,
        .kernel_coq = mask & 64 != 0,
        .kernel_lean = mask & 128 != 0,
        .cert_hole_steps = holes,
        .refuted = refuted,
    };
}

/// Order on levels with "no level" below every level.
fn rank(l: ?u8) u8 {
    return l orelse 0;
}

const hole_counts = [_]usize{ 0, 1, 4291 };

test "no passed check gives no level" {
    try std.testing.expectEqual(@as(?u8, null), level(.{}));
    for (hole_counts) |h| {
        try std.testing.expectEqual(@as(?u8, null), level(.{ .cert_hole_steps = h }));
    }
}

test "a certificate that is only present and shape-checked gives no level" {
    try std.testing.expectEqual(@as(?u8, null), level(.{ .cert_present = true, .cert_shape_checked = true }));
}

test "each check gives the level of the ladder" {
    try std.testing.expectEqual(@as(?u8, 2), level(.{ .z3_unsat = true }));
    try std.testing.expectEqual(@as(?u8, 2), level(.{ .cvc5_unsat = true }));
    try std.testing.expectEqual(@as(?u8, 3), level(.{ .cert_present = true, .cert_rules_checked = true }));
    try std.testing.expectEqual(@as(?u8, 4), level(.{ .cert_present = true, .cert_kernel_checked = true }));
    try std.testing.expectEqual(@as(?u8, 4), level(.{ .kernel_coq = true }));
    try std.testing.expectEqual(@as(?u8, 4), level(.{ .kernel_lean = true }));
    try std.testing.expectEqual(@as(?u8, 5), level(.{ .kernel_coq = true, .kernel_lean = true }));
}

test "a hole step keeps a certificate check from raising the level" {
    const forged: Evidence = .{
        .z3_unsat = true,
        .cvc5_unsat = true,
        .cert_present = true,
        .cert_shape_checked = true,
        .cert_hole_steps = 1,
        .cert_rules_checked = true,
        .cert_kernel_checked = true,
    };
    try std.testing.expectEqual(@as(?u8, 2), level(forged));
    try std.testing.expectEqual(@as(?u8, null), level(.{ .cert_present = true, .cert_hole_steps = 1, .cert_rules_checked = true }));
}

test "monotone: adding a passed check never lowers the level, removing one never raises it" {
    // Exhaustive over all 2^8 sets of passed checks, each hole count, and both
    // values of `refuted`: for every pair of sets with `small` contained in
    // `big`, the level of `small` is at most the level of `big`. The domain is
    // finite, so this covers it.
    for ([_]bool{ false, true }) |refuted| {
        for (hole_counts) |h| {
            var small: u16 = 0;
            while (small < (1 << check_count)) : (small += 1) {
                var big: u16 = 0;
                while (big < (1 << check_count)) : (big += 1) {
                    if (small & ~big != 0) continue;
                    const ls = rank(level(fromMaskRefuted(@intCast(small), h, refuted)));
                    const lb = rank(level(fromMaskRefuted(@intCast(big), h, refuted)));
                    try std.testing.expect(ls <= lb);
                }
            }
        }
    }
}

test "a refutation gives no level, whatever passed" {
    // Exhaustive over all 2^8 sets of passed checks and each hole count. The
    // case that matters: Z3 answered `unsat` and cvc5 answered `sat`.
    for (hole_counts) |h| {
        var m: u16 = 0;
        while (m < (1 << check_count)) : (m += 1) {
            try std.testing.expectEqual(@as(?u8, null), level(fromMaskRefuted(@intCast(m), h, true)));
        }
    }
    try std.testing.expectEqual(@as(?u8, null), level(.{ .z3_unsat = true, .refuted = true }));
    try std.testing.expectEqual(@as(?u8, null), runLevel(&.{ .{ .z3_unsat = true }, .{ .z3_unsat = true, .refuted = true } }));
}

test "every level is in the ladder" {
    for (hole_counts) |h| {
        var m: u16 = 0;
        while (m < (1 << check_count)) : (m += 1) {
            if (level(fromMask(@intCast(m), h))) |l| {
                try std.testing.expect(l >= 2 and l <= 5);
            }
        }
    }
}

test "run level is the lowest obligation level, and none for an empty run" {
    const two: Evidence = .{ .z3_unsat = true };
    const four: Evidence = .{ .kernel_coq = true };
    const five: Evidence = .{ .kernel_coq = true, .kernel_lean = true };
    const empty: Evidence = .{};
    try std.testing.expectEqual(@as(?u8, null), runLevel(&.{}));
    try std.testing.expectEqual(@as(?u8, 2), runLevel(&.{ five, two, four }));
    try std.testing.expectEqual(@as(?u8, 5), runLevel(&.{ five, five }));
    try std.testing.expectEqual(@as(?u8, null), runLevel(&.{ five, empty }));
}

test "run level is monotone in the evidence of each obligation" {
    const others = [_]Evidence{ .{}, .{ .z3_unsat = true }, .{ .kernel_coq = true }, .{ .kernel_coq = true, .kernel_lean = true } };
    for (others) |other| {
        var small: u16 = 0;
        while (small < (1 << check_count)) : (small += 1) {
            var big: u16 = 0;
            while (big < (1 << check_count)) : (big += 1) {
                if (small & ~big != 0) continue;
                const rs = rank(runLevel(&.{ fromMask(@intCast(small), 0), other }));
                const rb = rank(runLevel(&.{ fromMask(@intCast(big), 0), other }));
                try std.testing.expect(rs <= rb);
            }
        }
    }
}

test "this version can award level 2 at most, and calls it ADVISORY" {
    try std.testing.expectEqual(@as(u8, 2), max_reachable_level);
    try std.testing.expectEqualStrings("ADVISORY", headline(max_reachable_level));
    try std.testing.expectEqualStrings("unchecked", warrantStatus(max_reachable_level));
}

test "status words follow the level" {
    try std.testing.expectEqualStrings("FAILED", headline(null));
    try std.testing.expectEqualStrings("ADVISORY", headline(2));
    try std.testing.expectEqualStrings("ADVISORY", headline(3));
    try std.testing.expectEqualStrings("VERIFIED", headline(4));
    try std.testing.expectEqualStrings("VERIFIED", headline(5));
    try std.testing.expectEqualStrings("failed", reportStatus(null));
    try std.testing.expectEqualStrings("advisory", reportStatus(2));
    try std.testing.expectEqualStrings("advisory", reportStatus(3));
    try std.testing.expectEqualStrings("verified", reportStatus(4));
    try std.testing.expectEqualStrings("verified", reportStatus(5));
    try std.testing.expectEqualStrings("incomplete", warrantStatus(3));
    try std.testing.expectEqualStrings("incomplete", warrantStatus(4));
    try std.testing.expectEqualStrings("complete", warrantStatus(5));
}
