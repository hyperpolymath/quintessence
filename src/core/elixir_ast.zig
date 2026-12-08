// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// Elixir Lexer and Recursive-Descent AST Parser for Quintessence.
//
// Parses the sequential Layer A functional subset, Layer B GenServer Face and
// `@choreography` declarations, and Layer C `use Quintessence.Nif` stubs with
// exact `line:col` source locations.

const std = @import("std");

pub const TokKind = enum {
    ident,
    alias_ident, // Capitalized: Verisim, GenServer, ...
    atom, // :ok, :sha256, ...
    int_lit,
    str_lit,
    at, // @
    dot, // .
    comma, // ,
    colon, // :
    lparen,
    rparen,
    lbracket,
    rbracket,
    lbrace,
    rbrace,
    map_open, // %{
    bin_open, // <<
    bin_close, // >>
    pipe_bar, // |
    pipe_op, // |>
    arrow, // ->
    eq, // =
    eqeq, // ==
    neq, // !=
    lt,
    le,
    gt,
    ge,
    plus,
    minus,
    star,
    slash,
    kw_defmodule,
    kw_def,
    kw_defp,
    kw_do,
    kw_end,
    kw_case,
    kw_if,
    kw_else,
    kw_fn,
    kw_when,
    kw_and,
    kw_or,
    kw_not,
    kw_true,
    kw_false,
    kw_use,
    kw_import,
    kw_alias,
    kw_receive,
    eof,
};

pub const Token = struct {
    kind: TokKind,
    lexeme: []const u8,
    line: usize,
    col: usize,
};

pub const Pos = struct {
    line: usize,
    col: usize,

    fn le(a: Pos, b: Pos) bool {
        return a.line < b.line or (a.line == b.line and a.col <= b.col);
    }
};

fn posOf(t: Token) Pos {
    return .{ .line = t.line, .col = t.col };
}

/// A place where the lexer or the parser did not read the source exactly: a
/// character it does not know, an operator it splits, a construct it skips
/// or reshapes. Layer A refuses a function whose contracts or clauses hold
/// one, instead of proving something about text it did not read (H6).
pub const Lossy = struct {
    pos: Pos,
    what: []const u8,
};

const Region = struct { from: Pos, to: Pos };

fn firstLossyIn(events: []const Lossy, regions: []const Region) ?Lossy {
    for (events) |ev| {
        for (regions) |r| {
            if (Pos.le(r.from, ev.pos) and Pos.le(ev.pos, r.to)) return ev;
        }
    }
    return null;
}

/// A region from `from` to the end of the line of `last`.
fn regionTo(from: Pos, last: Token) Region {
    return .{ .from = from, .to = .{ .line = last.line, .col = std.math.maxInt(usize) } };
}

fn isOperatorTok(k: TokKind) bool {
    return switch (k) {
        .plus, .minus, .star, .slash, .lt, .le, .gt, .ge, .eq, .eqeq, .neq, .pipe_bar, .pipe_op, .dot, .arrow => true,
        else => false,
    };
}

/// A token after which an expression goes on to the next line.
fn continuesAfter(k: TokKind) bool {
    return isOperatorTok(k) or switch (k) {
        .comma, .colon, .kw_when, .kw_and, .kw_or, .kw_not => true,
        else => false,
    };
}

/// A token that, first on its line, goes on with the expression above it.
/// Not `+` or `-`: Elixir reads `- 1` there as a new expression.
fn continuesBefore(k: TokKind) bool {
    return switch (k) {
        .pipe_op, .pipe_bar, .dot, .kw_when, .kw_and, .kw_or, .star, .slash, .lt, .le, .gt, .ge, .eqeq, .neq => true,
        else => false,
    };
}

pub fn tokenize(alloc: std.mem.Allocator, src: []const u8) ![]Token {
    var lossy: std.ArrayList(Lossy) = .empty;
    var semis: std.ArrayList(Pos) = .empty;
    return tokenizeLossy(alloc, src, &lossy, &semis);
}

/// `tokenize`, also recording what it does not read exactly in `lossy` and
/// where the source has `;` in `semis`. The tokens are the same.
pub fn tokenizeLossy(alloc: std.mem.Allocator, src: []const u8, lossy: *std.ArrayList(Lossy), semis: *std.ArrayList(Pos)) ![]Token {
    var list: std.ArrayList(Token) = .empty;
    var i: usize = 0;
    var line: usize = 1;
    var col: usize = 1;

    while (i < src.len) {
        const c = src[i];
        if (c == '\n') {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }
        if (c == ' ' or c == '\t' or c == '\r' or c == ';') {
            if (c == ';') try semis.append(alloc, .{ .line = line, .col = col });
            i += 1;
            col += 1;
            continue;
        }
        if (c == '#') {
            while (i < src.len and src[i] != '\n') : (i += 1) {}
            continue;
        }
        // Triple-quoted heredoc or standard string literal
        if (c == '"') {
            const sl = line;
            const sc = col;
            if (i + 2 < src.len and src[i + 1] == '"' and src[i + 2] == '"') {
                const start = i;
                i += 3;
                col += 3;
                while (i + 2 < src.len) {
                    if (src[i] == '"' and src[i + 1] == '"' and src[i + 2] == '"') {
                        i += 3;
                        col += 3;
                        break;
                    }
                    if (src[i] == '\n') {
                        line += 1;
                        col = 1;
                    } else {
                        col += 1;
                    }
                    i += 1;
                }
                try list.append(alloc, .{ .kind = .str_lit, .lexeme = src[start..i], .line = sl, .col = sc });
                continue;
            } else {
                const start = i + 1;
                i += 1;
                col += 1;
                while (i < src.len and src[i] != '"') {
                    if (src[i] == '\\' and i + 1 < src.len) {
                        i += 2;
                        col += 2;
                        continue;
                    }
                    if (src[i] == '\n') {
                        line += 1;
                        col = 1;
                    } else {
                        col += 1;
                    }
                    i += 1;
                }
                const content = src[start..i];
                if (i < src.len and src[i] == '"') {
                    i += 1;
                    col += 1;
                }
                try list.append(alloc, .{ .kind = .str_lit, .lexeme = content, .line = sl, .col = sc });
                continue;
            }
        }
        // Multi-char operators & delimiters
        if (c == '%' and i + 1 < src.len and src[i + 1] == '{') {
            try list.append(alloc, .{ .kind = .map_open, .lexeme = "%{", .line = line, .col = col });
            i += 2;
            col += 2;
            continue;
        }
        if (c == '<' and i + 1 < src.len and src[i + 1] == '<') {
            try list.append(alloc, .{ .kind = .bin_open, .lexeme = "<<", .line = line, .col = col });
            i += 2;
            col += 2;
            continue;
        }
        if (c == '>' and i + 1 < src.len and src[i + 1] == '>') {
            try list.append(alloc, .{ .kind = .bin_close, .lexeme = ">>", .line = line, .col = col });
            i += 2;
            col += 2;
            continue;
        }
        if (c == '|' and i + 1 < src.len and src[i + 1] == '>') {
            try list.append(alloc, .{ .kind = .pipe_op, .lexeme = "|>", .line = line, .col = col });
            i += 2;
            col += 2;
            continue;
        }
        if (c == '-' and i + 1 < src.len and src[i + 1] == '>') {
            try list.append(alloc, .{ .kind = .arrow, .lexeme = "->", .line = line, .col = col });
            i += 2;
            col += 2;
            continue;
        }
        if (c == '=' and i + 1 < src.len and src[i + 1] == '=') {
            try list.append(alloc, .{ .kind = .eqeq, .lexeme = "==", .line = line, .col = col });
            i += 2;
            col += 2;
            continue;
        }
        if (c == '!' and i + 1 < src.len and src[i + 1] == '=') {
            try list.append(alloc, .{ .kind = .neq, .lexeme = "!=", .line = line, .col = col });
            i += 2;
            col += 2;
            continue;
        }
        if (c == '<' and i + 1 < src.len and src[i + 1] == '=') {
            try list.append(alloc, .{ .kind = .le, .lexeme = "<=", .line = line, .col = col });
            i += 2;
            col += 2;
            continue;
        }
        if (c == '>' and i + 1 < src.len and src[i + 1] == '=') {
            try list.append(alloc, .{ .kind = .ge, .lexeme = ">=", .line = line, .col = col });
            i += 2;
            col += 2;
            continue;
        }
        if (c == ':' and i + 1 < src.len and src[i + 1] == ':') {
            try list.append(alloc, .{ .kind = .colon, .lexeme = "::", .line = line, .col = col });
            i += 2;
            col += 2;
            continue;
        }
        // Atom `:foo_bar`
        if (c == ':' and i + 1 < src.len and (std.ascii.isAlphabetic(src[i + 1]) or src[i + 1] == '_')) {
            const sl = line;
            const sc = col;
            const start = i + 1;
            i += 1;
            col += 1;
            while (i < src.len and (std.ascii.isAlphanumeric(src[i]) or src[i] == '_' or src[i] == '?' or src[i] == '!')) {
                i += 1;
                col += 1;
            }
            try list.append(alloc, .{ .kind = .atom, .lexeme = src[start..i], .line = sl, .col = sc });
            continue;
        }
        // Integer literal (with `_` separators or hex `0x...`)
        if (std.ascii.isDigit(c)) {
            const sl = line;
            const sc = col;
            const start = i;
            if (c == '0' and i + 1 < src.len and (src[i + 1] == 'x' or src[i + 1] == 'X')) {
                i += 2;
                col += 2;
                while (i < src.len and (std.ascii.isHex(src[i]) or src[i] == '_')) {
                    i += 1;
                    col += 1;
                }
            } else {
                while (i < src.len and (std.ascii.isDigit(src[i]) or src[i] == '_')) {
                    i += 1;
                    col += 1;
                }
            }
            try list.append(alloc, .{ .kind = .int_lit, .lexeme = src[start..i], .line = sl, .col = sc });
            continue;
        }
        // Identifier, keyword, or Module alias
        if (std.ascii.isAlphabetic(c) or c == '_') {
            const sl = line;
            const sc = col;
            const start = i;
            const is_upper = std.ascii.isUpper(c);
            while (i < src.len and (std.ascii.isAlphanumeric(src[i]) or src[i] == '_' or src[i] == '?' or src[i] == '!')) {
                i += 1;
                col += 1;
            }
            const word = src[start..i];
            if (i < src.len and src[i] == ':') {
                // Keyword-list key `layer:` -> emit atom + colon so key-value pairs parse cleanly
                i += 1;
                col += 1;
                try list.append(alloc, .{ .kind = .atom, .lexeme = word, .line = sl, .col = sc });
                try list.append(alloc, .{ .kind = .colon, .lexeme = ":", .line = sl, .col = col - 1 });
                continue;
            }
            const kw: TokKind = if (is_upper)
                .alias_ident
            else if (std.mem.eql(u8, word, "defmodule"))
                .kw_defmodule
            else if (std.mem.eql(u8, word, "def"))
                .kw_def
            else if (std.mem.eql(u8, word, "defp"))
                .kw_defp
            else if (std.mem.eql(u8, word, "do"))
                .kw_do
            else if (std.mem.eql(u8, word, "end"))
                .kw_end
            else if (std.mem.eql(u8, word, "case"))
                .kw_case
            else if (std.mem.eql(u8, word, "if"))
                .kw_if
            else if (std.mem.eql(u8, word, "else"))
                .kw_else
            else if (std.mem.eql(u8, word, "fn"))
                .kw_fn
            else if (std.mem.eql(u8, word, "when"))
                .kw_when
            else if (std.mem.eql(u8, word, "and"))
                .kw_and
            else if (std.mem.eql(u8, word, "or"))
                .kw_or
            else if (std.mem.eql(u8, word, "not"))
                .kw_not
            else if (std.mem.eql(u8, word, "true"))
                .kw_true
            else if (std.mem.eql(u8, word, "false"))
                .kw_false
            else if (std.mem.eql(u8, word, "use"))
                .kw_use
            else if (std.mem.eql(u8, word, "import"))
                .kw_import
            else if (std.mem.eql(u8, word, "alias"))
                .kw_alias
            else if (std.mem.eql(u8, word, "receive"))
                .kw_receive
            else
                .ident;
            try list.append(alloc, .{ .kind = kw, .lexeme = word, .line = sl, .col = sc });
            continue;
        }
        // Single-character punctuation
        const single: ?TokKind = switch (c) {
            '@' => .at,
            '.' => .dot,
            ',' => .comma,
            ':' => .colon,
            '(' => .lparen,
            ')' => .rparen,
            '[' => .lbracket,
            ']' => .rbracket,
            '{' => .lbrace,
            '}' => .rbrace,
            '|' => .pipe_bar,
            '=' => .eq,
            '<' => .lt,
            '>' => .gt,
            '+' => .plus,
            '-' => .minus,
            '*' => .star,
            '/' => .slash,
            else => null,
        };
        if (single) |sk| {
            try list.append(alloc, .{ .kind = sk, .lexeme = src[i .. i + 1], .line = line, .col = col });
        } else {
            // Dropped: `!` in `!(x > 0)`, `&` in `&&`, `^`, `~`, `\`, `?`, ...
            // Dropping them changed the meaning (falsifiers f36 to f38).
            const what = if (c >= 0x21 and c < 0x7f)
                try std.fmt.allocPrint(alloc, "the character `{c}`", .{c})
            else
                try std.fmt.allocPrint(alloc, "the byte 0x{x:0>2}", .{c});
            try lossy.append(alloc, .{ .pos = .{ .line = line, .col = col }, .what = what });
        }
        i += 1;
        col += 1;
    }

    // Two operator tokens with nothing between them are an operator this
    // lexer does not know, split in two: `--` became `-` and `-`, so list
    // subtraction read as arithmetic (falsifier f42). Also `<>`, `++`, `..`,
    // `<-`, `===`, `=>`, `||`. The shifts `<<<` and `>>>` became a binary
    // bracket and a comparison, so `x <<< 1` was read as `x`.
    var k: usize = 1;
    while (k < list.items.len) : (k += 1) {
        const a = list.items[k - 1];
        const b = list.items[k];
        const shift = (a.kind == .bin_open and b.kind == .lt) or (a.kind == .bin_close and b.kind == .gt);
        if ((shift or (isOperatorTok(a.kind) and isOperatorTok(b.kind))) and a.line == b.line and b.col == a.col + a.lexeme.len) {
            try lossy.append(alloc, .{ .pos = posOf(a), .what = try std.fmt.allocPrint(alloc, "the operator `{s}{s}`", .{ a.lexeme, b.lexeme }) });
        }
    }

    try list.append(alloc, .{ .kind = .eof, .lexeme = "", .line = line, .col = col });
    return list.toOwnedSlice(alloc);
}

pub const Expr = union(enum) {
    int_val: i64,
    bool_val: bool,
    atom_val: []const u8,
    str_val: []const u8,
    bin_zeros: usize, // <<0::256>> -> 32 bytes
    var_ref: []const u8,
    attr_ref: []const u8, // @max_payload
    field_access: struct { base: *const Expr, field: []const u8 },
    unary_not: *const Expr,
    unary_neg: *const Expr,
    bin_op: struct { op: []const u8, lhs: *const Expr, rhs: *const Expr },
    call: struct {
        target_mod: ?[]const u8, // e.g. "Code", ":crypto", "Verisim.Nif"
        func: []const u8,
        args: []*const Expr,
        line: usize,
        col: usize,
    },
    tuple: []*const Expr,
    list_lit: []*const Expr,
    list_cons: struct { head: *const Expr, tail: *const Expr },
    kv_pair: struct { key: []const u8, val: *const Expr },
    map_lit: []*const Expr, // list of kv_pair
    map_update: struct { base: *const Expr, updates: []*const Expr },
    let_bind: struct { name: []const u8, val: *const Expr, body: *const Expr },
    if_expr: struct { cond: *const Expr, then_br: *const Expr, else_br: *const Expr },
    case_expr: struct { scrutinee: *const Expr, arms: []CaseArm },
    fn_anon: struct { params: [][]const u8, body: *const Expr },
    receive_expr: struct { line: usize, col: usize, has_catch_all: bool, arms: []CaseArm },
};

pub const CaseArm = struct {
    pattern: *const Expr,
    guard: ?*const Expr,
    body: *const Expr,
};

pub const NifDecl = struct {
    name: []const u8,
    arity: usize,
    schedule: []const u8, // "auto", "normal", "dirty_cpu", "dirty_io"
    budget_us: u64,
    line: usize,
    col: usize,
};

pub const ChoreographyMsg = struct {
    sender: []const u8,
    receiver: []const u8,
    tag: []const u8,
    fields: [][]const u8,
    line: usize,
};

pub const KnowledgeClaim = struct {
    observer: []const u8,
    subject: []const u8,
    fact: []const u8,
    fields: [][]const u8,
    transport_kind: []const u8, // "call", "cast", "send", "assumed"
    transport_tag: []const u8,
    epoch_checked: bool,
    after_commit: bool,
    line: usize,
    col: usize,
};

pub const FuncClause = struct {
    params: []*const Expr,
    guard: ?*const Expr,
    body: *const Expr,
    line: usize,
    col: usize,
};

pub const FuncDecl = struct {
    name: []const u8,
    is_private: bool,
    arity: usize,
    role: ?[]const u8,
    handles_kind: ?[]const u8, // "call" or "cast"
    handles_tag: ?[]const u8,
    pres: []*const Expr,
    posts: []*const Expr,
    measure: ?*const Expr,
    trusted: bool,
    clauses: []FuncClause,
    line: usize,
    col: usize,
    /// The first place in this function's contracts or clauses that the
    /// parser did not read exactly. Layer A refuses the function.
    lossy: ?Lossy = null,
};

pub const ModuleAst = struct {
    file: []const u8,
    name: []const u8,
    layer: ?[]const u8, // "a", "b", "c", or null
    uses_genserver: bool,
    is_nif_stub: bool,
    nif_library: ?[]const u8,
    nif_abi_mod: ?[]const u8,
    nif_receipt_path: ?[]const u8,
    constants: std.StringHashMapUnmanaged(i64),
    caps: [][]const u8,
    secrets: std.StringHashMapUnmanaged([]const u8), // field -> classification ("confidential", "public", ...)
    declassifications: [][]const u8, // fields explicitly declassified
    invariants: []*const Expr,
    budgets: std.StringHashMapUnmanaged(u64),
    roles: [][]const u8,
    messages: []ChoreographyMsg,
    knowledge_claims: []KnowledgeClaim,
    nifs: []NifDecl,
    funcs: []FuncDecl,
    mailbox_capacity: ?u64,
    /// A module-wide declaration the parser did not read exactly, such as a
    /// `@secret` that is not a keyword list. Layer A refuses every function.
    lossy: ?Lossy = null,
};

pub fn parseCleanInt(raw: []const u8) i64 {
    var clean: [64]u8 = undefined;
    var n: usize = 0;
    for (raw) |c| {
        if (c != '_' and n < clean.len) {
            clean[n] = c;
            n += 1;
        }
    }
    return std.fmt.parseInt(i64, clean[0..n], 0) catch 0;
}

/// The value of an integer literal, or null when it does not fit in an `i64`.
/// `parseCleanInt` reads such a literal as 0 (falsifier f35).
pub fn parseIntExact(raw: []const u8) ?i64 {
    var clean: [64]u8 = undefined;
    var n: usize = 0;
    for (raw) |c| {
        if (c == '_') continue;
        if (n == clean.len) return null;
        clean[n] = c;
        n += 1;
    }
    return std.fmt.parseInt(i64, clean[0..n], 0) catch null;
}

/// The size in bytes of `<<>>`, `<<0::N>>` with N a multiple of 8, or
/// `<<0, 0, ...>>`, given the tokens between `<<` and `>>`; null for any other
/// binary literal.
fn binZerosExact(content: []const Token) ?usize {
    if (content.len == 0) return 0;
    if (content.len == 3 and content[0].kind == .int_lit and content[1].kind == .colon and
        std.mem.eql(u8, content[1].lexeme, "::") and content[2].kind == .int_lit)
    {
        const v = parseIntExact(content[0].lexeme) orelse return null;
        const bits = parseIntExact(content[2].lexeme) orelse return null;
        if (v != 0 or bits <= 0 or @rem(bits, 8) != 0) return null;
        return @intCast(@divExact(bits, 8));
    }
    if (content.len % 2 == 0) return null;
    var count: usize = 0;
    for (content, 0..) |tok, k| {
        if (k % 2 == 0) {
            if (tok.kind != .int_lit) return null;
            const v = parseIntExact(tok.lexeme) orelse return null;
            if (v != 0) return null;
            count += 1;
        } else if (tok.kind != .comma) return null;
    }
    return count;
}

/// The size the parser has always given a binary literal, kept for the layers
/// that read it: the bits after `::`, divided by 8, or else the number of
/// integers. It ignores the contents (falsifier f34).
fn legacyBinBytes(content: []const Token) usize {
    var bits: usize = 0;
    var byte_count: usize = 0;
    var k: usize = 0;
    while (k < content.len) : (k += 1) {
        const tok = content[k];
        if (tok.kind == .colon and k + 1 < content.len and content[k + 1].kind == .int_lit) {
            bits = @intCast(parseCleanInt(content[k + 1].lexeme));
            k += 1;
        } else if (tok.kind == .int_lit) {
            byte_count += 1;
        }
    }
    return if (bits > 0) bits / 8 else byte_count;
}

const Parser = struct {
    alloc: std.mem.Allocator,
    toks: []const Token,
    pos: usize = 0,
    /// Every place this parse did not read exactly (see `Lossy`).
    lossy: std.ArrayList(Lossy) = .empty,
    /// Where the source has `;`, which the lexer otherwise skips.
    semis: []const Pos = &.{},
    /// The integer attributes of the module being read, with the values they
    /// hold at the current token. `@k` reads the value given above its use.
    consts: ?*const std.StringHashMapUnmanaged(i64) = null,
    /// Set when skipping a part-read expression passed a definition: the
    /// parser may have lost its place in the module.
    lost: ?Lossy = null,

    fn note(self: *Parser, tok: Token, comptime fmt: []const u8, args: anytype) !void {
        try self.lossy.append(self.alloc, .{ .pos = posOf(tok), .what = try std.fmt.allocPrint(self.alloc, fmt, args) });
    }

    /// Two expressions on one line with no `;` between them are one
    /// expression this parser split: `abs x` is the call `abs(x)`, but it was
    /// read as `abs` and then `x` (falsifier f41).
    fn checkJuxtaposed(self: *Parser) !void {
        if (self.pos == 0) return;
        const prev = self.toks[self.pos - 1];
        const next = self.peek();
        if (next.kind == .eof or next.line != prev.line) return;
        for (self.semis) |s| {
            if (s.line == prev.line and s.col > prev.col and s.col < next.col) return;
        }
        try self.note(next, "a second expression on the same line as the one before (a call without parentheses?)", .{});
    }

    /// Consume a token of kind `kind`, or note that the source does not have
    /// it where this parser expects it. A missing closer used to be skipped
    /// in silence, and everything after it was read out of place: `(x; x + 1)`
    /// was read as `x`.
    fn expect(self: *Parser, kind: TokKind, name: []const u8) !void {
        if (self.match(kind)) return;
        const t = self.peek();
        try self.note(t, "`{s}` where {s} should be", .{ t.lexeme, name });
    }

    /// The keyword of a keyword-list block, `do:` or `else:`, which the lexer
    /// reads as an atom and a colon. It consumes what it always did (any atom,
    /// then a colon), so Layers B and C parse as before.
    fn expectKeyword(self: *Parser, comptime word: []const u8) !void {
        const t = self.peek();
        if (!(t.kind == .atom and std.mem.eql(u8, t.lexeme, word) and self.peekAt(1).kind == .colon)) {
            try self.note(t, "`{s}` where `{s}:` should be", .{ t.lexeme, word });
        }
        _ = self.match(.atom);
        _ = self.match(.colon);
    }

    /// After an element of a list, a tuple, a map or an argument list: a `,`,
    /// or the closer. Two elements with nothing between them were read as two,
    /// where Elixir reads `f(x y)` as `f(x(y))`.
    fn expectSeparator(self: *Parser, closer: TokKind, closer_name: []const u8) !void {
        if (self.match(.comma)) return;
        if (self.peek().kind == closer or self.peek().kind == .eof) return;
        const t = self.peek();
        try self.note(t, "`{s}` where `,` or {s} should be", .{ t.lexeme, closer_name });
    }

    /// The index just after the closer of the bracket or block opened at
    /// `open` (`(`, `[`, `{`, `%{`, `do`, `fn`), counting every bracket and
    /// block in between, or of the end of input if there is none.
    fn closeAfter(self: *const Parser, open: usize) usize {
        var depth: usize = 0;
        var i = open;
        while (i < self.toks.len and self.toks[i].kind != .eof) : (i += 1) {
            switch (self.toks[i].kind) {
                .lparen, .lbracket, .lbrace, .map_open, .kw_do, .kw_fn => depth += 1,
                .rparen, .rbracket, .rbrace, .kw_end => {
                    depth -|= 1;
                    if (depth == 0) return i + 1;
                },
                else => {},
            }
        }
        return @min(i, self.toks.len - 1);
    }

    /// The closer of the bracket or block opened at `open`: consumed when it
    /// is next. Otherwise noted, and the parse goes on after the closer that
    /// matches, so that what the bracket holds is not read as what follows
    /// it: in `(x;` and `x + 1)` on the next line, `x + 1)` was read as
    /// module-level code.
    fn close(self: *Parser, open: usize, kind: TokKind, name: []const u8) !void {
        if (self.match(kind)) return;
        const t = self.peek();
        try self.note(t, "`{s}` where {s} should be", .{ t.lexeme, name });
        const after = self.closeAfter(open);
        if (after > self.pos) self.pos = after;
    }

    /// The `do` of a block: its index, or null when it is missing (noted, and
    /// the module marked: where the block ends is then not known).
    fn openDo(self: *Parser) !?usize {
        const at = self.pos;
        if (self.match(.kw_do)) return at;
        const t = self.peek();
        try self.note(t, "`{s}` where `do` should be", .{t.lexeme});
        if (self.lost == null) self.lost = .{ .pos = posOf(t), .what = "a block with no `do`" };
        return null;
    }

    /// The `end` of a block opened by `openDo`.
    fn closeDo(self: *Parser, do_at: ?usize) !void {
        if (do_at) |at| return self.close(at, .kw_end, "`end`");
        try self.expect(.kw_end, "`end`");
    }

    /// A `;` between `a` and `b`, which ends the expression `a` is in.
    fn semiBetween(self: *const Parser, a: Token, b: Token) bool {
        for (self.semis) |s| {
            if (s.line == a.line and s.col > a.col and (b.line > a.line or s.col < b.col)) return true;
        }
        return false;
    }

    /// The index of the `end` that closes the block opened just before
    /// `from`, counting the `do ... end` and `fn ... end` blocks in between,
    /// or of the end of input if there is none.
    fn matchingEnd(self: *const Parser, from: usize) usize {
        var depth: usize = 1;
        var i = from;
        while (i < self.toks.len and self.toks[i].kind != .eof) : (i += 1) {
            switch (self.toks[i].kind) {
                .kw_do, .kw_fn => depth += 1,
                .kw_end => {
                    depth -= 1;
                    if (depth == 0) return i;
                },
                else => {},
            }
        }
        return @min(i, self.toks.len - 1);
    }

    /// Skip the rest of an expression read in part, whose clause or attribute
    /// is refused already, so that what follows it is read in place: up to
    /// the first token outside any bracket or block that starts a new line
    /// after a token that does not continue the expression. A definition
    /// passed on the way is recorded in `lost`.
    fn skipRest(self: *Parser) void {
        var depth: usize = 0;
        while (self.peek().kind != .eof) {
            const t = self.peek();
            const prev = self.toks[self.pos -| 1];
            const new_line = t.line != prev.line;
            if (depth == 0) {
                if (t.kind == .kw_end or self.semiBetween(prev, t)) break;
                if (new_line and !continuesAfter(prev.kind) and !continuesBefore(t.kind)) break;
            }
            const def_start = t.kind == .kw_def or t.kind == .kw_defp or t.kind == .kw_defmodule or (new_line and t.kind == .at);
            if (def_start and self.lost == null) {
                self.lost = .{ .pos = posOf(t), .what = "a definition inside an expression the parser read in part" };
            }
            switch (t.kind) {
                .lparen, .lbracket, .lbrace, .map_open, .kw_do, .kw_fn => depth += 1,
                .rparen, .rbracket, .rbrace, .kw_end => depth -|= 1,
                else => {},
            }
            _ = self.advance();
        }
    }

    /// After an attribute value read from `from`: text left on its line, or a
    /// note made while reading it (`notes_before` is the ledger length before
    /// it), means the value was read in part. Returns the first such note,
    /// after skipping the rest of the value.
    fn finishAttr(self: *Parser, from: Pos, notes_before: usize) !?Lossy {
        const next = self.peek();
        const last = self.toks[self.pos -| 1];
        if (next.kind != .eof and next.kind != .kw_end and next.line == last.line and !self.semiBetween(last, next)) {
            try self.note(next, "`{s}` after an attribute value, on the same line", .{next.lexeme});
        }
        const found = firstLossyIn(self.lossy.items, &.{regionTo(from, last)}) orelse
            (if (self.lossy.items.len > notes_before) self.lossy.items[notes_before] else null);
        if (found != null) self.skipRest();
        return found;
    }

    fn peek(self: *const Parser) Token {
        return self.toks[@min(self.pos, self.toks.len - 1)];
    }

    fn peekAt(self: *const Parser, offset: usize) Token {
        return self.toks[@min(self.pos + offset, self.toks.len - 1)];
    }

    fn advance(self: *Parser) Token {
        const t = self.peek();
        if (self.pos + 1 < self.toks.len) self.pos += 1;
        return t;
    }

    fn match(self: *Parser, kind: TokKind) bool {
        if (self.peek().kind == kind) {
            _ = self.advance();
            return true;
        }
        return false;
    }

    fn box(self: *Parser, e: Expr) !*const Expr {
        const p = try self.alloc.create(Expr);
        p.* = e;
        return p;
    }

    fn parseAliasPath(self: *Parser) ![]const u8 {
        var out: std.ArrayList(u8) = .empty;
        const first = self.advance();
        try out.appendSlice(self.alloc, first.lexeme);
        while (self.peek().kind == .dot and self.peekAt(1).kind == .alias_ident) {
            _ = self.advance();
            try out.append(self.alloc, '.');
            try out.appendSlice(self.alloc, self.advance().lexeme);
        }
        return out.toOwnedSlice(self.alloc);
    }

    fn unwrapSpec(e: *const Expr) *const Expr {
        switch (e.*) {
            .call => |c| {
                if (c.target_mod == null and std.mem.eql(u8, c.func, "spec") and c.args.len >= 1) {
                    return c.args[0];
                }
            },
            else => {},
        }
        return e;
    }

    fn parseSeq(self: *Parser, stop1: TokKind, stop2: TokKind, stop3: TokKind) anyerror!*const Expr {
        var exprs: std.ArrayList(*const Expr) = .empty;
        while (self.peek().kind != .eof and
            self.peek().kind != stop1 and
            self.peek().kind != stop2 and
            self.peek().kind != stop3)
        {
            // Stop before next top-level arm `pat ->` inside case/fn after parsing arm body
            if (exprs.items.len > 0 and stop1 == .kw_end and self.isNextCaseArm()) break;
            if (exprs.items.len > 0) try self.checkJuxtaposed();

            const lhs = try self.parseExpr();
            if (self.match(.eq)) {
                const rhs = try self.parseExpr();
                const nk = self.peek().kind;
                if (nk != stop1 and nk != stop2 and nk != stop3) try self.checkJuxtaposed();
                const rest = try self.parseSeq(stop1, stop2, stop3);
                const var_name = switch (lhs.*) {
                    .var_ref => |v| v,
                    else => "_",
                };
                const bind = try self.box(.{ .let_bind = .{ .name = var_name, .val = rhs, .body = rest } });
                if (exprs.items.len == 0) return bind;
                try exprs.append(self.alloc, bind);
                break;
            }
            try exprs.append(self.alloc, lhs);
        }
        if (exprs.items.len == 0) return self.box(.{ .atom_val = "nil" });
        return exprs.items[exprs.items.len - 1];
    }

    fn isNextCaseArm(self: *const Parser) bool {
        // Scan ahead on the same statement up to 16 tokens for `->` before `case`/`fn`/`end`
        var k: usize = 0;
        var depth: isize = 0;
        while (k < 20) : (k += 1) {
            const tk = self.peekAt(k).kind;
            if (tk == .eof or tk == .kw_end or tk == .kw_case or tk == .kw_fn or tk == .kw_def or tk == .kw_defp) return false;
            if (tk == .lparen or tk == .lbrace or tk == .lbracket or tk == .map_open) depth += 1;
            if (tk == .rparen or tk == .rbrace or tk == .rbracket) {
                if (depth == 0) return false;
                depth -= 1;
            }
            if (depth == 0 and tk == .arrow) return true;
        }
        return false;
    }

    fn parseExpr(self: *Parser) anyerror!*const Expr {
        return self.parseOr();
    }

    fn parseOr(self: *Parser) anyerror!*const Expr {
        var left = try self.parseAnd();
        while (self.peek().kind == .kw_or) {
            _ = self.advance();
            const right = try self.parseAnd();
            left = try self.box(.{ .bin_op = .{ .op = "or", .lhs = left, .rhs = right } });
        }
        return left;
    }

    fn parseAnd(self: *Parser) anyerror!*const Expr {
        var left = try self.parseCmp();
        while (self.peek().kind == .kw_and) {
            _ = self.advance();
            const right = try self.parseCmp();
            left = try self.box(.{ .bin_op = .{ .op = "and", .lhs = left, .rhs = right } });
        }
        return left;
    }

    fn parseCmp(self: *Parser) anyerror!*const Expr {
        var left = try self.parsePipe();
        while (true) {
            const op: ?[]const u8 = switch (self.peek().kind) {
                .eqeq => "==",
                .neq => "!=",
                .lt => "<",
                .le => "<=",
                .gt => ">",
                .ge => ">=",
                else => null,
            };
            if (op) |o| {
                _ = self.advance();
                const right = try self.parsePipe();
                left = try self.box(.{ .bin_op = .{ .op = o, .lhs = left, .rhs = right } });
            } else break;
        }
        return left;
    }

    fn parsePipe(self: *Parser) anyerror!*const Expr {
        var left = try self.parseAdd();
        while (self.peek().kind == .pipe_op) {
            const op_tok = self.advance();
            const rhs = try self.parseAdd();
            switch (rhs.*) {
                .call => |c| {
                    var new_args: std.ArrayList(*const Expr) = .empty;
                    try new_args.append(self.alloc, left);
                    for (c.args) |a| try new_args.append(self.alloc, a);
                    left = try self.box(.{
                        .call = .{
                            .target_mod = c.target_mod,
                            .func = c.func,
                            .args = try new_args.toOwnedSlice(self.alloc),
                            .line = c.line,
                            .col = c.col,
                        },
                    });
                },
                else => {
                    try self.note(op_tok, "`|>` into an expression that is not a call", .{});
                    left = rhs;
                },
            }
        }
        return left;
    }

    fn parseAdd(self: *Parser) anyerror!*const Expr {
        var left = try self.parseMul();
        while (self.peek().kind == .plus or self.peek().kind == .minus) {
            // Elixir reads `x` and then, on the next line, `- 1` as two
            // expressions; this parser reads `x - 1` (falsifier f40).
            const op_tok = self.peek();
            if (self.pos > 0 and op_tok.line > self.toks[self.pos - 1].line) {
                try self.note(op_tok, "a line that starts with `{s}` (Elixir reads it as a new expression)", .{op_tok.lexeme});
            }
            const op = self.advance().lexeme;
            const right = try self.parseMul();
            left = try self.box(.{ .bin_op = .{ .op = op, .lhs = left, .rhs = right } });
        }
        return left;
    }

    fn parseMul(self: *Parser) anyerror!*const Expr {
        var left = try self.parseUnary();
        while (self.peek().kind == .star or self.peek().kind == .slash) {
            const op = self.advance().lexeme;
            const right = try self.parseUnary();
            left = try self.box(.{ .bin_op = .{ .op = op, .lhs = left, .rhs = right } });
        }
        return left;
    }

    fn parseUnary(self: *Parser) anyerror!*const Expr {
        if (self.match(.kw_not)) {
            return self.box(.{ .unary_not = try self.parseUnary() });
        }
        if (self.match(.minus)) {
            const sub = try self.parseUnary();
            if (sub.* == .int_val) return self.box(.{ .int_val = -sub.int_val });
            return self.box(.{ .unary_neg = sub });
        }
        return self.parsePostfix();
    }

    /// After the `(` of an argument list.
    fn parseArgList(self: *Parser) anyerror![]*const Expr {
        const open = self.pos - 1;
        var args: std.ArrayList(*const Expr) = .empty;
        while (self.peek().kind != .rparen and self.peek().kind != .eof) {
            if (self.peek().kind == .atom and self.peekAt(1).kind == .colon) {
                const k = self.advance().lexeme;
                _ = self.advance();
                const v = try self.parseExpr();
                try args.append(self.alloc, try self.box(.{ .kv_pair = .{ .key = k, .val = v } }));
            } else {
                try args.append(self.alloc, try self.parseExpr());
            }
            try self.expectSeparator(.rparen, "`)`");
        }
        try self.close(open, .rparen, "`)`");
        return args.toOwnedSlice(self.alloc);
    }

    fn parsePostfix(self: *Parser) anyerror!*const Expr {
        var base = try self.parsePrimary();
        while (self.peek().kind == .dot) {
            _ = self.advance();
            const member = self.advance();
            if (self.match(.lparen)) {
                const args = try self.parseArgList();
                const mod_name = switch (base.*) {
                    .var_ref => |v| v,
                    .atom_val => |a| try std.fmt.allocPrint(self.alloc, ":{s}", .{a}),
                    else => "dynamic",
                };
                base = try self.box(.{
                    .call = .{
                        .target_mod = mod_name,
                        .func = member.lexeme,
                        .args = args,
                        .line = member.line,
                        .col = member.col,
                    },
                });
            } else {
                base = try self.box(.{ .field_access = .{ .base = base, .field = member.lexeme } });
            }
        }
        return base;
    }

    fn parseCaseArms(self: *Parser) anyerror![]CaseArm {
        var arms: std.ArrayList(CaseArm) = .empty;
        while (self.peek().kind != .kw_end and self.peek().kind != .eof) {
            const pat = try self.parseExpr();
            const guard: ?*const Expr = if (self.match(.kw_when)) try self.parseExpr() else null;
            try self.expect(.arrow, "`->`");
            const body = try self.parseSeq(.kw_end, .eof, .eof);
            try arms.append(self.alloc, .{ .pattern = pat, .guard = guard, .body = body });
        }
        return arms.toOwnedSlice(self.alloc);
    }

    fn parsePrimary(self: *Parser) anyerror!*const Expr {
        const t = self.peek();
        switch (t.kind) {
            .int_lit => {
                _ = self.advance();
                const v = parseIntExact(t.lexeme) orelse blk: {
                    try self.note(t, "the integer `{s}`, which does not fit in 64 bits", .{t.lexeme});
                    break :blk 0;
                };
                return self.box(.{ .int_val = v });
            },
            .kw_true => {
                _ = self.advance();
                return self.box(.{ .bool_val = true });
            },
            .kw_false => {
                _ = self.advance();
                return self.box(.{ .bool_val = false });
            },
            .str_lit => {
                _ = self.advance();
                return self.box(.{ .str_val = t.lexeme });
            },
            .atom => {
                _ = self.advance();
                if (self.match(.colon)) {
                    const v = try self.parseExpr();
                    return self.box(.{ .kv_pair = .{ .key = t.lexeme, .val = v } });
                }
                return self.box(.{ .atom_val = t.lexeme });
            },
            .at => {
                _ = self.advance();
                const nm = self.advance();
                // Elixir reads an attribute where it is used: after `@k 5`,
                // `def f, do: @k`, `@k 6`, f() is 5. Reading every use at the
                // last value gave f() == 6. A use with no integer value above
                // it stays a reference, which Layer A refuses.
                if (self.consts) |cs| {
                    if (cs.get(nm.lexeme)) |v| return self.box(.{ .int_val = v });
                }
                return self.box(.{ .attr_ref = nm.lexeme });
            },
            .alias_ident => {
                const mod_path = try self.parseAliasPath();
                return self.box(.{ .var_ref = mod_path });
            },
            .ident => {
                _ = self.advance();
                if (self.match(.lparen)) {
                    const args = try self.parseArgList();
                    return self.box(.{
                        .call = .{
                            .target_mod = null,
                            .func = t.lexeme,
                            .args = args,
                            .line = t.line,
                            .col = t.col,
                        },
                    });
                }
                if (self.peek().kind == .slash and self.peekAt(1).kind == .int_lit) {
                    _ = self.advance();
                    const ar = self.advance();
                    // Meant for a capture `&name/arity`, but `x / 2` is division.
                    try self.note(t, "`{s}/{s}`, read as a function name and arity", .{ t.lexeme, ar.lexeme });
                    const combined = try std.fmt.allocPrint(self.alloc, "{s}/{s}", .{ t.lexeme, ar.lexeme });
                    return self.box(.{ .atom_val = combined });
                }
                return self.box(.{ .var_ref = t.lexeme });
            },
            .lparen => {
                const open = self.pos;
                _ = self.advance();
                const inner = try self.parseExpr();
                // `(a; b)` is a block whose value is `b`; it was read as `a`.
                try self.close(open, .rparen, "`)`");
                return inner;
            },
            .lbrace => {
                const open = self.pos;
                _ = self.advance();
                var elems: std.ArrayList(*const Expr) = .empty;
                while (self.peek().kind != .rbrace and self.peek().kind != .eof) {
                    try elems.append(self.alloc, try self.parseExpr());
                    try self.expectSeparator(.rbrace, "`}`");
                }
                try self.close(open, .rbrace, "`}`");
                return self.box(.{ .tuple = try elems.toOwnedSlice(self.alloc) });
            },
            .lbracket => {
                const open = self.pos;
                _ = self.advance();
                if (self.match(.rbracket)) return self.box(.{ .list_lit = &.{} });
                const first = try self.parseExpr();
                if (self.match(.pipe_bar)) {
                    const tail = try self.parseExpr();
                    try self.close(open, .rbracket, "`]`");
                    return self.box(.{ .list_cons = .{ .head = first, .tail = tail } });
                }
                var items: std.ArrayList(*const Expr) = .empty;
                try items.append(self.alloc, first);
                while (self.match(.comma)) {
                    if (self.peek().kind == .rbracket) break;
                    try items.append(self.alloc, try self.parseExpr());
                }
                try self.close(open, .rbracket, "`]`");
                return self.box(.{ .list_lit = try items.toOwnedSlice(self.alloc) });
            },
            .map_open => {
                const open = self.pos;
                _ = self.advance();
                if (self.match(.rbrace)) return self.box(.{ .map_lit = &.{} });
                const first = try self.parseExpr();
                if (self.match(.pipe_bar)) {
                    var updates: std.ArrayList(*const Expr) = .empty;
                    while (self.peek().kind != .rbrace and self.peek().kind != .eof) {
                        try updates.append(self.alloc, try self.parseExpr());
                        try self.expectSeparator(.rbrace, "`}`");
                    }
                    try self.close(open, .rbrace, "`}`");
                    return self.box(.{ .map_update = .{ .base = first, .updates = try updates.toOwnedSlice(self.alloc) } });
                }
                var fields: std.ArrayList(*const Expr) = .empty;
                try fields.append(self.alloc, first);
                while (self.match(.comma)) {
                    if (self.peek().kind == .rbrace) break;
                    try fields.append(self.alloc, try self.parseExpr());
                }
                try self.close(open, .rbrace, "`}`");
                return self.box(.{ .map_lit = try fields.toOwnedSlice(self.alloc) });
            },
            .bin_open => {
                const open_tok = self.advance();
                const start = self.pos;
                while (self.peek().kind != .bin_close and self.peek().kind != .eof) _ = self.advance();
                const content = self.toks[start..self.pos];
                _ = self.match(.bin_close);
                if (binZerosExact(content)) |bytes| return self.box(.{ .bin_zeros = bytes });
                // Any other binary used to become that many zero bytes, whatever
                // it held: `<<x::8>> == <<0>>` held for every x (falsifier f34).
                try self.note(open_tok, "a binary literal other than `<<>>`, `<<0::N>>` (N a multiple of 8) or `<<0, ..., 0>>`", .{});
                return self.box(.{ .bin_zeros = legacyBinBytes(content) });
            },
            .kw_if => {
                _ = self.advance();
                const cond = try self.parseExpr();
                if (self.match(.comma)) {
                    // Inline `if cond, do: a, else: b`
                    try self.expectKeyword("do");
                    const th = try self.parseExpr();
                    var el: *const Expr = try self.box(.{ .atom_val = "nil" });
                    if (self.match(.comma)) {
                        try self.expectKeyword("else");
                        el = try self.parseExpr();
                    }
                    return self.box(.{ .if_expr = .{ .cond = cond, .then_br = th, .else_br = el } });
                }
                const do_at = try self.openDo();
                const th = try self.parseSeq(.kw_else, .kw_end, .eof);
                var el: *const Expr = try self.box(.{ .atom_val = "nil" });
                if (self.match(.kw_else)) {
                    el = try self.parseSeq(.kw_end, .eof, .eof);
                }
                try self.closeDo(do_at);
                return self.box(.{ .if_expr = .{ .cond = cond, .then_br = th, .else_br = el } });
            },
            .kw_case => {
                _ = self.advance();
                const scrut = try self.parseExpr();
                const do_at = try self.openDo();
                const arms = try self.parseCaseArms();
                try self.closeDo(do_at);
                return self.box(.{ .case_expr = .{ .scrutinee = scrut, .arms = arms } });
            },
            .kw_receive => {
                const rl = t.line;
                const rc = t.col;
                _ = self.advance();
                const do_at = try self.openDo();
                const arms = try self.parseCaseArms();
                try self.closeDo(do_at);
                var catch_all = false;
                for (arms) |arm| {
                    if (arm.pattern.* == .var_ref and arm.guard == null) catch_all = true;
                }
                return self.box(.{ .receive_expr = .{ .line = rl, .col = rc, .has_catch_all = catch_all, .arms = arms } });
            },
            .kw_fn => {
                const open = self.pos;
                _ = self.advance();
                var params: std.ArrayList([]const u8) = .empty;
                while (self.peek().kind != .arrow and self.peek().kind != .eof) {
                    const p = self.advance();
                    if (p.kind == .ident) try params.append(self.alloc, p.lexeme);
                }
                try self.expect(.arrow, "`->`");
                const body = try self.parseSeq(.kw_end, .eof, .eof);
                try self.close(open, .kw_end, "`end`");
                return self.box(.{ .fn_anon = .{ .params = try params.toOwnedSlice(self.alloc), .body = body } });
            },
            else => {
                _ = self.advance();
                try self.note(t, "`{s}` where an expression should start", .{t.lexeme});
                return self.box(.{ .atom_val = "unknown" });
            },
        }
    }

    /// `spec(e)` -> `e`, noting a `spec(...)` that does not have exactly one
    /// argument: the others used to be dropped.
    fn contractBody(self: *Parser, attr_tok: Token, e: *const Expr) !*const Expr {
        if (e.* == .call and e.call.target_mod == null and std.mem.eql(u8, e.call.func, "spec") and e.call.args.len != 1) {
            try self.note(attr_tok, "a `spec(...)` with {d} arguments", .{e.call.args.len});
        }
        return unwrapSpec(e);
    }
};

fn collectCapAtoms(alloc: std.mem.Allocator, e: *const Expr, out: *std.ArrayList([]const u8)) !void {
    switch (e.*) {
        .atom_val => |a| try out.append(alloc, a),
        .kv_pair => |kv| {
            try out.append(alloc, kv.key);
            try collectCapAtoms(alloc, kv.val, out);
        },
        .list_lit => |xs| for (xs) |x| try collectCapAtoms(alloc, x, out),
        .tuple => |xs| for (xs) |x| try collectCapAtoms(alloc, x, out),
        else => {},
    }
}

fn atomStr(e: *const Expr) []const u8 {
    return switch (e.*) {
        .atom_val => |a| a,
        .var_ref => |v| v,
        .str_val => |s| s,
        else => "",
    };
}

fn parseChoreographyList(
    alloc: std.mem.Allocator,
    e: *const Expr,
    roles: *std.ArrayList([]const u8),
    msgs: *std.ArrayList(ChoreographyMsg),
    claims: *std.ArrayList(KnowledgeClaim),
    line: usize,
    col: usize,
) !void {
    if (e.* != .list_lit) return;
    for (e.list_lit) |item| {
        if (item.* != .kv_pair) continue;
        const kv = item.kv_pair;
        if (std.mem.eql(u8, kv.key, "roles") and kv.val.* == .list_lit) {
            for (kv.val.list_lit) |r| try roles.append(alloc, atomStr(r));
        } else if (std.mem.eql(u8, kv.key, "messages") and kv.val.* == .list_lit) {
            for (kv.val.list_lit) |m| {
                if (m.* == .tuple and m.tuple.len >= 3) {
                    var flds: std.ArrayList([]const u8) = .empty;
                    if (m.tuple.len >= 4 and m.tuple[3].* == .list_lit) {
                        for (m.tuple[3].list_lit) |f| try flds.append(alloc, atomStr(f));
                    }
                    try msgs.append(alloc, .{
                        .sender = atomStr(m.tuple[0]),
                        .receiver = atomStr(m.tuple[1]),
                        .tag = atomStr(m.tuple[2]),
                        .fields = try flds.toOwnedSlice(alloc),
                        .line = line,
                    });
                }
            }
        } else if (std.mem.eql(u8, kv.key, "knowledge") and kv.val.* == .list_lit) {
            for (kv.val.list_lit) |k| {
                if (k.* == .tuple and k.tuple.len >= 5) {
                    var flds: std.ArrayList([]const u8) = .empty;
                    if (k.tuple[3].* == .list_lit) {
                        for (k.tuple[3].list_lit) |f| try flds.append(alloc, atomStr(f));
                    }
                    var tkind: []const u8 = "unknown";
                    var ttag: []const u8 = "";
                    var epoch_checked = true;
                    var after_commit = true;
                    if (k.tuple[4].* == .tuple and k.tuple[4].tuple.len >= 2) {
                        tkind = atomStr(k.tuple[4].tuple[0]);
                        ttag = atomStr(k.tuple[4].tuple[1]);
                        if (k.tuple[4].tuple.len >= 3) {
                            const opt = atomStr(k.tuple[4].tuple[2]);
                            if (std.mem.eql(u8, opt, "ignore_epoch")) epoch_checked = false;
                            if (std.mem.eql(u8, opt, "before_commit")) after_commit = false;
                        }
                    } else {
                        tkind = atomStr(k.tuple[4]);
                    }
                    try claims.append(alloc, .{
                        .observer = atomStr(k.tuple[0]),
                        .subject = atomStr(k.tuple[1]),
                        .fact = atomStr(k.tuple[2]),
                        .fields = try flds.toOwnedSlice(alloc),
                        .transport_kind = tkind,
                        .transport_tag = ttag,
                        .epoch_checked = epoch_checked,
                        .after_commit = after_commit,
                        .line = line,
                        .col = col,
                    });
                }
            }
        }
    }
}

pub fn parseFile(alloc: std.mem.Allocator, file_path: []const u8, src: []const u8) ![]ModuleAst {
    var lex_lossy: std.ArrayList(Lossy) = .empty;
    var semis: std.ArrayList(Pos) = .empty;
    const toks = try tokenizeLossy(alloc, src, &lex_lossy, &semis);
    var p = Parser{ .alloc = alloc, .toks = toks, .lossy = lex_lossy, .semis = semis.items };
    var mods: std.ArrayList(ModuleAst) = .empty;

    while (p.peek().kind != .eof) {
        if (!p.match(.kw_defmodule)) {
            _ = p.advance();
            continue;
        }
        const mod_name = try p.parseAliasPath();
        const mod_do = p.peek();
        const has_do = p.match(.kw_do);

        var mod = ModuleAst{
            .file = file_path,
            .name = mod_name,
            .layer = null,
            .uses_genserver = false,
            .is_nif_stub = false,
            .nif_library = null,
            .nif_abi_mod = null,
            .nif_receipt_path = null,
            .constants = .{},
            .caps = &.{},
            .secrets = .{},
            .declassifications = &.{},
            .invariants = &.{},
            .budgets = .{},
            .roles = &.{},
            .messages = &.{},
            .knowledge_claims = &.{},
            .nifs = &.{},
            .funcs = &.{},
            .mailbox_capacity = null,
        };
        if (!has_do) mod.lossy = .{ .pos = posOf(mod_do), .what = "a `defmodule` with no `do`" };
        p.consts = &mod.constants;
        p.lost = null;
        defer p.consts = null;

        var caps: std.ArrayList([]const u8) = .empty;
        var declass: std.ArrayList([]const u8) = .empty;
        var invs: std.ArrayList(*const Expr) = .empty;
        var roles: std.ArrayList([]const u8) = .empty;
        var msgs: std.ArrayList(ChoreographyMsg) = .empty;
        var claims: std.ArrayList(KnowledgeClaim) = .empty;
        var nifs: std.ArrayList(NifDecl) = .empty;
        var funcs: std.ArrayList(FuncDecl) = .empty;

        // Pending function-level attributes
        var pend_pres: std.ArrayList(*const Expr) = .empty;
        var pend_posts: std.ArrayList(*const Expr) = .empty;
        var pend_measure: ?*const Expr = null;
        var pend_trusted = false;
        var pend_role: ?[]const u8 = null;
        var pend_hk: ?[]const u8 = null;
        var pend_ht: ?[]const u8 = null;
        var pend_nif: ?NifDecl = null;
        // Where the pending contracts are, for `FuncDecl.lossy`.
        var pend_regions: std.ArrayList(Region) = .empty;
        // A note made while reading a pending contract, wherever it falls.
        var pend_note: ?Lossy = null;
        // Depth in a `do ... end` or `fn ... end` block at module level that
        // this parser does not read: a nested `defmodule`, `if`, `for`,
        // `quote`, `defmacro`. Its `end` used to end the module, and what came
        // after it was dropped without a word.
        var skip_depth: usize = 0;

        while (p.peek().kind != .eof) {
            const tk = p.peek();
            if (skip_depth > 0) {
                switch (tk.kind) {
                    .kw_do, .kw_fn => skip_depth += 1,
                    .kw_end => skip_depth -= 1,
                    else => {},
                }
                _ = p.advance();
                continue;
            }
            if (tk.kind == .kw_end) break;
            if (p.match(.kw_use)) {
                const target = try p.parseAliasPath();
                if (std.mem.eql(u8, target, "GenServer")) mod.uses_genserver = true;
                if (std.mem.eql(u8, target, "Quintessence.Nif")) mod.is_nif_stub = true;
                // `use` runs the target's `__using__` macro, which can define
                // or wrap functions here. Only these targets are known.
                const known_use = std.mem.eql(u8, target, "Quintessence.Face") or
                    std.mem.eql(u8, target, "Quintessence.Nif") or std.mem.eql(u8, target, "GenServer");
                if (!known_use and mod.lossy == null) {
                    mod.lossy = .{ .pos = posOf(tk), .what = try std.fmt.allocPrint(alloc, "`use {s}` (the code its `__using__` adds)", .{target}) };
                }
                while (p.match(.comma)) {
                    const kv = try p.parseExpr();
                    if (kv.* == .kv_pair) {
                        const k = kv.kv_pair.key;
                        const v = kv.kv_pair.val;
                        if (std.mem.eql(u8, target, "Quintessence.Face") and std.mem.eql(u8, k, "layer")) {
                            mod.layer = atomStr(v);
                        } else if (std.mem.eql(u8, target, "Quintessence.Nif")) {
                            if (std.mem.eql(u8, k, "library")) mod.nif_library = atomStr(v);
                            if (std.mem.eql(u8, k, "abi")) mod.nif_abi_mod = atomStr(v);
                            if (std.mem.eql(u8, k, "receipt")) mod.nif_receipt_path = atomStr(v);
                        }
                    }
                }
                continue;
            }
            const is_require = tk.kind == .ident and std.mem.eql(u8, tk.lexeme, "require");
            if (p.match(.kw_import) or p.match(.kw_alias) or is_require) {
                if (is_require) _ = p.advance();
                _ = try p.parseAliasPath();
                // Options: `import Bitwise, only: [band: 2]`, `alias A.B, as: C`.
                while (p.match(.comma)) _ = try p.parseExpr();
                continue;
            }
            if (p.match(.at)) {
                const attr = p.advance();
                const aname = attr.lexeme;
                if (std.mem.eql(u8, aname, "moduledoc") or std.mem.eql(u8, aname, "doc") or std.mem.eql(u8, aname, "impl")) {
                    const n0 = p.lossy.items.len;
                    _ = try p.parseExpr();
                    _ = try p.finishAttr(posOf(tk), n0);
                    continue;
                }
                // Typespecs say nothing the encoding uses; their syntax
                // (`::`, `|`, `when`) is skipped, not read.
                const typespecs = [_][]const u8{ "spec", "type", "typep", "opaque", "typedoc", "callback", "macrocallback" };
                var is_typespec = false;
                for (typespecs) |ts| is_typespec = is_typespec or std.mem.eql(u8, aname, ts);
                if (is_typespec) {
                    p.skipRest();
                    continue;
                }
                if (std.mem.eql(u8, aname, "trusted")) {
                    _ = try p.parseExpr();
                    pend_trusted = true;
                    continue;
                }
                const is_contract = std.mem.eql(u8, aname, "pre") or std.mem.eql(u8, aname, "post") or std.mem.eql(u8, aname, "measure");
                if (is_contract) {
                    const n0 = p.lossy.items.len;
                    if (std.mem.eql(u8, aname, "measure") and pend_measure != null) {
                        try p.note(attr, "a second `@measure` for the same function (the first was dropped)", .{});
                    }
                    const c = try p.contractBody(attr, try p.parseExpr());
                    if (std.mem.eql(u8, aname, "pre")) try pend_pres.append(alloc, c);
                    if (std.mem.eql(u8, aname, "post")) try pend_posts.append(alloc, c);
                    if (std.mem.eql(u8, aname, "measure")) pend_measure = c;
                    try pend_regions.append(alloc, regionTo(posOf(tk), p.toks[p.pos - 1]));
                    // A contract read in part: `@post spec((result;\n 0) == x)`
                    // was noted on a line outside its region.
                    if (try p.finishAttr(posOf(tk), n0)) |l| {
                        if (pend_note == null) pend_note = l;
                    }
                    continue;
                }
                if (std.mem.eql(u8, aname, "invariant")) {
                    try invs.append(alloc, Parser.unwrapSpec(try p.parseExpr()));
                    continue;
                }
                if (std.mem.eql(u8, aname, "role")) {
                    pend_role = atomStr(try p.parseExpr());
                    continue;
                }
                if (std.mem.eql(u8, aname, "handles")) {
                    const h = try p.parseExpr();
                    if (h.* == .tuple and h.tuple.len >= 2) {
                        pend_hk = atomStr(h.tuple[0]);
                        pend_ht = atomStr(h.tuple[1]);
                    }
                    continue;
                }
                if (std.mem.eql(u8, aname, "mailbox_capacity")) {
                    const mc = try p.parseExpr();
                    if (mc.* == .int_val and mc.int_val > 0) mod.mailbox_capacity = @intCast(mc.int_val);
                    continue;
                }
                if (std.mem.eql(u8, aname, "cap")) {
                    const ce = try p.parseExpr();
                    try collectCapAtoms(alloc, ce, &caps);
                    continue;
                }
                if (std.mem.eql(u8, aname, "secret")) {
                    const se = try p.parseExpr();
                    var read_all = se.* == .list_lit;
                    if (se.* == .list_lit) {
                        for (se.list_lit) |item| {
                            if (item.* == .kv_pair) {
                                try mod.secrets.put(alloc, item.kv_pair.key, atomStr(item.kv_pair.val));
                            } else read_all = false;
                        }
                    }
                    // A secret the parser cannot read is a non-interference
                    // check that silently never runs: refuse the module.
                    if (!read_all and mod.lossy == null) {
                        mod.lossy = .{ .pos = posOf(attr), .what = "a `@secret` that is not a keyword list such as `[key: :confidential]`" };
                    }
                    continue;
                }
                if (std.mem.eql(u8, aname, "declassify")) {
                    const first = try p.parseExpr();
                    if (first.* == .kv_pair) try declass.append(alloc, first.kv_pair.key);
                    while (p.match(.comma)) {
                        const nxt = try p.parseExpr();
                        if (nxt.* == .kv_pair and !std.mem.eql(u8, nxt.kv_pair.key, "reason")) {
                            try declass.append(alloc, nxt.kv_pair.key);
                        }
                    }
                    continue;
                }
                if (std.mem.eql(u8, aname, "budget")) {
                    const first = try p.parseExpr();
                    if (first.* == .kv_pair and first.kv_pair.val.* == .int_val) {
                        try mod.budgets.put(alloc, first.kv_pair.key, @intCast(first.kv_pair.val.int_val));
                    }
                    while (p.match(.comma)) {
                        const nxt = try p.parseExpr();
                        if (nxt.* == .kv_pair and nxt.kv_pair.val.* == .int_val) {
                            try mod.budgets.put(alloc, nxt.kv_pair.key, @intCast(nxt.kv_pair.val.int_val));
                        }
                    }
                    continue;
                }
                if (std.mem.eql(u8, aname, "choreography")) {
                    const ch = try p.parseExpr();
                    try parseChoreographyList(alloc, ch, &roles, &msgs, &claims, attr.line, attr.col);
                    continue;
                }
                if (std.mem.eql(u8, aname, "nif")) {
                    const nm = atomStr(try p.parseExpr());
                    var sched: []const u8 = "auto";
                    var bud: u64 = 1_000;
                    while (p.match(.comma)) {
                        const opt = try p.parseExpr();
                        if (opt.* == .kv_pair) {
                            if (std.mem.eql(u8, opt.kv_pair.key, "schedule")) sched = atomStr(opt.kv_pair.val);
                            if (std.mem.eql(u8, opt.kv_pair.key, "budget_us") and opt.kv_pair.val.* == .int_val) {
                                bud = @intCast(opt.kv_pair.val.int_val);
                            }
                        }
                    }
                    pend_nif = .{ .name = nm, .arity = 0, .schedule = sched, .budget_us = bud, .line = attr.line, .col = attr.col };
                    continue;
                }
                // Module integer constant `@max_payload 1_048_576`, kept only
                // when it was read exactly: a literal too large for 64 bits
                // used to be kept as 0.
                // `@before_compile` adds code at the end of the module.
                if (std.mem.eql(u8, aname, "before_compile") and mod.lossy == null) {
                    mod.lossy = .{ .pos = posOf(tk), .what = "`@before_compile` (the code it adds)" };
                }
                const lossy_before = p.lossy.items.len;
                const val = try p.parseExpr();
                const partial = try p.finishAttr(posOf(tk), lossy_before);
                if (val.* == .int_val and partial == null) {
                    try mod.constants.put(alloc, aname, val.int_val);
                } else {
                    // `@k` now holds something else: a later use must not
                    // read the integer it held before.
                    _ = mod.constants.remove(aname);
                }
                continue;
            }
            if (p.peek().kind == .kw_def or p.peek().kind == .kw_defp) {
                const notes_before = p.lossy.items.len;
                const is_priv = p.advance().kind == .kw_defp;
                const fn_tok = p.advance();
                var params: std.ArrayList(*const Expr) = .empty;
                const params_open = p.pos;
                if (p.match(.lparen)) {
                    while (p.peek().kind != .rparen and p.peek().kind != .eof) {
                        try params.append(alloc, try p.parseExpr());
                        try p.expectSeparator(.rparen, "`)`");
                    }
                    try p.close(params_open, .rparen, "`)`");
                }
                const guard: ?*const Expr = if (p.match(.kw_when)) try p.parseExpr() else null;
                var body: *const Expr = undefined;
                // The token where this clause stops being read as Elixir reads
                // it, if any. The clause's region runs to the end of its line.
                var region_end = p.toks[p.pos - 1];
                const short_form = p.match(.comma);
                if (short_form) {
                    try p.expectKeyword("do");
                    body = try p.parseExpr();
                    // Text left on the line after a `do:` body was skipped:
                    // `do: x > 0 && false` was read as `do: x > 0`.
                    if (p.peek().kind != .kw_end) try p.checkJuxtaposed();
                    region_end = p.toks[p.pos - 1];
                } else {
                    // Without its `do`, where the clause ends is not known.
                    if (p.peek().kind != .kw_do and p.lost == null) {
                        p.lost = .{ .pos = posOf(p.peek()), .what = "a `def` with neither `do` nor `, do:`" };
                    }
                    try p.expect(.kw_do, "`do`");
                    const end_at = p.matchingEnd(p.pos);
                    body = try p.parseSeq(.kw_end, .eof, .eof);
                    region_end = p.toks[p.pos - 1];
                    // The body stopped before its `end` (`cond do ... end` was
                    // read as `cond`, a `rescue` clause was dropped) or read
                    // past it. Go on from that `end`, so that the functions
                    // after this one are read in place.
                    if (p.pos < end_at) {
                        region_end = p.peek();
                        try p.note(p.peek(), "`{s}` where `end` should be", .{p.peek().lexeme});
                    } else if (p.pos > end_at) {
                        try p.note(p.toks[end_at], "a body read past its `end`", .{});
                    }
                    p.pos = end_at;
                    try p.expect(.kw_end, "`end`");
                }
                const clause_region = regionTo(posOf(tk), region_end);
                // A note made while reading the clause marks it wherever it
                // falls: in `do: (x;` and `x + 1)` on the next line, the
                // missing `)` was noted outside the clause's region.
                const clause_lossy = firstLossyIn(p.lossy.items, &.{clause_region}) orelse
                    (if (p.lossy.items.len > notes_before) p.lossy.items[notes_before] else null);
                if (short_form and clause_lossy != null) p.skipRest();
                const pslice = try params.toOwnedSlice(alloc);
                if (pend_nif) |*nd| {
                    nd.arity = pslice.len;
                    try nifs.append(alloc, nd.*);
                    pend_nif = null;
                }
                const clause = FuncClause{
                    .params = pslice,
                    .guard = guard,
                    .body = body,
                    .line = fn_tok.line,
                    .col = fn_tok.col,
                };
                // Merge consecutive clauses of the same `def`/`defp` name & arity
                if (funcs.items.len > 0 and
                    std.mem.eql(u8, funcs.items[funcs.items.len - 1].name, fn_tok.lexeme) and
                    funcs.items[funcs.items.len - 1].arity == pslice.len and
                    pend_pres.items.len == 0 and pend_posts.items.len == 0 and pend_measure == null)
                {
                    var prev = &funcs.items[funcs.items.len - 1];
                    var merged: std.ArrayList(FuncClause) = .empty;
                    for (prev.clauses) |c| try merged.append(alloc, c);
                    try merged.append(alloc, clause);
                    prev.clauses = try merged.toOwnedSlice(alloc);
                    if (prev.lossy == null) prev.lossy = clause_lossy;
                } else {
                    var cl_list: std.ArrayList(FuncClause) = .empty;
                    try cl_list.append(alloc, clause);
                    // Contracts first, then the clause: the first note in their
                    // regions, else one made while reading them.
                    try pend_regions.append(alloc, clause_region);
                    const fn_lossy = firstLossyIn(p.lossy.items, pend_regions.items) orelse pend_note orelse clause_lossy;
                    pend_regions.clearRetainingCapacity();
                    pend_note = null;
                    try funcs.append(alloc, .{
                        .name = fn_tok.lexeme,
                        .is_private = is_priv,
                        .arity = pslice.len,
                        .role = pend_role,
                        .handles_kind = pend_hk,
                        .handles_tag = pend_ht,
                        .pres = try pend_pres.toOwnedSlice(alloc),
                        .posts = try pend_posts.toOwnedSlice(alloc),
                        .measure = pend_measure,
                        .trusted = pend_trusted,
                        .clauses = try cl_list.toOwnedSlice(alloc),
                        .line = fn_tok.line,
                        .col = fn_tok.col,
                        .lossy = fn_lossy,
                    });
                    pend_pres = .empty;
                    pend_posts = .empty;
                    pend_measure = null;
                    pend_trusted = false;
                    pend_role = null;
                    pend_hk = null;
                    pend_ht = null;
                }
                continue;
            }
            // Skipped. Contracts waiting for a function would go to whatever
            // `def` comes next, not to the construct they were written for.
            if (pend_pres.items.len > 0 or pend_posts.items.len > 0 or pend_measure != null) {
                try p.note(tk, "contracts separated from their function by `{s}`", .{tk.lexeme});
                try pend_regions.append(alloc, regionTo(posOf(tk), tk));
            }
            // Code at module level can define, redefine or wrap the functions
            // here (`defdelegate`, `Module.put_attribute`, a nested
            // `defmodule`, `if ... do def ... end`). Layer A reads a function
            // only when the parser reads all of its module.
            if (mod.lossy == null) {
                mod.lossy = .{ .pos = posOf(tk), .what = try std.fmt.allocPrint(alloc, "module-level code (`{s}`)", .{tk.lexeme}) };
            }
            if (tk.kind == .kw_do or tk.kind == .kw_fn) skip_depth = 1;
            _ = p.advance();
        }
        if (p.lost) |l| {
            if (mod.lossy == null) mod.lossy = l;
        }
        if ((pend_pres.items.len > 0 or pend_posts.items.len > 0 or pend_measure != null) and mod.lossy == null) {
            mod.lossy = .{ .pos = posOf(p.peek()), .what = "a contract with no function after it" };
        }
        if (p.peek().kind != .kw_end and mod.lossy == null) {
            mod.lossy = .{ .pos = posOf(p.peek()), .what = "a `defmodule` with no `end`" };
        }
        _ = p.match(.kw_end);

        mod.caps = try caps.toOwnedSlice(alloc);
        mod.declassifications = try declass.toOwnedSlice(alloc);
        mod.invariants = try invs.toOwnedSlice(alloc);
        mod.roles = try roles.toOwnedSlice(alloc);
        mod.messages = try msgs.toOwnedSlice(alloc);
        mod.knowledge_claims = try claims.toOwnedSlice(alloc);
        mod.nifs = try nifs.toOwnedSlice(alloc);
        mod.funcs = try funcs.toOwnedSlice(alloc);
        if (mod.is_nif_stub and mod.layer == null) mod.layer = "c";

        try mods.append(alloc, mod);
    }

    return mods.toOwnedSlice(alloc);
}
