#!/usr/bin/env python3
"""Untrusted lint for the gcc-runtime build (scripts/build_gcc.py).

  lint_order.py UNIT.json...     (the c/csyntax files of one linked program)

The source-level theorems (NautyVerified/Statement/Source.lean) are about the Clight that
SimplExpr produces from the linked Csyntax. SimplExpr evaluates the operands of an
expression in one fixed order. ISO C leaves that order open for the operands of binary
operators, assignments and calls, and gcc may choose differently. This lint flags every
expression in which the order could change the result.

Two sibling operands A and B, with no sequence point between them, are flagged when one
may write a location that the other reads or writes. Locations are:
- each variable;
- MEM, any memory reached through a pointer. MEM covers address-taken variables, but not
  scalar variables whose address is never taken in the program;
- VOL, the volatile event stream.

Writes come from assignments, compound assignments, ++/--, volatile accesses and calls.
Each call's effect is taken from a whole-program fixpoint of per-function summaries
(direct writes and reads plus those of every callee). An unknown callee (a call through
a pointer, or an external function) reads and writes MEM, VOL and every global.

The store of an assignment is also checked against its operands' side effects
(C11 6.5.16p3); side effects inside a call are sequenced before the store.

Findings that have been reviewed by hand are listed in REVIEWED, each with its reason; they
are printed as "reviewed". The script exits 1 on any other finding.
"""
import json
import sys
from pathlib import Path

MEM, VOL = "MEM", "VOL"


def is_volatile(ty):
    return isinstance(ty, list) and ty and isinstance(ty[-1], list) and ty[-1][:1] == ["Ctypes_attr"] \
        and ty[-1][1] is True


def ty_head(ty):
    return ty[0] if isinstance(ty, list) and ty else None


def exprlist(e):
    out = []
    while e[0] == "Econs":
        out.append(e[1])
        e = e[2]
    return out


EXPRS = {"Eval", "Evar", "Efield", "Evalof", "Ederef", "Eaddrof", "Eunop", "Ebinop", "Ecast",
         "Eseqand", "Eseqor", "Econdition", "Esizeof", "Ealignof", "Eassign", "Eassignop",
         "Epostincr", "Ecomma", "Ecall", "Ebuiltin", "Eloc", "Eparen"}


class Eff:
    """Writes wu (unsequenced side effects), wc (inside calls), reads r."""
    __slots__ = ("wu", "wc", "r")

    def __init__(self, wu=(), wc=(), r=()):
        self.wu, self.wc, self.r = set(wu), set(wc), set(r)

    def __or__(self, o):
        return Eff(self.wu | o.wu, self.wc | o.wc, self.r | o.r)

    @property
    def w(self):
        return self.wu | self.wc


AGGREGATE = ("Tstruct", "Tunion", "Tarray", "Tfunction")


def strip_casts(e):
    while e[0] in ("Ecast", "Eparen"):
        e = e[1]
    return e


def same_field(a, b):
    return a[0] == b[0] and (a[1] == b[1] or "*" in (a[1], b[1]))


# External functions of the linked programs with known effects. malloc returns a fresh block
# and changes no existing memory. The shim calls are events. Anything else (fprintf,
# exit, putc, ... on error paths) is unknown.
EXTERNAL = {}


def _externals():
    EXTERNAL["malloc"] = Eff()
    EXTERNAL["free"] = Eff(wc={("L", MEM, ())}, r={("L", MEM, ())})
    EXTERNAL["memcpy"] = Eff(wc={("L", MEM, ())}, r={("L", MEM, ())})
    EXTERNAL["memset"] = Eff(wc={("L", MEM, ())}, r={("L", MEM, ())})
    EXTERNAL["nv_sysread"] = Eff(wc={VOL}, r={VOL})
    EXTERNAL["nv_syswrite"] = Eff(wc={VOL}, r={VOL})


class Program:
    def __init__(self, paths):
        self.units = []
        self.taken = set()      # variable keys whose address is taken
        self.unitnames = {}
        self.funcs = {}         # function key -> (unit, name, fn json, local ids)
        self.byname = {}        # extern name -> key
        self.globals = set()
        for path in paths:
            d = json.loads(Path(path).read_text())
            unit = Path(path).stem
            names = dict((a, b) for a, b in d["names"])
            self.unitnames[unit] = names
            static = {i for i, f in d["configuration"]["functions"] if f.get("static")}
            static |= {i for i, s in d["configuration"]["symbols"] if s.get("storage") == "static"}
            gl = {}
            for ident, g in d["definitions"]:
                key = f"{unit}:{names[ident]}" if ident in static else names[ident]
                gl[ident] = key
            self.units.append((unit, names, gl, d))
            for ident, g in d["definitions"]:
                if g[0] == "Gvar":
                    self.globals.add(gl[ident])
                elif g[1][0] == "Internal":
                    self.funcs[gl[ident]] = (unit, gl, g[1][1])
        self.summary = {k: Eff() for k in self.funcs}

    def key(self, gl, fn, x):
        """The location key of variable x in function fn (json)."""
        _, _, _, params, vars_, _ = fn
        if x in {p[0] for p in params} | {v[0] for v in vars_}:
            return ("local", id(fn), x)
        return gl.get(x, x)

    def mark_taken(self, gl, fn, x):
        if isinstance(x, list):
            if x and x[0] == "Eaddrof":
                base = x[1]
                while isinstance(base, list) and base and base[0] == "Efield":
                    base = base[1]
                if isinstance(base, list) and base and base[0] == "Evar":
                    self.taken.add(self.key(gl, fn, base[1]))
            if x and x[0] == "Evar" and ty_head(x[2]) in ("Tarray", "Tstruct", "Tunion"):
                self.taken.add(self.key(gl, fn, x[1]))
            for y in x:
                self.mark_taken(gl, fn, y)


class Walker:
    def __init__(self, prog, fkey, check):
        self.p = prog
        self.unit, self.gl, self.fn = prog.funcs[fkey]
        self.fkey = fkey
        self.check_on = check
        self.findings = []

    def k(self, x):
        return self.p.key(self.gl, self.fn, x)

    def meets(self, s, t):
        return any(self.meet1(x, y) for x in s for y in t)

    def meet1(self, x, y):
        if x == VOL or y == VOL:
            return x == y
        (_, bx, px), (_, by, py) = x, y
        if bx == by:
            n = min(len(px), len(py))
            return all(same_field(a, b) for a, b in zip(px[:n], py[:n]))
        if bx == MEM:
            return by in self.p.taken
        if by == MEM:
            return bx in self.p.taken
        return False

    def conflict(self, a, b):
        return self.meets(a.w, b.w | b.r) or self.meets(b.w, a.r)

    def name(self, x):
        k = self.k(x)
        return k[2] if isinstance(k, tuple) else k

    def pp(self, e):
        """C-like rendering of an expression, for findings."""
        h = e[0]
        if h == "Eval":
            return str(e[1][1]) if len(e[1]) > 1 else "?"
        if h == "Evar":
            n = self.p.unitnames[self.unit].get(e[1], e[1])
            return n
        if h == "Evalof" or h in ("Ecast", "Eparen"):
            return self.pp(e[1])
        if h == "Efield":
            return f"{self.pp(e[1])}.{self.p.unitnames[self.unit].get(e[2], e[2])}"
        if h == "Ederef":
            return f"*({self.pp(e[1])})"
        if h == "Eaddrof":
            return f"&{self.pp(e[1])}"
        if h == "Eunop":
            return f"{e[1][0]}({self.pp(e[2])})"
        if h == "Ebinop":
            return f"({self.pp(e[2])} {e[1][0]} {self.pp(e[3])})"
        if h == "Eassign":
            return f"{self.pp(e[1])} = {self.pp(e[2])}"
        if h == "Eassignop":
            return f"{self.pp(e[2])} {e[1][0]}= {self.pp(e[3])}"
        if h == "Epostincr":
            return f"{self.pp(e[2])}{'++' if e[1][0] == 'Incr' else '--'}"
        if h == "Ecall":
            return f"{self.pp(e[1])}({', '.join(self.pp(a) for a in exprlist(e[2]))})"
        if h in ("Eseqand", "Eseqor", "Ecomma"):
            return f"({self.pp(e[1])} {h[1:]} {self.pp(e[2])})"
        if h == "Econdition":
            return f"({self.pp(e[1])} ? {self.pp(e[2])} : {self.pp(e[3])})"
        return h

    def check(self, parts, what, e=None):
        if not self.check_on:
            return
        for i in range(len(parts)):
            for j in range(i + 1, len(parts)):
                if self.conflict(parts[i], parts[j]):
                    self.findings.append(f"{self.unit} {self.fkey}: {what}: operands {i} and {j} may conflict"
                                         + (f": {self.pp(e)[:200]}" if e is not None else ""))

    def store(self, l, ops, what, e=None):
        if self.check_on and any(self.meets({l}, o.wu) or self.meets(o.wu, {l}) for o in ops):
            self.findings.append(f"{self.unit} {self.fkey}: {what}: store conflicts with an operand's side effect"
                                 + (f": {self.pp(e)[:200]}" if e is not None else ""))

    def loc(self, e):
        h = e[0]
        if h == "Evar":
            return ("L", self.k(e[1]), ())
        if h == "Efield":
            st = e[1]
            base = self.loc(st[1]) if st[0] == "Evalof" else ("L", MEM, ())
            sty = st[-1]
            elt = (sty[1], e[2] if ty_head(sty) == "Tstruct" else "*")
            return (base[0], base[1], base[2] + (elt,))
        return ("L", MEM, ())

    def lval(self, e):
        """Effects of evaluating lvalue e to a location (not reading it)."""
        h = e[0]
        if h == "Evar" or h == "Eloc":
            return Eff()
        if h == "Efield":
            st = e[1]
            return self.lval(st[1]) if st[0] == "Evalof" else self.rval(st)
        if h == "Ederef":
            return self.rval(e[1])
        return self.rval(e)

    def call(self, f, args, what):
        parts = [self.rval(f)] + [self.rval(a) for a in args]
        self.check(parts, what, self.cur)
        eff = Eff()
        for x in parts:
            eff = eff | x
        callee = None
        if f[0] == "Evalof" and f[1][0] == "Evar":
            callee = self.k(f[1][1])
        s = self.p.summary.get(callee)
        if s is None and callee in EXTERNAL:
            s = EXTERNAL[callee]
        if s is None:   # unknown external or through a pointer: anything
            every = {("L", MEM, ()), VOL} | {("L", g, ()) for g in self.p.globals}
            return eff | Eff(wc=every, r=every)
        return eff | Eff(wc=s.w, r=s.r)

    def rval(self, e):
        h = e[0]
        if h in ("Eval", "Esizeof", "Ealignof"):
            return Eff()
        if h == "Evalof":
            eff = self.lval(e[1])
            if ty_head(e[2]) in AGGREGATE:     # by reference: the address, no read
                return eff
            vol = {VOL} if is_volatile(e[2]) or is_volatile(e[1][-1]) else set()
            return eff | Eff(wu=vol, r={self.loc(e[1])} | vol)
        if h == "Eaddrof":
            return self.lval(e[1])
        if h == "Eunop":
            return self.rval(e[2])
        if h in ("Ecast", "Eparen"):
            return self.rval(e[1])
        if h == "Ebinop":
            a, b = self.rval(e[2]), self.rval(e[3])
            self.check([a, b], f"binop {e[1][0]}", e)
            return a | b
        if h in ("Eseqand", "Eseqor", "Ecomma"):
            return self.rval(e[1]) | self.rval(e[2])
        if h == "Econdition":
            return self.rval(e[1]) | self.rval(e[2]) | self.rval(e[3])
        if h == "Eassign":
            a, b = self.lval(e[1]), self.rval(e[2])
            l = self.loc(e[1])
            self.check([a, b], "assignment", e)
            inner = strip_casts(e[2])
            bs = b
            if inner[0] == "Eassign" and inner[-1] == e[-1]:
                # x = y = v: both stores write the same bytes, so their order does not matter
                # once v has no side effects of its own.
                v = self.rval(inner[2]) | self.lval(inner[1])
                if not v.w:
                    bs = Eff(wu=b.wu - {self.loc(inner[1])}, wc=b.wc, r=b.r)
            self.store(l, [a, bs], "assignment", e)
            vol = {VOL} if is_volatile(e[1][-1]) else set()
            return a | b | Eff(wu={l} | vol)
        if h == "Eassignop":
            a, b = self.lval(e[2]), self.rval(e[3])
            l = self.loc(e[2])
            self.check([a, b], "compound assignment", e)
            self.store(l, [a, b], "compound assignment", e)
            return a | b | Eff(wu={l}, r={l})
        if h == "Epostincr":
            l = self.loc(e[2])
            return self.lval(e[2]) | Eff(wu={l}, r={l})
        if h == "Ecall":
            self.cur = e
            return self.call(e[1], exprlist(e[2]), "call")
        if h == "Ebuiltin":
            parts = [self.rval(a) for a in exprlist(e[3])]
            self.check(parts, "builtin")
            eff = Eff(wc={("L", MEM, ()), VOL}, r={("L", MEM, ()), VOL})
            for x in parts:
                eff = eff | x
            return eff
        if h in ("Evar", "Efield", "Ederef", "Eloc"):
            return self.lval(e)
        raise ValueError(f"{self.unit} {self.fkey}: unknown expression {h}")

    def stmts(self, s):
        eff = Eff()
        if isinstance(s, list):
            if s and isinstance(s[0], str) and s[0] in EXPRS:
                return self.rval(s)
            for x in s:
                eff = eff | self.stmts(x)
        return eff


# Reviewed findings: (unit, function, rendered expression) -> why the order does not matter.
REVIEWED = {
    ("naugraph", "refine", "*((workperm Oadd *((bucket Oadd *((count Oadd i))))++)) = *((lab Oadd i))"):
        "c/opt/naugraph.c, refine and refine1, workperm[bucket[count[i]]++] = lab[i]. "
        "workperm, bucket and count are naugraph's DYNALLOC arrays (separate nauty_zalloc blocks), "
        "and lab is the caller's array, so the ++ on bucket[...] writes none of the locations "
        "the other operands read",
}
REVIEWED[("naugraph", "refine1", next(iter(REVIEWED))[2])] = next(iter(REVIEWED.values()))


def main():
    _externals()
    prog = Program(sys.argv[1:])
    for key, (unit, gl, fn) in prog.funcs.items():
        prog.mark_taken(gl, fn, fn[5])
    # summaries: a function's effects, minus its own locals, to a fixpoint
    for _ in range(100):
        changed = False
        for key in prog.funcs:
            eff = Walker(prog, key, False).stmts(prog.funcs[key][2][5])
            keep = lambda s: {x for x in s if not (x != VOL and isinstance(x[1], tuple) and x[1][0] == "local")}
            new = Eff(wc=keep(eff.w), r=keep(eff.r))
            old = prog.summary[key]
            if new.wc != old.wc or new.r != old.r:
                prog.summary[key] = new
                changed = True
        if not changed:
            break
    else:
        sys.exit("lint_order: no fixpoint")
    total = reviewed = 0
    for key in prog.funcs:
        w = Walker(prog, key, True)
        w.stmts(prog.funcs[key][2][5])
        for x in w.findings:
            unit, fkey, rest = x.split(" ", 2)
            expr = rest.split(": ", 2)[-1]
            why = REVIEWED.get((unit, fkey.rstrip(":"), expr))
            if why:
                print(f"reviewed {x}")
                reviewed += 1
            else:
                print(x)
                total += 1
    print(f"lint_order: {len(prog.funcs)} functions, {total} findings, {reviewed} reviewed")
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main())
