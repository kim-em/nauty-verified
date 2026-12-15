import NautyVerified.Proofs.Syntax
import NautyVerified.Source.Dense

/-!
# The Clight of `nv_read` and `nv_read_ints`, in pieces

Both functions share the parse of one number (`parse`), with the same
temporaries, over the shim's identifiers `sr` (`nv_sysread`), `fl`
(`nv_fail`) and `ib` (`nv_inbuf`) and the identifiers `st` and `u`, which the
dense and the sparse link number differently (their other locals and
temporaries are numbered alike). `parse tl` runs `tl` after the parse: `nv_read`'s
return, or `nv_read_ints`'s store and `j++`.

Since check36 both functions first run a fast path (`fastP`, c/opt/nv_io.c,
c_source.nv_io_fast_read): its loads of `q[0..10]` take the temporaries 703..713
(`R.tq 703 k`), so the parse's temporaries are 714..721. The pointer `q` is a parameter:
the dense and the sparse link number it differently. The parse itself (`parse`) is
the original code, unchanged.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.AST
open NautyVerified.Proofs

namespace R
abbrev v : ident := Source.dense.id.v
abbrev pos : ident := Source.dense.id.pos
abbrev len : ident := Source.dense.id.len
abbrev c : ident := Source.dense.id.c
abbrev k : ident := Source.dense.id.k
abbrev j : ident := Source.dense.id.j
abbrev a : ident := Source.dense.id.a
abbrev n : ident := Source.dense.id.n
abbrev t714 : ident := idOf 714
abbrev t715 : ident := idOf 715
abbrev t716 : ident := idOf 716
abbrev t717 : ident := idOf 717
abbrev t718 : ident := idOf 718
abbrev t719 : ident := idOf 719
abbrev t720 : ident := idOf 720
abbrev t721 : ident := idOf 721
abbrev i : ident := Source.dense.id.i
abbrev d : ident := Source.dense.id.d
/-- The temporary of the fast path's load of `q[k]`, `k ≤ 10`, numbered from `tb`
(703 in `nv_read` and `nv_read_ints`; 703 and 715 for the two numbers of each edge in
dense_main.c's `nv_read_edges`). -/
abbrev tq (tb k : Nat) : ident := idOf (tb + k)
end R

/-- A statement after a skip, as SimplExpr emits them. -/
abbrev sk (s : statement) : statement := .Ssequence .Sskip s

/-- `volatile unsigned char`. -/
abbrev tvuchar : type := .Tint .I8 .Unsigned vattr
/-- The type of `nv_inbuf`. -/
abbrev tyIb : type := tarray tvuchar 32768
/-- The type of `nv_sysread`. -/
abbrev tySr : type := tfun [tptr tvuchar, tlong] tlong

abbrev eqPL : expr := .Ebinop .Oeq (.Etempvar R.pos tlong) (.Etempvar R.len tlong) tint
abbrev incr : statement := sk (.Sset R.pos (.Ebinop .Oadd (.Etempvar R.pos tlong) (ci 1 tint) tlong))
abbrev failCall (fl : ident) : statement := sk (.Scall none (.Evar fl (tfun [] .Tvoid)) [])
abbrev srCall (sr ib : ident) (t : ident) : statement :=
  sk (.Scall (some t) (.Evar sr tySr) [.Evar ib tyIb, ci 32768 tint])

/-- `if (pos == len) { len = nv_sysread(nv_inbuf, NV_CAP); pos = 0; if (len <= 0) nv_fail(); }` -/
@[irreducible] def refill (sr fl ib t : ident) : statement :=
  sk (.Sifthenelse eqPL
    (.Ssequence
      (.Ssequence (srCall sr ib t) (.Sset R.len (.Etempvar t tlong)))
      (.Ssequence
        (sk (.Sset R.pos (.Ecast (ci 0 tint) tlong)))
        (sk (.Sifthenelse (.Ebinop .Ole (.Etempvar R.len tlong) (ci 0 tint) tint)
          (failCall fl) .Sskip))))
    .Sskip)

/-- As `refill`, but `if (len <= 0) { len = 0; break; }`. -/
@[irreducible] def refillEof (sr ib t : ident) : statement :=
  sk (.Sifthenelse eqPL
    (.Ssequence
      (.Ssequence (srCall sr ib t) (.Sset R.len (.Etempvar t tlong)))
      (.Ssequence
        (sk (.Sset R.pos (.Ecast (ci 0 tint) tlong)))
        (sk (.Sifthenelse (.Ebinop .Ole (.Etempvar R.len tlong) (ci 0 tint) tint)
          (.Ssequence (sk (.Sset R.len (.Ecast (ci 0 tint) tlong))) .Sbreak) .Sskip))))
    .Sskip)

/-- `c = nv_inbuf[pos];` -/
@[irreducible] def load (ib t : ident) : statement :=
  .Ssequence
    (sk (.Sbuiltin (some t) (.EF_vload .Mint8unsigned) [tptr tvuchar]
      [.Eaddrof (.Ederef (.Ebinop .Oadd (.Evar ib tyIb) (.Etempvar R.pos tlong) (tptr tvuchar)) tvuchar)
        (tptr tvuchar)]))
    (.Sset R.c (.Etempvar t tvuchar))

/-- `t716 = c == ' ' || (c >= 9 && c <= 13)` -/
@[irreducible] def wsTest : statement :=
  sk (.Sifthenelse (.Ebinop .Oeq (.Etempvar R.c tint) (ci 32 tint) tint)
    (.Sset R.t716 (ci 1 tint))
    (sk (.Sifthenelse (.Ebinop .Oge (.Etempvar R.c tint) (ci 9 tint) tint)
      (.Ssequence
        (sk (.Sset R.t716 (.Ecast (.Ebinop .Ole (.Etempvar R.c tint) (ci 13 tint) tint) tbool)))
        (.Sset R.t716 (.Ecast (.Etempvar R.t716 tint) tbool)))
      (sk (.Sset R.t716 (.Ecast (ci 0 tint) tbool))))))

/-- The white-space loop. -/
@[irreducible] def wsLoop (sr fl ib : ident) : statement :=
  .Sloop
    (.Ssequence (sk .Sskip)
      (.Ssequence (refill sr fl ib R.t714)
        (.Ssequence (load ib R.t715)
          (.Ssequence incr
            (.Ssequence wsTest
              (.Sifthenelse (.Eunop .Onotbool (.Etempvar R.t716 tint) tint) .Sbreak .Sskip))))))
    .Sskip

/-- The sign. -/
@[irreducible] def signS (sr fl ib : ident) : statement :=
  .Ssequence
    (sk (.Sifthenelse (.Ebinop .Oeq (.Etempvar R.c tint) (ci 45 tint) tint)
      (.Sset R.t719 (ci 1 tint))
      (sk (.Sset R.t719 (.Ecast (.Ebinop .Oeq (.Etempvar R.c tint) (ci 43 tint) tint) tbool)))))
    (.Sifthenelse (.Etempvar R.t719 tint)
      (.Ssequence
        (sk (.Sset R.k (.Ebinop .Oeq (.Etempvar R.c tint) (ci 45 tint) tint)))
        (.Ssequence (refill sr fl ib R.t717) (.Ssequence (load ib R.t718) incr)))
      .Sskip)

/-- `(unsigned int)(c - '0') > 9U` -/
abbrev notDigit : expr :=
  .Ebinop .Ogt (.Ecast (.Ebinop .Osub (.Etempvar R.c tint) (ci 48 tint) tint) tuint) (ci 9 tuint) tint

/-- The digit check before the digits. -/
@[irreducible] def chkS (fl : ident) : statement := sk (.Sifthenelse notDigit (failCall fl) .Sskip)

/-- The digit loop. -/
@[irreducible] def dlLoop (sr ib : ident) : statement :=
  .Sloop
    (.Ssequence (sk .Sskip)
      (.Ssequence
        (sk (.Sset R.v (.Ebinop .Oadd (.Ebinop .Omul (.Etempvar R.v tulong) (ci 10 tint) tulong)
          (.Ecast (.Ebinop .Osub (.Etempvar R.c tint) (ci 48 tint) tint) tulong) tulong)))
        (.Ssequence (refillEof sr ib R.t720)
          (.Ssequence (load ib R.t721)
            (.Ssequence incr (sk (.Sifthenelse notDigit .Sbreak .Sskip)))))))
    .Sskip

/-- `if (k) v = 0UL - v;` -/
@[irreducible] def negS : statement :=
  sk (.Sifthenelse (.Etempvar R.k tint)
    (sk (.Sset R.v (.Ebinop .Osub (cl 0 tulong) (.Etempvar R.v tulong) tulong))) .Sskip)

/-- The parse of one number, then `tl`. -/
def parse (sr fl ib : ident) (tl : statement) : statement :=
  .Ssequence (sk (.Sset R.k (ci 0 tint)))
    (.Ssequence (sk (.Sset R.v (.Ecast (ci 0 tint) tulong)))
      (.Ssequence (wsLoop sr fl ib)
        (.Ssequence (signS sr fl ib)
          (.Ssequence (chkS fl)
            (.Ssequence (dlLoop sr ib) (.Ssequence negS tl))))))

/-- `u = st; pos = (u >> 32) & 65535; len = u >> 48;`, then `tl`. -/
def unpack (st u : ident) (tl : statement) : statement :=
  .Ssequence (sk (.Sset u (.Ecast (.Etempvar st tlong) tulong)))
    (.Ssequence
      (sk (.Sset R.pos (.Ecast (.Ebinop .Oand (.Ebinop .Oshr (.Etempvar u tulong) (ci 32 tint) tulong)
        (cl 65535 tulong) tulong) tlong)))
      (.Ssequence (sk (.Sset R.len (.Ecast (.Ebinop .Oshr (.Etempvar u tulong) (ci 48 tint) tulong) tlong)))
        tl))

/-- `((unsigned long)len << 48) | ((unsigned long)pos << 32)` -/
abbrev packE : expr :=
  .Ebinop .Oor (.Ebinop .Oshl (.Ecast (.Etempvar R.len tlong) tulong) (ci 48 tint) tulong)
    (.Ebinop .Oshl (.Ecast (.Etempvar R.pos tlong) tulong) (ci 32 tint) tulong) tulong

/-- `nv_read`'s return. -/
@[irreducible] def readRet : statement :=
  sk (.Sreturn (some (.Ecast (.Ebinop .Oor packE
    (.Ebinop .Oand (.Etempvar R.v tulong) (cl 4294967295 tulong) tulong) tulong) tlong)))

/-! ## The fast path (check36)

`if (len - pos >= 12) { q = nv_inbuf + pos; d = q[0] - 48; if ((unsigned)d <= 9) { v = d;
 rungs; tail } }`, where the rungs load `q[1]`, ..., `q[10]` (`loadQ 1` then `rungIf 9 1`) and set `i`. -/

/-- `d = q[k] - 48;`: a volatile byte load through `q` into the temporary `tq k`. -/
@[irreducible] def loadQ (q : ident) (tb k : Nat) : statement :=
  .Ssequence
    (sk (.Sbuiltin (some (R.tq tb k)) (.EF_vload .Mint8unsigned) [tptr tvuchar]
      [.Eaddrof (.Ederef (.Ebinop .Oadd (.Etempvar q (tptr tvuchar)) (ci k tint) (tptr tvuchar)) tvuchar)
        (tptr tvuchar)]))
    (.Sset R.d (.Ebinop .Osub (.Etempvar (R.tq tb k) tvuchar) (ci 48 tint) tint))

/-- `(unsigned int)d > 9U` -/
abbrev gtD : expr := .Ebinop .Ogt (.Ecast (.Etempvar R.d tint) tuint) (ci 9 tuint) tint
/-- `(unsigned int)d <= 9U` -/
abbrev leD : expr := .Ebinop .Ole (.Ecast (.Etempvar R.d tint) tuint) (ci 9 tuint) tint

/-- `i = k;` -/
abbrev setI (k : Nat) : statement := sk (.Sset R.i (.Ecast (ci k tint) tlong))

/-- `v = v * 10 + (unsigned long)d;` -/
abbrev vstep : statement :=
  sk (.Sset R.v (.Ebinop .Oadd (.Ebinop .Omul (.Etempvar R.v tulong) (ci 10 tint) tulong)
    (.Ecast (.Etempvar R.d tint) tulong) tulong))

/-- The test of `d = q[k] - 48` and what follows, `n` more rungs to go:
`if ((unsigned)d > 9) i = k; else { v = 10 v + d; d = q[k+1] - 48; ... }`, the innermost `else`
(at `k = 10`) ending with `i = 0`. -/
def rungIf (q : ident) (tb : Nat) : Nat → Nat → statement
  | 0, k => sk (.Sifthenelse gtD (setI k) (.Ssequence vstep (setI 0)))
  | n + 1, k => sk (.Sifthenelse gtD (setI k) (.Ssequence vstep (.Ssequence (loadQ q tb (k + 1)) (rungIf q tb n (k + 1)))))

/-- `len - pos >= 12` -/
abbrev ge12 : expr :=
  .Ebinop .Oge (.Ebinop .Osub (.Etempvar R.len tlong) (.Etempvar R.pos tlong) tlong) (ci 12 tint) tint

/-- The fast path, with `tl` after the rungs (`if (i > 0) ...`). -/
def fastP (q : ident) (tb : Nat) (ib : ident) (tl : statement) : statement :=
  sk (.Sifthenelse ge12
    (.Ssequence (sk (.Sset q (.Ebinop .Oadd (.Evar ib tyIb) (.Etempvar R.pos tlong) (tptr tvuchar))))
      (.Ssequence (loadQ q tb 0)
        (sk (.Sifthenelse leD
          (.Ssequence (sk (.Sset R.v (.Ecast (.Etempvar R.d tint) tulong)))
            (.Ssequence (loadQ q tb 1) (.Ssequence (rungIf q tb 9 1) tl)))
          .Sskip))))
    .Sskip)

/-- The fast path without a tail (dense_main.c's `nv_read_edges`, check39): the test
`if (i > 0)` comes after it. -/
def fastP0 (q : ident) (tb : Nat) (ib : ident) : statement :=
  sk (.Sifthenelse ge12
    (.Ssequence (sk (.Sset q (.Ebinop .Oadd (.Evar ib tyIb) (.Etempvar R.pos tlong) (tptr tvuchar))))
      (.Ssequence (loadQ q tb 0)
        (sk (.Sifthenelse leD
          (.Ssequence (sk (.Sset R.v (.Ecast (.Etempvar R.d tint) tulong)))
            (.Ssequence (loadQ q tb 1) (rungIf q tb 9 1)))
          .Sskip))))
    .Sskip)

/-- `i > 0` -/
abbrev gtI : expr := .Ebinop .Ogt (.Etempvar R.i tlong) (ci 0 tint) tint

/-- `nv_read`'s fast return:
`return (long)((len << 48) | ((pos + i + 1) << 32) | (v & 0xffffffff));` -/
@[irreducible] def readFastRet : statement :=
  sk (.Sreturn (some (.Ecast (.Ebinop .Oor (.Ebinop .Oor
    (.Ebinop .Oshl (.Ecast (.Etempvar R.len tlong) tulong) (ci 48 tint) tulong)
    (.Ebinop .Oshl (.Ecast (.Ebinop .Oadd (.Ebinop .Oadd (.Etempvar R.pos tlong) (.Etempvar R.i tlong) tlong)
      (ci 1 tint) tlong) tulong) (ci 32 tint) tulong) tulong)
    (.Ebinop .Oand (.Etempvar R.v tulong) (cl 4294967295 tulong) tulong) tulong) tlong)))

/-- `nv_read`'s fast-path tail: `if (i > 0) return ...;` -/
abbrev readTail : statement := sk (.Sifthenelse gtI readFastRet .Sskip)

/-- `nv_read`'s Clight: the fast path, then the original parse. -/
def readBody (st u q sr fl ib : ident) : statement :=
  unpack st u (.Ssequence (fastP q 703 ib readTail) (parse sr fl ib readRet))

/-- `a[j] = (int)v;` -/
@[irreducible] def storeS : statement :=
  sk (.Sassign (.Ederef (.Ebinop .Oadd (.Etempvar R.a (tptr tint)) (.Etempvar R.j tlong) (tptr tint)) tint)
    (.Ecast (.Etempvar R.v tulong) tint))

/-- `j++` -/
abbrev jinc : statement := sk (.Sset R.j (.Ebinop .Oadd (.Etempvar R.j tlong) (ci 1 tint) tlong))

/-- `nv_read_ints`'s fast-path tail: `if (i > 0) { a[j] = (int)v; j++; pos = pos + i + 1; continue; }` -/
abbrev intsTail : statement :=
  sk (.Sifthenelse gtI
    (.Ssequence storeS (.Ssequence jinc
      (.Ssequence (sk (.Sset R.pos (.Ebinop .Oadd (.Ebinop .Oadd (.Etempvar R.pos tlong) (.Etempvar R.i tlong) tlong)
        (ci 1 tint) tlong))) .Scontinue)))
    .Sskip)

/-- `nv_read_ints`'s loop: the test, the fast path, then the original parse, store and `j++`. -/
@[irreducible] def intsLoop (q sr fl ib : ident) : statement :=
  .Sloop
    (.Ssequence (sk (.Sifthenelse (.Ebinop .Olt (.Etempvar R.j tlong) (.Etempvar R.n tlong) tint)
        .Sskip .Sbreak))
      (.Ssequence (fastP q 703 ib intsTail) (parse sr fl ib (.Ssequence storeS jinc))))
    .Sskip

/-- `nv_read_ints`'s Clight. -/
def readIntsBody (st u q sr fl ib : ident) : statement :=
  unpack st u (.Ssequence (sk (.Sset R.j (.Ecast (ci 0 tint) tlong)))
    (.Ssequence (intsLoop q sr fl ib) (sk (.Sreturn (some (.Ecast packE tlong))))))

theorem dense_read_body :
    Source.dense.fn.nv_read.fn_body =
      readBody Source.dense.id.st Source.dense.id.u Source.dense.id.q Source.dense.id.nv_sysread Source.dense.id.nv_fail Source.dense.id.nv_inbuf := by
  with_unfolding_all rfl

theorem dense_readInts_body :
    Source.dense.fn.nv_read_ints.fn_body =
      readIntsBody Source.dense.id.st Source.dense.id.u Source.dense.id.q Source.dense.id.nv_sysread Source.dense.id.nv_fail Source.dense.id.nv_inbuf := by
  with_unfolding_all rfl

end NautyVerified.Proofs.IO
