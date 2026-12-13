import NautyVerified.Proofs.Syntax
import NautyVerified.Source.Dense

/-!
# The Clight of `nv_read` and `nv_read_ints`, in pieces

Both functions share the parse of one number (`parse`), with the same
temporaries, over the shim's identifiers `sr` (`nv_sysread`), `fl`
(`nv_fail`) and `ib` (`nv_inbuf`) and the identifiers `st` and `u`, which the
dense and the sparse link number differently (their other locals and
temporaries are numbered alike). `parse tl` runs `tl` after the parse: `nv_read`'s
return, or `nv_read_ints`'s store.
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
abbrev t703 : ident := idOf 703
abbrev t704 : ident := idOf 704
abbrev t705 : ident := idOf 705
abbrev t706 : ident := idOf 706
abbrev t707 : ident := idOf 707
abbrev t708 : ident := idOf 708
abbrev t709 : ident := idOf 709
abbrev t710 : ident := idOf 710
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

/-- `t705 = c == ' ' || (c >= 9 && c <= 13)` -/
@[irreducible] def wsTest : statement :=
  sk (.Sifthenelse (.Ebinop .Oeq (.Etempvar R.c tint) (ci 32 tint) tint)
    (.Sset R.t705 (ci 1 tint))
    (sk (.Sifthenelse (.Ebinop .Oge (.Etempvar R.c tint) (ci 9 tint) tint)
      (.Ssequence
        (sk (.Sset R.t705 (.Ecast (.Ebinop .Ole (.Etempvar R.c tint) (ci 13 tint) tint) tbool)))
        (.Sset R.t705 (.Ecast (.Etempvar R.t705 tint) tbool)))
      (sk (.Sset R.t705 (.Ecast (ci 0 tint) tbool))))))

/-- The white-space loop. -/
@[irreducible] def wsLoop (sr fl ib : ident) : statement :=
  .Sloop
    (.Ssequence (sk .Sskip)
      (.Ssequence (refill sr fl ib R.t703)
        (.Ssequence (load ib R.t704)
          (.Ssequence incr
            (.Ssequence wsTest
              (.Sifthenelse (.Eunop .Onotbool (.Etempvar R.t705 tint) tint) .Sbreak .Sskip))))))
    .Sskip

/-- The sign. -/
@[irreducible] def signS (sr fl ib : ident) : statement :=
  .Ssequence
    (sk (.Sifthenelse (.Ebinop .Oeq (.Etempvar R.c tint) (ci 45 tint) tint)
      (.Sset R.t708 (ci 1 tint))
      (sk (.Sset R.t708 (.Ecast (.Ebinop .Oeq (.Etempvar R.c tint) (ci 43 tint) tint) tbool)))))
    (.Sifthenelse (.Etempvar R.t708 tint)
      (.Ssequence
        (sk (.Sset R.k (.Ebinop .Oeq (.Etempvar R.c tint) (ci 45 tint) tint)))
        (.Ssequence (refill sr fl ib R.t706) (.Ssequence (load ib R.t707) incr)))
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
        (.Ssequence (refillEof sr ib R.t709)
          (.Ssequence (load ib R.t710)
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

/-- `nv_read`'s Clight. -/
def readBody (st u sr fl ib : ident) : statement := unpack st u (parse sr fl ib readRet)

/-- `a[j] = (int)v;` -/
@[irreducible] def storeS : statement :=
  sk (.Sassign (.Ederef (.Ebinop .Oadd (.Etempvar R.a (tptr tint)) (.Etempvar R.j tlong) (tptr tint)) tint)
    (.Ecast (.Etempvar R.v tulong) tint))

/-- `nv_read_ints`'s loop. -/
@[irreducible] def intsLoop (sr fl ib : ident) : statement :=
  .Sloop
    (.Ssequence (sk (.Sifthenelse (.Ebinop .Olt (.Etempvar R.j tlong) (.Etempvar R.n tlong) tint)
        .Sskip .Sbreak))
      (parse sr fl ib storeS))
    (sk (.Sset R.j (.Ebinop .Oadd (.Etempvar R.j tlong) (ci 1 tint) tlong)))

/-- `nv_read_ints`'s Clight. -/
def readIntsBody (st u sr fl ib : ident) : statement :=
  unpack st u (.Ssequence
    (.Ssequence (sk (.Sset R.j (.Ecast (ci 0 tint) tlong))) (intsLoop sr fl ib))
    (sk (.Sreturn (some (.Ecast packE tlong)))))

theorem dense_read_body :
    Source.dense.fn.nv_read.fn_body =
      readBody Source.dense.id.st Source.dense.id.u Source.dense.id.nv_sysread Source.dense.id.nv_fail Source.dense.id.nv_inbuf := by
  with_unfolding_all rfl

theorem dense_readInts_body :
    Source.dense.fn.nv_read_ints.fn_body =
      readIntsBody Source.dense.id.st Source.dense.id.u Source.dense.id.nv_sysread Source.dense.id.nv_fail Source.dense.id.nv_inbuf := by
  with_unfolding_all rfl

end NautyVerified.Proofs.IO
