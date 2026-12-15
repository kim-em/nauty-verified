import NautyVerified.Proofs.IO.Write
import NautyVerified.Proofs.Set.Syntax
import NautyVerified.Source.Sparse

/-!
# `nv_put_core` and the new `nv_put_ints`, factored

The Clight of c/opt/nv_io.c's `nv_put_core` (the digit loop over `a[j + k]`, each number one
8-byte word stored a byte at a time into `buf`) and of its `nv_put_ints` (the flush check, then
the call of `nv_put_core` on `nv_pis` and the copy into `nv_outbuf` for a number in [0, 9999],
or else `nv_put`'s body), in named pieces over the identifiers that the dense and the sparse
links number differently (`Ids`). `dense_core_body` and the other `_body` facts pin them to the
two programs.
-/

namespace NautyVerified.Proofs.PutCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.AST
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.IO (vuchar)
open NautyVerified.Proofs.IO.PutAux

/-- The identifiers the dense and the sparse link number differently: `nv_put_core`'s `buf`,
`hi`, `z8`, `nv_put_ints`'s `r`, `o`, `e`, the globals `nv_pis`, `nv_put_core`,
`nv_syswrite` and `nv_outbuf`. The other locals are the stock ones (`PI`, `id`). -/
structure Ids where
  buf : ident
  hi : ident
  z8 : ident
  r : ident
  o : ident
  e : ident
  pis : ident
  core : ident
  sw : ident
  ob : ident

def denseIds : Ids :=
  ⟨dense.id.buf, dense.id.hi, dense.id.z8, dense.id.r, dense.id.o, dense.id.e,
    dense.id.«nv_io:nv_pis», dense.id.nv_put_core, dense.id.nv_syswrite, dense.id.nv_outbuf⟩

def sparseIds : Ids :=
  ⟨sparse.id.buf, sparse.id.hi, sparse.id.z8, sparse.id.r, sparse.id.o, sparse.id.e,
    sparse.id.«nv_io:nv_pis», sparse.id.nv_put_core, sparse.id.nv_syswrite, sparse.id.nv_outbuf⟩

namespace id
abbrev a : ident := dense.id.a
abbrev n : ident := dense.id.n
abbrev j : ident := dense.id.j
abbrev pos : ident := dense.id.pos
abbrev w : ident := dense.id.w
abbrev m : ident := dense.id.m
abbrev t : ident := dense.id.t
abbrev v : ident := dense.id.v
abbrev k : ident := dense.id.k
abbrev len : ident := dense.id.len
abbrev b : ident := dense.id.b
abbrev x : ident := dense.id.x
abbrev p : ident := dense.id.p
/-- The call's result temporary. -/
abbrev res : ident := Proofs.idOf 703
/-- The slow path's count-loop temporary. -/
abbrev tmp : ident := Proofs.idOf 704
end id

abbrev tl (x : ident) : expr := .Etempvar x tlong
abbrev tu (x : ident) : expr := .Etempvar x tulong

/-! ## `nv_put_core` -/

/-- `w = (unsigned long)(long)a[j + k];` -/
abbrev loadW : statement :=
  sk (.Sset id.w (.Ecast (.Ecast (.Ederef (.Ebinop .Oadd (.Etempvar id.a (tptr tint))
    (.Ebinop .Oadd (tl id.j) (tl id.k) tlong) (tptr tint)) tint) tlong) tulong))

/-- `if (w > 9999UL) break;` -/
abbrev testW : statement :=
  sk (.Sifthenelse (.Ebinop .Ogt (tu id.w) (cl 9999 tulong) tint) .Sbreak .Sskip)

/-- The arithmetic from `w` to the word `v` and `z8`, then `rest`. -/
abbrev arith (I : Ids) (rest : statement) : statement :=
  .Ssequence
    (sk (.Sset I.hi (.Ebinop .Oshr (.Ebinop .Omul (tu id.w) (cl 5243 tulong) tulong) (ci 19 tint) tulong)))
  (.Ssequence
    (sk (.Sset id.m (.Ebinop .Osub (.Ebinop .Oadd (.Ebinop .Oshl (tu id.w) (ci 16 tint) tulong)
      (tu I.hi) tulong) (.Ebinop .Omul (tu I.hi) (cl 6553600 tulong) tulong) tulong)))
  (.Ssequence
    (sk (.Sset id.t (.Ebinop .Oand (.Ebinop .Oshr (.Ebinop .Omul (tu id.m) (cl 103 tulong) tulong)
      (ci 10 tint) tulong) (cl 983055 tulong) tulong)))
  (.Ssequence
    (sk (.Sset id.v (.Ebinop .Osub (.Ebinop .Oadd (.Ebinop .Oshl (tu id.m) (ci 8 tint) tulong)
      (tu id.t) tulong) (.Ebinop .Omul (tu id.t) (cl 2560 tulong) tulong) tulong)))
  (.Ssequence
    (sk (.Sset I.z8 (.Ecast (.Ebinop .Omul (ci 8 tint) (.Ebinop .Oadd (.Ebinop .Oadd
      (.Ebinop .Olt (tu id.w) (cl 1000 tulong) tint) (.Ebinop .Olt (tu id.w) (cl 100 tulong) tint) tint)
      (.Ebinop .Olt (tu id.w) (cl 10 tulong) tint) tint) tint) tlong)))
  (.Ssequence
    (sk (.Sset id.v (.Ebinop .Oshr (.Ebinop .Oadd (tu id.v) (cl 43758137392 tulong) tulong)
      (tl I.z8) tulong)))
    rest)))))

/-- `buf[len + b] = (unsigned char)(v >> (8 * b));` -/
abbrev storeB (I : Ids) : statement :=
  sk (.Sassign (.Ederef (.Ebinop .Oadd (.Etempvar I.buf (tptr tuchar))
    (.Ebinop .Oadd (tl id.len) (tl id.b) tlong) (tptr tuchar)) tuchar)
    (.Ecast (.Ebinop .Oshr (tu id.v) (.Ebinop .Omul (ci 8 tint) (tl id.b) tlong) tulong) tuchar))

/-- `for (b = 0; b < 8; b++) storeB` -/
abbrev bytes (I : Ids) : statement :=
  .Ssequence (sk (.Sset id.b (.Ecast (ci 0 tint) tlong)))
    (.Sloop (.Ssequence (sk (.Sifthenelse (.Ebinop .Olt (tl id.b) (ci 8 tint) tint) .Sskip .Sbreak))
        (storeB I))
      (sk (.Sset id.b (.Ebinop .Oadd (tl id.b) (ci 1 tint) tlong))))

/-- `len = len + 5 - z8 / 8; k++; if (pos + len > NV_CAP - 24) break; if (j + k >= n) break;` -/
abbrev tailC (I : Ids) : statement :=
  .Ssequence
    (sk (.Sset id.len (.Ebinop .Osub (.Ebinop .Oadd (tl id.len) (ci 5 tint) tlong)
      (.Ebinop .Odiv (tl I.z8) (ci 8 tint) tlong) tlong)))
  (.Ssequence (sk (.Sset id.k (.Ebinop .Oadd (tl id.k) (ci 1 tint) tlong)))
  (.Ssequence
    (sk (.Sifthenelse (.Ebinop .Ogt (.Ebinop .Oadd (tl id.pos) (tl id.len) tlong)
      (.Ebinop .Osub (ci 32768 tint) (ci 24 tint) tint) tint) .Sbreak .Sskip))
    (sk (.Sifthenelse (.Ebinop .Oge (.Ebinop .Oadd (tl id.j) (tl id.k) tlong) (tl id.n) tint)
      .Sbreak .Sskip))))

/-- One round of `nv_put_core`'s loop. -/
abbrev round (I : Ids) : statement :=
  .Ssequence (sk .Sskip)
    (.Ssequence loadW (.Ssequence testW (arith I (.Ssequence (bytes I) (tailC I)))))

abbrev coreBody (I : Ids) : statement :=
  .Ssequence (sk (.Sset id.k (.Ecast (ci 0 tint) tlong)))
  (.Ssequence (sk (.Sset id.len (.Ecast (ci 0 tint) tlong)))
  (.Ssequence (.Sloop (round I) .Sskip)
    (sk (.Sreturn (some (.Ebinop .Oor (.Ebinop .Oshl (tl id.k) (ci 32 tint) tlong) (tl id.len) tlong))))))

/-! ## `nv_put_ints` -/

/-- `nv_pis`. -/
abbrev pisArr (I : Ids) : expr := .Evar I.pis (tarray tuchar 32768)

/-- `r = nv_put_core(a, n, j, (long)pos, nv_pis);` -/
abbrev callCore (I : Ids) : statement :=
  .Ssequence
    (sk (.Scall (some id.res) (.Evar I.core (tfun [tptr tint, tlong, tlong, tlong, tptr tuchar] tlong))
      [.Etempvar id.a (tptr tint), tl id.n, tl id.j, .Ecast (.Etempvar id.pos tint) tlong, pisArr I]))
    (.Sset I.r (tl id.res))

/-- `o[c] = p[c];` -/
abbrev cp (I : Ids) (c : Int) : statement :=
  sk (.Sbuiltin none (.EF_vstore .Mint8unsigned) [tptr vuchar, vuchar]
    [.Eaddrof (.Ederef (.Ebinop .Oadd (.Etempvar I.o (tptr vuchar)) (ci c tint) (tptr vuchar)) vuchar)
      (tptr vuchar),
     .Ederef (.Ebinop .Oadd (.Etempvar id.p (tptr tuchar)) (ci c tint) (tptr tuchar)) tuchar])

/-- `if (p < e) ; else break;` -/
abbrev testPE (I : Ids) : statement :=
  sk (.Sifthenelse (.Ebinop .Olt (.Etempvar id.p (tptr tuchar)) (.Etempvar I.e (tptr tuchar)) tint)
    .Sskip .Sbreak)

/-- `o = o + c; p = p + c;` -/
abbrev bump (I : Ids) (c : Int) : statement :=
  .Ssequence (sk (.Sset I.o (.Ebinop .Oadd (.Etempvar I.o (tptr vuchar)) (ci c tint) (tptr vuchar))))
    (sk (.Sset id.p (.Ebinop .Oadd (.Etempvar id.p (tptr tuchar)) (ci c tint) (tptr tuchar))))

/-- `while (p < e) { o[0..3] = p[0..3]; o += 4; p += 4; }` -/
abbrev copy4 (I : Ids) : statement :=
  .Sloop (.Ssequence (testPE I)
    (.Ssequence (cp I 0) (.Ssequence (cp I 1) (.Ssequence (cp I 2) (.Ssequence (cp I 3) (bump I 4))))))
    .Sskip

/-- `while (p < e) { *o = *p; o++; p++; }` -/
abbrev copy1 (I : Ids) : statement :=
  .Sloop (.Ssequence (testPE I)
    (.Ssequence
      (sk (.Sbuiltin none (.EF_vstore .Mint8unsigned) [tptr vuchar, vuchar]
        [.Eaddrof (.Ederef (.Etempvar I.o (tptr vuchar)) vuchar) (tptr vuchar),
         .Ederef (.Etempvar id.p (tptr tuchar)) tuchar]))
      (bump I 1)))
    .Sskip

/-- The fast path, after the call: unpack, the two copies, `pos += m; continue;` -/
abbrev fastRest (I : Ids) : statement :=
  .Ssequence (sk (.Sset id.m (.Ebinop .Oand (tl I.r) (cl 4294967295 tlong) tlong)))
  (.Ssequence (sk (.Sset id.j (.Ebinop .Oadd (tl id.j) (.Ebinop .Oshr (tl I.r) (ci 32 tint) tlong) tlong)))
  (.Ssequence (sk (.Sset I.o (.Ebinop .Oadd (obArr I.ob) (.Etempvar id.pos tint) (tptr vuchar))))
  (.Ssequence (sk (.Sset id.p (pisArr I)))
  (.Ssequence (sk (.Sset I.e (.Ebinop .Oadd (pisArr I)
      (.Ebinop .Oand (tl id.m) (.Eunop .Onotint (cl 3 tlong) tlong) tlong) (tptr tuchar))))
  (.Ssequence (copy4 I)
  (.Ssequence (sk (.Sset I.e (.Ebinop .Oadd (pisArr I) (tl id.m) (tptr tuchar))))
  (.Ssequence (copy1 I)
  (.Ssequence (sk (.Sset id.pos (.Ecast (.Ebinop .Oadd (.Etempvar id.pos tint) (tl id.m) tlong) tint)))
    .Scontinue))))))))

abbrev fast (I : Ids) : statement := .Ssequence (callCore I) (fastRest I)

/-- `nv_put`'s body after the flush, with `j++` (the slow path). -/
abbrev slow (I : Ids) : statement :=
  .Ssequence (putSign I.ob) (.Ssequence putLen (.Ssequence putT (.Ssequence (putCountT id.tmp)
    (.Ssequence putI (.Ssequence (putNl I.ob) (.Ssequence (putDigits I.ob)
      (.Ssequence (sk (.Sset PI.pos nextPos))
        (sk (.Sset id.j (.Ebinop .Oadd (tl id.j) (ci 1 tint) tlong))))))))))

/-- One round of `nv_put_ints`'s loop. -/
abbrev step (I : Ids) : statement :=
  .Ssequence (sk (.Sifthenelse (.Ebinop .Olt (tl id.j) (tl id.n) tint) .Sskip .Sbreak))
  (.Ssequence (sk (.Sset id.x (.Ecast (.Ederef (.Ebinop .Oadd (.Etempvar id.a (tptr tint)) (tl id.j)
      (tptr tint)) tint) tlong)))
  (.Ssequence (putFlush I.sw I.ob)
  (.Ssequence (sk (.Sifthenelse (.Ebinop .Ole (.Ecast (tl id.x) tulong) (cl 9999 tulong) tint)
      (fast I) .Sskip))
    (slow I))))

abbrev intsBody (I : Ids) : statement :=
  .Ssequence (sk (.Sset id.j (.Ecast (ci 0 tint) tlong)))
  (.Ssequence (.Sloop (step I) .Sskip) (sk (.Sreturn (some (.Etempvar id.pos tint)))))

theorem dense_core_body : dense.body.nv_put_core = coreBody denseIds := rfl
theorem sparse_core_body : sparse.body.nv_put_core = coreBody sparseIds := rfl
theorem dense_ints_body : dense.body.nv_put_ints = intsBody denseIds := by
  unfold intsBody step slow putFlush putSign putCountT putNl putDigits; rfl
theorem sparse_ints_body : sparse.body.nv_put_ints = intsBody sparseIds := by
  unfold intsBody step slow putFlush putSign putCountT putNl putDigits; rfl

end NautyVerified.Proofs.PutCore
