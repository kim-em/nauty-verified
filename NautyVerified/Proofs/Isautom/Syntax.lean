import NautyVerified.Proofs.Set.Elem

/-!
# `isautom`, factored

The Clight of `isautom` (c/opt/naugraph.c: each row's setwords walked directly, a
word's members visited from its least significant set bit), in named pieces; `body_eq` pins
it to `dense.body.isautom`.
-/

namespace NautyVerified.Proofs.Isautom

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk pv isElement)

namespace id
abbrev g : Common.AST.ident := dense.id.g
abbrev perm : Common.AST.ident := dense.id.perm
abbrev digraph : Common.AST.ident := dense.id.digraph
abbrev m : Common.AST.ident := dense.id.m
abbrev n : Common.AST.ident := dense.id.n
abbrev pg : Common.AST.ident := dense.id.pg
abbrev pos : Common.AST.ident := dense.id.pos
abbrev pgp : Common.AST.ident := dense.id.pgp
abbrev posp : Common.AST.ident := dense.id.posp
abbrev i : Common.AST.ident := dense.id.i
abbrev t1 : Common.AST.ident := idOf 703
abbrev t2 : Common.AST.ident := idOf 704
abbrev w : Common.AST.ident := dense.id.w
abbrev b : Common.AST.ident := dense.id.b
abbrev x : Common.AST.ident := dense.id.x
abbrev setwd : Common.AST.ident := dense.id.setwd
abbrev bit : Common.AST.ident := dense.id.«naugraph:bit»
end id

abbrev tv (x : Common.AST.ident) : expr := .Etempvar x tint

/-- `perm[e]`. -/
abbrev permAt (e : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar id.perm (tptr tint)) e (tptr tint)) tint

/-- `x` as a `setword`. -/
abbrev tul (x : Common.AST.ident) : expr := .Etempvar x tulong

/-- `x != 0`. -/
abbrev xNonzero : expr := .Ebinop .One (tul id.x) (ci 0 tint) tint

/-- `while (x != 0) { x &= x - 1; --b; }` -/
abbrev tzLoop : statement :=
  .Sloop
    (.Ssequence (sk (.Sifthenelse xNonzero .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset id.x (.Ebinop .Oand (tul id.x) (.Ebinop .Osub (tul id.x) (ci 1 tint) tulong) tulong)))
        (sk (.Sset id.b (.Ebinop .Osub (tv id.b) (ci 1 tint) tint)))))
    .Sskip

/-- Clear the last element of `setwd`, check `perm[64 w + b]`. -/
abbrev rest : statement :=
  .Ssequence
    (sk (.Sset id.setwd (.Ebinop .Oand (tul id.setwd)
      (.Ebinop .Osub (tul id.setwd) (ci 1 tint) tulong) tulong)))
    (.Ssequence
      (sk (.Sset id.posp (permAt (.Ebinop .Oadd (.Ebinop .Oshl (tv id.w) (ci 6 tint) tint)
        (tv id.b) tint))))
      (sk (.Sifthenelse (.Eunop .Onotbool (isElement id.pgp id.bit (tv id.posp)) tint)
        (sk (.Sreturn (some (ci 0 tint)))) .Sskip)))

/-- The last element of `setwd` into `b`: `x = (setwd & (0 - setwd)) - 1; b = 63;`, the
count loop, then `rest`. -/
abbrev low : statement :=
  .Ssequence
    (sk (.Sset id.x (.Ebinop .Osub (.Ebinop .Oand (tul id.setwd)
      (.Ebinop .Osub (ci 0 tint) (tul id.setwd) tulong) tulong) (ci 1 tint) tulong)))
    (.Ssequence (sk (.Sset id.b (ci 63 tint))) (.Ssequence tzLoop rest))

/-- `while (setwd) { low; ... }` -/
abbrev bits : statement :=
  .Sloop (.Ssequence (sk (.Sifthenelse (tul id.setwd) .Sskip .Sbreak)) low) .Sskip

/-- `if (++w == M) break; setwd = pg[w];` -/
abbrev nextWord : statement :=
  .Ssequence
    (.Ssequence
      (.Ssequence (sk (.Sset id.t2 (.Ecast (.Ebinop .Oadd (tv id.w) (ci 1 tint) tint) tint)))
        (.Sset id.w (tv id.t2)))
      (.Sifthenelse (.Ebinop .Oeq (tv id.t2) (tv id.m) tint) .Sbreak .Sskip))
    (sk (.Sset id.setwd (.Ederef (.Ebinop .Oadd (pv id.pg) (tv id.w) (tptr tulong)) tulong)))

/-- The row scan: start at the word of `pos`, masked above `pos`, then the words. -/
abbrev scan : statement :=
  .Ssequence
    (sk (.Sifthenelse (.Ebinop .Olt (tv id.pos) (ci 0 tint) tint)
      (.Ssequence (sk (.Sset id.w (ci 0 tint)))
        (sk (.Sset id.setwd (.Ederef (.Ebinop .Oadd (pv id.pg) (ci 0 tint) (tptr tulong)) tulong))))
      (.Ssequence (sk (.Sset id.w (.Ebinop .Oshr (tv id.pos) (ci 6 tint) tint)))
        (sk (.Sset id.setwd (.Ebinop .Oand
          (.Ederef (.Ebinop .Oadd (pv id.pg) (tv id.w) (tptr tulong)) tulong)
          (.Ebinop .Oshr (cl 9223372036854775807 tulong) (.Ebinop .Oand (tv id.pos) (ci 63 tint) tint)
            tulong) tulong))))))
    (.Sloop (.Ssequence (.Ssequence .Sskip .Sskip) (.Ssequence bits nextWord)) .Sskip)

/-- One row: set `pgp` to row `perm[i]`, start at `pos = i`, scan. -/
abbrev row : statement :=
  .Ssequence
    (sk (.Sset id.pgp (.Ebinop .Oadd (.Ecast (pv id.g) (tptr tulong))
      (.Ebinop .Omul (tv id.m) (.Ecast (permAt (tv id.i)) tulong) tulong) (tptr tulong))))
    (.Ssequence
      (.Ssequence
        (sk (.Sifthenelse (tv id.digraph)
          (sk (.Sset id.t1 (.Ecast (.Eunop .Oneg (ci 1 tint) tint) tint)))
          (sk (.Sset id.t1 (.Ecast (tv id.i) tint)))))
        (.Sset id.pos (tv id.t1)))
      scan)

abbrev body : statement :=
  .Ssequence
    (.Ssequence
      (.Ssequence (sk (.Sset id.pg (pv id.g))) (.Sset id.i (ci 0 tint)))
      (.Sloop
        (.Ssequence (sk (.Sifthenelse (.Ebinop .Olt (tv id.i) (tv id.n) tint) .Sskip .Sbreak)) row)
        (.Ssequence (sk (.Sset id.pg (.Ebinop .Oadd (pv id.pg) (tv id.m) (tptr tulong))))
          (.Sset id.i (.Ebinop .Oadd (tv id.i) (ci 1 tint) tint)))))
    (sk (.Sreturn (some (ci 1 tint))))

kernel_rfl body_eq : dense.body.isautom = body

end NautyVerified.Proofs.Isautom
