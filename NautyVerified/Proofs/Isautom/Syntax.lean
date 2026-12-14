import NautyVerified.Proofs.Refine.DialectT

/-!
# `isautom_core` and `isautom`, factored

The Clight of `isautom_core` (c/opt/naugraph.c: each row's setwords walked directly, the
first element of a word found by halving searches, bits tested by shifts with `NV_IS`), in
named pieces; `body_eq` pins it to `dense.body.isautom_core`. `isautom` is the wrapper
`return (boolean)isautom_core(g,perm,digraph,m,n);` (`wrapper`, `wrapper_eq`).
-/

namespace NautyVerified.Proofs.Isautom

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk pv)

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
abbrev core : Common.AST.ident := dense.id.isautom_core
/-- `isautom`'s temporary for `isautom_core`'s result. -/
abbrev r : Common.AST.ident := idOf 703
end id

abbrev tv (x : Common.AST.ident) : expr := .Etempvar x tint

/-- `perm[e]`. -/
abbrev permAt (e : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar id.perm (tptr tint)) e (tptr tint)) tint

/-- `x` as a `setword`. -/
abbrev tul (x : Common.AST.ident) : expr := .Etempvar x tulong

/-- `(x & K) == 0`. -/
abbrev hiZero (K : Int) : expr :=
  .Ebinop .Oeq (.Ebinop .Oand (tul id.x) (cl K tulong) tulong) (ci 0 tint) tint

/-- `if ((x & K) == 0) { b += s; x <<= s; }` -/
abbrev cstep (K : Int) (s : Int) : statement :=
  sk (.Sifthenelse (hiZero K)
    (.Ssequence (sk (.Sset id.b (.Ebinop .Oadd (tv id.b) (ci s tint) tint)))
      (sk (.Sset id.x (.Ebinop .Oshl (tul id.x) (ci s tint) tulong))))
    .Sskip)

/-- Clear `b` from `setwd`, check `perm[64 w + b]`. -/
abbrev rest : statement :=
  .Ssequence
    (sk (.Sset id.setwd (.Ebinop .Oand (tul id.setwd)
      (.Ebinop .Oshr (cl 9223372036854775807 tulong) (tv id.b) tulong) tulong)))
    (.Ssequence
      (sk (.Sset id.posp (permAt (.Ebinop .Oadd (.Ebinop .Oshl (tv id.w) (ci 6 tint) tint)
        (tv id.b) tint))))
      (sk (.Sifthenelse (.Eunop .Onotbool (Refine.nvIs id.pgp (tv id.posp)) tint)
        (sk (.Sreturn (some (ci 0 tint)))) .Sskip)))

/-- The first element of `setwd` into `b`, by halving searches on `x`. -/
abbrev clz : statement :=
  .Ssequence (sk (.Sset id.x (tul id.setwd)))
    (.Ssequence (sk (.Sset id.b (ci 0 tint)))
      (.Ssequence
        (sk (.Sifthenelse (hiZero 18446744069414584320)
          (.Ssequence (sk (.Sset id.b (ci 32 tint)))
            (sk (.Sset id.x (.Ebinop .Oshl (tul id.x) (ci 32 tint) tulong))))
          .Sskip))
        (.Ssequence (cstep 18446462598732840960 16)
          (.Ssequence (cstep 18374686479671623680 8)
            (.Ssequence (cstep 17293822569102704640 4)
              (.Ssequence (cstep 13835058055282163712 2)
                (.Ssequence
                  (sk (.Sifthenelse (hiZero 9223372036854775808)
                    (sk (.Sset id.b (.Ebinop .Oadd (tv id.b) (ci 1 tint) tint))) .Sskip))
                  rest)))))))

/-- `while (setwd) { clz; ... }` -/
abbrev bits : statement :=
  .Sloop (.Ssequence (sk (.Sifthenelse (tul id.setwd) .Sskip .Sbreak)) clz) .Sskip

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

kernel_rfl body_eq : dense.body.isautom_core = body

/-- `isautom_core`'s type. -/
abbrev coreTy : Cfrontend.Ctypes.type :=
  Tfunction [tptr tulong, tptr tint, tint, tint, tint] tlong Common.AST.cc_default

/-- `return (boolean)isautom_core(g,perm,digraph,m,n);` -/
abbrev wrapper : statement :=
  .Ssequence
    (sk (.Scall (some id.r) (.Evar id.core coreTy)
      [.Etempvar id.g (tptr tulong), .Etempvar id.perm (tptr tint), tv id.digraph, tv id.m, tv id.n]))
    (.Sreturn (some (.Ecast (.Etempvar id.r tlong) tint)))

kernel_rfl wrapper_eq : dense.body.isautom = wrapper

end NautyVerified.Proofs.Isautom
