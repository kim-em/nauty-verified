import NautyVerified.Proofs.Isautom.Syntax
import NautyVerified.Logic.For

/-!
# `permset_core`, factored

The Clight of `permset_core` (c/opt/naugraph.c: `set2` cleared word by word, then each word
of `set1` walked by `isautom_core`'s halving search for its first element, and the image set
in `set2` by `NV_ADD`), in named pieces; `body_eq` pins it to `dense.body.permset_core`.
-/

namespace NautyVerified.Proofs.PermsetCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk pv)
open NautyVerified.Proofs.Isautom (hiZero cstep)

namespace id
abbrev set1 : Common.AST.ident := dense.id.set1
abbrev set2 : Common.AST.ident := dense.id.set2
abbrev m : Common.AST.ident := dense.id.m
abbrev n : Common.AST.ident := dense.id.n
abbrev perm : Common.AST.ident := dense.id.perm
abbrev w : Common.AST.ident := dense.id.w
abbrev b : Common.AST.ident := dense.id.b
abbrev pos : Common.AST.ident := dense.id.pos
abbrev setw : Common.AST.ident := dense.id.setw
abbrev x : Common.AST.ident := dense.id.x
end id

abbrev tv (x : Common.AST.ident) : expr := .Etempvar x tint

/-- `x` as a `setword`. -/
abbrev tul (x : Common.AST.ident) : expr := .Etempvar x tulong

/-- `perm[e]`. -/
abbrev permAt (e : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar id.perm (tptr tint)) e (tptr tint)) tint

/-- `set2[w] = 0;` -/
abbrev zero : statement :=
  sk (.Sassign (.Ederef (.Ebinop .Oadd (pv id.set2) (tv id.w) (tptr tulong)) tulong) (ci 0 tint))

/-- Clear `b` from `setw`, add `perm[64 w + b]` to `set2`. -/
abbrev rest : statement :=
  .Ssequence
    (sk (.Sset id.setw (.Ebinop .Oand (tul id.setw)
      (.Ebinop .Oshr (cl 9223372036854775807 tulong) (tv id.b) tulong) tulong)))
    (.Ssequence
      (sk (.Sset id.pos (permAt (.Ebinop .Oadd (.Ebinop .Oshl (tv id.w) (ci 6 tint) tint)
        (tv id.b) tint))))
      (Refine.nvAdd id.set2 (tv id.pos)))

/-- The first element of `setw` into `b`, by halving searches on `x`, then `rest`. -/
abbrev clz : statement :=
  .Ssequence (sk (.Sset id.x (tul id.setw)))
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

/-- `while (setw) { clz; rest }` -/
abbrev bits : statement :=
  .Sloop (.Ssequence (sk (.Sifthenelse (tul id.setw) .Sskip .Sbreak)) clz) .Sskip

/-- The body of the loop over words, for word `w`. -/
abbrev word : statement :=
  .Ssequence
    (sk (.Sset id.setw (.Ederef (.Ebinop .Oadd (pv id.set1) (tv id.w) (tptr tulong)) tulong)))
    bits

abbrev body : statement :=
  .Ssequence (NautyVerified.Logic.forLoop id.w id.m zero)
    (.Ssequence (NautyVerified.Logic.forLoop id.w id.m word) (sk (.Sreturn (some (ci 0 tint)))))

kernel_rfl body_eq : dense.body.permset_core = body

end NautyVerified.Proofs.PermsetCore
