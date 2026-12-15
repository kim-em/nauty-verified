import NautyVerified.Proofs.Sparse.IsautomSgCore.FunSpec
import NautyVerified.Proofs.Sparse.RefineSg.C.Marks
import NautyVerified.Proofs.DoWhile

/-!
# `isautom_sg_core`, factored

The Clight of nausparse.c's `isautom_sg_core` in named pieces; `body_eq` pins it to
`sparse.body.isautom_sg_core`. The field loads (`loads`), the loop over `i` (`iLoop`, one
`row` per vertex), `RESETMARKS1` on the local `val` (`resetS`, with the clearing loop
`RefineSg.clearLoopG mark marksz`), the two do-while loops (`markLoop`, `checkLoop`) and the
exits (`retS r`: `a->val = val; return r;`).
-/

namespace NautyVerified.Proofs.IsautomSgCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source

abbrev sge : genv := globalenv sparse.locals

abbrev sk (s : statement) : statement := .Ssequence .Sskip s
abbrev tv (x : Common.AST.ident) : expr := .Etempvar x tint

/-- The struct type. -/
abbrev sTy : type := Tstruct sparse.id.«nv_iasg» noattr

/-- `a->f`. -/
abbrev fld (f : Common.AST.ident) (t : type) : expr :=
  .Efield (.Ederef (.Etempvar sparse.id.«a» (tptr sTy)) sTy) f t

/-- `q[a]` for an `int *` temporary `q`. -/
abbrev ix (q : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar q (tptr tint)) a (tptr tint)) tint

/-- `v[a]`. -/
abbrev vx (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar sparse.id.«v» (tptr tulong)) a (tptr tulong)) tulong

/-- `mark[a]`. -/
abbrev mx (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar sparse.id.«mark» (tptr tshort)) a (tptr tshort)) tshort

/-- `*wp`. -/
abbrev wat : expr := .Ederef (.Etempvar sparse.id.«wp» (tptr tint)) tint

/-- `x = a->x;` -/
abbrev ld (x : Common.AST.ident) (t : type) : statement := sk (.Sset x (fld x t))

/-- `a->val = val; return r;` -/
abbrev retS (r : Int) : statement :=
  .Ssequence (sk (.Sassign (fld sparse.id.«val» tint) (tv sparse.id.«val»)))
    (sk (.Sreturn (some (ci r tint))))

/-- `++wp;` -/
abbrev bump : statement :=
  sk (.Sset sparse.id.«wp» (.Ebinop .Oadd (.Etempvar sparse.id.«wp» (tptr tint)) (ci 1 tint) (tptr tint)))

/-- `do { mark[p[*wp]] = tv; ++wp; } while (--di > 0);` -/
abbrev markLoop : statement :=
  .Sloop (.Ssequence (sk (.Sassign (mx (ix sparse.id.«p» wat)) (.Etempvar sparse.id.«tv» tshort))) bump)
    (DoWhile.decIter sparse.id.«di» (NautyVerified.Proofs.idOf 703))

/-- `do { if (mark[*wp] != tv) { a->val = val; return 0; } ++wp; } while (--di > 0);` -/
abbrev checkLoop : statement :=
  .Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .One (mx wat) (.Etempvar sparse.id.«tv» tshort) tint) (retS 0) .Sskip))
      bump)
    (DoWhile.decIter sparse.id.«di» (NautyVerified.Proofs.idOf 704))

/-- `if (val >= 32000) { for (ij = 0; ij < marksz; ++ij) mark[ij] = 0; val = 1; } else ++val;` -/
abbrev resetS : statement :=
  sk (.Sifthenelse (.Ebinop .Oge (tv sparse.id.«val») (ci 32000 tint) tint)
    (.Ssequence
      (.Ssequence (sk (.Sset sparse.id.«ij» (.Ecast (ci 0 tint) tulong)))
        (RefineSg.clearLoopG sparse.id.«mark» sparse.id.«marksz»))
      (sk (.Sset sparse.id.«val» (ci 1 tint))))
    (sk (.Sset sparse.id.«val» (.Ebinop .Oadd (tv sparse.id.«val») (ci 1 tint) tint))))

/-- `if (di > 0) { tv = (short)val; wp = e + vi; <markLoop>; wp = e + vpi; di = d[pi];
<checkLoop> }` -/
abbrev loops : statement :=
  sk (.Sifthenelse (.Ebinop .Ogt (tv sparse.id.«di») (ci 0 tint) tint)
    (.Ssequence (sk (.Sset sparse.id.«tv» (.Ecast (.Ecast (tv sparse.id.«val») tshort) tshort)))
      (.Ssequence
        (sk (.Sset sparse.id.«wp» (.Ebinop .Oadd (.Etempvar sparse.id.«e» (tptr tint))
          (.Etempvar sparse.id.«vi» tulong) (tptr tint))))
        (.Ssequence markLoop
          (.Ssequence
            (sk (.Sset sparse.id.«wp» (.Ebinop .Oadd (.Etempvar sparse.id.«e» (tptr tint))
              (.Etempvar sparse.id.«vpi» tulong) (tptr tint))))
            (.Ssequence (sk (.Sset sparse.id.«di» (ix sparse.id.«d» (tv sparse.id.«pi»)))) checkLoop)))))
    .Sskip)

/-- The body for a vertex that is not skipped. -/
abbrev moved : statement :=
  .Ssequence (sk (.Sset sparse.id.«pi» (ix sparse.id.«p» (tv sparse.id.«i»))))
    (.Ssequence (sk (.Sset sparse.id.«di» (ix sparse.id.«d» (tv sparse.id.«i»))))
      (.Ssequence
        (sk (.Sifthenelse (.Ebinop .One (ix sparse.id.«d» (tv sparse.id.«pi»)) (tv sparse.id.«di») tint)
          (retS 0) .Sskip))
        (.Ssequence (sk (.Sset sparse.id.«vi» (vx (tv sparse.id.«i»))))
          (.Ssequence (sk (.Sset sparse.id.«vpi» (vx (tv sparse.id.«pi»))))
            (.Ssequence resetS loops)))))

/-- The body of the loop over `i`. -/
abbrev row : statement :=
  .Ssequence
    (sk (.Sifthenelse (.Ebinop .One (ix sparse.id.«p» (tv sparse.id.«i»)) (tv sparse.id.«i») tint)
      (.Sset (NautyVerified.Proofs.idOf 705) (ci 1 tint))
      (sk (.Sset (NautyVerified.Proofs.idOf 705) (.Ecast (tv sparse.id.«digraph») tbool)))))
    (.Sifthenelse (tv (NautyVerified.Proofs.idOf 705)) moved .Sskip)

/-- `for (i = 0; i < n; ++i) <row>` -/
abbrev iLoop : statement :=
  .Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint)))
    (.Sloop
      (.Ssequence (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
        row)
      (sk (.Sset sparse.id.«i» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint))))

/-- The field loads. -/
abbrev loads (rest : statement) : statement :=
  .Ssequence (ld sparse.id.«v» (tptr tulong))
  (.Ssequence (ld sparse.id.«d» (tptr tint))
  (.Ssequence (ld sparse.id.«e» (tptr tint))
  (.Ssequence (ld sparse.id.«p» (tptr tint))
  (.Ssequence (ld sparse.id.«mark» (tptr tshort))
  (.Ssequence (ld sparse.id.«marksz» tulong)
  (.Ssequence (ld sparse.id.«digraph» tint)
  (.Ssequence (ld sparse.id.«n» tint)
  (.Ssequence (ld sparse.id.«val» tint) rest))))))))

abbrev body : statement := loads (.Ssequence iLoop (retS 1))

kernel_rfl body_eq : sparse.body.isautom_sg_core = body

end NautyVerified.Proofs.IsautomSgCore
