import NautyVerified.Proofs.Sparse.RefineSg.FunSpec
import NautyVerified.Proofs.Syntax
import NautyVerified.Program.Env
import NautyVerified.Source.Sparse

/-!
# `refine_sg_pure`, factored

The Clight of nausparse.c's `refine_sg_pure` in named pieces, cut out of the printed
body by `scripts/factor_clight.py` with `scripts/factor/refine_sg_pure.py`; `body_eq`
pins it to `sparse.body.refine_sg_pure`. The loops, with the model function each runs:

- `startsLoop`/`startRunLoop`: `CELLSTART` (`starts`/`startRun`);
- `mainLoop`: `while (nactive > 0 && numcells < n)`, one `step` per iteration:
  `firstLoop` (`firstTrivial`), `clear1Loop`/`clear2Loop` (`resetMarks`),
  `trivHitsLoop` (`trivHits`), `cellHitsLoop`/`rowHitsLoop`/`zeroLoop`
  (`cellHits`/`rowHits`/`zeroCell`), the shellsort `shellStartLoop`, `shellPassesLoop`,
  `shellPassLoop`, `shellShiftLoop`, and the divisions `trivDivLoop` (`divide` with
  `trivCell`: `trivScanLoop`, `trivBackLoop`) and `ntDivLoop` (`divide` with `ntCell`:
  `sameRunLoop`, `divScanLoop`, `cstLoop`, the sort `sortLoop` (`insSortLoop`,
  `insShiftLoop`, `partLoop`, `scanLLoop`, `scanRLoop`, `swapLoop1`, `swapLoop2`) and
  `fragsLoop`/`fragRunLoop`).
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source

/-- The global environment of the linked sparse program (`Proofs.Sparse.sge`). -/
abbrev sge : genv := globalenv sparse.locals

abbrev sk (s : statement) : statement := .Ssequence .Sskip s
abbrev tv (x : Common.AST.ident) : expr := .Etempvar x tint
abbrev pv (x : Common.AST.ident) : expr := .Etempvar x (tptr tulong)
abbrev pi (x : Common.AST.ident) : expr := .Etempvar x (tptr tint)

/-- `p[a]` for an `int *` temporary `p`. -/
abbrev ix (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (pi p) a (tptr tint)) tint

/-- `p[a]` for a `short *` temporary `p`. -/
abbrev sx (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar p (tptr tshort)) a (tptr tshort)) tshort

/-- `p[a]` for a `size_t *` (or `set *`) temporary `p`. -/
abbrev wx (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (pv p) a (tptr tulong)) tulong

/-- `a->f`. -/
abbrev fld (f : Common.AST.ident) (t : type) : expr :=
  .Efield (.Ederef (.Etempvar sparse.id.«a» (tptr (Tstruct sparse.id.«nv_sg» noattr)))
    (Tstruct sparse.id.«nv_sg» noattr)) f t

/-- `longcode = MASH(longcode, e)`. -/
abbrev mashS (e : expr) : statement :=
  .Sset sparse.id.«longcode» (.Ebinop .Oand (.Ebinop .Oadd (.Ebinop .Oxor
    (.Etempvar sparse.id.«longcode» tlong) (ci 27421 tint) tlong) e tlong) (ci 32767 tint) tlong)

/-- `NV_SGBIT(a)`. -/
abbrev nvBit (a : expr) : expr :=
  .Ebinop .Oshr (.Ebinop .Oshl (.Ecast (ci 1 tint) tulong) (.Ebinop .Osub (ci 64 tint) (ci 1 tint) tint)
    tulong) (.Ebinop .Oand a (ci 63 tint) tint) tulong

/-- `active[SETWD(a)]`. -/
abbrev aword (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (pv sparse.id.«active») (.Ebinop .Oshr a (ci 6 tint) tint) (tptr tulong)) tulong

/-- `NV_SGADD(a)`. -/
abbrev addA (a : expr) : statement :=
  sk (.Sassign (aword a) (.Ebinop .Oor (aword a) (nvBit a) tulong))

/-- `NV_SGIS(a)`. -/
abbrev isA (a : expr) : expr :=
  .Ebinop .One (.Ebinop .Oand (aword a) (nvBit a) tulong) (ci 0 tint) tint

/-- `++i`. -/
abbrev incr (i : Common.AST.ident) : statement :=
  sk (.Sset i (.Ebinop .Oadd (tv i) (ci 1 tint) tint))

abbrev startRunLoop : statement :=
  (.Sloop
    (sk (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«i»))) (tv sparse.id.«j»)))
    (.Ssequence
      (.Ssequence
        (sk (.Sset (idOf 703) (tv sparse.id.«i»)))
        (.Sset sparse.id.«i» (.Ebinop .Oadd (tv (idOf 703)) (ci 1 tint) tint)))
      (.Sifthenelse
        (.Ebinop .Ogt (ix sparse.id.«ptn» (tv (idOf 703))) (tv sparse.id.«level») tint)
        .Sskip
        .Sbreak)))

abbrev startsLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
      (sk
        (.Sifthenelse
          (.Ebinop .Ole (ix sparse.id.«ptn» (tv sparse.id.«i»)) (tv sparse.id.«level») tint)
          (.Ssequence
            (sk (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«i»))) (tv sparse.id.«n»)))
            (incr sparse.id.«i»))
          (.Ssequence (sk (.Sset sparse.id.«j» (tv sparse.id.«i»))) startRunLoop))))
    .Sskip)

abbrev firstLoop : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«nactive») tint)
            (sk (.Sset (idOf 705) (.Ecast (.Ebinop .Olt (tv sparse.id.«i») (ci 10 tint) tint) tbool)))
            (.Sset (idOf 705) (ci 0 tint))))
        (.Sifthenelse (tv (idOf 705)) .Sskip .Sbreak))
      (sk
        (.Sifthenelse
          (.Ebinop .Ole (ix sparse.id.«ptn» (ix sparse.id.«act» (tv sparse.id.«i»))) (tv sparse.id.«level») tint)
          .Sbreak
          .Sskip)))
    (incr sparse.id.«i»))

abbrev clear1Loop : statement :=
  (.Sloop
    (.Ssequence
      (sk
        (.Sifthenelse
          (.Ebinop .Olt (.Etempvar sparse.id.«ij» tulong) (.Etempvar sparse.id.«vm1sz» tulong) tint)
          .Sskip
          .Sbreak))
      (sk (.Sassign (sx sparse.id.«vm1» (.Etempvar sparse.id.«ij» tulong)) (ci 0 tint))))
    (sk (.Sset sparse.id.«ij» (.Ebinop .Oadd (.Etempvar sparse.id.«ij» tulong) (ci 1 tint) tulong))))

abbrev clear2Loop : statement :=
  (.Sloop
    (.Ssequence
      (sk
        (.Sifthenelse
          (.Ebinop .Olt (.Etempvar sparse.id.«ij» tulong) (.Etempvar sparse.id.«vm2sz» tulong) tint)
          .Sskip
          .Sbreak))
      (sk (.Sassign (sx sparse.id.«vm2» (.Etempvar sparse.id.«ij» tulong)) (ci 0 tint))))
    (sk (.Sset sparse.id.«ij» (.Ebinop .Oadd (.Etempvar sparse.id.«ij» tulong) (ci 1 tint) tulong))))

abbrev trivHitsLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ogt (tv sparse.id.«di») (ci 0 tint) tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset sparse.id.«j» (.Ederef (pi sparse.id.«ep») tint)))
        (.Ssequence
          (sk (.Sset sparse.id.«ep» (.Ebinop .Oadd (pi sparse.id.«ep») (ci 1 tint) (tptr tint))))
          (.Ssequence
            (sk (.Sassign (sx sparse.id.«vm2» (tv sparse.id.«j»)) (tv sparse.id.«mv2»)))
            (.Ssequence
              (sk (.Sset sparse.id.«k» (ix sparse.id.«cst» (tv sparse.id.«j»))))
              (sk
                (.Sifthenelse
                  (.Ebinop .One (tv sparse.id.«k») (tv sparse.id.«n») tint)
                  (sk
                    (.Sifthenelse
                      (.Ebinop .One (sx sparse.id.«vm1» (tv sparse.id.«k»)) (tv sparse.id.«mv1») tint)
                      (.Ssequence
                        (sk (.Sassign (sx sparse.id.«vm1» (tv sparse.id.«k»)) (tv sparse.id.«mv1»)))
                        (.Ssequence
                          (.Ssequence
                            (sk (.Sset (idOf 711) (tv sparse.id.«hitcells»)))
                            (.Sset sparse.id.«hitcells» (.Ebinop .Oadd (tv (idOf 711)) (ci 1 tint) tint)))
                          (.Sassign (ix sparse.id.«hcl» (tv (idOf 711))) (tv sparse.id.«k»))))
                      .Sskip))
                  .Sskip)))))))
    (sk (.Sset sparse.id.«di» (.Ebinop .Osub (tv sparse.id.«di») (ci 1 tint) tint))))

abbrev zeroLoop : statement :=
  (.Sloop
    (sk (.Sassign (ix sparse.id.«hits» (ix sparse.id.«lab» (tv sparse.id.«k»))) (ci 0 tint)))
    (.Ssequence
      (.Ssequence
        (sk (.Sset (idOf 714) (tv sparse.id.«k»)))
        (.Sset sparse.id.«k» (.Ebinop .Oadd (tv (idOf 714)) (ci 1 tint) tint)))
      (.Sifthenelse
        (.Ebinop .Ogt (ix sparse.id.«ptn» (tv (idOf 714))) (tv sparse.id.«level») tint)
        .Sskip
        .Sbreak)))

abbrev rowHitsLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ogt (tv sparse.id.«di») (ci 0 tint) tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset sparse.id.«j» (.Ederef (pi sparse.id.«ep») tint)))
        (.Ssequence
          (sk (.Sset sparse.id.«ep» (.Ebinop .Oadd (pi sparse.id.«ep») (ci 1 tint) (tptr tint))))
          (.Ssequence
            (sk (.Sset sparse.id.«k» (ix sparse.id.«cst» (tv sparse.id.«j»))))
            (sk
              (.Sifthenelse
                (.Ebinop .One (tv sparse.id.«k») (tv sparse.id.«n») tint)
                (.Ssequence
                  (sk
                    (.Sifthenelse
                      (.Ebinop .One (sx sparse.id.«vm1» (tv sparse.id.«k»)) (tv sparse.id.«mv1») tint)
                      (.Ssequence
                        (sk (.Sassign (sx sparse.id.«vm1» (tv sparse.id.«k»)) (tv sparse.id.«mv1»)))
                        (.Ssequence
                          (.Ssequence
                            (.Ssequence
                              (sk (.Sset (idOf 713) (tv sparse.id.«hitcells»)))
                              (.Sset sparse.id.«hitcells» (.Ebinop .Oadd (tv (idOf 713)) (ci 1 tint) tint)))
                            (.Sassign (ix sparse.id.«hcl» (tv (idOf 713))) (tv sparse.id.«k»)))
                          zeroLoop))
                      .Sskip))
                  (sk
                    (.Sassign
                      (ix sparse.id.«hits» (tv sparse.id.«j»))
                      (.Ebinop .Oadd (ix sparse.id.«hits» (tv sparse.id.«j»)) (ci 1 tint) tint))))
                .Sskip))))))
    (sk (.Sset sparse.id.«di» (.Ebinop .Osub (tv sparse.id.«di») (ci 1 tint) tint))))

abbrev cellHitsLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sset sparse.id.«x» (ix sparse.id.«lab» (tv sparse.id.«isplit»))))
      (.Ssequence
        (sk (.Sset sparse.id.«ep» (.Ebinop .Oadd (pi sparse.id.«e») (wx sparse.id.«v» (tv sparse.id.«x»)) (tptr tint))))
        (.Ssequence (sk (.Sset sparse.id.«di» (ix sparse.id.«d» (tv sparse.id.«x»)))) rowHitsLoop)))
    (.Ssequence
      (.Ssequence
        (sk (.Sset (idOf 712) (tv sparse.id.«isplit»)))
        (.Sset sparse.id.«isplit» (.Ebinop .Oadd (tv (idOf 712)) (ci 1 tint) tint)))
      (.Sifthenelse
        (.Ebinop .Ogt (ix sparse.id.«ptn» (tv (idOf 712))) (tv sparse.id.«level») tint)
        .Sskip
        .Sbreak)))

abbrev shellStartLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk
        (.Sifthenelse
          (.Ebinop .Olt (tv sparse.id.«h») (.Ebinop .Odiv (tv sparse.id.«hitcells») (ci 3 tint) tint) tint)
          .Sskip
          .Sbreak))
      (sk
        (.Sset sparse.id.«h» (.Ebinop .Oadd (.Ebinop .Omul (ci 3 tint) (tv sparse.id.«h») tint) (ci 1 tint) tint))))
    .Sskip)

abbrev shellShiftLoop : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Oge (tv sparse.id.«sj») (tv sparse.id.«h») tint)
            (sk
              (.Sset
                (idOf 715)
                (.Ecast
                  (.Ebinop .Ogt
                    (ix sparse.id.«hcl» (.Ebinop .Osub (tv sparse.id.«sj») (tv sparse.id.«h») tint))
                    (tv sparse.id.«sv»)
                    tint)
                  tbool)))
            (.Sset (idOf 715) (ci 0 tint))))
        (.Sifthenelse (tv (idOf 715)) .Sskip .Sbreak))
      (sk
        (.Sassign
          (ix sparse.id.«hcl» (tv sparse.id.«sj»))
          (ix sparse.id.«hcl» (.Ebinop .Osub (tv sparse.id.«sj») (tv sparse.id.«h») tint)))))
    (sk (.Sset sparse.id.«sj» (.Ebinop .Osub (tv sparse.id.«sj») (tv sparse.id.«h») tint))))

abbrev shellPassLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«si») (tv sparse.id.«hitcells») tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset sparse.id.«sv» (ix sparse.id.«hcl» (tv sparse.id.«si»))))
        (.Ssequence
          (.Ssequence (sk (.Sset sparse.id.«sj» (tv sparse.id.«si»))) shellShiftLoop)
          (sk (.Sassign (ix sparse.id.«hcl» (tv sparse.id.«sj»)) (tv sparse.id.«sv»))))))
    (incr sparse.id.«si»))

abbrev shellPassesLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ogt (tv sparse.id.«h») (ci 0 tint) tint) .Sskip .Sbreak))
      (.Ssequence (sk (.Sset sparse.id.«si» (tv sparse.id.«h»))) shellPassLoop))
    (sk (.Sset sparse.id.«h» (.Ebinop .Odiv (tv sparse.id.«h») (ci 3 tint) tint))))

abbrev trivScanLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sset sparse.id.«lj» (ix sparse.id.«lab» (tv sparse.id.«j»))))
      (sk
        (.Sifthenelse
          (.Ebinop .Oeq (sx sparse.id.«vm2» (tv sparse.id.«lj»)) (tv sparse.id.«mv2») tint)
          (.Ssequence
            (.Ssequence
              (sk (.Sset (idOf 719) (tv sparse.id.«k»)))
              (.Sset sparse.id.«k» (.Ebinop .Oadd (tv (idOf 719)) (ci 1 tint) tint)))
            (.Sassign (ix sparse.id.«hits» (tv (idOf 719))) (tv sparse.id.«lj»)))
          (.Ssequence
            (.Ssequence
              (sk (.Sset (idOf 720) (tv sparse.id.«v2»)))
              (.Sset sparse.id.«v2» (.Ebinop .Oadd (tv (idOf 720)) (ci 1 tint) tint)))
            (.Sassign (ix sparse.id.«lab» (tv (idOf 720))) (tv sparse.id.«lj»))))))
    (.Ssequence
      (.Ssequence
        (sk (.Sset (idOf 718) (tv sparse.id.«j»)))
        (.Sset sparse.id.«j» (.Ebinop .Oadd (tv (idOf 718)) (ci 1 tint) tint)))
      (.Sifthenelse
        (.Ebinop .Ogt (ix sparse.id.«ptn» (tv (idOf 718))) (tv sparse.id.«level») tint)
        .Sskip
        .Sbreak)))

abbrev trivBackLoop : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (.Ssequence
          (sk (.Sset (idOf 721) (.Ecast (.Ebinop .Osub (tv sparse.id.«k») (ci 1 tint) tint) tint)))
          (.Sset sparse.id.«k» (tv (idOf 721))))
        (.Sifthenelse (.Ebinop .Oge (tv (idOf 721)) (ci 0 tint) tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset sparse.id.«j» (ix sparse.id.«hits» (tv sparse.id.«k»))))
        (.Ssequence
          (sk (.Sassign (ix sparse.id.«cst» (tv sparse.id.«j»)) (tv sparse.id.«v2»)))
          (.Ssequence
            (.Ssequence
              (sk (.Sset (idOf 722) (tv sparse.id.«v3»)))
              (.Sset sparse.id.«v3» (.Ebinop .Oadd (tv (idOf 722)) (ci 1 tint) tint)))
            (.Sassign (ix sparse.id.«lab» (tv (idOf 722))) (tv sparse.id.«j»))))))
    .Sskip)

abbrev trivDivLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«hitcells») tint) .Sskip .Sbreak))
      (.Ssequence
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (sk (.Sset (idOf 716) (.Ecast (ix sparse.id.«hcl» (tv sparse.id.«i»)) tint)))
                (.Sset sparse.id.«v2» (tv (idOf 716))))
              (.Sset (idOf 717) (.Ecast (tv (idOf 716)) tint)))
            (.Sset sparse.id.«v1» (tv (idOf 717))))
          (.Sset sparse.id.«j» (tv (idOf 717))))
        (.Ssequence
          (sk (mashS (tv sparse.id.«v2»)))
          (.Ssequence
            (sk (.Sset sparse.id.«k» (ci 0 tint)))
            (.Ssequence trivScanLoop
              (.Ssequence
                (sk (mashS (tv sparse.id.«k»)))
                (.Ssequence
                  (sk (.Sset sparse.id.«v3» (tv sparse.id.«v2»)))
                  (.Ssequence trivBackLoop
                    (.Ssequence
                      (sk
                        (.Sifthenelse
                          (.Ebinop .One (tv sparse.id.«v2») (tv sparse.id.«v3») tint)
                          (sk
                            (.Sset
                              (idOf 726)
                              (.Ecast (.Ebinop .One (tv sparse.id.«v2») (tv sparse.id.«v1») tint) tbool)))
                          (.Sset (idOf 726) (ci 0 tint))))
                      (.Sifthenelse
                        (tv (idOf 726))
                        (.Ssequence
                          (incr sparse.id.«numcells»)
                          (.Ssequence
                            (sk
                              (.Sifthenelse
                                (.Ebinop .Oeq
                                  (tv sparse.id.«v2»)
                                  (.Ebinop .Oadd (tv sparse.id.«v1») (ci 1 tint) tint)
                                  tint)
                                (sk (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«v1»))) (tv sparse.id.«n»)))
                                .Sskip))
                            (.Ssequence
                              (sk
                                (.Sifthenelse
                                  (.Ebinop .Oeq
                                    (tv sparse.id.«v3»)
                                    (.Ebinop .Oadd (tv sparse.id.«v2») (ci 1 tint) tint)
                                    tint)
                                  (sk
                                    (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«v2»))) (tv sparse.id.«n»)))
                                  .Sskip))
                              (.Ssequence
                                (sk
                                  (.Sassign
                                    (ix sparse.id.«ptn» (.Ebinop .Osub (tv sparse.id.«v2») (ci 1 tint) tint))
                                    (tv sparse.id.«level»)))
                                (.Ssequence
                                  (sk (mashS (tv sparse.id.«v2»)))
                                  (.Ssequence
                                    (sk
                                      (.Sifthenelse
                                        (.Ebinop .Ole
                                          (.Ebinop .Osub (tv sparse.id.«v2») (tv sparse.id.«v1») tint)
                                          (.Ebinop .Osub (tv sparse.id.«v3») (tv sparse.id.«v2») tint)
                                          tint)
                                        (sk
                                          (.Sset
                                            (idOf 725)
                                            (.Ecast
                                              (.Eunop .Onotbool (isA (tv sparse.id.«v1»)) tint)
                                              tbool)))
                                        (.Sset (idOf 725) (ci 0 tint))))
                                    (.Sifthenelse
                                      (tv (idOf 725))
                                      (.Ssequence
                                        (addA (tv sparse.id.«v1»))
                                        (.Ssequence
                                          (.Ssequence
                                            (sk (.Sset (idOf 723) (tv sparse.id.«nactive»)))
                                            (.Sset sparse.id.«nactive»
                                              (.Ebinop .Oadd (tv (idOf 723)) (ci 1 tint) tint)))
                                          (.Sassign (ix sparse.id.«act» (tv (idOf 723))) (tv sparse.id.«v1»))))
                                      (.Ssequence
                                        (addA (tv sparse.id.«v2»))
                                        (.Ssequence
                                          (.Ssequence
                                            (sk (.Sset (idOf 724) (tv sparse.id.«nactive»)))
                                            (.Sset sparse.id.«nactive»
                                              (.Ebinop .Oadd (tv (idOf 724)) (ci 1 tint) tint)))
                                          (.Sassign (ix sparse.id.«act» (tv (idOf 724))) (tv sparse.id.«v2»)))))))))))
                        .Sskip))))))))))
    (incr sparse.id.«i»))

abbrev sameRunLoop : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Ogt
              (ix sparse.id.«ptn» (.Ebinop .Osub (tv sparse.id.«v2») (ci 1 tint) tint))
              (tv sparse.id.«level»)
              tint)
            (sk
              (.Sset
                (idOf 727)
                (.Ecast
                  (.Ebinop .Oeq (ix sparse.id.«hits» (ix sparse.id.«lab» (tv sparse.id.«v2»))) (tv sparse.id.«w1») tint)
                  tbool)))
            (.Sset (idOf 727) (ci 0 tint))))
        (.Sifthenelse (tv (idOf 727)) .Sskip .Sbreak))
      (incr sparse.id.«v2»))
    .Sskip)

abbrev divScanLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sset sparse.id.«lj» (ix sparse.id.«lab» (tv sparse.id.«j»))))
      (.Ssequence
        (sk (.Sset sparse.id.«w3» (ix sparse.id.«hits» (tv sparse.id.«lj»))))
        (sk
          (.Sifthenelse
            (.Ebinop .Oeq (tv sparse.id.«w3») (tv sparse.id.«w1») tint)
            (.Ssequence
              (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«j»)) (ix sparse.id.«lab» (tv sparse.id.«v3»))))
              (.Ssequence
                (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«v3»)) (ix sparse.id.«lab» (tv sparse.id.«v2»))))
                (.Ssequence
                  (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«v2»)) (tv sparse.id.«lj»)))
                  (.Ssequence (incr sparse.id.«v2») (incr sparse.id.«v3»)))))
            (sk
              (.Sifthenelse
                (.Ebinop .Oeq (tv sparse.id.«w3») (tv sparse.id.«w2») tint)
                (.Ssequence
                  (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«j»)) (ix sparse.id.«lab» (tv sparse.id.«v3»))))
                  (.Ssequence
                    (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«v3»)) (tv sparse.id.«lj»)))
                    (incr sparse.id.«v3»)))
                (sk
                  (.Sifthenelse
                    (.Ebinop .Olt (tv sparse.id.«w3») (tv sparse.id.«w1») tint)
                    (.Ssequence
                      (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«j»)) (ix sparse.id.«lab» (tv sparse.id.«v2»))))
                      (.Ssequence
                        (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«v2»)) (ix sparse.id.«lab» (tv sparse.id.«v1»))))
                        (.Ssequence
                          (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«v1»)) (tv sparse.id.«lj»)))
                          (.Ssequence
                            (sk (.Sset sparse.id.«v3» (.Ebinop .Oadd (tv sparse.id.«v2») (ci 1 tint) tint)))
                            (.Ssequence
                              (sk (.Sset sparse.id.«v2» (.Ebinop .Oadd (tv sparse.id.«v1») (ci 1 tint) tint)))
                              (.Ssequence
                                (sk (.Sset sparse.id.«w2» (tv sparse.id.«w1»)))
                                (sk (.Sset sparse.id.«w1» (tv sparse.id.«w3»)))))))))
                    (sk
                      (.Sifthenelse
                        (.Ebinop .Olt (tv sparse.id.«w3») (tv sparse.id.«w2») tint)
                        (.Ssequence
                          (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«j»)) (ix sparse.id.«lab» (tv sparse.id.«v2»))))
                          (.Ssequence
                            (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«v2»)) (tv sparse.id.«lj»)))
                            (.Ssequence
                              (sk (.Sset sparse.id.«v3» (.Ebinop .Oadd (tv sparse.id.«v2») (ci 1 tint) tint)))
                              (sk (.Sset sparse.id.«w2» (tv sparse.id.«w3»))))))
                        .Sskip))))))))))
    (.Ssequence
      (.Ssequence
        (sk (.Sset (idOf 729) (tv sparse.id.«j»)))
        (.Sset sparse.id.«j» (.Ebinop .Oadd (tv (idOf 729)) (ci 1 tint) tint)))
      (.Sifthenelse
        (.Ebinop .Ogt (ix sparse.id.«ptn» (tv (idOf 729))) (tv sparse.id.«level») tint)
        .Sskip
        .Sbreak)))

abbrev cstLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«k») (tv sparse.id.«v3») tint) .Sskip .Sbreak))
      (sk (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«k»))) (tv sparse.id.«v2»))))
    (incr sparse.id.«k»))

abbrev insShiftLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk
        (.Sifthenelse
          (.Ebinop .Ogt
            (ix sparse.id.«hits»
              (ix sparse.id.«lab»
                (.Ebinop .Osub (.Ebinop .Oadd (tv sparse.id.«x0») (tv sparse.id.«sj») tint) (ci 1 tint) tint)))
            (tv sparse.id.«t2»)
            tint)
          .Sskip
          .Sbreak))
      (.Ssequence
        (sk
          (.Sassign
            (ix sparse.id.«lab» (.Ebinop .Oadd (tv sparse.id.«x0») (tv sparse.id.«sj») tint))
            (ix sparse.id.«lab»
              (.Ebinop .Osub (.Ebinop .Oadd (tv sparse.id.«x0») (tv sparse.id.«sj») tint) (ci 1 tint) tint))))
        (.Ssequence
          (.Ssequence
            (sk (.Sset (idOf 733) (.Ecast (.Ebinop .Osub (tv sparse.id.«sj») (ci 1 tint) tint) tint)))
            (.Sset sparse.id.«sj» (tv (idOf 733))))
          (.Sifthenelse (.Ebinop .Oeq (tv (idOf 733)) (ci 0 tint) tint) .Sbreak .Sskip))))
    .Sskip)

abbrev insSortLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«si») (tv sparse.id.«nn») tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset sparse.id.«t1» (ix sparse.id.«lab» (.Ebinop .Oadd (tv sparse.id.«x0») (tv sparse.id.«si») tint))))
        (.Ssequence
          (sk (.Sset sparse.id.«t2» (ix sparse.id.«hits» (tv sparse.id.«t1»))))
          (.Ssequence
            (.Ssequence (sk (.Sset sparse.id.«sj» (tv sparse.id.«si»))) insShiftLoop)
            (sk
              (.Sassign (ix sparse.id.«lab» (.Ebinop .Oadd (tv sparse.id.«x0») (tv sparse.id.«sj») tint)) (tv sparse.id.«t1»)))))))
    (incr sparse.id.«si»))

abbrev scanLLoop : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Ole (tv sparse.id.«xb») (tv sparse.id.«xc») tint)
            (sk
              (.Sset
                (idOf 741)
                (.Ecast
                  (.Ebinop .Ole (ix sparse.id.«hits» (ix sparse.id.«lab» (tv sparse.id.«xb»))) (tv sparse.id.«pv») tint)
                  tbool)))
            (.Sset (idOf 741) (ci 0 tint))))
        (.Sifthenelse (tv (idOf 741)) .Sskip .Sbreak))
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Oeq (ix sparse.id.«hits» (ix sparse.id.«lab» (tv sparse.id.«xb»))) (tv sparse.id.«pv») tint)
            (.Ssequence
              (sk (.Sset sparse.id.«t1» (ix sparse.id.«lab» (tv sparse.id.«xa»))))
              (.Ssequence
                (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«xa»)) (ix sparse.id.«lab» (tv sparse.id.«xb»))))
                (.Ssequence (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«xb»)) (tv sparse.id.«t1»))) (incr sparse.id.«xa»))))
            .Sskip))
        (incr sparse.id.«xb»)))
    .Sskip)

abbrev scanRLoop : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Oge (tv sparse.id.«xc») (tv sparse.id.«xb») tint)
            (sk
              (.Sset
                (idOf 742)
                (.Ecast
                  (.Ebinop .Oge (ix sparse.id.«hits» (ix sparse.id.«lab» (tv sparse.id.«xc»))) (tv sparse.id.«pv») tint)
                  tbool)))
            (.Sset (idOf 742) (ci 0 tint))))
        (.Sifthenelse (tv (idOf 742)) .Sskip .Sbreak))
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Oeq (ix sparse.id.«hits» (ix sparse.id.«lab» (tv sparse.id.«xc»))) (tv sparse.id.«pv») tint)
            (.Ssequence
              (sk (.Sset sparse.id.«t1» (ix sparse.id.«lab» (tv sparse.id.«xc»))))
              (.Ssequence
                (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«xc»)) (ix sparse.id.«lab» (tv sparse.id.«xd»))))
                (.Ssequence
                  (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«xd»)) (tv sparse.id.«t1»)))
                  (sk (.Sset sparse.id.«xd» (.Ebinop .Osub (tv sparse.id.«xd») (ci 1 tint) tint))))))
            .Sskip))
        (sk (.Sset sparse.id.«xc» (.Ebinop .Osub (tv sparse.id.«xc») (ci 1 tint) tint)))))
    .Sskip)

abbrev partLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk .Sskip)
      (.Ssequence scanLLoop
        (.Ssequence scanRLoop
          (.Ssequence
            (sk (.Sifthenelse (.Ebinop .Ogt (tv sparse.id.«xb») (tv sparse.id.«xc») tint) .Sbreak .Sskip))
            (.Ssequence
              (sk (.Sset sparse.id.«t1» (ix sparse.id.«lab» (tv sparse.id.«xb»))))
              (.Ssequence
                (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«xb»)) (ix sparse.id.«lab» (tv sparse.id.«xc»))))
                (.Ssequence
                  (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«xc»)) (tv sparse.id.«t1»)))
                  (.Ssequence
                    (incr sparse.id.«xb»)
                    (sk (.Sset sparse.id.«xc» (.Ebinop .Osub (tv sparse.id.«xc») (ci 1 tint) tint)))))))))))
    .Sskip)

abbrev swapLoop1 : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ogt (tv sparse.id.«s») (ci 0 tint) tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset sparse.id.«t1» (ix sparse.id.«lab» (tv sparse.id.«xl»))))
        (.Ssequence
          (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«xl»)) (ix sparse.id.«lab» (tv sparse.id.«xh»))))
          (.Ssequence
            (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«xh»)) (tv sparse.id.«t1»)))
            (.Ssequence (incr sparse.id.«xl») (incr sparse.id.«xh»))))))
    (sk (.Sset sparse.id.«s» (.Ebinop .Osub (tv sparse.id.«s») (ci 1 tint) tint))))

abbrev swapLoop2 : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ogt (tv sparse.id.«s») (ci 0 tint) tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset sparse.id.«t1» (ix sparse.id.«lab» (tv sparse.id.«xl»))))
        (.Ssequence
          (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«xl»)) (ix sparse.id.«lab» (tv sparse.id.«xh»))))
          (.Ssequence
            (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«xh»)) (tv sparse.id.«t1»)))
            (.Ssequence (incr sparse.id.«xl») (incr sparse.id.«xh»))))))
    (sk (.Sset sparse.id.«s» (.Ebinop .Osub (tv sparse.id.«s») (ci 1 tint) tint))))

abbrev sortLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ogt (tv sparse.id.«top») (ci 0 tint) tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset sparse.id.«top» (.Ebinop .Osub (tv sparse.id.«top») (ci 1 tint) tint)))
        (.Ssequence
          (sk (.Sset sparse.id.«x0» (ix sparse.id.«stk» (.Ebinop .Omul (ci 2 tint) (tv sparse.id.«top») tint))))
          (.Ssequence
            (sk
              (.Sset sparse.id.«nn»
                (ix sparse.id.«stk»
                  (.Ebinop .Oadd (.Ebinop .Omul (ci 2 tint) (tv sparse.id.«top») tint) (ci 1 tint) tint))))
            (.Ssequence
              (sk
                (.Sifthenelse
                  (.Ebinop .Olt (tv sparse.id.«nn») (ci 11 tint) tint)
                  (.Ssequence (.Ssequence (sk (.Sset sparse.id.«si» (ci 1 tint))) insSortLoop) .Scontinue)
                  .Sskip))
              (.Ssequence
                (sk
                  (.Sifthenelse
                    (.Ebinop .Olt (tv sparse.id.«nn») (ci 320 tint) tint)
                    (.Ssequence
                      (sk (.Sset sparse.id.«p1» (ix sparse.id.«hits» (ix sparse.id.«lab» (tv sparse.id.«x0»)))))
                      (.Ssequence
                        (sk
                          (.Sset sparse.id.«p2»
                            (ix sparse.id.«hits»
                              (ix sparse.id.«lab»
                                (.Ebinop .Oadd
                                  (tv sparse.id.«x0»)
                                  (.Ebinop .Odiv (tv sparse.id.«nn») (ci 2 tint) tint)
                                  tint)))))
                        (.Ssequence
                          (sk
                            (.Sset sparse.id.«p3»
                              (ix sparse.id.«hits»
                                (ix sparse.id.«lab»
                                  (.Ebinop .Osub
                                    (.Ebinop .Oadd (tv sparse.id.«x0») (tv sparse.id.«nn») tint)
                                    (ci 1 tint)
                                    tint)))))
                          (.Ssequence
                            (sk
                              (.Sifthenelse
                                (.Ebinop .Ole (tv sparse.id.«p1») (tv sparse.id.«p2») tint)
                                (sk
                                  (.Sifthenelse
                                    (.Ebinop .Ole (tv sparse.id.«p2») (tv sparse.id.«p3») tint)
                                    (.Ssequence
                                      (sk (.Sset (idOf 734) (.Ecast (tv sparse.id.«p2») tint)))
                                      (.Sset (idOf 734) (.Ecast (tv (idOf 734)) tint)))
                                    (sk
                                      (.Sifthenelse
                                        (.Ebinop .Ole (tv sparse.id.«p3») (tv sparse.id.«p1») tint)
                                        (.Ssequence
                                          (.Ssequence
                                            (sk (.Sset (idOf 734) (.Ecast (tv sparse.id.«p1») tint)))
                                            (.Sset (idOf 734) (.Ecast (tv (idOf 734)) tint)))
                                          (.Sset (idOf 734) (.Ecast (tv (idOf 734)) tint)))
                                        (.Ssequence
                                          (.Ssequence
                                            (sk (.Sset (idOf 734) (.Ecast (tv sparse.id.«p3») tint)))
                                            (.Sset (idOf 734) (.Ecast (tv (idOf 734)) tint)))
                                          (.Sset (idOf 734) (.Ecast (tv (idOf 734)) tint)))))))
                                (sk
                                  (.Sifthenelse
                                    (.Ebinop .Ole (tv sparse.id.«p1») (tv sparse.id.«p3») tint)
                                    (.Ssequence
                                      (sk (.Sset (idOf 734) (.Ecast (tv sparse.id.«p1») tint)))
                                      (.Sset (idOf 734) (.Ecast (tv (idOf 734)) tint)))
                                    (sk
                                      (.Sifthenelse
                                        (.Ebinop .Ole (tv sparse.id.«p3») (tv sparse.id.«p2») tint)
                                        (.Ssequence
                                          (.Ssequence
                                            (sk (.Sset (idOf 734) (.Ecast (tv sparse.id.«p2») tint)))
                                            (.Sset (idOf 734) (.Ecast (tv (idOf 734)) tint)))
                                          (.Sset (idOf 734) (.Ecast (tv (idOf 734)) tint)))
                                        (.Ssequence
                                          (.Ssequence
                                            (sk (.Sset (idOf 734) (.Ecast (tv sparse.id.«p3») tint)))
                                            (.Sset (idOf 734) (.Ecast (tv (idOf 734)) tint)))
                                          (.Sset (idOf 734) (.Ecast (tv (idOf 734)) tint)))))))))
                            (.Sset sparse.id.«pv» (tv (idOf 734)))))))
                    (.Ssequence
                      (sk (.Sset sparse.id.«p1» (ix sparse.id.«hits» (ix sparse.id.«lab» (tv sparse.id.«x0»)))))
                      (.Ssequence
                        (sk
                          (.Sset sparse.id.«p2»
                            (ix sparse.id.«hits»
                              (ix sparse.id.«lab» (.Ebinop .Oadd (tv sparse.id.«x0») (ci 1 tint) tint)))))
                        (.Ssequence
                          (sk
                            (.Sset sparse.id.«p3»
                              (ix sparse.id.«hits»
                                (ix sparse.id.«lab» (.Ebinop .Oadd (tv sparse.id.«x0») (ci 2 tint) tint)))))
                          (.Ssequence
                            (.Ssequence
                              (sk
                                (.Sifthenelse
                                  (.Ebinop .Ole (tv sparse.id.«p1») (tv sparse.id.«p2») tint)
                                  (sk
                                    (.Sifthenelse
                                      (.Ebinop .Ole (tv sparse.id.«p2») (tv sparse.id.«p3») tint)
                                      (.Ssequence
                                        (sk (.Sset (idOf 735) (.Ecast (tv sparse.id.«p2») tint)))
                                        (.Sset (idOf 735) (.Ecast (tv (idOf 735)) tint)))
                                      (sk
                                        (.Sifthenelse
                                          (.Ebinop .Ole (tv sparse.id.«p3») (tv sparse.id.«p1») tint)
                                          (.Ssequence
                                            (.Ssequence
                                              (sk (.Sset (idOf 735) (.Ecast (tv sparse.id.«p1») tint)))
                                              (.Sset (idOf 735) (.Ecast (tv (idOf 735)) tint)))
                                            (.Sset (idOf 735) (.Ecast (tv (idOf 735)) tint)))
                                          (.Ssequence
                                            (.Ssequence
                                              (sk (.Sset (idOf 735) (.Ecast (tv sparse.id.«p3») tint)))
                                              (.Sset (idOf 735) (.Ecast (tv (idOf 735)) tint)))
                                            (.Sset (idOf 735) (.Ecast (tv (idOf 735)) tint)))))))
                                  (sk
                                    (.Sifthenelse
                                      (.Ebinop .Ole (tv sparse.id.«p1») (tv sparse.id.«p3») tint)
                                      (.Ssequence
                                        (sk (.Sset (idOf 735) (.Ecast (tv sparse.id.«p1») tint)))
                                        (.Sset (idOf 735) (.Ecast (tv (idOf 735)) tint)))
                                      (sk
                                        (.Sifthenelse
                                          (.Ebinop .Ole (tv sparse.id.«p3») (tv sparse.id.«p2») tint)
                                          (.Ssequence
                                            (.Ssequence
                                              (sk (.Sset (idOf 735) (.Ecast (tv sparse.id.«p2») tint)))
                                              (.Sset (idOf 735) (.Ecast (tv (idOf 735)) tint)))
                                            (.Sset (idOf 735) (.Ecast (tv (idOf 735)) tint)))
                                          (.Ssequence
                                            (.Ssequence
                                              (sk (.Sset (idOf 735) (.Ecast (tv sparse.id.«p3») tint)))
                                              (.Sset (idOf 735) (.Ecast (tv (idOf 735)) tint)))
                                            (.Sset (idOf 735) (.Ecast (tv (idOf 735)) tint)))))))))
                              (.Sset sparse.id.«sa» (tv (idOf 735))))
                            (.Ssequence
                              (sk
                                (.Sset sparse.id.«p1»
                                  (ix sparse.id.«hits»
                                    (ix sparse.id.«lab»
                                      (.Ebinop .Osub
                                        (.Ebinop .Oadd
                                          (tv sparse.id.«x0»)
                                          (.Ebinop .Odiv (tv sparse.id.«nn») (ci 2 tint) tint)
                                          tint)
                                        (ci 1 tint)
                                        tint)))))
                              (.Ssequence
                                (sk
                                  (.Sset sparse.id.«p2»
                                    (ix sparse.id.«hits»
                                      (ix sparse.id.«lab»
                                        (.Ebinop .Oadd
                                          (tv sparse.id.«x0»)
                                          (.Ebinop .Odiv (tv sparse.id.«nn») (ci 2 tint) tint)
                                          tint)))))
                                (.Ssequence
                                  (sk
                                    (.Sset sparse.id.«p3»
                                      (ix sparse.id.«hits»
                                        (ix sparse.id.«lab»
                                          (.Ebinop .Oadd
                                            (.Ebinop .Oadd
                                              (tv sparse.id.«x0»)
                                              (.Ebinop .Odiv (tv sparse.id.«nn») (ci 2 tint) tint)
                                              tint)
                                            (ci 1 tint)
                                            tint)))))
                                  (.Ssequence
                                    (.Ssequence
                                      (sk
                                        (.Sifthenelse
                                          (.Ebinop .Ole (tv sparse.id.«p1») (tv sparse.id.«p2») tint)
                                          (sk
                                            (.Sifthenelse
                                              (.Ebinop .Ole (tv sparse.id.«p2») (tv sparse.id.«p3») tint)
                                              (.Ssequence
                                                (sk (.Sset (idOf 736) (.Ecast (tv sparse.id.«p2») tint)))
                                                (.Sset (idOf 736) (.Ecast (tv (idOf 736)) tint)))
                                              (sk
                                                (.Sifthenelse
                                                  (.Ebinop .Ole (tv sparse.id.«p3») (tv sparse.id.«p1») tint)
                                                  (.Ssequence
                                                    (.Ssequence
                                                      (sk
                                                        (.Sset
                                                          (idOf 736)
                                                          (.Ecast (tv sparse.id.«p1») tint)))
                                                      (.Sset
                                                        (idOf 736)
                                                        (.Ecast (tv (idOf 736)) tint)))
                                                    (.Sset (idOf 736) (.Ecast (tv (idOf 736)) tint)))
                                                  (.Ssequence
                                                    (.Ssequence
                                                      (sk
                                                        (.Sset
                                                          (idOf 736)
                                                          (.Ecast (tv sparse.id.«p3») tint)))
                                                      (.Sset
                                                        (idOf 736)
                                                        (.Ecast (tv (idOf 736)) tint)))
                                                    (.Sset (idOf 736) (.Ecast (tv (idOf 736)) tint)))))))
                                          (sk
                                            (.Sifthenelse
                                              (.Ebinop .Ole (tv sparse.id.«p1») (tv sparse.id.«p3») tint)
                                              (.Ssequence
                                                (sk (.Sset (idOf 736) (.Ecast (tv sparse.id.«p1») tint)))
                                                (.Sset (idOf 736) (.Ecast (tv (idOf 736)) tint)))
                                              (sk
                                                (.Sifthenelse
                                                  (.Ebinop .Ole (tv sparse.id.«p3») (tv sparse.id.«p2») tint)
                                                  (.Ssequence
                                                    (.Ssequence
                                                      (sk
                                                        (.Sset
                                                          (idOf 736)
                                                          (.Ecast (tv sparse.id.«p2») tint)))
                                                      (.Sset
                                                        (idOf 736)
                                                        (.Ecast (tv (idOf 736)) tint)))
                                                    (.Sset (idOf 736) (.Ecast (tv (idOf 736)) tint)))
                                                  (.Ssequence
                                                    (.Ssequence
                                                      (sk
                                                        (.Sset
                                                          (idOf 736)
                                                          (.Ecast (tv sparse.id.«p3») tint)))
                                                      (.Sset
                                                        (idOf 736)
                                                        (.Ecast (tv (idOf 736)) tint)))
                                                    (.Sset (idOf 736) (.Ecast (tv (idOf 736)) tint)))))))))
                                      (.Sset sparse.id.«sd» (tv (idOf 736))))
                                    (.Ssequence
                                      (sk
                                        (.Sset sparse.id.«p1»
                                          (ix sparse.id.«hits»
                                            (ix sparse.id.«lab»
                                              (.Ebinop .Osub
                                                (.Ebinop .Oadd (tv sparse.id.«x0») (tv sparse.id.«nn») tint)
                                                (ci 3 tint)
                                                tint)))))
                                      (.Ssequence
                                        (sk
                                          (.Sset sparse.id.«p2»
                                            (ix sparse.id.«hits»
                                              (ix sparse.id.«lab»
                                                (.Ebinop .Osub
                                                  (.Ebinop .Oadd (tv sparse.id.«x0») (tv sparse.id.«nn») tint)
                                                  (ci 2 tint)
                                                  tint)))))
                                        (.Ssequence
                                          (sk
                                            (.Sset sparse.id.«p3»
                                              (ix sparse.id.«hits»
                                                (ix sparse.id.«lab»
                                                  (.Ebinop .Osub
                                                    (.Ebinop .Oadd (tv sparse.id.«x0») (tv sparse.id.«nn») tint)
                                                    (ci 1 tint)
                                                    tint)))))
                                          (.Ssequence
                                            (.Ssequence
                                              (sk
                                                (.Sifthenelse
                                                  (.Ebinop .Ole (tv sparse.id.«p1») (tv sparse.id.«p2») tint)
                                                  (sk
                                                    (.Sifthenelse
                                                      (.Ebinop .Ole (tv sparse.id.«p2») (tv sparse.id.«p3») tint)
                                                      (.Ssequence
                                                        (sk
                                                          (.Sset
                                                            (idOf 737)
                                                            (.Ecast (tv sparse.id.«p2») tint)))
                                                        (.Sset
                                                          (idOf 737)
                                                          (.Ecast (tv (idOf 737)) tint)))
                                                      (sk
                                                        (.Sifthenelse
                                                          (.Ebinop .Ole
                                                            (tv sparse.id.«p3»)
                                                            (tv sparse.id.«p1»)
                                                            tint)
                                                          (.Ssequence
                                                            (.Ssequence
                                                              (sk
                                                                (.Sset
                                                                  (idOf 737)
                                                                  (.Ecast (tv sparse.id.«p1») tint)))
                                                              (.Sset
                                                                (idOf 737)
                                                                (.Ecast (tv (idOf 737)) tint)))
                                                            (.Sset
                                                              (idOf 737)
                                                              (.Ecast (tv (idOf 737)) tint)))
                                                          (.Ssequence
                                                            (.Ssequence
                                                              (sk
                                                                (.Sset
                                                                  (idOf 737)
                                                                  (.Ecast (tv sparse.id.«p3») tint)))
                                                              (.Sset
                                                                (idOf 737)
                                                                (.Ecast (tv (idOf 737)) tint)))
                                                            (.Sset
                                                              (idOf 737)
                                                              (.Ecast (tv (idOf 737)) tint)))))))
                                                  (sk
                                                    (.Sifthenelse
                                                      (.Ebinop .Ole (tv sparse.id.«p1») (tv sparse.id.«p3») tint)
                                                      (.Ssequence
                                                        (sk
                                                          (.Sset
                                                            (idOf 737)
                                                            (.Ecast (tv sparse.id.«p1») tint)))
                                                        (.Sset
                                                          (idOf 737)
                                                          (.Ecast (tv (idOf 737)) tint)))
                                                      (sk
                                                        (.Sifthenelse
                                                          (.Ebinop .Ole
                                                            (tv sparse.id.«p3»)
                                                            (tv sparse.id.«p2»)
                                                            tint)
                                                          (.Ssequence
                                                            (.Ssequence
                                                              (sk
                                                                (.Sset
                                                                  (idOf 737)
                                                                  (.Ecast (tv sparse.id.«p2») tint)))
                                                              (.Sset
                                                                (idOf 737)
                                                                (.Ecast (tv (idOf 737)) tint)))
                                                            (.Sset
                                                              (idOf 737)
                                                              (.Ecast (tv (idOf 737)) tint)))
                                                          (.Ssequence
                                                            (.Ssequence
                                                              (sk
                                                                (.Sset
                                                                  (idOf 737)
                                                                  (.Ecast (tv sparse.id.«p3») tint)))
                                                              (.Sset
                                                                (idOf 737)
                                                                (.Ecast (tv (idOf 737)) tint)))
                                                            (.Sset
                                                              (idOf 737)
                                                              (.Ecast (tv (idOf 737)) tint)))))))))
                                              (.Sset sparse.id.«s» (tv (idOf 737))))
                                            (.Ssequence
                                              (sk
                                                (.Sifthenelse
                                                  (.Ebinop .Ole (tv sparse.id.«sa») (tv sparse.id.«sd») tint)
                                                  (sk
                                                    (.Sifthenelse
                                                      (.Ebinop .Ole (tv sparse.id.«sd») (tv sparse.id.«s») tint)
                                                      (.Ssequence
                                                        (sk
                                                          (.Sset
                                                            (idOf 738)
                                                            (.Ecast (tv sparse.id.«sd») tint)))
                                                        (.Sset
                                                          (idOf 738)
                                                          (.Ecast (tv (idOf 738)) tint)))
                                                      (sk
                                                        (.Sifthenelse
                                                          (.Ebinop .Ole
                                                            (tv sparse.id.«s»)
                                                            (tv sparse.id.«sa»)
                                                            tint)
                                                          (.Ssequence
                                                            (.Ssequence
                                                              (sk
                                                                (.Sset
                                                                  (idOf 738)
                                                                  (.Ecast (tv sparse.id.«sa») tint)))
                                                              (.Sset
                                                                (idOf 738)
                                                                (.Ecast (tv (idOf 738)) tint)))
                                                            (.Sset
                                                              (idOf 738)
                                                              (.Ecast (tv (idOf 738)) tint)))
                                                          (.Ssequence
                                                            (.Ssequence
                                                              (sk
                                                                (.Sset
                                                                  (idOf 738)
                                                                  (.Ecast (tv sparse.id.«s») tint)))
                                                              (.Sset
                                                                (idOf 738)
                                                                (.Ecast (tv (idOf 738)) tint)))
                                                            (.Sset
                                                              (idOf 738)
                                                              (.Ecast (tv (idOf 738)) tint)))))))
                                                  (sk
                                                    (.Sifthenelse
                                                      (.Ebinop .Ole (tv sparse.id.«sa») (tv sparse.id.«s») tint)
                                                      (.Ssequence
                                                        (sk
                                                          (.Sset
                                                            (idOf 738)
                                                            (.Ecast (tv sparse.id.«sa») tint)))
                                                        (.Sset
                                                          (idOf 738)
                                                          (.Ecast (tv (idOf 738)) tint)))
                                                      (sk
                                                        (.Sifthenelse
                                                          (.Ebinop .Ole
                                                            (tv sparse.id.«s»)
                                                            (tv sparse.id.«sd»)
                                                            tint)
                                                          (.Ssequence
                                                            (.Ssequence
                                                              (sk
                                                                (.Sset
                                                                  (idOf 738)
                                                                  (.Ecast (tv sparse.id.«sd») tint)))
                                                              (.Sset
                                                                (idOf 738)
                                                                (.Ecast (tv (idOf 738)) tint)))
                                                            (.Sset
                                                              (idOf 738)
                                                              (.Ecast (tv (idOf 738)) tint)))
                                                          (.Ssequence
                                                            (.Ssequence
                                                              (sk
                                                                (.Sset
                                                                  (idOf 738)
                                                                  (.Ecast (tv sparse.id.«s») tint)))
                                                              (.Sset
                                                                (idOf 738)
                                                                (.Ecast (tv (idOf 738)) tint)))
                                                            (.Sset
                                                              (idOf 738)
                                                              (.Ecast (tv (idOf 738)) tint)))))))))
                                              (.Sset sparse.id.«pv» (tv (idOf 738))))))))))))))))))
                (.Ssequence
                  (.Ssequence
                    (.Ssequence
                      (sk (.Sset (idOf 739) (.Ecast (tv sparse.id.«x0») tint)))
                      (.Sset sparse.id.«xb» (tv (idOf 739))))
                    (.Sset sparse.id.«xa» (tv (idOf 739))))
                  (.Ssequence
                    (.Ssequence
                      (.Ssequence
                        (sk
                          (.Sset
                            (idOf 740)
                            (.Ecast
                              (.Ebinop .Oadd
                                (tv sparse.id.«x0»)
                                (.Ebinop .Osub (tv sparse.id.«nn») (ci 1 tint) tint)
                                tint)
                              tint)))
                        (.Sset sparse.id.«xd» (tv (idOf 740))))
                      (.Sset sparse.id.«xc» (tv (idOf 740))))
                    (.Ssequence partLoop
                      (.Ssequence
                        (sk (.Sset sparse.id.«sa» (.Ebinop .Osub (tv sparse.id.«xa») (tv sparse.id.«x0») tint)))
                        (.Ssequence
                          (sk (.Sset sparse.id.«ba» (.Ebinop .Osub (tv sparse.id.«xb») (tv sparse.id.«xa») tint)))
                          (.Ssequence
                            (sk
                              (.Sifthenelse
                                (.Ebinop .Ogt (tv sparse.id.«ba») (tv sparse.id.«sa») tint)
                                (sk (.Sset sparse.id.«s» (tv sparse.id.«sa»)))
                                (sk (.Sset sparse.id.«s» (tv sparse.id.«ba»)))))
                            (.Ssequence
                              (.Ssequence
                                (.Ssequence
                                  (sk (.Sset sparse.id.«xl» (tv sparse.id.«x0»)))
                                  (.Sset sparse.id.«xh» (.Ebinop .Osub (tv sparse.id.«xb») (tv sparse.id.«s») tint)))
                                swapLoop1)
                              (.Ssequence
                                (sk (.Sset sparse.id.«sd» (.Ebinop .Osub (tv sparse.id.«xd») (tv sparse.id.«x0») tint)))
                                (.Ssequence
                                  (sk
                                    (.Sset sparse.id.«dc» (.Ebinop .Osub (tv sparse.id.«xd») (tv sparse.id.«xc») tint)))
                                  (.Ssequence
                                    (sk
                                      (.Sifthenelse
                                        (.Ebinop .Ogt
                                          (tv sparse.id.«dc»)
                                          (.Ebinop .Osub
                                            (.Ebinop .Osub (tv sparse.id.«nn») (ci 1 tint) tint)
                                            (tv sparse.id.«sd»)
                                            tint)
                                          tint)
                                        (sk
                                          (.Sset sparse.id.«s»
                                            (.Ebinop .Osub
                                              (.Ebinop .Osub (tv sparse.id.«nn») (ci 1 tint) tint)
                                              (tv sparse.id.«sd»)
                                              tint)))
                                        (sk (.Sset sparse.id.«s» (tv sparse.id.«dc»)))))
                                    (.Ssequence
                                      (.Ssequence
                                        (.Ssequence
                                          (sk (.Sset sparse.id.«xl» (tv sparse.id.«xb»)))
                                          (.Sset sparse.id.«xh»
                                            (.Ebinop .Oadd
                                              (tv sparse.id.«x0»)
                                              (.Ebinop .Osub (tv sparse.id.«nn») (tv sparse.id.«s») tint)
                                              tint)))
                                        swapLoop2)
                                      (sk
                                        (.Sifthenelse
                                          (.Ebinop .Ogt (tv sparse.id.«ba») (tv sparse.id.«dc») tint)
                                          (.Ssequence
                                            (sk
                                              (.Sifthenelse
                                                (.Ebinop .Ogt (tv sparse.id.«ba») (ci 1 tint) tint)
                                                (.Ssequence
                                                  (sk
                                                    (.Sassign
                                                      (ix sparse.id.«stk»
                                                        (.Ebinop .Omul
                                                          (ci 2 tint)
                                                          (tv sparse.id.«top»)
                                                          tint))
                                                      (tv sparse.id.«x0»)))
                                                  (.Ssequence
                                                    (sk
                                                      (.Sassign
                                                        (ix sparse.id.«stk»
                                                          (.Ebinop .Oadd
                                                            (.Ebinop .Omul
                                                              (ci 2 tint)
                                                              (tv sparse.id.«top»)
                                                              tint)
                                                            (ci 1 tint)
                                                            tint))
                                                        (tv sparse.id.«ba»)))
                                                    (incr sparse.id.«top»)))
                                                .Sskip))
                                            (sk
                                              (.Sifthenelse
                                                (.Ebinop .Ogt (tv sparse.id.«dc») (ci 1 tint) tint)
                                                (.Ssequence
                                                  (sk
                                                    (.Sassign
                                                      (ix sparse.id.«stk»
                                                        (.Ebinop .Omul
                                                          (ci 2 tint)
                                                          (tv sparse.id.«top»)
                                                          tint))
                                                      (.Ebinop .Oadd
                                                        (tv sparse.id.«x0»)
                                                        (.Ebinop .Osub
                                                          (tv sparse.id.«nn»)
                                                          (tv sparse.id.«dc»)
                                                          tint)
                                                        tint)))
                                                  (.Ssequence
                                                    (sk
                                                      (.Sassign
                                                        (ix sparse.id.«stk»
                                                          (.Ebinop .Oadd
                                                            (.Ebinop .Omul
                                                              (ci 2 tint)
                                                              (tv sparse.id.«top»)
                                                              tint)
                                                            (ci 1 tint)
                                                            tint))
                                                        (tv sparse.id.«dc»)))
                                                    (incr sparse.id.«top»)))
                                                .Sskip)))
                                          (.Ssequence
                                            (sk
                                              (.Sifthenelse
                                                (.Ebinop .Ogt (tv sparse.id.«dc») (ci 1 tint) tint)
                                                (.Ssequence
                                                  (sk
                                                    (.Sassign
                                                      (ix sparse.id.«stk»
                                                        (.Ebinop .Omul
                                                          (ci 2 tint)
                                                          (tv sparse.id.«top»)
                                                          tint))
                                                      (.Ebinop .Oadd
                                                        (tv sparse.id.«x0»)
                                                        (.Ebinop .Osub
                                                          (tv sparse.id.«nn»)
                                                          (tv sparse.id.«dc»)
                                                          tint)
                                                        tint)))
                                                  (.Ssequence
                                                    (sk
                                                      (.Sassign
                                                        (ix sparse.id.«stk»
                                                          (.Ebinop .Oadd
                                                            (.Ebinop .Omul
                                                              (ci 2 tint)
                                                              (tv sparse.id.«top»)
                                                              tint)
                                                            (ci 1 tint)
                                                            tint))
                                                        (tv sparse.id.«dc»)))
                                                    (incr sparse.id.«top»)))
                                                .Sskip))
                                            (sk
                                              (.Sifthenelse
                                                (.Ebinop .Ogt (tv sparse.id.«ba») (ci 1 tint) tint)
                                                (.Ssequence
                                                  (sk
                                                    (.Sassign
                                                      (ix sparse.id.«stk»
                                                        (.Ebinop .Omul
                                                          (ci 2 tint)
                                                          (tv sparse.id.«top»)
                                                          tint))
                                                      (tv sparse.id.«x0»)))
                                                  (.Ssequence
                                                    (sk
                                                      (.Sassign
                                                        (ix sparse.id.«stk»
                                                          (.Ebinop .Oadd
                                                            (.Ebinop .Omul
                                                              (ci 2 tint)
                                                              (tv sparse.id.«top»)
                                                              tint)
                                                            (ci 1 tint)
                                                            tint))
                                                        (tv sparse.id.«ba»)))
                                                    (incr sparse.id.«top»)))
                                                .Sskip))))))))))))))))))))))
    .Sskip)

abbrev fragRunLoop : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Olt (tv sparse.id.«k») (.Ebinop .Osub (tv sparse.id.«j») (ci 1 tint) tint) tint)
            (sk
              (.Sset
                (idOf 745)
                (.Ecast
                  (.Ebinop .Oeq
                    (ix sparse.id.«hits» (ix sparse.id.«lab» (.Ebinop .Oadd (tv sparse.id.«k») (ci 1 tint) tint)))
                    (tv sparse.id.«w3»)
                    tint)
                  tbool)))
            (.Sset (idOf 745) (ci 0 tint))))
        (.Sifthenelse (tv (idOf 745)) .Sskip .Sbreak))
      (sk
        (.Sassign
          (ix sparse.id.«cst» (ix sparse.id.«lab» (.Ebinop .Oadd (tv sparse.id.«k») (ci 1 tint) tint)))
          (tv sparse.id.«l»))))
    (incr sparse.id.«k»))

abbrev fragsLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk
        (.Sifthenelse
          (.Ebinop .Olt (tv sparse.id.«k») (.Ebinop .Osub (tv sparse.id.«j») (ci 1 tint) tint) tint)
          .Sskip
          .Sbreak))
      (.Ssequence
        (sk (.Sassign (ix sparse.id.«ptn» (tv sparse.id.«k»)) (tv sparse.id.«level»)))
        (.Ssequence
          (incr sparse.id.«numcells»)
          (.Ssequence
            (sk (.Sset sparse.id.«l» (.Ebinop .Oadd (tv sparse.id.«k») (ci 1 tint) tint)))
            (.Ssequence
              (addA (tv sparse.id.«l»))
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset (idOf 744) (tv sparse.id.«nactive»)))
                    (.Sset sparse.id.«nactive» (.Ebinop .Oadd (tv (idOf 744)) (ci 1 tint) tint)))
                  (.Sassign (ix sparse.id.«act» (tv (idOf 744))) (tv sparse.id.«l»)))
                (.Ssequence
                  (sk (.Sset sparse.id.«w3» (ix sparse.id.«hits» (ix sparse.id.«lab» (tv sparse.id.«l»)))))
                  (.Ssequence
                    (sk (mashS (tv sparse.id.«w3»)))
                    (.Ssequence
                      (.Ssequence (sk (.Sset sparse.id.«k» (tv sparse.id.«l»))) fragRunLoop)
                      (.Ssequence
                        (sk
                          (.Sset sparse.id.«size»
                            (.Ebinop .Oadd
                              (.Ebinop .Osub (tv sparse.id.«k») (tv sparse.id.«l») tint)
                              (ci 1 tint)
                              tint)))
                        (sk
                          (.Sifthenelse
                            (.Ebinop .Oeq (tv sparse.id.«size») (ci 1 tint) tint)
                            (sk (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«l»))) (tv sparse.id.«n»)))
                            (.Ssequence
                              (sk (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«l»))) (tv sparse.id.«l»)))
                              (sk
                                (.Sifthenelse
                                  (.Ebinop .Ogt (tv sparse.id.«size») (tv sparse.id.«bigsize») tint)
                                  (.Ssequence
                                    (sk (.Sset sparse.id.«bigsize» (tv sparse.id.«size»)))
                                    (sk
                                      (.Sset sparse.id.«bigpos»
                                        (.Ebinop .Osub (tv sparse.id.«nactive») (ci 1 tint) tint))))
                                  .Sskip)))))))))))))))
    .Sskip)

abbrev ntDivLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«hitcells») tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset sparse.id.«v1» (ix sparse.id.«hcl» (tv sparse.id.«i»))))
        (.Ssequence
          (sk (.Sset sparse.id.«w1» (ix sparse.id.«hits» (ix sparse.id.«lab» (tv sparse.id.«v1»)))))
          (.Ssequence
            (sk (mashS (tv sparse.id.«v1»)))
            (.Ssequence
              (sk (.Sset sparse.id.«v2» (.Ebinop .Oadd (tv sparse.id.«v1») (ci 1 tint) tint)))
              (.Ssequence sameRunLoop
                (.Ssequence
                  (sk
                    (.Sifthenelse
                      (.Ebinop .Ole
                        (ix sparse.id.«ptn» (.Ebinop .Osub (tv sparse.id.«v2») (ci 1 tint) tint))
                        (tv sparse.id.«level»)
                        tint)
                      .Scontinue
                      .Sskip))
                  (.Ssequence
                    (sk (.Sset sparse.id.«w2» (ci 2000000002 tint)))
                    (.Ssequence
                      (.Ssequence
                        (.Ssequence
                          (sk (.Sset (idOf 728) (.Ecast (tv sparse.id.«v2») tint)))
                          (.Sset sparse.id.«j» (tv (idOf 728))))
                        (.Sset sparse.id.«v3» (tv (idOf 728))))
                      (.Ssequence divScanLoop
                        (.Ssequence
                          (sk (mashS (tv sparse.id.«w1»)))
                          (.Ssequence
                            (sk (mashS (tv sparse.id.«v2»)))
                            (sk
                              (.Sifthenelse
                                (.Ebinop .One (tv sparse.id.«j») (tv sparse.id.«v2») tint)
                                (.Ssequence
                                  (sk
                                    (.Sifthenelse
                                      (.Ebinop .Oeq
                                        (tv sparse.id.«v2»)
                                        (.Ebinop .Oadd (tv sparse.id.«v1») (ci 1 tint) tint)
                                        tint)
                                      (sk
                                        (.Sassign
                                          (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«v1»)))
                                          (tv sparse.id.«n»)))
                                      .Sskip))
                                  (.Ssequence
                                    (sk
                                      (.Sifthenelse
                                        (.Ebinop .Oeq
                                          (tv sparse.id.«v3»)
                                          (.Ebinop .Oadd (tv sparse.id.«v2») (ci 1 tint) tint)
                                          tint)
                                        (sk
                                          (.Sassign
                                            (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«v2»)))
                                            (tv sparse.id.«n»)))
                                        (.Ssequence (sk (.Sset sparse.id.«k» (tv sparse.id.«v2»))) cstLoop)))
                                    (.Ssequence
                                      (incr sparse.id.«numcells»)
                                      (.Ssequence
                                        (sk
                                          (.Sassign
                                            (ix sparse.id.«ptn»
                                              (.Ebinop .Osub (tv sparse.id.«v2») (ci 1 tint) tint))
                                            (tv sparse.id.«level»)))
                                        (sk
                                          (.Sifthenelse
                                            (.Ebinop .Oeq (tv sparse.id.«j») (tv sparse.id.«v3») tint)
                                            (.Ssequence
                                              (sk
                                                (.Sifthenelse
                                                  (.Ebinop .Ole
                                                    (.Ebinop .Osub (tv sparse.id.«v2») (tv sparse.id.«v1») tint)
                                                    (.Ebinop .Osub (tv sparse.id.«v3») (tv sparse.id.«v2») tint)
                                                    tint)
                                                  (sk
                                                    (.Sset
                                                      (idOf 732)
                                                      (.Ecast
                                                        (.Eunop .Onotbool (isA (tv sparse.id.«v1»)) tint)
                                                        tbool)))
                                                  (.Sset (idOf 732) (ci 0 tint))))
                                              (.Sifthenelse
                                                (tv (idOf 732))
                                                (.Ssequence
                                                  (addA (tv sparse.id.«v1»))
                                                  (.Ssequence
                                                    (.Ssequence
                                                      (sk (.Sset (idOf 730) (tv sparse.id.«nactive»)))
                                                      (.Sset sparse.id.«nactive»
                                                        (.Ebinop .Oadd
                                                          (tv (idOf 730))
                                                          (ci 1 tint)
                                                          tint)))
                                                    (.Sassign
                                                      (ix sparse.id.«act» (tv (idOf 730)))
                                                      (tv sparse.id.«v1»))))
                                                (.Ssequence
                                                  (addA (tv sparse.id.«v2»))
                                                  (.Ssequence
                                                    (.Ssequence
                                                      (sk (.Sset (idOf 731) (tv sparse.id.«nactive»)))
                                                      (.Sset sparse.id.«nactive»
                                                        (.Ebinop .Oadd
                                                          (tv (idOf 731))
                                                          (ci 1 tint)
                                                          tint)))
                                                    (.Sassign
                                                      (ix sparse.id.«act» (tv (idOf 731)))
                                                      (tv sparse.id.«v2»))))))
                                            (.Ssequence
                                              (sk (mashS (tv sparse.id.«v3»)))
                                              (.Ssequence
                                                (sk (.Sset sparse.id.«top» (ci 0 tint)))
                                                (.Ssequence
                                                  (sk
                                                    (.Sifthenelse
                                                      (.Ebinop .Ogt
                                                        (.Ebinop .Osub
                                                          (tv sparse.id.«j»)
                                                          (tv sparse.id.«v3»)
                                                          tint)
                                                        (ci 1 tint)
                                                        tint)
                                                      (.Ssequence
                                                        (sk
                                                          (.Sassign
                                                            (ix sparse.id.«stk» (ci 0 tint))
                                                            (tv sparse.id.«v3»)))
                                                        (.Ssequence
                                                          (sk
                                                            (.Sassign
                                                              (ix sparse.id.«stk» (ci 1 tint))
                                                              (.Ebinop .Osub
                                                                (tv sparse.id.«j»)
                                                                (tv sparse.id.«v3»)
                                                                tint)))
                                                          (sk (.Sset sparse.id.«top» (ci 1 tint)))))
                                                      .Sskip))
                                                  (.Ssequence sortLoop
                                                    (.Ssequence
                                                      (.Ssequence
                                                        (.Ssequence
                                                          (sk (.Sset (idOf 743) (tv sparse.id.«nactive»)))
                                                          (.Sset sparse.id.«nactive»
                                                            (.Ebinop .Oadd
                                                              (tv (idOf 743))
                                                              (ci 1 tint)
                                                              tint)))
                                                        (.Sassign
                                                          (ix sparse.id.«act» (tv (idOf 743)))
                                                          (tv sparse.id.«v2»)))
                                                      (.Ssequence
                                                        (addA (tv sparse.id.«v2»))
                                                        (.Ssequence
                                                          (sk
                                                            (.Sifthenelse
                                                              (.Ebinop .Oge
                                                                (.Ebinop .Osub
                                                                  (tv sparse.id.«v2»)
                                                                  (tv sparse.id.«v1»)
                                                                  tint)
                                                                (.Ebinop .Osub
                                                                  (tv sparse.id.«v3»)
                                                                  (tv sparse.id.«v2»)
                                                                  tint)
                                                                tint)
                                                              (.Ssequence
                                                                (sk
                                                                  (.Sset sparse.id.«bigpos»
                                                                    (.Eunop .Oneg (ci 1 tint) tint)))
                                                                (sk
                                                                  (.Sset sparse.id.«bigsize»
                                                                    (.Ebinop .Osub
                                                                      (tv sparse.id.«v2»)
                                                                      (tv sparse.id.«v1»)
                                                                      tint))))
                                                              (.Ssequence
                                                                (sk
                                                                  (.Sset sparse.id.«bigpos»
                                                                    (.Ebinop .Osub
                                                                      (tv sparse.id.«nactive»)
                                                                      (ci 1 tint)
                                                                      tint)))
                                                                (.Ssequence
                                                                  (sk
                                                                    (.Sset sparse.id.«bigsize»
                                                                      (.Ebinop .Osub
                                                                        (tv sparse.id.«v3»)
                                                                        (tv sparse.id.«v2»)
                                                                        tint)))
                                                                  (sk (mashS (tv sparse.id.«bigsize»)))))))
                                                          (.Ssequence
                                                            (.Ssequence
                                                              (sk
                                                                (.Sset sparse.id.«k»
                                                                  (.Ebinop .Osub
                                                                    (tv sparse.id.«v3»)
                                                                    (ci 1 tint)
                                                                    tint)))
                                                              fragsLoop)
                                                            (.Ssequence
                                                              (sk
                                                                (.Sifthenelse
                                                                  (.Ebinop .Oge
                                                                    (tv sparse.id.«bigpos»)
                                                                    (ci 0 tint)
                                                                    tint)
                                                                  (sk
                                                                    (.Sset
                                                                      (idOf 746)
                                                                      (.Ecast
                                                                        (.Eunop .Onotbool
                                                                          (isA (tv sparse.id.«v1»))
                                                                          tint)
                                                                        tbool)))
                                                                  (.Sset (idOf 746) (ci 0 tint))))
                                                              (.Sifthenelse
                                                                (tv (idOf 746))
                                                                (.Ssequence
                                                                  (sk
                                                                    (.Sassign
                                                                      (aword
                                                                        (ix sparse.id.«act»
                                                                          (tv sparse.id.«bigpos»)))
                                                                      (.Ebinop .Oand
                                                                        (aword
                                                                          (ix sparse.id.«act»
                                                                            (tv sparse.id.«bigpos»)))
                                                                        (.Eunop .Onotint
                                                                          (nvBit
                                                                            (ix sparse.id.«act»
                                                                              (tv sparse.id.«bigpos»)))
                                                                          tulong)
                                                                        tulong)))
                                                                  (.Ssequence
                                                                    (addA (tv sparse.id.«v1»))
                                                                    (sk
                                                                      (.Sassign
                                                                        (ix sparse.id.«act»
                                                                          (tv sparse.id.«bigpos»))
                                                                        (tv sparse.id.«v1»)))))
                                                                .Sskip))))))))))))))))
                                .Sskip))))))))))))))
    (incr sparse.id.«i»))

abbrev mainLoop : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Ogt (tv sparse.id.«nactive») (ci 0 tint) tint)
            (sk
              (.Sset (idOf 704) (.Ecast (.Ebinop .Olt (tv sparse.id.«numcells») (tv sparse.id.«n») tint) tbool)))
            (.Sset (idOf 704) (ci 0 tint))))
        (.Sifthenelse (tv (idOf 704)) .Sskip .Sbreak))
      (.Ssequence
        (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) firstLoop)
        (.Ssequence
          (.Ssequence
            (sk
              (.Sifthenelse
                (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«nactive») tint)
                (sk (.Sset (idOf 708) (.Ecast (.Ebinop .Olt (tv sparse.id.«i») (ci 10 tint) tint) tbool)))
                (.Sset (idOf 708) (ci 0 tint))))
            (.Sifthenelse
              (tv (idOf 708))
              (.Ssequence
                (sk (.Sset sparse.id.«trivsplit» (ci 1 tint)))
                (.Ssequence
                  (sk (.Sset sparse.id.«isplit» (ix sparse.id.«act» (tv sparse.id.«i»))))
                  (.Ssequence
                    (.Ssequence
                      (sk
                        (.Sset
                          (idOf 706)
                          (.Ecast (.Ebinop .Osub (tv sparse.id.«nactive») (ci 1 tint) tint) tint)))
                      (.Sset sparse.id.«nactive» (tv (idOf 706))))
                    (.Sassign (ix sparse.id.«act» (tv sparse.id.«i»)) (ix sparse.id.«act» (tv (idOf 706)))))))
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk
                      (.Sset
                        (idOf 707)
                        (.Ecast (.Ebinop .Osub (tv sparse.id.«nactive») (ci 1 tint) tint) tint)))
                    (.Sset sparse.id.«nactive» (tv (idOf 707))))
                  (.Sset sparse.id.«isplit» (ix sparse.id.«act» (tv (idOf 707)))))
                (sk
                  (.Sset sparse.id.«trivsplit»
                    (.Ebinop .Ole (ix sparse.id.«ptn» (tv sparse.id.«isplit»)) (tv sparse.id.«level») tint))))))
          (.Ssequence
            (sk
              (.Sassign
                (aword (tv sparse.id.«isplit»))
                (.Ebinop .Oand
                  (aword (tv sparse.id.«isplit»))
                  (.Eunop .Onotint (nvBit (tv sparse.id.«isplit»)) tulong)
                  tulong)))
            (.Ssequence
              (sk (mashS (tv sparse.id.«isplit»)))
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset (idOf 709) (tv sparse.id.«mv1»)))
                    (.Sset sparse.id.«mv1» (.Ebinop .Oadd (tv (idOf 709)) (ci 1 tint) tint)))
                  (.Sifthenelse
                    (.Ebinop .Oge (tv (idOf 709)) (ci 32000 tint) tint)
                    (.Ssequence
                      (.Ssequence (sk (.Sset sparse.id.«ij» (.Ecast (ci 0 tint) tulong))) clear1Loop)
                      (sk (.Sset sparse.id.«mv1» (ci 1 tint))))
                    .Sskip))
                (.Ssequence
                  (sk (.Sset sparse.id.«hitcells» (ci 0 tint)))
                  (.Ssequence
                    (sk
                      (.Sifthenelse
                        (tv sparse.id.«trivsplit»)
                        (.Ssequence
                          (.Ssequence
                            (.Ssequence
                              (sk (.Sset (idOf 710) (tv sparse.id.«mv2»)))
                              (.Sset sparse.id.«mv2» (.Ebinop .Oadd (tv (idOf 710)) (ci 1 tint) tint)))
                            (.Sifthenelse
                              (.Ebinop .Oge (tv (idOf 710)) (ci 32000 tint) tint)
                              (.Ssequence
                                (.Ssequence
                                  (sk (.Sset sparse.id.«ij» (.Ecast (ci 0 tint) tulong)))
                                  clear2Loop)
                                (sk (.Sset sparse.id.«mv2» (ci 1 tint))))
                              .Sskip))
                          (.Ssequence
                            (sk (.Sset sparse.id.«x» (ix sparse.id.«lab» (tv sparse.id.«isplit»))))
                            (.Ssequence
                              (sk
                                (.Sset sparse.id.«ep»
                                  (.Ebinop .Oadd (pi sparse.id.«e») (wx sparse.id.«v» (tv sparse.id.«x»)) (tptr tint))))
                              (.Ssequence (sk (.Sset sparse.id.«di» (ix sparse.id.«d» (tv sparse.id.«x»)))) trivHitsLoop))))
                        cellHitsLoop))
                    (.Ssequence
                      (sk (.Sset sparse.id.«h» (ci 1 tint)))
                      (.Ssequence shellStartLoop
                        (.Ssequence shellPassesLoop
                          (.Ssequence
                            (sk (mashS (tv sparse.id.«hitcells»)))
                            (sk
                              (.Sifthenelse
                                (tv sparse.id.«trivsplit»)
                                (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) trivDivLoop)
                                (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) ntDivLoop)))))))))))))))
    .Sskip)

abbrev body : statement :=
  (.Ssequence
    (sk (.Sset sparse.id.«lab» (fld sparse.id.«lab» (tptr tint))))
    (.Ssequence
      (sk (.Sset sparse.id.«ptn» (fld sparse.id.«ptn» (tptr tint))))
      (.Ssequence
        (sk (.Sset sparse.id.«active» (fld sparse.id.«active» (tptr tulong))))
        (.Ssequence
          (sk (.Sset sparse.id.«v» (fld sparse.id.«v» (tptr tulong))))
          (.Ssequence
            (sk (.Sset sparse.id.«d» (fld sparse.id.«d» (tptr tint))))
            (.Ssequence
              (sk (.Sset sparse.id.«e» (fld sparse.id.«e» (tptr tint))))
              (.Ssequence
                (sk (.Sset sparse.id.«cst» (fld sparse.id.«cst» (tptr tint))))
                (.Ssequence
                  (sk (.Sset sparse.id.«act» (fld sparse.id.«act» (tptr tint))))
                  (.Ssequence
                    (sk (.Sset sparse.id.«hits» (fld sparse.id.«hits» (tptr tint))))
                    (.Ssequence
                      (sk (.Sset sparse.id.«hcl» (fld sparse.id.«hcl» (tptr tint))))
                      (.Ssequence
                        (sk (.Sset sparse.id.«stk» (fld sparse.id.«stk» (tarray tint 80))))
                        (.Ssequence
                          (sk (.Sset sparse.id.«vm1» (fld sparse.id.«vm1» (tptr tshort))))
                          (.Ssequence
                            (sk (.Sset sparse.id.«vm2» (fld sparse.id.«vm2» (tptr tshort))))
                            (.Ssequence
                              (sk (.Sset sparse.id.«vm1sz» (fld sparse.id.«vm1sz» tulong)))
                              (.Ssequence
                                (sk (.Sset sparse.id.«vm2sz» (fld sparse.id.«vm2sz» tulong)))
                                (.Ssequence
                                  (sk (.Sset sparse.id.«level» (fld sparse.id.«level» tint)))
                                  (.Ssequence
                                    (sk (.Sset sparse.id.«n» (fld sparse.id.«n» tint)))
                                    (.Ssequence
                                      (sk (.Sset sparse.id.«nactive» (fld sparse.id.«nactive» tint)))
                                      (.Ssequence
                                        (sk (.Sset sparse.id.«numcells» (fld sparse.id.«numcells» tint)))
                                        (.Ssequence
                                          (sk (.Sset sparse.id.«mv1» (fld sparse.id.«mv1» tint)))
                                          (.Ssequence
                                            (sk (.Sset sparse.id.«mv2» (fld sparse.id.«mv2» tint)))
                                            (.Ssequence
                                              (sk (.Sset sparse.id.«longcode» (fld sparse.id.«longcode» tlong)))
                                              (.Ssequence
                                                (sk
                                                  (.Sifthenelse
                                                    (fld sparse.id.«init» tint)
                                                    (.Ssequence
                                                      (sk (.Sset sparse.id.«i» (ci 0 tint)))
                                                      startsLoop)
                                                    .Sskip))
                                                (.Ssequence mainLoop
                                                  (.Ssequence
                                                    (sk (mashS (tv sparse.id.«numcells»)))
                                                    (.Ssequence
                                                      (sk
                                                        (.Sassign
                                                          (fld sparse.id.«numcells» tint)
                                                          (tv sparse.id.«numcells»)))
                                                      (.Ssequence
                                                        (sk
                                                          (.Sassign
                                                            (fld sparse.id.«mv1» tint)
                                                            (tv sparse.id.«mv1»)))
                                                        (.Ssequence
                                                          (sk
                                                            (.Sassign
                                                              (fld sparse.id.«mv2» tint)
                                                              (tv sparse.id.«mv2»)))
                                                          (sk
                                                            (.Sreturn
                                                              (some (.Etempvar sparse.id.«longcode» tlong))))))))))))))))))))))))))))))))

kernel_rfl body_eq : sparse.body.refine_sg_pure = body

end NautyVerified.Proofs.RefineSg
