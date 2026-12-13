import NautyVerified.Proofs.RefineCells.FunSpec
import NautyVerified.Program.Dense

/-!
# `refine_cells`, factored

The Clight of naugraph.c's `refine_cells` in named pieces, cut out of the
printed body by `scripts/factor_clight.py` with `scripts/factor/refine_cells.py`;
`body_eq` pins it to `dense.body.refine_cells`.

- `cellsLoop`: `for (cell1 = 0; cell1 < n; cell1 = next)` over clist's cell list in `count`;
  each cell's end is `cell2 = posp[cell1]` (`posp = bucket + (n + 2)`, set at entry);
- `cellBody`: the members' counts (`membersLoop`, `member`, the SWAR popcount loop
  `popLoop`), then `splitS`: the equitable case, `zeroLoop`, `fillLoop`, `scanLoop`
  (`scanGroup`, which also stores `posp[c1] = c2 - 1`), `placeLoop`, `copyLoop`, the active-set fix `fixS`, and `tailS`: the
  cell's link and `relinkLoop`, which reads each fragment's end `c2 = posp[c1]` and links the
  other nonsingleton fragments in.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source

abbrev sk (s : statement) : statement := .Ssequence .Sskip s
abbrev tv (x : Common.AST.ident) : expr := .Etempvar x tint
abbrev pv (x : Common.AST.ident) : expr := .Etempvar x (tptr tulong)
abbrev pi (x : Common.AST.ident) : expr := .Etempvar x (tptr tint)

/-- `p[a]` for an `int *` temporary `p`. -/
abbrev ix (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (pi p) a (tptr tint)) tint

/-- `a->f`. -/
abbrev fld (f : Common.AST.ident) (t : type) : expr :=
  .Efield (.Ederef (.Etempvar dense.id.«a» (tptr (Tstruct dense.id.«nv_cells» noattr)))
    (Tstruct dense.id.«nv_cells» noattr)) f t

/-- `longcode = MASH(longcode, e)`. -/
abbrev mashS (e : expr) : statement :=
  .Sset dense.id.«longcode» (.Ebinop .Oand (.Ebinop .Oadd (.Ebinop .Oxor
    (.Etempvar dense.id.«longcode» tlong) (ci 27421 tint) tlong) e tlong) (ci 32767 tint) tlong)

/-- `NV_BIT(a)`. -/
abbrev nvBit (a : expr) : expr :=
  .Ebinop .Oshr (.Ebinop .Oshl (.Ecast (ci 1 tint) tulong) (.Ebinop .Osub (ci 64 tint) (ci 1 tint) tint)
    tulong) (.Ebinop .Oand a (ci 63 tint) tint) tulong

/-- `active[SETWD(a)]`. -/
abbrev aword (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (pv dense.id.«active») (.Ebinop .Oshr a (ci 6 tint) tint) (tptr tulong)) tulong

/-- `++i`. -/
abbrev incr (i : Common.AST.ident) : statement :=
  sk (.Sset i (.Ebinop .Oadd (tv i) (ci 1 tint) tint))

/-- `for (; ptn[y] > level; ++y) {}`. -/
abbrev endLoop (y : Common.AST.ident) : statement :=
  .Sloop (.Ssequence (sk (.Sifthenelse (.Ebinop .Ogt (ix dense.id.«ptn» (tv y)) (tv dense.id.«level») tint)
    .Sskip .Sbreak)) .Sskip) (incr y)

abbrev popBody : statement :=
  (.Ssequence
    (.Ssequence
      (.Ssequence
        (.Ssequence
          (.Ssequence
            (sk (.Sset (idOf 704) (pv dense.id.«set1»)))
            (.Sset dense.id.«set1» (.Ebinop .Oadd (pv (idOf 704)) (ci 1 tint) (tptr tulong))))
          (.Sset (idOf 705) (pv dense.id.«set2»)))
        (.Sset dense.id.«set2» (.Ebinop .Oadd (pv (idOf 705)) (ci 1 tint) (tptr tulong))))
      (.Sset dense.id.«x»
        (.Ebinop .Oand (.Ederef (pv (idOf 704)) tulong) (.Ederef (pv (idOf 705)) tulong) tulong)))
    (.Ssequence
      (.Ssequence
        (.Ssequence
          (sk
            (.Sset dense.id.«nv_t»
              (.Ebinop .Osub
                (.Etempvar dense.id.«x» tulong)
                (.Ebinop .Oand
                  (.Ebinop .Oshr (.Etempvar dense.id.«x» tulong) (ci 1 tint) tulong)
                  (cl 6148914691236517205 tulong)
                  tulong)
                tulong)))
          (.Sset dense.id.«nv_t»
            (.Ebinop .Oadd
              (.Ebinop .Oand (.Etempvar dense.id.«nv_t» tulong) (cl 3689348814741910323 tulong) tulong)
              (.Ebinop .Oand
                (.Ebinop .Oshr (.Etempvar dense.id.«nv_t» tulong) (ci 2 tint) tulong)
                (cl 3689348814741910323 tulong)
                tulong)
              tulong)))
        (.Sset dense.id.«nv_t»
          (.Ebinop .Oand
            (.Ebinop .Oadd
              (.Etempvar dense.id.«nv_t» tulong)
              (.Ebinop .Oshr (.Etempvar dense.id.«nv_t» tulong) (ci 4 tint) tulong)
              tulong)
            (cl 1085102592571150095 tulong)
            tulong)))
      (.Sset dense.id.«cnt»
        (.Ebinop .Oadd
          (tv dense.id.«cnt»)
          (.Ecast
            (.Ebinop .Oshr
              (.Ebinop .Omul (.Etempvar dense.id.«nv_t» tulong) (cl 72340172838076673 tulong) tulong)
              (ci 56 tint)
              tulong)
            tint)
          tint))))

abbrev popLoop : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (.Ssequence
          (sk (.Sset (idOf 703) (.Ecast (.Ebinop .Osub (tv dense.id.«c1») (ci 1 tint) tint) tint)))
          (.Sset dense.id.«c1» (tv (idOf 703))))
        (.Sifthenelse (.Ebinop .Oge (tv (idOf 703)) (ci 0 tint) tint) .Sskip .Sbreak))
      popBody)
    .Sskip)

abbrev member : statement :=
  (.Ssequence
    (sk (.Sset dense.id.«set1» (.Ebinop .Oadd (pv dense.id.«workset__1») (tv dense.id.«wlo») (tptr tulong))))
    (.Ssequence
      (sk
        (.Sset dense.id.«set2»
          (.Ebinop .Oadd
            (.Ebinop .Oadd
              (.Ecast (pv dense.id.«g») (tptr tulong))
              (.Ebinop .Omul (tv dense.id.«m») (.Ecast (ix dense.id.«lab» (tv dense.id.«i»)) tulong) tulong)
              (tptr tulong))
            (tv dense.id.«wlo»)
            (tptr tulong))))
      (.Ssequence
        (sk (.Sset dense.id.«cnt» (ci 0 tint)))
        (.Ssequence
          (.Ssequence (sk (.Sset dense.id.«c1» (tv dense.id.«wn»))) popLoop)
          (.Ssequence
            (sk (.Sassign (ix dense.id.«count» (tv dense.id.«i»)) (tv dense.id.«cnt»)))
            (.Ssequence
              (sk
                (.Sifthenelse
                  (.Ebinop .Olt (tv dense.id.«cnt») (tv dense.id.«bmin») tint)
                  (sk (.Sset dense.id.«bmin» (tv dense.id.«cnt»)))
                  .Sskip))
              (sk
                (.Sifthenelse
                  (.Ebinop .Ogt (tv dense.id.«cnt») (tv dense.id.«bmax») tint)
                  (sk (.Sset dense.id.«bmax» (tv dense.id.«cnt»)))
                  .Sskip))))))))

abbrev membersLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«cell2») tint) .Sskip .Sbreak))
      member)
    (incr dense.id.«i»))

abbrev zeroLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«bmax») tint) .Sskip .Sbreak))
      (sk (.Sassign (ix dense.id.«bucket__1» (tv dense.id.«i»)) (ci 0 tint))))
    (incr dense.id.«i»))

abbrev fillLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«cell2») tint) .Sskip .Sbreak))
      (sk
        (.Sassign
          (ix dense.id.«bucket__1» (ix dense.id.«count» (tv dense.id.«i»)))
          (.Ebinop .Oadd (ix dense.id.«bucket__1» (ix dense.id.«count» (tv dense.id.«i»))) (ci 1 tint) tint))))
    (incr dense.id.«i»))

abbrev scanGroup : statement :=
  (.Ssequence
    (sk (.Sset dense.id.«c2» (.Ebinop .Oadd (tv dense.id.«c1») (ix dense.id.«bucket__1» (tv dense.id.«i»)) tint)))
    (.Ssequence
      (sk (.Sassign (ix dense.id.«bucket__1» (tv dense.id.«i»)) (tv dense.id.«c1»)))
      (.Ssequence
        (sk (mashS (.Ebinop .Oadd (tv dense.id.«i») (tv dense.id.«c1») tint)))
        (.Ssequence
          (sk
            (.Sifthenelse
              (.Ebinop .Ogt (.Ebinop .Osub (tv dense.id.«c2») (tv dense.id.«c1») tint) (tv dense.id.«maxcell») tint)
              (.Ssequence
                (sk (.Sset dense.id.«maxcell» (.Ebinop .Osub (tv dense.id.«c2») (tv dense.id.«c1») tint)))
                (sk (.Sset dense.id.«maxpos» (tv dense.id.«c1»))))
              .Sskip))
          (.Ssequence
            (sk
              (.Sifthenelse
                (.Ebinop .One (tv dense.id.«c1») (tv dense.id.«cell1») tint)
                (.Ssequence
                  (sk
                    (.Sassign
                      (aword (tv dense.id.«c1»))
                      (.Ebinop .Oor (aword (tv dense.id.«c1»)) (nvBit (tv dense.id.«c1»)) tulong)))
                  (.Ssequence
                    (sk
                      (.Sifthenelse
                        (.Ebinop .Oeq
                          (.Ebinop .Osub (tv dense.id.«c2») (tv dense.id.«c1») tint)
                          (ci 1 tint)
                          tint)
                        (sk (.Sset dense.id.«hint» (tv dense.id.«c1»)))
                        .Sskip))
                    (sk
                      (.Sassign
                        (.Ederef (pi dense.id.«numcells») tint)
                        (.Ebinop .Oadd (.Ederef (pi dense.id.«numcells») tint) (ci 1 tint) tint)))))
                .Sskip))
            (.Ssequence
              (sk
                (.Sifthenelse
                  (.Ebinop .Ole (tv dense.id.«c2») (tv dense.id.«cell2») tint)
                  (sk
                    (.Sassign
                      (ix dense.id.«ptn» (.Ebinop .Osub (tv dense.id.«c2») (ci 1 tint) tint))
                      (tv dense.id.«level»)))
                  .Sskip))
              (.Ssequence
                (sk
                  (.Sassign
                    (ix dense.id.«posp» (tv dense.id.«c1»))
                    (.Ebinop .Osub (tv dense.id.«c2») (ci 1 tint) tint)))
                (sk (.Sset dense.id.«c1» (tv dense.id.«c2»))))))))))

abbrev scanLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«bmax») tint) .Sskip .Sbreak))
      (sk (.Sifthenelse (ix dense.id.«bucket__1» (tv dense.id.«i»)) scanGroup .Sskip)))
    (incr dense.id.«i»))

abbrev placeLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«cell2») tint) .Sskip .Sbreak))
      (.Ssequence
        (.Ssequence
          (sk (.Sset (idOf 706) (ix dense.id.«bucket__1» (ix dense.id.«count» (tv dense.id.«i»)))))
          (.Sassign
            (ix dense.id.«bucket__1» (ix dense.id.«count» (tv dense.id.«i»)))
            (.Ebinop .Oadd (tv (idOf 706)) (ci 1 tint) tint)))
        (.Sassign (ix dense.id.«workperm__1» (tv (idOf 706))) (ix dense.id.«lab» (tv dense.id.«i»)))))
    (incr dense.id.«i»))

abbrev copyLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«cell2») tint) .Sskip .Sbreak))
      (sk (.Sassign (ix dense.id.«lab» (tv dense.id.«i»)) (ix dense.id.«workperm__1» (tv dense.id.«i»)))))
    (incr dense.id.«i»))

abbrev fixS : statement :=
  (.Sifthenelse
    (.Eunop .Onotbool
      (.Ebinop .One
        (.Ebinop .Oand (aword (tv dense.id.«cell1»)) (nvBit (tv dense.id.«cell1»)) tulong)
        (ci 0 tint)
        tint)
      tint)
    (.Ssequence
      (sk
        (.Sassign
          (aword (tv dense.id.«cell1»))
          (.Ebinop .Oor (aword (tv dense.id.«cell1»)) (nvBit (tv dense.id.«cell1»)) tulong)))
      (sk
        (.Sassign
          (aword (tv dense.id.«maxpos»))
          (.Ebinop .Oand
            (aword (tv dense.id.«maxpos»))
            (.Eunop .Onotint (nvBit (tv dense.id.«maxpos»)) tulong)
            tulong))))
    .Sskip)

abbrev relinkLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«c1») (tv dense.id.«cell2») tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset dense.id.«c2» (ix dense.id.«posp» (tv dense.id.«c1»))))
        (.Ssequence
          (sk
            (.Sifthenelse
              (.Ebinop .One (tv dense.id.«c1») (tv dense.id.«c2») tint)
              (sk
                (.Sset (idOf 707) (.Ecast (.Ebinop .One (tv dense.id.«c1») (tv dense.id.«cell1») tint) tbool)))
              (.Sset (idOf 707) (ci 0 tint))))
          (.Sifthenelse
            (tv (idOf 707))
            (.Ssequence
              (sk (.Sassign (ix dense.id.«count» (tv dense.id.«c1»)) (tv dense.id.«next»)))
              (.Ssequence
                (sk (.Sassign (ix dense.id.«count» (tv dense.id.«prev»)) (tv dense.id.«c1»)))
                (sk (.Sset dense.id.«prev» (tv dense.id.«c1»)))))
            .Sskip))))
    (sk (.Sset dense.id.«c1» (.Ebinop .Oadd (tv dense.id.«c2») (ci 1 tint) tint))))

abbrev tailS : statement :=
  (.Ssequence
    (sk (.Sassign (ix dense.id.«count» (tv dense.id.«cell1»)) (tv dense.id.«next»)))
    (.Ssequence
      (sk (.Sset dense.id.«prev» (tv dense.id.«cell1»)))
      (.Ssequence (sk (.Sset dense.id.«c1» (tv dense.id.«cell1»))) relinkLoop)))

abbrev splitS : statement :=
  (.Ssequence
    (sk
      (.Sifthenelse
        (.Ebinop .Oeq (tv dense.id.«bmin») (tv dense.id.«bmax») tint)
        (.Ssequence
          (sk (mashS (.Ebinop .Oadd (tv dense.id.«bmin») (tv dense.id.«cell1») tint)))
          (.Ssequence
            (sk (.Sassign (ix dense.id.«count» (tv dense.id.«cell1»)) (tv dense.id.«next»)))
            (.Ssequence (sk (.Sset dense.id.«prev» (tv dense.id.«cell1»))) .Scontinue)))
        .Sskip))
    (.Ssequence
      (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«bmin»))) zeroLoop)
      (.Ssequence
        (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«cell1»))) fillLoop)
        (.Ssequence
          (sk (.Sset dense.id.«c1» (tv dense.id.«cell1»)))
          (.Ssequence
            (sk (.Sset dense.id.«maxcell» (.Eunop .Oneg (ci 1 tint) tint)))
            (.Ssequence
              (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«bmin»))) scanLoop)
              (.Ssequence
                (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«cell1»))) placeLoop)
                (.Ssequence
                  (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«cell1»))) copyLoop)
                  (.Ssequence (sk fixS) tailS)))))))))

abbrev cellBody : statement :=
  (.Ssequence
    (sk (.Sset dense.id.«bmin» (.Ebinop .Oadd (tv dense.id.«n») (ci 1 tint) tint)))
    (.Ssequence
      (sk (.Sset dense.id.«bmax» (ci 0 tint)))
      (.Ssequence (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«cell1»))) membersLoop) splitS)))

abbrev cellsLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv dense.id.«cell1») (tv dense.id.«n») tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset dense.id.«next» (ix dense.id.«count» (tv dense.id.«cell1»))))
        (.Ssequence
          (sk (.Sset dense.id.«cell2» (ix dense.id.«posp» (tv dense.id.«cell1»))))
          (.Ssequence
            (sk
              (.Sifthenelse
                (.Ebinop .Oeq (tv dense.id.«cell1») (tv dense.id.«cell2») tint)
                (.Ssequence
                  (sk
                    (.Sifthenelse
                      (.Ebinop .One (tv dense.id.«cell1») (ci 0 tint) tint)
                      (sk (.Sassign (ix dense.id.«count» (tv dense.id.«prev»)) (tv dense.id.«next»)))
                      .Sskip))
                  .Scontinue)
                .Sskip))
            cellBody))))
    (sk (.Sset dense.id.«cell1» (tv dense.id.«next»))))

abbrev body : statement :=
  (.Ssequence
    (sk (.Sset dense.id.«g» (fld dense.id.«g» (tptr tulong))))
    (.Ssequence
      (sk (.Sset dense.id.«lab» (fld dense.id.«lab» (tptr tint))))
      (.Ssequence
        (sk (.Sset dense.id.«ptn» (fld dense.id.«ptn» (tptr tint))))
        (.Ssequence
          (sk (.Sset dense.id.«numcells» (fld dense.id.«numcells» (tptr tint))))
          (.Ssequence
            (sk (.Sset dense.id.«count» (fld dense.id.«count» (tptr tint))))
            (.Ssequence
              (sk (.Sset dense.id.«active» (fld dense.id.«active» (tptr tulong))))
              (.Ssequence
                (sk (.Sset dense.id.«workset__1» (fld dense.id.«workset» (tptr tulong))))
                (.Ssequence
                  (sk (.Sset dense.id.«bucket__1» (fld dense.id.«bucket» (tptr tint))))
                  (.Ssequence
                    (sk (.Sset dense.id.«workperm__1» (fld dense.id.«workperm» (tptr tint))))
                    (.Ssequence
                      (sk (.Sset dense.id.«level» (fld dense.id.«level» tint)))
                      (.Ssequence
                        (sk (.Sset dense.id.«m» (fld dense.id.«m» tint)))
                        (.Ssequence
                          (sk (.Sset dense.id.«n» (fld dense.id.«n» tint)))
                          (.Ssequence
                            (sk (.Sset dense.id.«wlo» (fld dense.id.«wlo» tint)))
                            (.Ssequence
                              (sk (.Sset dense.id.«wn» (fld dense.id.«wn» tint)))
                              (.Ssequence
                                (sk (.Sset dense.id.«hint» (fld dense.id.«hint» tint)))
                                (.Ssequence
                                  (sk (.Sset dense.id.«maxpos» (fld dense.id.«maxpos» tint)))
                                  (.Ssequence
                                    (sk (.Sset dense.id.«longcode» (fld dense.id.«longcode» tlong)))
                                    (.Ssequence
                                      (sk
                                        (.Sset dense.id.«posp»
                                          (.Ebinop .Oadd
                                            (pi dense.id.«bucket__1»)
                                            (.Ebinop .Oadd (tv dense.id.«n») (ci 2 tint) tint)
                                            (tptr tint))))
                                      (.Ssequence
                                        (sk (.Sset dense.id.«prev» (ci 0 tint)))
                                        (.Ssequence
                                          (.Ssequence (sk (.Sset dense.id.«cell1» (ci 0 tint))) cellsLoop)
                                          (.Ssequence
                                            (sk (.Sassign (fld dense.id.«hint» tint) (tv dense.id.«hint»)))
                                            (.Ssequence
                                              (sk
                                                (.Sassign (fld dense.id.«maxpos» tint) (tv dense.id.«maxpos»)))
                                              (sk (.Sreturn (some (.Etempvar dense.id.«longcode» tlong))))))))))))))))))))))))))

kernel_rfl body_eq : dense.body.refine_cells = body

end NautyVerified.Proofs.RefineCells
