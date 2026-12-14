import NautyVerified.Proofs.Set.Bit
import NautyVerified.Proofs.Alloc.Dyn

/-!
# `refine`, factored

The Clight of nauty's general `refine` (naugraph.c, `MAXM != 1`), in named
pieces; `body_eq` pins it to `dense.body.refine`. The pieces were cut out of
the printed body by `scripts/factor_clight.py` with `scripts/factor/refine.py`.

- `guard`: `*numcells < n` and the choice of `split1` (the hint, else the
  next active position after it, else the least active position);
- `step`: `DELELEMENT(active, split1)`, `split2`, the code, then `trivial` or
  `nontrivial`;
- `trivial`: the call of `refine_trivial`, the pass over all cells for a singleton
  splitter, outlined (its body is `Trivial.trivialG`), and the unpacking of its result;
- `nontrivial`: the splitter's vertex set (`fillWS`), then the pass over all
  cells (`cellLoopN`, `cellN`): neighbour counts (`countRest`), the window scan
  (`scanLoop`), the counting-sort placement (`placeLoop`, `copyLoop`) and the
  active-set fix (`fixN`);
- `finish`: the final code.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk pv setWord bitOf isElement addElementB delElementB)
open NautyVerified.Proofs.Alloc (dynalloc1)

abbrev tv (x : Common.AST.ident) : expr := .Etempvar x tint
abbrev pi (x : Common.AST.ident) : expr := .Etempvar x (tptr tint)

/-- `p[a]` for an `int *` temporary `p`. -/
abbrev ix (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (pi p) a (tptr tint)) tint

/-- `(long)(s[SETWD(a)] << SETBT(a)) < 0`: `ISELEMENT(s, a)` with the bit shifted to the sign. -/
abbrev inRowE (s : Common.AST.ident) (a : expr) : expr :=
  .Ebinop .Olt (.Ecast (.Ebinop .Oshl (setWord s a) (.Ebinop .Oand a (ci 63 tint) tint) tulong) tlong)
    (ci 0 tint) tint

/-- The trivial-splitter partition loop
`for (;;) { if (inRow(gptr, labc1)) { if (++c1 > c2) break; labc1 = lab[c1]; }
else { i = lab[c2]; lab[c1] = i; lab[c2] = labc1; labc1 = i; if (--c2 < c1) break; } }`,
with SimplExpr's temporaries `t1` (for `++c1`) and `t2` (for `--c2`). -/
abbrev swapLoopT (t1 t2 : Common.AST.ident) : statement :=
  .Sloop
    (.Ssequence (sk .Sskip)
      (sk
        (.Sifthenelse (inRowE dense.id.«gptr» (tv dense.id.«labc1»))
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (sk (.Sset t1 (.Ecast (.Ebinop .Oadd (tv dense.id.«c1») (ci 1 tint) tint) tint)))
                (.Sset dense.id.«c1» (tv t1)))
              (.Sifthenelse (.Ebinop .Ogt (tv t1) (tv dense.id.«c2») tint) .Sbreak .Sskip))
            (sk (.Sset dense.id.«labc1» (ix dense.id.«lab» (tv dense.id.«c1»)))))
          (.Ssequence
            (sk (.Sset dense.id.«i» (ix dense.id.«lab» (tv dense.id.«c2»))))
            (.Ssequence
              (sk (.Sassign (ix dense.id.«lab» (tv dense.id.«c1»)) (tv dense.id.«i»)))
              (.Ssequence
                (sk (.Sassign (ix dense.id.«lab» (tv dense.id.«c2»)) (tv dense.id.«labc1»)))
                (.Ssequence
                  (sk (.Sset dense.id.«labc1» (tv dense.id.«i»)))
                  (.Ssequence
                    (.Ssequence
                      (sk (.Sset t2 (.Ecast (.Ebinop .Osub (tv dense.id.«c2») (ci 1 tint) tint) tint)))
                      (.Sset dense.id.«c2» (tv t2)))
                    (.Sifthenelse (.Ebinop .Olt (tv t2) (tv dense.id.«c1») tint) .Sbreak .Sskip)))))))))
    .Sskip

/-- `p[a]` for an `int *` global `p`. -/
abbrev gix (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Evar p (tptr tint)) a (tptr tint)) tint

/-- `longcode = MASH(longcode, e)`. -/
abbrev mash (e : expr) : statement :=
  .Sset dense.id.«longcode» (.Ebinop .Oand (.Ebinop .Oadd (.Ebinop .Oxor
    (.Etempvar dense.id.«longcode» tlong) (ci 27421 tint) tlong) e tlong) (ci 32767 tint) tlong)

/-- `for (x = y; ptn[x] > level; ++x) {}` -/
abbrev scanEnd (x y : Common.AST.ident) : statement :=
  .Ssequence (sk (.Sset x (tv y)))
    (.Sloop
      (.Ssequence
        (sk (.Sifthenelse (.Ebinop .Ogt (ix dense.id.«ptn» (tv x)) (tv dense.id.«level») tint)
          .Sskip .Sbreak))
        .Sskip)
      (sk (.Sset x (.Ebinop .Oadd (tv x) (ci 1 tint) tint))))

/-- `posp[i] = v`: the end of the cell starting at `i`, kept in `bucket`'s upper half. -/
abbrev pospStore (i v : expr) : statement := .Sassign (ix dense.id.«posp» i) v

/-- `y = posp[x]`: the end of the cell starting at `x`. -/
abbrev pospLoad (y x : Common.AST.ident) : statement := .Sset y (ix dense.id.«posp» (tv x))

/-- `bucket + (n + 2)`. -/
abbrev pospE : expr :=
  .Ebinop .Oadd (.Evar dense.id.«naugraph:bucket» (tptr tint))
    (.Ebinop .Oadd (tv dense.id.«n») (ci 2 tint) tint) (tptr tint)

/-- `bytecount[x >> k & 0xFF]`. -/
abbrev byteAt (k : Int) : expr :=
  .Ederef (.Ebinop .Oadd (.Evar dense.id.«naugraph:bytecount» (tarray tint 256))
    (.Ebinop .Oand (.Ebinop .Oshr (.Etempvar dense.id.«x» tulong) (ci k tint) tulong)
      (ci 255 tint) tulong) (tptr tint)) tint

/-- `bytecount[x & 0xFF]`. -/
abbrev byte0 : expr :=
  .Ederef (.Ebinop .Oadd (.Evar dense.id.«naugraph:bytecount» (tarray tint 256))
    (.Ebinop .Oand (.Etempvar dense.id.«x» tulong) (ci 255 tint) tulong) (tptr tint)) tint

/-- `POPCOUNT(x)` from the `bytecount` table. -/
abbrev popcount : expr :=
  .Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd
    (.Ebinop .Oadd (byteAt 56) (byteAt 48) tint) (byteAt 40) tint) (byteAt 32) tint)
    (byteAt 24) tint) (byteAt 16) tint) (byteAt 8) tint) byte0 tint

/-- `do { x &= x - 1; ++cnt; } while (x != 0);`: adds `popCount x` to `cnt` for `x ≠ 0`. -/
abbrev clearLoop : statement :=
  .Sloop
    (.Ssequence
      (sk (.Sset dense.id.«x» (.Ebinop .Oand (.Etempvar dense.id.«x» tulong)
        (.Ebinop .Osub (.Etempvar dense.id.«x» tulong) (ci 1 tint) tulong) tulong)))
      (sk (.Sset dense.id.«cnt» (.Ebinop .Oadd (tv dense.id.«cnt») (ci 1 tint) tint))))
    (sk (.Sifthenelse (.Ebinop .One (.Etempvar dense.id.«x» tulong) (ci 0 tint) tint) .Sskip .Sbreak))

/-- `for (c1 = w; --c1 >= 0;) if ((x = *set1++ & *set2++) != 0)
do { x &= x - 1; ++cnt; } while (x != 0);` over `w` words, with SimplExpr's temporaries
`a b c d`. -/
abbrev popLoopG (w a b c d : Common.AST.ident) : statement :=
  .Ssequence (sk (.Sset dense.id.«c1» (tv w)))
    (.Sloop
      (.Ssequence
        (.Ssequence
          (.Ssequence (sk (.Sset a (.Ecast (.Ebinop .Osub (tv dense.id.«c1») (ci 1 tint) tint) tint)))
            (.Sset dense.id.«c1» (tv a)))
          (.Sifthenelse (.Ebinop .Oge (tv a) (ci 0 tint) tint) .Sskip .Sbreak))
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset b (pv dense.id.«set1»)))
                    (.Sset dense.id.«set1» (.Ebinop .Oadd (pv b) (ci 1 tint) (tptr tulong))))
                  (.Sset c (pv dense.id.«set2»)))
                (.Sset dense.id.«set2» (.Ebinop .Oadd (pv c) (ci 1 tint) (tptr tulong))))
              (.Sset d (.Ecast (.Ebinop .Oand (.Ederef (pv b) tulong) (.Ederef (pv c) tulong) tulong)
                tulong)))
            (.Sset dense.id.«x» (.Etempvar d tulong)))
          (.Sifthenelse (.Ebinop .One (.Etempvar d tulong) (ci 0 tint) tint)
            clearLoop .Sskip)))
      .Sskip)

/-- The word loop over all `m` words of a set. -/
abbrev popLoop (a b c d : Common.AST.ident) : statement := popLoopG dense.id.«m» a b c d

/-- `p + wlo`: the first word of the splitter's window. -/
abbrev winPtr (p : expr) : expr := .Ebinop .Oadd p (tv dense.id.«wlo») (tptr tulong)

/-- `workset[e] == 0`. -/
abbrev wsZero (e : expr) : expr :=
  .Ebinop .Oeq (.Ederef (.Ebinop .Oadd (.Evar dense.id.«naugraph:workset» (tptr tulong)) e (tptr tulong)) tulong)
    (ci 0 tint) tint

/-- `for (wlo = 0; workset[wlo] == 0; ++wlo) {}` -/
abbrev scanLo : statement :=
  .Ssequence (sk (.Sset dense.id.«wlo» (ci 0 tint)))
    (.Sloop (.Ssequence (sk (.Sifthenelse (wsZero (tv dense.id.«wlo»)) .Sskip .Sbreak)) .Sskip)
      (sk (.Sset dense.id.«wlo» (.Ebinop .Oadd (tv dense.id.«wlo») (ci 1 tint) tint))))

/-- `for (wn = m; workset[wn-1] == 0; --wn) {}` -/
abbrev scanHi : statement :=
  .Ssequence (sk (.Sset dense.id.«wn» (tv dense.id.«m»)))
    (.Sloop
      (.Ssequence
        (sk (.Sifthenelse (wsZero (.Ebinop .Osub (tv dense.id.«wn») (ci 1 tint) tint)) .Sskip .Sbreak))
        .Sskip)
      (sk (.Sset dense.id.«wn» (.Ebinop .Osub (tv dense.id.«wn») (ci 1 tint) tint))))

/-- The splitter's word window `[wlo, wlo + wn)`, then `rest`:
`for (wlo = 0; …) {} for (wn = m; …) {} wn -= wlo;` -/
abbrev windowThen (rest : statement) : statement :=
  .Ssequence scanLo
    (.Ssequence scanHi
      (.Ssequence (sk (.Sset dense.id.«wn» (.Ebinop .Osub (tv dense.id.«wn») (tv dense.id.«wlo») tint))) rest))

abbrev guard : statement :=
  (.Ssequence
    (sk
      (.Sifthenelse
        (.Ebinop .Olt (.Ederef (pi dense.id.«numcells») tint) (tv dense.id.«n») tint)
        (.Ssequence
          (.Ssequence
            (sk (.Sset dense.id.«split1» (tv dense.id.«hint»)))
            (.Sifthenelse
              (isElement dense.id.«active» dense.id.«naugraph:bit» (tv dense.id.«split1»))
              (.Sset (idOf 710) (ci 1 tint))
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk
                      (.Scall
                        (some (idOf 711))
                        (.Evar dense.id.«nextelement» (tfun [(tptr tulong), tint, tint] tint))
                        [(pv dense.id.«active»), (tv dense.id.«m»), (tv dense.id.«split1»)]))
                    (.Sset (idOf 712) (.Ecast (tv (idOf 711)) tint)))
                  (.Sset dense.id.«split1» (tv (idOf 712))))
                (.Sset (idOf 710) (.Ecast (.Ebinop .Oge (tv (idOf 712)) (ci 0 tint) tint) tbool)))))
          (.Sifthenelse
            (tv (idOf 710))
            (sk (.Sset (idOf 709) (.Ecast (ci 1 tint) tbool)))
            (.Ssequence
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk
                      (.Scall
                        (some (idOf 713))
                        (.Evar dense.id.«nextelement» (tfun [(tptr tulong), tint, tint] tint))
                        [(pv dense.id.«active»), (tv dense.id.«m»), (.Eunop .Oneg (ci 1 tint) tint)]))
                    (.Sset (idOf 714) (.Ecast (tv (idOf 713)) tint)))
                  (.Sset dense.id.«split1» (tv (idOf 714))))
                (.Sset (idOf 709) (.Ecast (.Ebinop .Oge (tv (idOf 714)) (ci 0 tint) tint) tbool)))
              (.Sset (idOf 709) (.Ecast (tv (idOf 709)) tbool)))))
        (.Sset (idOf 709) (ci 0 tint))))
    (.Sifthenelse (tv (idOf 709)) .Sskip .Sbreak))

/-- The argument types of the outlined trivial pass `refine_trivial`. -/
abbrev trivialArgTys : List type :=
  [tptr tulong, tptr tint, tptr tint, tint, tptr tint, tptr tint, tptr tulong, tptr tint, tint, tint,
   tint, tlong, tint, tint]

/-- `refine_trivial(g,lab,ptn,level,numcells,count,active,code,M,n,split1,longcode,hint,maxpos)`
into SimplExpr's temporary `(idOf 715)`. -/
abbrev trivialCall : statement :=
  .Scall (some (idOf 715))
    (.Evar dense.id.«naugraph:refine_trivial» (tfun trivialArgTys tlong))
    [.Etempvar dense.id.«g» (tptr tulong), .Etempvar dense.id.«lab» (tptr tint),
     .Etempvar dense.id.«ptn» (tptr tint), tv dense.id.«level»,
     .Etempvar dense.id.«numcells» (tptr tint), .Etempvar dense.id.«count» (tptr tint),
     .Etempvar dense.id.«active» (tptr tulong), .Etempvar dense.id.«code» (tptr tint),
     tv dense.id.«m», tv dense.id.«n», tv dense.id.«split1», .Etempvar dense.id.«longcode» tlong,
     tv dense.id.«hint», tv dense.id.«maxpos»]

/-- The trivial-splitter pass, outlined: `packed = refine_trivial(…); hint = packed / 32768;
longcode = packed % 32768;` The callee's body is `Trivial.trivialG D0 (idOf 704) (idOf 703)`. -/
abbrev trivial : statement :=
  (.Ssequence
    (.Ssequence (sk trivialCall) (.Sset dense.id.«packed» (.Etempvar (idOf 715) tlong)))
    (.Ssequence
      (sk (.Sset dense.id.«hint»
        (.Ecast (.Ebinop .Odiv (.Etempvar dense.id.«packed» tlong) (ci 32768 tint) tlong) tint)))
      (sk (.Sset dense.id.«longcode»
        (.Ebinop .Omod (.Etempvar dense.id.«packed» tlong) (ci 32768 tint) tlong)))))

abbrev fillWS : statement :=
  (.Ssequence
    (sk (.Sset dense.id.«i» (tv dense.id.«split1»)))
    (.Sloop
      (.Ssequence
        (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«split2») tint) .Sskip .Sbreak))
        (sk
          (.Sassign
            (.Ederef
              (.Ebinop .Oadd
                (.Evar dense.id.«naugraph:workset» (tptr tulong))
                (.Ebinop .Oshr (ix dense.id.«lab» (tv dense.id.«i»)) (ci 6 tint) tint)
                (tptr tulong))
              tulong)
            (.Ebinop .Oor
              (.Ederef
                (.Ebinop .Oadd
                  (.Evar dense.id.«naugraph:workset» (tptr tulong))
                  (.Ebinop .Oshr (ix dense.id.«lab» (tv dense.id.«i»)) (ci 6 tint) tint)
                  (tptr tulong))
                tulong)
              (bitOf dense.id.«naugraph:bit» (ix dense.id.«lab» (tv dense.id.«i»)))
              tulong))))
      (sk (.Sset dense.id.«i» (.Ebinop .Oadd (tv dense.id.«i») (ci 1 tint) tint)))))

abbrev countRest : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (.Ssequence
          (sk (.Sset (idOf 723) (.Ecast (.Ebinop .Oadd (tv dense.id.«i») (ci 1 tint) tint) tint)))
          (.Sset dense.id.«i» (tv (idOf 723))))
        (.Sifthenelse (.Ebinop .Ole (tv (idOf 723)) (tv dense.id.«cell2») tint) .Sskip .Sbreak))
      (.Ssequence (sk (.Sset dense.id.«cnt» (ci 0 tint)))
(.Ssequence (sk (.Sifthenelse (.Ebinop .Oeq (tv dense.id.«split2») (.Ebinop .Oadd (tv dense.id.«split1») (ci 1 tint) tint) tint)
(.Ssequence (sk (.Sset dense.id.«set2» (.Ebinop .Oadd (.Ecast (pv dense.id.«g») (tptr tulong)) (.Ebinop .Omul (tv dense.id.«m») (.Ecast (ix dense.id.«lab» (tv dense.id.«i»)) tulong) tulong) (tptr tulong))))
 (.Ssequence (sk (.Sifthenelse (isElement dense.id.«set2» dense.id.«naugraph:bit» (tv dense.id.«v1»)) (sk (.Sset dense.id.«cnt» (.Ebinop .Oadd (tv dense.id.«cnt») (ci 1 tint) tint))) .Sskip))
 (sk (.Sifthenelse (.Ebinop .One (tv dense.id.«v2») (tv dense.id.«v1») tint)
   (sk (.Sifthenelse (isElement dense.id.«set2» dense.id.«naugraph:bit» (tv dense.id.«v2»)) (sk (.Sset dense.id.«cnt» (.Ebinop .Oadd (tv dense.id.«cnt») (ci 1 tint) tint))) .Sskip)) .Sskip))))
(.Ssequence (sk (.Sset dense.id.«set1» (winPtr (.Evar dense.id.«naugraph:workset» (tptr tulong))))) (.Ssequence (sk
            (.Sset dense.id.«set2»
              (winPtr (.Ebinop .Oadd
                (.Ecast (pv dense.id.«g») (tptr tulong))
                (.Ebinop .Omul (tv dense.id.«m») (.Ecast (ix dense.id.«lab» (tv dense.id.«i»)) tulong) tulong)
                (tptr tulong))))) (popLoopG dense.id.«wn» (idOf 724) (idOf 725) (idOf 726) (idOf 727))))))
(.Ssequence
                (.Sloop
                  (.Ssequence
                    (sk
                      (.Sifthenelse (.Ebinop .Ogt (tv dense.id.«bmin») (tv dense.id.«cnt») tint) .Sskip .Sbreak))
                    (.Ssequence
                      (.Ssequence
                        (sk
                          (.Sset
                            (idOf 728)
                            (.Ecast (.Ebinop .Osub (tv dense.id.«bmin») (ci 1 tint) tint) tint)))
                        (.Sset dense.id.«bmin» (tv (idOf 728))))
                      (.Sassign (gix dense.id.«naugraph:bucket» (tv (idOf 728))) (ci 0 tint))))
                  .Sskip)
                (.Ssequence
                  (.Sloop
                    (.Ssequence
                      (sk
                        (.Sifthenelse
                          (.Ebinop .Olt (tv dense.id.«bmax») (tv dense.id.«cnt») tint)
                          .Sskip
                          .Sbreak))
                      (.Ssequence
                        (.Ssequence
                          (sk
                            (.Sset
                              (idOf 729)
                              (.Ecast (.Ebinop .Oadd (tv dense.id.«bmax») (ci 1 tint) tint) tint)))
                          (.Sset dense.id.«bmax» (tv (idOf 729))))
                        (.Sassign (gix dense.id.«naugraph:bucket» (tv (idOf 729))) (ci 0 tint))))
                    .Sskip)
                  (.Ssequence
                    (sk
                      (.Sassign
                        (gix dense.id.«naugraph:bucket» (tv dense.id.«cnt»))
                        (.Ebinop .Oadd (gix dense.id.«naugraph:bucket» (tv dense.id.«cnt»)) (ci 1 tint) tint)))
                    (sk (.Sassign (ix dense.id.«count» (tv dense.id.«i»)) (tv dense.id.«cnt»)))))))))
    .Sskip)

abbrev scanLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«bmax») tint) .Sskip .Sbreak))
      (sk
        (.Sifthenelse
          (gix dense.id.«naugraph:bucket» (tv dense.id.«i»))
          (.Ssequence
            (sk
              (.Sset dense.id.«c2»
                (.Ebinop .Oadd (tv dense.id.«c1») (gix dense.id.«naugraph:bucket» (tv dense.id.«i»)) tint)))
            (.Ssequence
              (sk (.Sassign (gix dense.id.«naugraph:bucket» (tv dense.id.«i»)) (tv dense.id.«c1»)))
              (.Ssequence
                (sk (mash (.Ebinop .Oadd (tv dense.id.«i») (tv dense.id.«c1») tint)))
                (.Ssequence
                  (sk
                    (.Sifthenelse
                      (.Ebinop .Ogt
                        (.Ebinop .Osub (tv dense.id.«c2») (tv dense.id.«c1») tint)
                        (tv dense.id.«maxcell»)
                        tint)
                      (.Ssequence
                        (sk (.Sset dense.id.«maxcell» (.Ebinop .Osub (tv dense.id.«c2») (tv dense.id.«c1») tint)))
                        (sk (.Sset dense.id.«maxpos» (tv dense.id.«c1»))))
                      .Sskip))
                  (.Ssequence
                    (sk
                      (.Sifthenelse
                        (.Ebinop .One (tv dense.id.«c1») (tv dense.id.«cell1») tint)
                        (.Ssequence
                          (addElementB dense.id.«active» dense.id.«naugraph:bit» (tv dense.id.«c1»))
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
                      (.Ssequence (sk (pospStore (tv dense.id.«c1»)
                          (.Ebinop .Osub (tv dense.id.«c2») (ci 1 tint) tint)))
                        (sk (.Sset dense.id.«c1» (tv dense.id.«c2»))))))))))
          .Sskip)))
    (sk (.Sset dense.id.«i» (.Ebinop .Oadd (tv dense.id.«i») (ci 1 tint) tint))))

abbrev placeLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«cell2») tint) .Sskip .Sbreak))
      (.Ssequence
        (.Ssequence
          (sk (.Sset (idOf 730) (gix dense.id.«naugraph:bucket» (ix dense.id.«count» (tv dense.id.«i»)))))
          (.Sassign
            (gix dense.id.«naugraph:bucket» (ix dense.id.«count» (tv dense.id.«i»)))
            (.Ebinop .Oadd (tv (idOf 730)) (ci 1 tint) tint)))
        (.Sassign (gix dense.id.«naugraph:workperm» (tv (idOf 730))) (ix dense.id.«lab» (tv dense.id.«i»)))))
    (sk (.Sset dense.id.«i» (.Ebinop .Oadd (tv dense.id.«i») (ci 1 tint) tint))))

abbrev copyLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«cell2») tint) .Sskip .Sbreak))
      (sk (.Sassign (ix dense.id.«lab» (tv dense.id.«i»)) (gix dense.id.«naugraph:workperm» (tv dense.id.«i»)))))
    (sk (.Sset dense.id.«i» (.Ebinop .Oadd (tv dense.id.«i») (ci 1 tint) tint))))

abbrev fixN : statement :=
  (.Sifthenelse
    (.Eunop .Onotbool (isElement dense.id.«active» dense.id.«naugraph:bit» (tv dense.id.«cell1»)) tint)
    (.Ssequence
      (addElementB dense.id.«active» dense.id.«naugraph:bit» (tv dense.id.«cell1»))
      (delElementB dense.id.«active» dense.id.«naugraph:bit» (tv dense.id.«maxpos»)))
    .Sskip)

abbrev splitN : statement :=
  (.Ssequence
    (sk
      (.Sifthenelse
        (.Ebinop .Oeq (tv dense.id.«bmin») (tv dense.id.«bmax») tint)
        (.Ssequence (sk (mash (.Ebinop .Oadd (tv dense.id.«bmin») (tv dense.id.«cell1») tint))) .Scontinue)
        .Sskip))
    (.Ssequence
      (sk (.Sset dense.id.«c1» (tv dense.id.«cell1»)))
      (.Ssequence
        (sk (.Sset dense.id.«maxcell» (.Eunop .Oneg (ci 1 tint) tint)))
        (.Ssequence
          (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«bmin»))) scanLoop)
          (.Ssequence
            (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«cell1»))) placeLoop)
            (.Ssequence (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«cell1»))) copyLoop) (sk fixN)))))))

abbrev cellN : statement :=
  (.Ssequence
    (sk (.Sset dense.id.«i» (tv dense.id.«cell1»)))
    (.Ssequence (sk (.Sset dense.id.«cnt» (ci 0 tint)))
(.Ssequence (sk (.Sifthenelse (.Ebinop .Oeq (tv dense.id.«split2») (.Ebinop .Oadd (tv dense.id.«split1») (ci 1 tint) tint) tint)
(.Ssequence (sk (.Sset dense.id.«set2» (.Ebinop .Oadd (.Ecast (pv dense.id.«g») (tptr tulong)) (.Ebinop .Omul (tv dense.id.«m») (.Ecast (ix dense.id.«lab» (tv dense.id.«i»)) tulong) tulong) (tptr tulong))))
 (.Ssequence (sk (.Sifthenelse (isElement dense.id.«set2» dense.id.«naugraph:bit» (tv dense.id.«v1»)) (sk (.Sset dense.id.«cnt» (.Ebinop .Oadd (tv dense.id.«cnt») (ci 1 tint) tint))) .Sskip))
 (sk (.Sifthenelse (.Ebinop .One (tv dense.id.«v2») (tv dense.id.«v1») tint)
   (sk (.Sifthenelse (isElement dense.id.«set2» dense.id.«naugraph:bit» (tv dense.id.«v2»)) (sk (.Sset dense.id.«cnt» (.Ebinop .Oadd (tv dense.id.«cnt») (ci 1 tint) tint))) .Sskip)) .Sskip))))
(.Ssequence (sk (.Sset dense.id.«set1» (winPtr (.Evar dense.id.«naugraph:workset» (tptr tulong))))) (.Ssequence (sk
          (.Sset dense.id.«set2»
            (winPtr (.Ebinop .Oadd
              (.Ecast (pv dense.id.«g») (tptr tulong))
              (.Ebinop .Omul (tv dense.id.«m») (.Ecast (ix dense.id.«lab» (tv dense.id.«i»)) tulong) tulong)
              (tptr tulong))))) (popLoopG dense.id.«wn» (idOf 717) (idOf 718) (idOf 719) (idOf 720))))))
(.Ssequence
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (.Ssequence
                      (sk (.Sset (idOf 721) (.Ecast (tv dense.id.«cnt») tint)))
                      (.Sset dense.id.«bmax» (tv (idOf 721))))
                    (.Sset (idOf 722) (.Ecast (tv (idOf 721)) tint)))
                  (.Sset dense.id.«bmin» (tv (idOf 722))))
                (.Sassign (ix dense.id.«count» (tv dense.id.«i»)) (tv (idOf 722))))
              (.Ssequence
                (sk (.Sassign (gix dense.id.«naugraph:bucket» (tv dense.id.«cnt»)) (ci 1 tint)))
                (.Ssequence countRest splitN))))))

abbrev cellLoopN : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv dense.id.«cell1») (tv dense.id.«n») tint) .Sskip .Sbreak))
      (.Ssequence
        (scanEnd dense.id.«cell2» dense.id.«cell1»)
        (.Ssequence
          (sk (.Sifthenelse (.Ebinop .Oeq (tv dense.id.«cell1») (tv dense.id.«cell2») tint) .Scontinue .Sskip))
          cellN)))
    (sk (.Sset dense.id.«cell1» (.Ebinop .Oadd (tv dense.id.«cell2») (ci 1 tint) tint))))

/-- `count[i] = v;` -/
abbrev cntStore (i v : expr) : statement := .Sassign (ix dense.id.«count» i) v

/-- The walk over the cells of `[x, …)` while `cond` that links each nonsingleton cell
other than the one starting at `base` after `prev`, with successor `nxt`: `refine`'s entry
builds the list with it, and the nontrivial pass re-links a split cell's fragments. -/
abbrev linkLoopG (x y : Common.AST.ident) (hd : statement → statement) (cond base nxt : expr) :
    statement :=
  .Sloop
    (.Ssequence (sk (.Sifthenelse cond .Sskip .Sbreak))
      (hd
        (sk (.Sifthenelse (.Ebinop .One (tv x) (tv y) tint)
          (sk (.Sifthenelse (.Ebinop .One (tv x) base tint)
            (.Ssequence (sk (cntStore (tv x) nxt))
              (.Ssequence (sk (cntStore (tv dense.id.«prev») (tv x)))
                (sk (.Sset dense.id.«prev» (tv x)))))
            .Sskip))
          .Sskip))))
    (sk (.Sset x (.Ebinop .Oadd (tv y) (ci 1 tint) tint)))

/-- The entry's walk finds each cell's end by scanning `ptn` and records it in `posp`. -/
abbrev entryHd (x y : Common.AST.ident) (r : statement) : statement :=
  .Ssequence (scanEnd y x) (.Ssequence (sk (pospStore (tv x) (tv y))) r)

/-- The re-link walk reads each fragment's end from `posp`. -/
abbrev relinkHd (x y : Common.AST.ident) (r : statement) : statement :=
  .Ssequence (sk (pospLoad y x)) r

/-- A singleton listed cell: unlink it unless it is cell `0`, and go on. -/
abbrev pruneG : statement :=
  sk (.Sifthenelse (.Ebinop .Oeq (tv dense.id.«cell1») (tv dense.id.«cell2») tint)
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .One (tv dense.id.«cell1») (ci 0 tint) tint)
        (sk (cntStore (tv dense.id.«prev») (tv dense.id.«next»)))
        .Sskip))
      .Scontinue)
    .Sskip)

/-- The nontrivial pass's walk over the listed cells. -/
abbrev cellLoopNL : statement :=
  .Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv dense.id.«cell1») (tv dense.id.«n») tint) .Sskip .Sbreak))
      (.Ssequence (sk (.Sset dense.id.«next» (ix dense.id.«count» (tv dense.id.«cell1»))))
        (.Ssequence (sk (pospLoad dense.id.«cell2» dense.id.«cell1»))
          (.Ssequence pruneG
            (.Ssequence (.Sloop cellN (sk .Sbreak))
              (.Ssequence (sk (cntStore (tv dense.id.«cell1») (tv dense.id.«next»)))
                (.Ssequence (sk (.Sset dense.id.«prev» (tv dense.id.«cell1»)))
                  (.Ssequence (sk (.Sset dense.id.«c1» (tv dense.id.«cell1»)))
                    (linkLoopG dense.id.«c1» dense.id.«c2» (relinkHd dense.id.«c1» dense.id.«c2»)
                      (.Ebinop .Ole (tv dense.id.«c1») (tv dense.id.«cell2») tint)
                      (tv dense.id.«cell1») (tv dense.id.«next»))))))))))
    (sk (.Sset dense.id.«cell1» (tv dense.id.«next»)))

/-- `refine`'s entry builds the list. -/
abbrev buildList (rest : statement) : statement :=
  .Ssequence (sk (cntStore (ci 0 tint) (tv dense.id.«n»)))
    (.Ssequence (sk (.Sset dense.id.«prev» (ci 0 tint)))
      (.Ssequence
        (.Ssequence (sk (.Sset dense.id.«cell1» (ci 0 tint)))
          (linkLoopG dense.id.«cell1» dense.id.«cell2» (entryHd dense.id.«cell1» dense.id.«cell2»)
            (.Ebinop .Olt (tv dense.id.«cell1») (tv dense.id.«n») tint) (ci 0 tint) (tv dense.id.«n»)))
        rest))

abbrev nontrivial : statement :=
  (.Ssequence
    (.Ssequence
      (sk
        (.Sset dense.id.«es_»
          (.Ebinop .Oadd
            (.Ecast (.Evar dense.id.«naugraph:workset» (tptr tulong)) (tptr tulong))
            (tv dense.id.«m»)
            (tptr tulong))))
      (.Sloop
        (.Ssequence
          (sk
            (.Sifthenelse
              (.Ebinop .Ogt
                (pv dense.id.«es_»)
                (.Ecast (.Evar dense.id.«naugraph:workset» (tptr tulong)) (tptr tulong))
                tint)
              .Sskip
              .Sbreak))
          (.Ssequence
            (.Ssequence
              (sk
                (.Sset
                  (idOf 716)
                  (.Ecast (.Ebinop .Osub (pv dense.id.«es_») (ci 1 tint) (tptr tulong)) (tptr tulong))))
              (.Sset dense.id.«es_» (pv (idOf 716))))
            (.Sassign (.Ederef (pv (idOf 716)) tulong) (ci 0 tint))))
        .Sskip))
    (.Ssequence fillWS
      (windowThen
        (.Ssequence (sk (.Sset dense.id.«v1» (ix dense.id.«lab» (tv dense.id.«split1»))))
        (.Ssequence (sk (.Sset dense.id.«v2» (ix dense.id.«lab» (tv dense.id.«split2»))))
        (.Ssequence
          (sk
            (mash
              (.Ebinop .Oadd (.Ebinop .Osub (tv dense.id.«split2») (tv dense.id.«split1») tint) (ci 1 tint) tint)))
          (.Ssequence (sk (.Sset dense.id.«prev» (ci 0 tint)))
            (.Ssequence (sk (.Sset dense.id.«cell1» (ci 0 tint))) cellLoopNL))))))))

abbrev step : statement :=
  (.Ssequence
    (delElementB dense.id.«active» dense.id.«naugraph:bit» (tv dense.id.«split1»))
    (.Ssequence
      (scanEnd dense.id.«split2» dense.id.«split1»)
      (.Ssequence
        (sk (mash (.Ebinop .Oadd (tv dense.id.«split1») (tv dense.id.«split2») tint)))
        (sk (.Sifthenelse (.Ebinop .Oeq (tv dense.id.«split1») (tv dense.id.«split2») tint) trivial nontrivial)))))

abbrev mainLoop : statement :=
  (.Sloop (.Ssequence guard step) .Sskip)

abbrev finish : statement :=
  (.Ssequence
    (sk (mash (.Ederef (pi dense.id.«numcells») tint)))
    (sk
      (.Sassign
        (.Ederef (pi dense.id.«code») tint)
        (.Ecast (.Ebinop .Omod (.Etempvar dense.id.«longcode» tlong) (ci 32767 tint) tlong) tint))))

abbrev body : statement :=
  (.Ssequence
    (dynalloc1 dense.id.«naugraph:workperm_sz» dense.id.«naugraph:workperm» tint
      (tv dense.id.«n»)
      (idOf 703)
      (idOf 704)
      dense.id.«naugraph:__stringlit_3»
      7)
    (.Ssequence
      (dynalloc1 dense.id.«naugraph:workset_sz» dense.id.«naugraph:workset» tulong
        (tv dense.id.«m»)
        (idOf 705)
        (idOf 706)
        dense.id.«naugraph:__stringlit_3»
        7)
      (.Ssequence
        (dynalloc1 dense.id.«naugraph:bucket_sz» dense.id.«naugraph:bucket» tint
          (.Ebinop .Oadd (.Ebinop .Omul (ci 2 tint) (tv dense.id.«n») tint) (ci 2 tint) tint)
          (idOf 707)
          (idOf 708)
          dense.id.«naugraph:__stringlit_3»
          7)
        (.Ssequence (sk (.Sset dense.id.«posp» pospE)) (buildList
          (.Ssequence
            (sk (.Sset dense.id.«longcode» (.Ecast (.Ederef (pi dense.id.«numcells») tint) tlong)))
            (.Ssequence
              (sk (.Sset dense.id.«split1» (.Eunop .Oneg (ci 1 tint) tint)))
              (.Ssequence
                (sk (.Sset dense.id.«hint» (ci 0 tint)))
                (.Ssequence (sk (.Sset dense.id.«maxpos» (ci 0 tint))) (.Ssequence mainLoop finish))))))))))

kernel_rfl body_eq : dense.body.refine = body

end NautyVerified.Proofs.Refine
