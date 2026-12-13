import NautyVerified.Proofs.Set.Bit
import NautyVerified.Proofs.Alloc.Dyn
import NautyVerified.Source.Sparse

/-!
# `refine_sg`, factored

The Clight of nausparse.c's `refine_sg`, in named pieces; `body_eq` pins it
to `sparse.body.refine_sg`. The pieces were cut out of the printed body by
`scripts/factor_clight.py` with `scripts/factor/refine_sg.py`. The main loop is
outlined into `refine_sg_pure` (`Proofs/Sparse/RefineSg`), called through the
struct `nv_sg_arg`.

- `queueLoop`: `ACTIVE[0..nactive-1]`, the active cell starts in ascending
  order (`nextelement`);
- `dist`: the test of the distance split (`level <= 2`, ...); when it holds,
  `startLoop` (`CELLSTART`, each vertex's cell start, `n` for singletons), the
  removal of the sole queue entry, `distvals` into `HITS` and `distLoop` over the
  cells (the first run `runD`, the three-way insertion `minD` and the installation
  of the fragments `installD`, with `startsD`, `fragLoopD` and `runLoopD`), then
  `nv_sg_arg.init = 0`; otherwise `nv_sg_arg.init = 1`;
- `tail`: the stores of the arguments into `nv_sg_arg`, `e0Fix` (a graph without
  edges passes the one-`int` `nv_sg_e0` as `e`, with `elen = 1`), `activeLoop` (each word of
  `active` stored back to itself, so it holds plain bytes), `callPure` (the call of
  `refine_sg_pure`), `copyBack` (`*numcells` and the two mark stamps from the
  struct) and the final code.
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk pv setWord bitOf isElement addElementB delElementB)
open NautyVerified.Proofs.Alloc (dynalloc1)

namespace id
abbrev «_1406» : Common.AST.ident := sparse.id.«_1406»
abbrev «active» : Common.AST.ident := sparse.id.«active»
abbrev «bigpos» : Common.AST.ident := sparse.id.«bigpos»
abbrev «bigsize» : Common.AST.ident := sparse.id.«bigsize»
abbrev «code» : Common.AST.ident := sparse.id.«code»
abbrev «d» : Common.AST.ident := sparse.id.«d»
abbrev «di» : Common.AST.ident := sparse.id.«di»
abbrev «distvals» : Common.AST.ident := sparse.id.«distvals»
abbrev «e» : Common.AST.ident := sparse.id.«e»
abbrev «g» : Common.AST.ident := sparse.id.«g»
abbrev «hitcells» : Common.AST.ident := sparse.id.«hitcells»
abbrev «i» : Common.AST.ident := sparse.id.«i»
abbrev «ii» : Common.AST.ident := sparse.id.«ii»
abbrev «ij» : Common.AST.ident := sparse.id.«ij»
abbrev «isplit» : Common.AST.ident := sparse.id.«isplit»
abbrev «j» : Common.AST.ident := sparse.id.«j»
abbrev «k» : Common.AST.ident := sparse.id.«k»
abbrev «l» : Common.AST.ident := sparse.id.«l»
abbrev «lab» : Common.AST.ident := sparse.id.«lab»
abbrev «level» : Common.AST.ident := sparse.id.«level»
abbrev «lj» : Common.AST.ident := sparse.id.«lj»
abbrev «longcode» : Common.AST.ident := sparse.id.«longcode»
abbrev «m» : Common.AST.ident := sparse.id.«m»
abbrev «n» : Common.AST.ident := sparse.id.«n»
abbrev «nactive» : Common.AST.ident := sparse.id.«nactive»
abbrev «nausparse:__stringlit_6» : Common.AST.ident := sparse.id.«nausparse:__stringlit_6»
abbrev «nausparse:bit» : Common.AST.ident := sparse.id.«nausparse:bit»
abbrev «nausparse:preparemarks1» : Common.AST.ident := sparse.id.«nausparse:preparemarks1»
abbrev «nausparse:preparemarks2» : Common.AST.ident := sparse.id.«nausparse:preparemarks2»
abbrev «nausparse:sortindirect» : Common.AST.ident := sparse.id.«nausparse:sortindirect»
abbrev «nausparse:sortints» : Common.AST.ident := sparse.id.«nausparse:sortints»
abbrev «nausparse:vmark1» : Common.AST.ident := sparse.id.«nausparse:vmark1»
abbrev «nausparse:vmark1_sz» : Common.AST.ident := sparse.id.«nausparse:vmark1_sz»
abbrev «nausparse:vmark1_val» : Common.AST.ident := sparse.id.«nausparse:vmark1_val»
abbrev «nausparse:vmark2» : Common.AST.ident := sparse.id.«nausparse:vmark2»
abbrev «nausparse:vmark2_sz» : Common.AST.ident := sparse.id.«nausparse:vmark2_sz»
abbrev «nausparse:vmark2_val» : Common.AST.ident := sparse.id.«nausparse:vmark2_val»
abbrev «nausparse:work1» : Common.AST.ident := sparse.id.«nausparse:work1»
abbrev «nausparse:work1_sz» : Common.AST.ident := sparse.id.«nausparse:work1_sz»
abbrev «nausparse:work2» : Common.AST.ident := sparse.id.«nausparse:work2»
abbrev «nausparse:work2_sz» : Common.AST.ident := sparse.id.«nausparse:work2_sz»
abbrev «nausparse:work3» : Common.AST.ident := sparse.id.«nausparse:work3»
abbrev «nausparse:work3_sz» : Common.AST.ident := sparse.id.«nausparse:work3_sz»
abbrev «nausparse:work4» : Common.AST.ident := sparse.id.«nausparse:work4»
abbrev «nausparse:work4_sz» : Common.AST.ident := sparse.id.«nausparse:work4_sz»
abbrev «nextelement» : Common.AST.ident := sparse.id.«nextelement»
abbrev «numcells» : Common.AST.ident := sparse.id.«numcells»
abbrev «ptn» : Common.AST.ident := sparse.id.«ptn»
abbrev «size» : Common.AST.ident := sparse.id.«size»
abbrev «splitv» : Common.AST.ident := sparse.id.«splitv»
abbrev «trivsplit» : Common.AST.ident := sparse.id.«trivsplit»
abbrev «v» : Common.AST.ident := sparse.id.«v»
abbrev «v1» : Common.AST.ident := sparse.id.«v1»
abbrev «v2» : Common.AST.ident := sparse.id.«v2»
abbrev «v3» : Common.AST.ident := sparse.id.«v3»
abbrev «vi» : Common.AST.ident := sparse.id.«vi»
abbrev «w1» : Common.AST.ident := sparse.id.«w1»
abbrev «w2» : Common.AST.ident := sparse.id.«w2»
abbrev «w3» : Common.AST.ident := sparse.id.«w3»
abbrev «nv_sg» : Common.AST.ident := sparse.id.«nv_sg»
abbrev «nausparse:nv_sg_arg» : Common.AST.ident := sparse.id.«nausparse:nv_sg_arg»
abbrev «nausparse:nv_sg_e0» : Common.AST.ident := sparse.id.«nausparse:nv_sg_e0»
abbrev «refine_sg_pure» : Common.AST.ident := sparse.id.«refine_sg_pure»
abbrev «init» : Common.AST.ident := sparse.id.«init»
abbrev «cst» : Common.AST.ident := sparse.id.«cst»
abbrev «act» : Common.AST.ident := sparse.id.«act»
abbrev «hits» : Common.AST.ident := sparse.id.«hits»
abbrev «hcl» : Common.AST.ident := sparse.id.«hcl»
abbrev «vm1» : Common.AST.ident := sparse.id.«vm1»
abbrev «vm2» : Common.AST.ident := sparse.id.«vm2»
abbrev «vm1sz» : Common.AST.ident := sparse.id.«vm1sz»
abbrev «vm2sz» : Common.AST.ident := sparse.id.«vm2sz»
abbrev «elen» : Common.AST.ident := sparse.id.«elen»
abbrev «nde» : Common.AST.ident := sparse.id.«nde»
abbrev «mv1» : Common.AST.ident := sparse.id.«mv1»
abbrev «mv2» : Common.AST.ident := sparse.id.«mv2»
end id

abbrev tv (x : Common.AST.ident) : expr := .Etempvar x tint
abbrev pi (x : Common.AST.ident) : expr := .Etempvar x (tptr tint)

/-- `p[a]` for an `int *` temporary `p`. -/
abbrev ix (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (pi p) a (tptr tint)) tint

/-- `p[a]` for an `int *` global `p`. -/
abbrev gix (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Evar p (tptr tint)) a (tptr tint)) tint

/-- `arr[a]` for a `short *` global `arr`. -/
abbrev mk (arr : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Evar arr (tptr tshort)) a (tptr tshort)) tshort

/-- `longcode = MASH(longcode, e)`. -/
abbrev mash (e : expr) : statement :=
  .Sset id.«longcode» (.Ebinop .Oand (.Ebinop .Oadd (.Ebinop .Oxor
    (.Etempvar id.«longcode» tlong) (ci 27421 tint) tlong) e tlong) (ci 32767 tint) tlong)

/-- `RESETMARKS` on the stamp `val`, capacity `sz` and array `arr`, with
temporaries `t` (the old stamp) and `ij` (the index). -/
abbrev resetmarks (val sz arr t ij : Common.AST.ident) : statement :=
  .Ssequence
    (.Ssequence
      (.Ssequence .Sskip (.Sset t (.Evar val tshort)))
      (.Sassign (.Evar val tshort) (.Ebinop .Oadd (.Etempvar t tshort) (ci 1 tint) tint)))
    (.Sifthenelse (.Ebinop .Oge (.Etempvar t tshort) (ci 32000 tint) tint)
      (.Ssequence
        (.Ssequence
          (.Ssequence .Sskip (.Sset ij (.Ecast (ci 0 tint) tulong)))
          (.Sloop
            (.Ssequence
              (.Ssequence .Sskip
                (.Sifthenelse (.Ebinop .Olt (.Etempvar ij tulong) (.Evar sz tulong) tint)
                  .Sskip .Sbreak))
              (.Ssequence .Sskip (.Sassign (mk arr (.Etempvar ij tulong)) (ci 0 tint))))
            (.Ssequence .Sskip (.Sset ij (.Ebinop .Oadd (.Etempvar ij tulong) (ci 1 tint) tulong)))))
        (.Ssequence .Sskip (.Sassign (.Evar val tshort) (ci 1 tint))))
      .Sskip)

/-- The field `f` of `nv_sg_arg`. -/
abbrev nvf (f : Common.AST.ident) (t : Cfrontend.Ctypes.type) : expr :=
  .Efield (.Evar id.«nausparse:nv_sg_arg» (Tstruct id.«nv_sg» noattr)) f t

abbrev queueLoop : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (.Ssequence
          (.Ssequence
            (sk
              (.Scall
                (some (idOf 711))
                (.Evar id.«nextelement» (tfun [(tptr tulong), tint, tint] tint))
                [(pv id.«active»), (tv id.«m»), (tv id.«i»)]))
            (.Sset (idOf 712) (.Ecast (tv (idOf 711)) tint)))
          (.Sset id.«i» (tv (idOf 712))))
        (.Sifthenelse (.Ebinop .Oge (tv (idOf 712)) (ci 0 tint) tint) .Sskip .Sbreak))
      (.Ssequence
        (.Ssequence
          (sk (.Sset (idOf 713) (tv id.«nactive»)))
          (.Sset id.«nactive» (.Ebinop .Oadd (tv (idOf 713)) (ci 1 tint) tint)))
        (.Sassign (gix id.«nausparse:work2» (tv (idOf 713))) (tv id.«i»))))
    .Sskip)

abbrev startLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv id.«i») (tv id.«n») tint) .Sskip .Sbreak))
      (sk
        (.Sifthenelse
          (.Ebinop .Ole (ix id.«ptn» (tv id.«i»)) (tv id.«level») tint)
          (.Ssequence
            (sk (.Sassign (gix id.«nausparse:work1» (ix id.«lab» (tv id.«i»))) (tv id.«n»)))
            (sk (.Sset id.«i» (.Ebinop .Oadd (tv id.«i») (ci 1 tint) tint))))
          (.Ssequence
            (sk (.Sset id.«j» (tv id.«i»)))
            (.Sloop
              (sk (.Sassign (gix id.«nausparse:work1» (ix id.«lab» (tv id.«i»))) (tv id.«j»)))
              (.Ssequence
                (.Ssequence
                  (sk (.Sset (idOf 714) (tv id.«i»)))
                  (.Sset id.«i» (.Ebinop .Oadd (tv (idOf 714)) (ci 1 tint) tint)))
                (.Sifthenelse
                  (.Ebinop .Ogt (ix id.«ptn» (tv (idOf 714))) (tv id.«level») tint)
                  .Sskip
                  .Sbreak)))))))
    .Sskip)

abbrev runD : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Ogt
              (ix id.«ptn» (.Ebinop .Osub (tv id.«v2») (ci 1 tint) tint))
              (tv id.«level»)
              tint)
            (sk
              (.Sset
                (idOf 716)
                (.Ecast
                  (.Ebinop .Oeq
                    (gix id.«nausparse:work3» (ix id.«lab» (tv id.«v2»)))
                    (tv id.«w1»)
                    tint)
                  tbool)))
            (.Sset (idOf 716) (ci 0 tint))))
        (.Sifthenelse (tv (idOf 716)) .Sskip .Sbreak))
      (sk (.Sset id.«v2» (.Ebinop .Oadd (tv id.«v2») (ci 1 tint) tint))))
    .Sskip)

abbrev minD : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sset id.«lj» (ix id.«lab» (tv id.«j»))))
      (.Ssequence
        (sk (.Sset id.«w3» (gix id.«nausparse:work3» (tv id.«lj»))))
        (sk
          (.Sifthenelse
            (.Ebinop .Oeq (tv id.«w3») (tv id.«w1») tint)
            (.Ssequence
              (sk (.Sassign (ix id.«lab» (tv id.«j»)) (ix id.«lab» (tv id.«v3»))))
              (.Ssequence
                (sk (.Sassign (ix id.«lab» (tv id.«v3»)) (ix id.«lab» (tv id.«v2»))))
                (.Ssequence
                  (sk (.Sassign (ix id.«lab» (tv id.«v2»)) (tv id.«lj»)))
                  (.Ssequence
                    (sk (.Sset id.«v2» (.Ebinop .Oadd (tv id.«v2») (ci 1 tint) tint)))
                    (sk (.Sset id.«v3» (.Ebinop .Oadd (tv id.«v3») (ci 1 tint) tint)))))))
            (sk
              (.Sifthenelse
                (.Ebinop .Oeq (tv id.«w3») (tv id.«w2») tint)
                (.Ssequence
                  (sk (.Sassign (ix id.«lab» (tv id.«j»)) (ix id.«lab» (tv id.«v3»))))
                  (.Ssequence
                    (sk (.Sassign (ix id.«lab» (tv id.«v3»)) (tv id.«lj»)))
                    (sk (.Sset id.«v3» (.Ebinop .Oadd (tv id.«v3») (ci 1 tint) tint)))))
                (sk
                  (.Sifthenelse
                    (.Ebinop .Olt (tv id.«w3») (tv id.«w1») tint)
                    (.Ssequence
                      (sk (.Sassign (ix id.«lab» (tv id.«j»)) (ix id.«lab» (tv id.«v2»))))
                      (.Ssequence
                        (sk (.Sassign (ix id.«lab» (tv id.«v2»)) (ix id.«lab» (tv id.«v1»))))
                        (.Ssequence
                          (sk (.Sassign (ix id.«lab» (tv id.«v1»)) (tv id.«lj»)))
                          (.Ssequence
                            (sk (.Sset id.«v3» (.Ebinop .Oadd (tv id.«v2») (ci 1 tint) tint)))
                            (.Ssequence
                              (sk (.Sset id.«v2» (.Ebinop .Oadd (tv id.«v1») (ci 1 tint) tint)))
                              (.Ssequence
                                (sk (.Sset id.«w2» (tv id.«w1»)))
                                (sk (.Sset id.«w1» (tv id.«w3»)))))))))
                    (sk
                      (.Sifthenelse
                        (.Ebinop .Olt (tv id.«w3») (tv id.«w2») tint)
                        (.Ssequence
                          (sk (.Sassign (ix id.«lab» (tv id.«j»)) (ix id.«lab» (tv id.«v2»))))
                          (.Ssequence
                            (sk (.Sassign (ix id.«lab» (tv id.«v2»)) (tv id.«lj»)))
                            (.Ssequence
                              (sk (.Sset id.«v3» (.Ebinop .Oadd (tv id.«v2») (ci 1 tint) tint)))
                              (sk (.Sset id.«w2» (tv id.«w3»))))))
                        .Sskip))))))))))
    (.Ssequence
      (.Ssequence
        (sk (.Sset (idOf 718) (tv id.«j»)))
        (.Sset id.«j» (.Ebinop .Oadd (tv (idOf 718)) (ci 1 tint) tint)))
      (.Sifthenelse
        (.Ebinop .Ogt (ix id.«ptn» (tv (idOf 718))) (tv id.«level») tint)
        .Sskip
        .Sbreak)))

abbrev startsD : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv id.«k») (tv id.«v3») tint) .Sskip .Sbreak))
      (sk (.Sassign (gix id.«nausparse:work1» (ix id.«lab» (tv id.«k»))) (tv id.«v2»))))
    (sk (.Sset id.«k» (.Ebinop .Oadd (tv id.«k») (ci 1 tint) tint))))

abbrev runLoopD : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Olt (tv id.«k») (.Ebinop .Osub (tv id.«j») (ci 1 tint) tint) tint)
            (sk
              (.Sset
                (idOf 724)
                (.Ecast
                  (.Ebinop .Oeq
                    (gix id.«nausparse:work3»
                      (ix id.«lab» (.Ebinop .Oadd (tv id.«k») (ci 1 tint) tint)))
                    (tv id.«w3»)
                    tint)
                  tbool)))
            (.Sset (idOf 724) (ci 0 tint))))
        (.Sifthenelse (tv (idOf 724)) .Sskip .Sbreak))
      (sk
        (.Sassign
          (gix id.«nausparse:work1» (ix id.«lab» (.Ebinop .Oadd (tv id.«k») (ci 1 tint) tint)))
          (tv id.«l»))))
    (sk (.Sset id.«k» (.Ebinop .Oadd (tv id.«k») (ci 1 tint) tint))))

abbrev fragLoopD : statement :=
  (.Sloop
    (.Ssequence
      (sk
        (.Sifthenelse
          (.Ebinop .Olt (tv id.«k») (.Ebinop .Osub (tv id.«j») (ci 1 tint) tint) tint)
          .Sskip
          .Sbreak))
      (.Ssequence
        (sk (.Sassign (ix id.«ptn» (tv id.«k»)) (tv id.«level»)))
        (.Ssequence
          (sk (mash (tv id.«k»)))
          (.Ssequence
            (sk
              (.Sassign
                (.Ederef (pi id.«numcells») tint)
                (.Ebinop .Oadd (.Ederef (pi id.«numcells») tint) (ci 1 tint) tint)))
            (.Ssequence
              (sk (.Sset id.«l» (.Ebinop .Oadd (tv id.«k») (ci 1 tint) tint)))
              (.Ssequence
                (addElementB id.«active» id.«nausparse:bit» (tv id.«l»))
                (.Ssequence
                  (.Ssequence
                    (.Ssequence
                      (sk (.Sset (idOf 723) (tv id.«nactive»)))
                      (.Sset id.«nactive» (.Ebinop .Oadd (tv (idOf 723)) (ci 1 tint) tint)))
                    (.Sassign (gix id.«nausparse:work2» (tv (idOf 723))) (tv id.«l»)))
                  (.Ssequence
                    (sk (.Sset id.«w3» (gix id.«nausparse:work3» (ix id.«lab» (tv id.«l»)))))
                    (.Ssequence
                      (.Ssequence (sk (.Sset id.«k» (tv id.«l»))) runLoopD)
                      (.Ssequence
                        (sk
                          (.Sset id.«size»
                            (.Ebinop .Oadd
                              (.Ebinop .Osub (tv id.«k») (tv id.«l») tint)
                              (ci 1 tint)
                              tint)))
                        (sk
                          (.Sifthenelse
                            (.Ebinop .Oeq (tv id.«size») (ci 1 tint) tint)
                            (sk
                              (.Sassign
                                (gix id.«nausparse:work1» (ix id.«lab» (tv id.«l»)))
                                (tv id.«n»)))
                            (.Ssequence
                              (sk
                                (.Sassign
                                  (gix id.«nausparse:work1» (ix id.«lab» (tv id.«l»)))
                                  (tv id.«l»)))
                              (sk
                                (.Sifthenelse
                                  (.Ebinop .Ogt (tv id.«size») (tv id.«bigsize») tint)
                                  (.Ssequence
                                    (sk (.Sset id.«bigsize» (tv id.«size»)))
                                    (sk
                                      (.Sset id.«bigpos»
                                        (.Ebinop .Osub (tv id.«nactive») (ci 1 tint) tint))))
                                  .Sskip)))))))))))))))
    .Sskip)

abbrev installD : statement :=
  (.Ssequence
    (sk (mash (tv id.«w2»)))
    (.Ssequence
      (sk (mash (tv id.«v2»)))
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .One (tv id.«j») (tv id.«v2») tint)
            (.Ssequence
              (sk
                (.Sifthenelse
                  (.Ebinop .Oeq (tv id.«v2») (.Ebinop .Oadd (tv id.«v1») (ci 1 tint) tint) tint)
                  (sk (.Sassign (gix id.«nausparse:work1» (ix id.«lab» (tv id.«v1»))) (tv id.«n»)))
                  .Sskip))
              (.Ssequence
                (sk
                  (.Sifthenelse
                    (.Ebinop .Oeq (tv id.«v3») (.Ebinop .Oadd (tv id.«v2») (ci 1 tint) tint) tint)
                    (sk
                      (.Sassign (gix id.«nausparse:work1» (ix id.«lab» (tv id.«v2»))) (tv id.«n»)))
                    (.Ssequence (sk (.Sset id.«k» (tv id.«v2»))) startsD)))
                (.Ssequence
                  (sk
                    (.Sassign
                      (.Ederef (pi id.«numcells») tint)
                      (.Ebinop .Oadd (.Ederef (pi id.«numcells») tint) (ci 1 tint) tint)))
                  (.Ssequence
                    (sk
                      (.Sassign
                        (ix id.«ptn» (.Ebinop .Osub (tv id.«v2») (ci 1 tint) tint))
                        (tv id.«level»)))
                    (sk
                      (.Sifthenelse
                        (.Ebinop .Oeq (tv id.«j») (tv id.«v3») tint)
                        (.Ssequence
                          (sk
                            (.Sifthenelse
                              (.Ebinop .Ole
                                (.Ebinop .Osub (tv id.«v2») (tv id.«v1») tint)
                                (.Ebinop .Osub (tv id.«v3») (tv id.«v2») tint)
                                tint)
                              (sk
                                (.Sset
                                  (idOf 721)
                                  (.Ecast
                                    (.Eunop .Onotbool
                                      (isElement id.«active» id.«nausparse:bit» (tv id.«v1»))
                                      tint)
                                    tbool)))
                              (.Sset (idOf 721) (ci 0 tint))))
                          (.Sifthenelse
                            (tv (idOf 721))
                            (.Ssequence
                              (addElementB id.«active» id.«nausparse:bit» (tv id.«v1»))
                              (.Ssequence
                                (.Ssequence
                                  (sk (.Sset (idOf 719) (tv id.«nactive»)))
                                  (.Sset id.«nactive»
                                    (.Ebinop .Oadd (tv (idOf 719)) (ci 1 tint) tint)))
                                (.Sassign (gix id.«nausparse:work2» (tv (idOf 719))) (tv id.«v1»))))
                            (.Ssequence
                              (addElementB id.«active» id.«nausparse:bit» (tv id.«v2»))
                              (.Ssequence
                                (.Ssequence
                                  (sk (.Sset (idOf 720) (tv id.«nactive»)))
                                  (.Sset id.«nactive»
                                    (.Ebinop .Oadd (tv (idOf 720)) (ci 1 tint) tint)))
                                (.Sassign (gix id.«nausparse:work2» (tv (idOf 720))) (tv id.«v2»))))))
                        (.Ssequence
                          (sk
                            (.Scall none
                              (.Evar id.«nausparse:sortindirect»
                                (tfun [(tptr tint), (tptr tint), tint] Tvoid))
                              [(.Ebinop .Oadd (pi id.«lab») (tv id.«v3») (tptr tint)),
                               (.Evar id.«nausparse:work3» (tptr tint)),
                               (.Ebinop .Osub (tv id.«j») (tv id.«v3») tint)]))
                          (.Ssequence
                            (.Ssequence
                              (.Ssequence
                                (sk (.Sset (idOf 722) (tv id.«nactive»)))
                                (.Sset id.«nactive»
                                  (.Ebinop .Oadd (tv (idOf 722)) (ci 1 tint) tint)))
                              (.Sassign (gix id.«nausparse:work2» (tv (idOf 722))) (tv id.«v2»)))
                            (.Ssequence
                              (addElementB id.«active» id.«nausparse:bit» (tv id.«v2»))
                              (.Ssequence
                                (sk
                                  (.Sifthenelse
                                    (.Ebinop .Oge
                                      (.Ebinop .Osub (tv id.«v2») (tv id.«v1») tint)
                                      (.Ebinop .Osub (tv id.«v3») (tv id.«v2») tint)
                                      tint)
                                    (.Ssequence
                                      (sk (.Sset id.«bigpos» (.Eunop .Oneg (ci 1 tint) tint)))
                                      (sk
                                        (.Sset id.«bigsize»
                                          (.Ebinop .Osub (tv id.«v2») (tv id.«v1») tint))))
                                    (.Ssequence
                                      (sk
                                        (.Sset id.«bigpos»
                                          (.Ebinop .Osub (tv id.«nactive») (ci 1 tint) tint)))
                                      (sk
                                        (.Sset id.«bigsize»
                                          (.Ebinop .Osub (tv id.«v3») (tv id.«v2») tint))))))
                                (.Ssequence
                                  (.Ssequence
                                    (sk
                                      (.Sset id.«k» (.Ebinop .Osub (tv id.«v3») (ci 1 tint) tint)))
                                    fragLoopD)
                                  (.Ssequence
                                    (sk
                                      (.Sifthenelse
                                        (.Ebinop .Oge (tv id.«bigpos») (ci 0 tint) tint)
                                        (sk
                                          (.Sset
                                            (idOf 725)
                                            (.Ecast
                                              (.Eunop .Onotbool
                                                (isElement id.«active» id.«nausparse:bit»
                                                  (tv id.«v1»))
                                                tint)
                                              tbool)))
                                        (.Sset (idOf 725) (ci 0 tint))))
                                    (.Sifthenelse
                                      (tv (idOf 725))
                                      (.Ssequence
                                        (sk (mash (tv id.«bigpos»)))
                                        (.Ssequence
                                          (delElementB id.«active» id.«nausparse:bit»
                                            (gix id.«nausparse:work2» (tv id.«bigpos»)))
                                          (.Ssequence
                                            (addElementB id.«active» id.«nausparse:bit»
                                              (tv id.«v1»))
                                            (sk
                                              (.Sassign
                                                (gix id.«nausparse:work2» (tv id.«bigpos»))
                                                (tv id.«v1»))))))
                                      .Sskip)))))))))))))
            .Sskip))
        (sk (.Sset id.«v1» (tv id.«j»))))))

abbrev distLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv id.«v1») (tv id.«n») tint) .Sskip .Sbreak))
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Ole (ix id.«ptn» (tv id.«v1»)) (tv id.«level») tint)
            (.Ssequence
              (sk (.Sset id.«v1» (.Ebinop .Oadd (tv id.«v1») (ci 1 tint) tint)))
              .Scontinue)
            .Sskip))
        (.Ssequence
          (sk (mash (tv id.«v1»)))
          (.Ssequence
            (sk (.Sset id.«w1» (gix id.«nausparse:work3» (ix id.«lab» (tv id.«v1»)))))
            (.Ssequence
              (sk (.Sset id.«v2» (.Ebinop .Oadd (tv id.«v1») (ci 1 tint) tint)))
              (.Ssequence runD
                (.Ssequence
                  (sk
                    (.Sifthenelse
                      (.Ebinop .Ole
                        (ix id.«ptn» (.Ebinop .Osub (tv id.«v2») (ci 1 tint) tint))
                        (tv id.«level»)
                        tint)
                      (.Ssequence (sk (.Sset id.«v1» (tv id.«v2»))) .Scontinue)
                      .Sskip))
                  (.Ssequence
                    (sk (.Sset id.«w2» (ci 2000000002 tint)))
                    (.Ssequence
                      (.Ssequence
                        (.Ssequence
                          (sk (.Sset (idOf 717) (.Ecast (tv id.«v2») tint)))
                          (.Sset id.«j» (tv (idOf 717))))
                        (.Sset id.«v3» (tv (idOf 717))))
                      (.Ssequence minD installD))))))))))
    .Sskip)

abbrev dist : statement :=
  (.Ssequence
    (.Ssequence
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Ole (tv id.«level») (ci 2 tint) tint)
            (sk (.Sset (idOf 726) (.Ecast (.Ebinop .Oeq (tv id.«nactive») (ci 1 tint) tint) tbool)))
            (.Sset (idOf 726) (ci 0 tint))))
        (.Sifthenelse
          (tv (idOf 726))
          (sk
            (.Sset
              (idOf 727)
              (.Ecast
                (.Ebinop .Ole
                  (ix id.«ptn» (gix id.«nausparse:work2» (ci 0 tint)))
                  (tv id.«level»)
                  tint)
                tbool)))
          (.Sset (idOf 727) (ci 0 tint))))
      (.Sifthenelse
        (tv (idOf 727))
        (sk
          (.Sset
            (idOf 728)
            (.Ecast
              (.Ebinop .Ole
                (.Ederef (pi id.«numcells») tint)
                (.Ebinop .Odiv (tv id.«n») (ci 8 tint) tint)
                tint)
              tbool)))
        (.Sset (idOf 728) (ci 0 tint))))
    (.Sifthenelse
      (tv (idOf 728))
      (.Ssequence
        (.Ssequence (sk (.Sset id.«i» (ci 0 tint))) startLoop)
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (sk
                (.Sset (idOf 715) (.Ecast (.Ebinop .Osub (tv id.«nactive») (ci 1 tint) tint) tint)))
              (.Sset id.«nactive» (tv (idOf 715))))
            (.Sset id.«isplit» (gix id.«nausparse:work2» (tv (idOf 715)))))
          (.Ssequence
            (delElementB id.«active» id.«nausparse:bit» (tv id.«isplit»))
            (.Ssequence
              (sk
                (.Scall none
                  (.Evar id.«distvals»
                    (tfun [(tptr (Tstruct id.«_1406» noattr)), tint, (tptr tint), tint] Tvoid))
                  [(.Ecast (pv id.«g») (tptr (Tstruct id.«_1406» noattr))),
                   (ix id.«lab» (tv id.«isplit»)),
                   (.Evar id.«nausparse:work3» (tptr tint)),
                   (tv id.«n»)]))
              (.Ssequence
                (.Ssequence (sk (.Sset id.«v1» (ci 0 tint))) distLoop)
                (sk (.Sassign (nvf id.«init» tint) (ci 0 tint))))))))
      (sk (.Sassign (nvf id.«init» tint) (ci 1 tint)))))

abbrev activeLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv id.«i») (tv id.«m») tint) .Sskip .Sbreak))
      (sk
        (.Sassign
          (.Ederef (.Ebinop .Oadd (pv id.«active») (tv id.«i») (tptr tulong)) tulong)
          (.Ederef (.Ebinop .Oadd (pv id.«active») (tv id.«i») (tptr tulong)) tulong))))
    (sk (.Sset id.«i» (.Ebinop .Oadd (tv id.«i») (ci 1 tint) tint))))

/-- `if (nv_sg_arg.elen == 0) { nv_sg_arg.e = nv_sg_e0; nv_sg_arg.elen = 1; }` -/
abbrev e0Fix : statement :=
  (.Sifthenelse (.Ebinop .Oeq (nvf id.«elen» tulong) (ci 0 tint) tint)
    (.Ssequence
      (sk (.Sassign (nvf id.«e» (tptr tint)) (.Evar id.«nausparse:nv_sg_e0» (tarray tint 1))))
      (sk (.Sassign (nvf id.«elen» tulong) (ci 1 tint))))
    .Sskip)

abbrev callPure : statement :=
  (.Ssequence
    (sk
      (.Scall
        (some (idOf 729))
        (.Evar id.«refine_sg_pure» (tfun [(tptr (Tstruct id.«nv_sg» noattr))] tlong))
        [(.Eaddrof
           (.Evar id.«nausparse:nv_sg_arg» (Tstruct id.«nv_sg» noattr))
           (tptr (Tstruct id.«nv_sg» noattr)))]))
    (.Sset id.«longcode» (.Etempvar (idOf 729) tlong)))

abbrev copyBack : statement :=
  (.Ssequence
    (sk (.Sassign (.Ederef (pi id.«numcells») tint) (nvf id.«numcells» tint)))
    (.Ssequence
      (sk (.Sassign (.Evar id.«nausparse:vmark1_val» tshort) (nvf id.«mv1» tint)))
      (.Ssequence
        (sk (.Sassign (.Evar id.«nausparse:vmark2_val» tshort) (nvf id.«mv2» tint)))
        (sk
          (.Sassign
            (.Ederef (pi id.«code») tint)
            (.Ecast (.Ebinop .Omod (.Etempvar id.«longcode» tlong) (ci 32767 tint) tlong) tint))))))

abbrev tail : statement :=
  (.Ssequence
    (sk (.Sassign (nvf id.«lab» (tptr tint)) (pi id.«lab»)))
    (.Ssequence
      (sk (.Sassign (nvf id.«ptn» (tptr tint)) (pi id.«ptn»)))
      (.Ssequence
        (sk (.Sassign (nvf id.«active» (tptr tulong)) (pv id.«active»)))
        (.Ssequence
          (sk (.Sassign (nvf id.«v» (tptr tulong)) (pv id.«v»)))
          (.Ssequence
            (sk (.Sassign (nvf id.«d» (tptr tint)) (pi id.«d»)))
            (.Ssequence
              (sk (.Sassign (nvf id.«e» (tptr tint)) (pi id.«e»)))
              (.Ssequence
                (sk (.Sassign (nvf id.«cst» (tptr tint)) (.Evar id.«nausparse:work1» (tptr tint))))
                (.Ssequence
                  (sk
                    (.Sassign (nvf id.«act» (tptr tint)) (.Evar id.«nausparse:work2» (tptr tint))))
                  (.Ssequence
                    (sk
                      (.Sassign
                        (nvf id.«hits» (tptr tint))
                        (.Evar id.«nausparse:work3» (tptr tint))))
                    (.Ssequence
                      (sk
                        (.Sassign
                          (nvf id.«hcl» (tptr tint))
                          (.Evar id.«nausparse:work4» (tptr tint))))
                      (.Ssequence
                        (sk
                          (.Sassign
                            (nvf id.«vm1» (tptr tshort))
                            (.Evar id.«nausparse:vmark1» (tptr tshort))))
                        (.Ssequence
                          (sk
                            (.Sassign
                              (nvf id.«vm2» (tptr tshort))
                              (.Evar id.«nausparse:vmark2» (tptr tshort))))
                          (.Ssequence
                            (sk
                              (.Sassign
                                (nvf id.«vm1sz» tulong)
                                (.Evar id.«nausparse:vmark1_sz» tulong)))
                            (.Ssequence
                              (sk
                                (.Sassign
                                  (nvf id.«vm2sz» tulong)
                                  (.Evar id.«nausparse:vmark2_sz» tulong)))
                              (.Ssequence
                                (sk
                                  (.Sassign
                                    (nvf id.«elen» tulong)
                                    (.Efield
                                      (.Ederef
                                        (.Ecast (pv id.«g») (tptr (Tstruct id.«_1406» noattr)))
                                        (Tstruct id.«_1406» noattr))
                                      id.«nde»
                                      tulong)))
                                (.Ssequence
                                  (sk
                                    (.Sassign
                                      (nvf id.«longcode» tlong)
                                      (.Etempvar id.«longcode» tlong)))
                                  (.Ssequence
                                    (sk (.Sassign (nvf id.«level» tint) (tv id.«level»)))
                                    (.Ssequence
                                      (sk (.Sassign (nvf id.«n» tint) (tv id.«n»)))
                                      (.Ssequence
                                        (sk (.Sassign (nvf id.«m» tint) (tv id.«m»)))
                                        (.Ssequence
                                          (sk (.Sassign (nvf id.«nactive» tint) (tv id.«nactive»)))
                                          (.Ssequence
                                            (sk
                                              (.Sassign
                                                (nvf id.«numcells» tint)
                                                (.Ederef (pi id.«numcells») tint)))
                                            (.Ssequence
                                              (sk
                                                (.Sassign
                                                  (nvf id.«mv1» tint)
                                                  (.Evar id.«nausparse:vmark1_val» tshort)))
                                              (.Ssequence
                                                (sk
                                                  (.Sassign
                                                    (nvf id.«mv2» tint)
                                                    (.Evar id.«nausparse:vmark2_val» tshort)))
                                                (.Ssequence
                                                  (sk e0Fix)
                                                  (.Ssequence
                                                    (.Ssequence
                                                      (sk (.Sset id.«i» (ci 0 tint)))
                                                      activeLoop)
                                                    (.Ssequence callPure copyBack))))))))))))))))))))))))))

abbrev body : statement :=
  (.Ssequence
    (.Sloop
      (.Ssequence
        (sk
          (.Sset id.«v»
            (.Efield
              (.Ederef
                (.Ecast (pv id.«g») (tptr (Tstruct id.«_1406» noattr)))
                (Tstruct id.«_1406» noattr))
              id.«v»
              (tptr tulong))))
        (.Ssequence
          (sk
            (.Sset id.«d»
              (.Efield
                (.Ederef
                  (.Ecast (pv id.«g») (tptr (Tstruct id.«_1406» noattr)))
                  (Tstruct id.«_1406» noattr))
                id.«d»
                (tptr tint))))
          (sk
            (.Sset id.«e»
              (.Efield
                (.Ederef
                  (.Ecast (pv id.«g») (tptr (Tstruct id.«_1406» noattr)))
                  (Tstruct id.«_1406» noattr))
                id.«e»
                (tptr tint))))))
      (sk .Sbreak))
    (.Ssequence
      (dynalloc1 id.«nausparse:work1_sz» id.«nausparse:work1» tint
        (tv id.«n»)
        (idOf 703)
        (idOf 704)
        id.«nausparse:__stringlit_6»
        10)
      (.Ssequence
        (dynalloc1 id.«nausparse:work2_sz» id.«nausparse:work2» tint
          (tv id.«n»)
          (idOf 705)
          (idOf 706)
          id.«nausparse:__stringlit_6»
          10)
        (.Ssequence
          (dynalloc1 id.«nausparse:work3_sz» id.«nausparse:work3» tint
            (tv id.«n»)
            (idOf 707)
            (idOf 708)
            id.«nausparse:__stringlit_6»
            10)
          (.Ssequence
            (dynalloc1 id.«nausparse:work4_sz» id.«nausparse:work4» tint
              (tv id.«n»)
              (idOf 709)
              (idOf 710)
              id.«nausparse:__stringlit_6»
              10)
            (.Ssequence
              (sk
                (.Scall none
                  (.Evar id.«nausparse:preparemarks1» (tfun [tulong] Tvoid))
                  [(tv id.«n»)]))
              (.Ssequence
                (sk
                  (.Scall none
                    (.Evar id.«nausparse:preparemarks2» (tfun [tulong] Tvoid))
                    [(tv id.«n»)]))
                (.Ssequence
                  (sk (.Sset id.«longcode» (.Ecast (.Ederef (pi id.«numcells») tint) tlong)))
                  (.Ssequence
                    (sk (.Sset id.«nactive» (ci 0 tint)))
                    (.Ssequence
                      (.Ssequence (sk (.Sset id.«i» (.Eunop .Oneg (ci 1 tint) tint))) queueLoop)
                      (.Ssequence
                        (sk
                          (.Sifthenelse
                            (.Ebinop .Oeq (tv id.«nactive») (ci 0 tint) tint)
                            (.Ssequence
                              (sk
                                (.Sassign
                                  (.Ederef (pi id.«code») tint)
                                  (.Ecast
                                    (.Ebinop .Omod
                                      (.Etempvar id.«longcode» tlong)
                                      (ci 32767 tint)
                                      tlong)
                                    tint)))
                              (.Sreturn none))
                            .Sskip))
                        (.Ssequence dist tail))))))))))))

kernel_rfl body_eq : sparse.body.refine_sg = body

end NautyVerified.Proofs.Sparse.Refine
