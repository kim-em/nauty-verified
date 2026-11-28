import NautyVerified.Proofs.Harness.Syntax
import NautyVerified.Source.Sparse

/-!
# `sparse_main`'s `main`, factored

The Clight of the sparse harness's `main`, cut by `scripts/factor_clight.py`
with `scripts/factor/sparse_main.py` (the macros of `scripts/factor/main.py`);
`body_eq` pins it to `sparse.body.main`. The loops are `colourLoop` (the
colours), `degLoop` (the degrees, `sg.v[i]` the running sum `nde`),
`edgeLoop` (the `nde` neighbours), `cellLoop` and `endLoop` (the partition),
`labOut`, `orbOut` and `rowOut` with `rowInner` (the output); `sgInit` and
`cgInit` are `SG_INIT(sg)` and `SG_INIT(canong)`. `cellLoop` is the dense
`cellLoop` and `colourLoop`, `endLoop` differ from the dense ones only in a
SimplExpr temporary.
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.Harness (tv pi pl ix rd wr za)

abbrev colourLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
      (.Ssequence
        (.Ssequence
          (sk (rd (idOf 708)))
          (.Sassign (ix sparse.id.«colour» (tv sparse.id.«i»)) (.Ecast (.Etempvar (idOf 708) tlong) tint)))
        (sk
          (.Sifthenelse
            (.Ebinop .Ogt (ix sparse.id.«colour» (tv sparse.id.«i»)) (tv sparse.id.«maxc») tint)
            (sk (.Sset sparse.id.«maxc» (ix sparse.id.«colour» (tv sparse.id.«i»))))
            .Sskip))))
    (sk (.Sset sparse.id.«i» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint))))

abbrev sgInit : statement :=
  (.Sloop
    (.Ssequence
      (sk
        (.Sassign
          (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«v» (tptr tulong))
          (.Ecast (ci 0 tint) (tptr Tvoid))))
      (.Ssequence
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (sk (.Sset (idOf 709) (.Ecast (.Ecast (ci 0 tint) (tptr Tvoid)) (tptr tint))))
                (.Sassign
                  (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«w» (tptr tint))
                  (pi (idOf 709))))
              (.Sset (idOf 710) (.Ecast (pi (idOf 709)) (tptr tint))))
            (.Sassign
              (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«e» (tptr tint))
              (pi (idOf 710))))
          (.Sassign
            (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint))
            (pi (idOf 710))))
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset (idOf 711) (.Ecast (ci 0 tint) tulong)))
                    (.Sassign
                      (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«wlen» tulong)
                      (.Etempvar (idOf 711) tulong)))
                  (.Sset (idOf 712) (.Ecast (.Etempvar (idOf 711) tulong) tulong)))
                (.Sassign
                  (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«elen» tulong)
                  (.Etempvar (idOf 712) tulong)))
              (.Sset (idOf 713) (.Ecast (.Etempvar (idOf 712) tulong) tulong)))
            (.Sassign
              (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«dlen» tulong)
              (.Etempvar (idOf 713) tulong)))
          (.Sassign
            (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«vlen» tulong)
            (.Etempvar (idOf 713) tulong)))))
    (sk .Sbreak))

abbrev cgInit : statement :=
  (.Sloop
    (.Ssequence
      (sk
        (.Sassign
          (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«v» (tptr tulong))
          (.Ecast (ci 0 tint) (tptr Tvoid))))
      (.Ssequence
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (sk (.Sset (idOf 714) (.Ecast (.Ecast (ci 0 tint) (tptr Tvoid)) (tptr tint))))
                (.Sassign
                  (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«w» (tptr tint))
                  (pi (idOf 714))))
              (.Sset (idOf 715) (.Ecast (pi (idOf 714)) (tptr tint))))
            (.Sassign
              (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«e» (tptr tint))
              (pi (idOf 715))))
          (.Sassign
            (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint))
            (pi (idOf 715))))
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset (idOf 716) (.Ecast (ci 0 tint) tulong)))
                    (.Sassign
                      (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«wlen» tulong)
                      (.Etempvar (idOf 716) tulong)))
                  (.Sset (idOf 717) (.Ecast (.Etempvar (idOf 716) tulong) tulong)))
                (.Sassign
                  (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«elen» tulong)
                  (.Etempvar (idOf 717) tulong)))
              (.Sset (idOf 718) (.Ecast (.Etempvar (idOf 717) tulong) tulong)))
            (.Sassign
              (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«dlen» tulong)
              (.Etempvar (idOf 718) tulong)))
          (.Sassign
            (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«vlen» tulong)
            (.Etempvar (idOf 718) tulong)))))
    (sk .Sbreak))

abbrev degLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
      (.Ssequence
        (.Ssequence
          (sk (rd (idOf 721)))
          (.Sassign
            (.Ederef
              (.Ebinop .Oadd
                (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint))
                (tv sparse.id.«i»)
                (tptr tint))
              tint)
            (.Ecast (.Etempvar (idOf 721) tlong) tint)))
        (.Ssequence
          (sk
            (.Sassign
              (.Ederef
                (.Ebinop .Oadd
                  (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«v» (tptr tulong))
                  (tv sparse.id.«i»)
                  (tptr tulong))
                tulong)
              (.Etempvar sparse.id.«nde» tulong)))
          (sk
            (.Sset sparse.id.«nde»
              (.Ebinop .Oadd
                (.Etempvar sparse.id.«nde» tulong)
                (.Ecast
                  (.Ederef
                    (.Ebinop .Oadd
                      (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint))
                      (tv sparse.id.«i»)
                      (tptr tint))
                    tint)
                  tulong)
                tulong))))))
    (sk (.Sset sparse.id.«i» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint))))

abbrev edgeLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk
        (.Sifthenelse
          (.Ebinop .Olt (.Etempvar sparse.id.«k» tulong) (.Etempvar sparse.id.«nde» tulong) tint)
          .Sskip
          .Sbreak))
      (.Ssequence
        (sk (rd (idOf 724)))
        (.Sassign
          (.Ederef
            (.Ebinop .Oadd
              (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«e» (tptr tint))
              (.Etempvar sparse.id.«k» tulong)
              (tptr tint))
            tint)
          (.Ecast (.Etempvar (idOf 724) tlong) tint))))
    (sk (.Sset sparse.id.«k» (.Ebinop .Oadd (.Etempvar sparse.id.«k» tulong) (ci 1 tint) tulong))))

abbrev cellLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv sparse.id.«c») (tv sparse.id.«maxc») tint) .Sskip .Sbreak))
      (.Ssequence
        (sk (.Sset sparse.id.«j» (ci 0 tint)))
        (.Sloop
          (.Ssequence
            (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«j») (tv sparse.id.«n») tint) .Sskip .Sbreak))
            (sk
              (.Sifthenelse
                (.Ebinop .Oeq (ix sparse.id.«colour» (tv sparse.id.«j»)) (tv sparse.id.«c») tint)
                (.Ssequence
                  (sk (.Sassign (ix sparse.id.«lab» (tv sparse.id.«pos»)) (tv sparse.id.«j»)))
                  (.Ssequence
                    (sk (.Sassign (ix sparse.id.«ptn» (tv sparse.id.«pos»)) (ci 1 tint)))
                    (sk (.Sset sparse.id.«pos» (.Ebinop .Oadd (tv sparse.id.«pos») (ci 1 tint) tint)))))
                .Sskip)))
          (sk (.Sset sparse.id.«j» (.Ebinop .Oadd (tv sparse.id.«j») (ci 1 tint) tint))))))
    (sk (.Sset sparse.id.«c» (.Ebinop .Oadd (tv sparse.id.«c») (ci 1 tint) tint))))

abbrev endLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Oeq (tv sparse.id.«i») (.Ebinop .Osub (tv sparse.id.«n») (ci 1 tint) tint) tint)
            (.Sset (idOf 725) (ci 1 tint))
            (sk
              (.Sset
                (idOf 725)
                (.Ecast
                  (.Ebinop .One
                    (ix sparse.id.«colour» (ix sparse.id.«lab» (tv sparse.id.«i»)))
                    (ix sparse.id.«colour» (ix sparse.id.«lab» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint)))
                    tint)
                  tbool)))))
        (.Sifthenelse (tv (idOf 725)) (sk (.Sassign (ix sparse.id.«ptn» (tv sparse.id.«i»)) (ci 0 tint))) .Sskip)))
    (sk (.Sset sparse.id.«i» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint))))

abbrev labOut : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
      (sk (wr (ix sparse.id.«lab» (tv sparse.id.«i»)))))
    (sk (.Sset sparse.id.«i» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint))))

abbrev orbOut : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
      (sk (wr (ix sparse.id.«orbits» (tv sparse.id.«i»)))))
    (sk (.Sset sparse.id.«i» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint))))

abbrev rowInner : statement :=
  (.Sloop
    (.Ssequence
      (sk
        (.Sifthenelse
          (.Ebinop .Olt
            (tv sparse.id.«j»)
            (.Ederef
              (.Ebinop .Oadd
                (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint))
                (tv sparse.id.«i»)
                (tptr tint))
              tint)
            tint)
          .Sskip
          .Sbreak))
      (sk
        (wr
          (.Ederef
            (.Ebinop .Oadd
              (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«e» (tptr tint))
              (.Ebinop .Oadd
                (.Ederef
                  (.Ebinop .Oadd
                    (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«v» (tptr tulong))
                    (tv sparse.id.«i»)
                    (tptr tulong))
                  tulong)
                (.Ecast (tv sparse.id.«j») tulong)
                tulong)
              (tptr tint))
            tint))))
    (sk (.Sset sparse.id.«j» (.Ebinop .Oadd (tv sparse.id.«j») (ci 1 tint) tint))))

abbrev rowOut : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
      (.Ssequence
        (sk
          (wr
            (.Ederef
              (.Ebinop .Oadd
                (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint))
                (tv sparse.id.«i»)
                (tptr tint))
              tint)))
        (.Ssequence (sk (.Sset sparse.id.«j» (ci 0 tint))) rowInner)))
    (sk (.Sset sparse.id.«i» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint))))

abbrev body : statement :=
  (.Ssequence
    (.Ssequence
      (.Ssequence (sk (rd (idOf 703))) (.Sset sparse.id.«n» (.Ecast (.Etempvar (idOf 703) tlong) tint)))
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Ole (tv sparse.id.«n») (ci 0 tint) tint)
            (.Ssequence
              (sk (wr (.Eunop .Oneg (ci 1 tint) tint)))
              (sk (.Sreturn (some (ci 0 tint)))))
            .Sskip))
        (.Ssequence
          (.Ssequence
            (sk
              (za
                (idOf 704)
                (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tint tulong) tulong)))
            (.Sset sparse.id.«colour» (.Etempvar (idOf 704) (tptr Tvoid))))
          (.Ssequence
            (.Ssequence
              (sk
                (za
                  (idOf 705)
                  (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tint tulong) tulong)))
              (.Sset sparse.id.«lab» (.Etempvar (idOf 705) (tptr Tvoid))))
            (.Ssequence
              (.Ssequence
                (sk
                  (za
                    (idOf 706)
                    (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tint tulong) tulong)))
                (.Sset sparse.id.«ptn» (.Etempvar (idOf 706) (tptr Tvoid))))
              (.Ssequence
                (.Ssequence
                  (sk
                    (za
                      (idOf 707)
                      (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tint tulong) tulong)))
                  (.Sset sparse.id.«orbits» (.Etempvar (idOf 707) (tptr Tvoid))))
                (.Ssequence
                  (sk (.Sset sparse.id.«maxc» (ci 0 tint)))
                  (.Ssequence
                    (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) colourLoop)
                    (.Ssequence sgInit
                      (.Ssequence cgInit
                        (.Ssequence
                          (sk
                            (.Sassign
                              (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«nv» tint)
                              (tv sparse.id.«n»)))
                          (.Ssequence
                            (.Ssequence
                              (sk
                                (za
                                  (idOf 719)
                                  (.Ebinop .Omul
                                    (.Ecast (tv sparse.id.«n») tulong)
                                    (.Esizeof tulong tulong)
                                    tulong)))
                              (.Sassign
                                (.Efield
                                  (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr))
                                  sparse.id.«v»
                                  (tptr tulong))
                                (.Etempvar (idOf 719) (tptr Tvoid))))
                            (.Ssequence
                              (.Ssequence
                                (sk
                                  (za
                                    (idOf 720)
                                    (.Ebinop .Omul
                                      (.Ecast (tv sparse.id.«n») tulong)
                                      (.Esizeof tint tulong)
                                      tulong)))
                                (.Sassign
                                  (.Efield
                                    (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr))
                                    sparse.id.«d»
                                    (tptr tint))
                                  (.Etempvar (idOf 720) (tptr Tvoid))))
                              (.Ssequence
                                (sk (.Sset sparse.id.«nde» (.Ecast (ci 0 tint) tulong)))
                                (.Ssequence
                                  (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) degLoop)
                                  (.Ssequence
                                    (sk
                                      (.Sassign
                                        (.Efield
                                          (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr))
                                          sparse.id.«nde»
                                          tulong)
                                        (.Etempvar sparse.id.«nde» tulong)))
                                    (.Ssequence
                                      (.Ssequence
                                        (.Ssequence
                                          (sk
                                            (.Sifthenelse
                                              (.Ebinop .Ogt
                                                (.Etempvar sparse.id.«nde» tulong)
                                                (ci 0 tint)
                                                tint)
                                              (sk
                                                (.Sset
                                                  (idOf 722)
                                                  (.Ecast (.Etempvar sparse.id.«nde» tulong) tulong)))
                                              (sk (.Sset (idOf 722) (.Ecast (ci 1 tint) tulong)))))
                                          (za
                                            (idOf 723)
                                            (.Ebinop .Omul
                                              (.Etempvar (idOf 722) tulong)
                                              (.Esizeof tint tulong)
                                              tulong)))
                                        (.Sassign
                                          (.Efield
                                            (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr))
                                            sparse.id.«e»
                                            (tptr tint))
                                          (.Etempvar (idOf 723) (tptr Tvoid))))
                                      (.Ssequence
                                        (.Ssequence
                                          (sk (.Sset sparse.id.«k» (.Ecast (ci 0 tint) tulong)))
                                          edgeLoop)
                                        (.Ssequence
                                          (sk (.Sset sparse.id.«pos» (ci 0 tint)))
                                          (.Ssequence
                                            (.Ssequence (sk (.Sset sparse.id.«c» (ci 0 tint))) cellLoop)
                                            (.Ssequence
                                              (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) endLoop)
                                              (.Ssequence
                                                (sk
                                                  (.Sassign
                                                    (.Efield
                                                      (.Evar sparse.id.«sparse_main:options»
                                                        (Tstruct sparse.id.«optionstruct» noattr))
                                                      sparse.id.«getcanon»
                                                      tint)
                                                    (ci 1 tint)))
                                                (.Ssequence
                                                  (sk
                                                    (.Sassign
                                                      (.Efield
                                                        (.Evar sparse.id.«sparse_main:options»
                                                          (Tstruct sparse.id.«optionstruct» noattr))
                                                        sparse.id.«defaultptn»
                                                        tint)
                                                      (ci 0 tint)))
                                                  (.Ssequence
                                                    (sk
                                                      (.Sassign
                                                        (.Efield
                                                          (.Evar sparse.id.«sparse_main:options»
                                                            (Tstruct sparse.id.«optionstruct» noattr))
                                                          sparse.id.«userautomproc»
                                                          (tptr
                                                            (tfun
                                                              [tint,
                                                               (tptr tint),
                                                               (tptr tint),
                                                               tint,
                                                               tint,
                                                               tint]
                                                              Tvoid)))
                                                        (.Evar sparse.id.«sparse_main:emit_generator»
                                                          (tfun
                                                            [tint,
                                                             (tptr tint),
                                                             (tptr tint),
                                                             tint,
                                                             tint,
                                                             tint]
                                                            Tvoid))))
                                                    (.Ssequence
                                                      (sk
                                                        (.Sassign
                                                          (.Efield
                                                            (.Evar sparse.id.«sparse_main:options»
                                                              (Tstruct sparse.id.«optionstruct» noattr))
                                                            sparse.id.«outfile»
                                                            (tptr (Tstruct sparse.id.«_IO_FILE» noattr)))
                                                          (.Ecast
                                                            (.Eaddrof
                                                              (.Evar sparse.id.«sparse_main:dummyfile» tschar)
                                                              (tptr tschar))
                                                            (tptr (Tstruct sparse.id.«_IO_FILE» noattr)))))
                                                      (.Ssequence
                                                        (sk
                                                          (.Scall none
                                                            (.Evar sparse.id.«sparsenauty»
                                                              (tfun
                                                                [(tptr (Tstruct sparse.id.«_1406» noattr)),
                                                                 (tptr tint),
                                                                 (tptr tint),
                                                                 (tptr tint),
                                                                 (tptr
                                                                   (Tstruct sparse.id.«optionstruct» noattr)),
                                                                 (tptr (Tstruct sparse.id.«_1024» noattr)),
                                                                 (tptr (Tstruct sparse.id.«_1406» noattr))]
                                                                Tvoid))
                                                            [(.Eaddrof
                                                               (.Evar sparse.id.«sg»
                                                                 (Tstruct sparse.id.«_1406» noattr))
                                                               (tptr (Tstruct sparse.id.«_1406» noattr))),
                                                             (pi sparse.id.«lab»),
                                                             (pi sparse.id.«ptn»),
                                                             (pi sparse.id.«orbits»),
                                                             (.Eaddrof
                                                               (.Evar sparse.id.«sparse_main:options»
                                                                 (Tstruct sparse.id.«optionstruct» noattr))
                                                               (tptr
                                                                 (Tstruct sparse.id.«optionstruct» noattr))),
                                                             (.Eaddrof
                                                               (.Evar sparse.id.«stats»
                                                                 (Tstruct sparse.id.«_1024» noattr))
                                                               (tptr (Tstruct sparse.id.«_1024» noattr))),
                                                             (.Eaddrof
                                                               (.Evar sparse.id.«canong»
                                                                 (Tstruct sparse.id.«_1406» noattr))
                                                               (tptr (Tstruct sparse.id.«_1406» noattr)))]))
                                                        (.Ssequence
                                                          (sk (wr (ci 2 tint)))
                                                          (.Ssequence
                                                            (.Ssequence
                                                              (sk (.Sset sparse.id.«i» (ci 0 tint)))
                                                              labOut)
                                                            (.Ssequence
                                                              (sk (wr (ci 3 tint)))
                                                              (.Ssequence
                                                                (.Ssequence
                                                                  (sk (.Sset sparse.id.«i» (ci 0 tint)))
                                                                  orbOut)
                                                                (.Ssequence
                                                                  (sk (wr (ci 4 tint)))
                                                                  (.Ssequence
                                                                    (.Ssequence
                                                                      (sk
                                                                        (.Sset sparse.id.«i» (ci 0 tint)))
                                                                      rowOut)
                                                                    (.Ssequence
                                                                      (sk (wr (ci 5 tint)))
                                                                      (.Ssequence
                                                                        (sk
                                                                          (wr
                                                                            (.Efield
                                                                              (.Evar sparse.id.«stats»
                                                                                (Tstruct sparse.id.«_1024» noattr))
                                                                              sparse.id.«numorbits»
                                                                              tint)))
                                                                        (.Ssequence
                                                                          (sk
                                                                            (wr
                                                                              (.Efield
                                                                                (.Evar sparse.id.«stats»
                                                                                  (Tstruct sparse.id.«_1024» noattr))
                                                                                sparse.id.«numgenerators»
                                                                                tint)))
                                                                          (.Ssequence
                                                                            (sk
                                                                              (wr
                                                                                (.Ecast
                                                                                  (.Efield
                                                                                    (.Evar sparse.id.«stats»
                                                                                      (Tstruct sparse.id.«_1024» noattr))
                                                                                    sparse.id.«numnodes»
                                                                                    tulong)
                                                                                  tlong)))
                                                                            (.Ssequence
                                                                              (sk
                                                                                (wr
                                                                                  (.Ecast
                                                                                    (.Efield
                                                                                      (.Evar sparse.id.«stats»
                                                                                        (Tstruct sparse.id.«_1024» noattr))
                                                                                      sparse.id.«numbadleaves»
                                                                                      tulong)
                                                                                    tlong)))
                                                                              (.Ssequence
                                                                                (sk
                                                                                  (wr
                                                                                    (.Efield
                                                                                      (.Evar sparse.id.«stats»
                                                                                        (Tstruct sparse.id.«_1024» noattr))
                                                                                      sparse.id.«maxlevel»
                                                                                      tint)))
                                                                                (.Ssequence
                                                                                  (sk
                                                                                    (wr
                                                                                      (.Ecast
                                                                                        (.Efield
                                                                                          (.Evar sparse.id.«stats»
                                                                                            (Tstruct sparse.id.«_1024» noattr))
                                                                                          sparse.id.«tctotal»
                                                                                          tulong)
                                                                                        tlong)))
                                                                                  (.Ssequence
                                                                                    (sk
                                                                                      (wr
                                                                                        (.Ecast
                                                                                          (.Efield
                                                                                            (.Evar sparse.id.«stats»
                                                                                              (Tstruct sparse.id.«_1024» noattr))
                                                                                            sparse.id.«canupdates»
                                                                                            tulong)
                                                                                          tlong)))
                                                                                    (.Ssequence
                                                                                      (sk
                                                                                        (wr
                                                                                          (.Efield
                                                                                            (.Evar sparse.id.«stats»
                                                                                              (Tstruct sparse.id.«_1024» noattr))
                                                                                            sparse.id.«errstatus»
                                                                                            tint)))
                                                                                      (sk
                                                                                        (.Sreturn
                                                                                          (some
                                                                                            (ci 0 tint)))))))))))))))))))))))))))))))))))))))))))))
    (sk (.Sreturn (some (ci 0 tint)))))

kernel_rfl body_eq : sparse.body.main = body

/-- The partition's cell loop is the dense harness's. -/
theorem cellLoop_dense : cellLoop = Harness.cellLoop := rfl

end NautyVerified.Proofs.SparseHarness
