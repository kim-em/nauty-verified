import NautyVerified.Proofs.Harness.Syntax
import NautyVerified.Source.Sparse

/-!
# `sparse_main`'s `main`, factored

The Clight of the sparse harness's `main`, cut by `scripts/factor_clight.py`
with `scripts/factor/sparse_main.py` (the macros of `scripts/factor/main.py`);
`body_eq` pins it to `sparse.body.main`. The loops are `maxLoop` (the largest
colour, after `nv_read_ints` has read the colours), `degLoop` (`sg.v[i]` the
running sum `nde` of the degrees `nv_read_ints` read), `cellLoop` and
`endLoop` (the partition) and `rowOut` (the canonical graph's rows, through
`nv_put` and `nv_put_ints`); `sgInit` and `cgInit` are `SG_INIT(sg)` and
`SG_INIT(canong)`. `cellLoop` is the dense `cellLoop`.
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.Harness (tv pi pl ix rd wr za)

abbrev maxLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
      (sk
        (.Sifthenelse
          (.Ebinop .Ogt (ix sparse.id.«colour» (tv sparse.id.«i»)) (tv sparse.id.«maxc») tint)
          (sk (.Sset sparse.id.«maxc» (ix sparse.id.«colour» (tv sparse.id.«i»))))
          .Sskip)))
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
                (sk (.Sset (idOf 710) (.Ecast (.Ecast (ci 0 tint) (tptr Tvoid)) (tptr tint))))
                (.Sassign
                  (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«w» (tptr tint))
                  (pi (idOf 710))))
              (.Sset (idOf 711) (.Ecast (pi (idOf 710)) (tptr tint))))
            (.Sassign
              (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«e» (tptr tint))
              (pi (idOf 711))))
          (.Sassign
            (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint))
            (pi (idOf 711))))
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset (idOf 712) (.Ecast (ci 0 tint) tulong)))
                    (.Sassign
                      (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«wlen» tulong)
                      (.Etempvar (idOf 712) tulong)))
                  (.Sset (idOf 713) (.Ecast (.Etempvar (idOf 712) tulong) tulong)))
                (.Sassign
                  (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«elen» tulong)
                  (.Etempvar (idOf 713) tulong)))
              (.Sset (idOf 714) (.Ecast (.Etempvar (idOf 713) tulong) tulong)))
            (.Sassign
              (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«dlen» tulong)
              (.Etempvar (idOf 714) tulong)))
          (.Sassign
            (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«vlen» tulong)
            (.Etempvar (idOf 714) tulong)))))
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
                (sk (.Sset (idOf 715) (.Ecast (.Ecast (ci 0 tint) (tptr Tvoid)) (tptr tint))))
                (.Sassign
                  (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«w» (tptr tint))
                  (pi (idOf 715))))
              (.Sset (idOf 716) (.Ecast (pi (idOf 715)) (tptr tint))))
            (.Sassign
              (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«e» (tptr tint))
              (pi (idOf 716))))
          (.Sassign
            (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint))
            (pi (idOf 716))))
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset (idOf 717) (.Ecast (ci 0 tint) tulong)))
                    (.Sassign
                      (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«wlen» tulong)
                      (.Etempvar (idOf 717) tulong)))
                  (.Sset (idOf 718) (.Ecast (.Etempvar (idOf 717) tulong) tulong)))
                (.Sassign
                  (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«elen» tulong)
                  (.Etempvar (idOf 718) tulong)))
              (.Sset (idOf 719) (.Ecast (.Etempvar (idOf 718) tulong) tulong)))
            (.Sassign
              (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«dlen» tulong)
              (.Etempvar (idOf 719) tulong)))
          (.Sassign
            (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«vlen» tulong)
            (.Etempvar (idOf 719) tulong)))))
    (sk .Sbreak))

abbrev degLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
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
              tulong)))))
    (sk (.Sset sparse.id.«i» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint))))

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
            (.Sset (idOf 726) (ci 1 tint))
            (sk
              (.Sset
                (idOf 726)
                (.Ecast
                  (.Ebinop .One
                    (ix sparse.id.«colour» (ix sparse.id.«lab» (tv sparse.id.«i»)))
                    (ix sparse.id.«colour» (ix sparse.id.«lab» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint)))
                    tint)
                  tbool)))))
        (.Sifthenelse (tv (idOf 726)) (sk (.Sassign (ix sparse.id.«ptn» (tv sparse.id.«i»)) (ci 0 tint))) .Sskip)))
    (sk (.Sset sparse.id.«i» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint))))

abbrev rowOut : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
      (.Ssequence
        (.Ssequence
          (sk
            (.Scall
              (some (idOf 732))
              (.Evar sparse.id.«nv_put» (tfun [tint, tlong] tint))
              [(tv sparse.id.«op»),
               (.Ederef
                 (.Ebinop .Oadd
                   (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint))
                   (tv sparse.id.«i»)
                   (tptr tint))
                 tint)]))
          (.Sset sparse.id.«op» (tv (idOf 732))))
        (.Ssequence
          (sk
            (.Scall
              (some (idOf 733))
              (.Evar sparse.id.«nv_put_ints» (tfun [tint, (tptr tint), tlong] tint))
              [(tv sparse.id.«op»),
               (.Ebinop .Oadd
                 (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«e» (tptr tint))
                 (.Ederef
                   (.Ebinop .Oadd
                     (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«v» (tptr tulong))
                     (tv sparse.id.«i»)
                     (tptr tulong))
                   tulong)
                 (tptr tint)),
               (.Ederef
                 (.Ebinop .Oadd
                   (.Efield (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint))
                   (tv sparse.id.«i»)
                   (tptr tint))
                 tint)]))
          (.Sset sparse.id.«op» (tv (idOf 733))))))
    (sk (.Sset sparse.id.«i» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint))))

abbrev body : statement :=
  (.Ssequence
    (.Ssequence
      (.Ssequence
        (sk (.Scall (some (idOf 703)) (.Evar sparse.id.«nv_read» (tfun [tlong] tlong)) [(ci 0 tint)]))
        (.Sset sparse.id.«st» (.Etempvar (idOf 703) tlong)))
      (.Ssequence
        (sk (.Sset sparse.id.«n» (.Ecast (.Etempvar sparse.id.«st» tlong) tint)))
        (.Ssequence
          (sk
            (.Sifthenelse
              (.Ebinop .Ole (tv sparse.id.«n») (ci 0 tint) tint)
              (.Ssequence
                (.Ssequence
                  (sk
                    (.Scall
                      (some (idOf 704))
                      (.Evar sparse.id.«nv_put» (tfun [tint, tlong] tint))
                      [(ci 0 tint), (.Eunop .Oneg (ci 1 tint) tint)]))
                  (.Scall none (.Evar sparse.id.«nv_flush» (tfun [tint] Tvoid)) [(tv (idOf 704))]))
                (sk (.Sreturn (some (ci 0 tint)))))
              .Sskip))
          (.Ssequence
            (.Ssequence
              (sk
                (za
                  (idOf 705)
                  (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tint tulong) tulong)))
              (.Sset sparse.id.«colour» (.Etempvar (idOf 705) (tptr Tvoid))))
            (.Ssequence
              (.Ssequence
                (sk
                  (za
                    (idOf 706)
                    (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tint tulong) tulong)))
                (.Sset sparse.id.«lab» (.Etempvar (idOf 706) (tptr Tvoid))))
              (.Ssequence
                (.Ssequence
                  (sk
                    (za
                      (idOf 707)
                      (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tint tulong) tulong)))
                  (.Sset sparse.id.«ptn» (.Etempvar (idOf 707) (tptr Tvoid))))
                (.Ssequence
                  (.Ssequence
                    (sk
                      (za
                        (idOf 708)
                        (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tint tulong) tulong)))
                    (.Sset sparse.id.«orbits» (.Etempvar (idOf 708) (tptr Tvoid))))
                  (.Ssequence
                    (sk (.Sset sparse.id.«maxc» (ci 0 tint)))
                    (.Ssequence
                      (.Ssequence
                        (sk
                          (.Scall
                            (some (idOf 709))
                            (.Evar sparse.id.«nv_read_ints» (tfun [tlong, (tptr tint), tlong] tlong))
                            [(.Etempvar sparse.id.«st» tlong), (pi sparse.id.«colour»), (tv sparse.id.«n»)]))
                        (.Sset sparse.id.«st» (.Etempvar (idOf 709) tlong)))
                      (.Ssequence
                        (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) maxLoop)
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
                                      (idOf 720)
                                      (.Ebinop .Omul
                                        (.Ecast (tv sparse.id.«n») tulong)
                                        (.Esizeof tulong tulong)
                                        tulong)))
                                  (.Sassign
                                    (.Efield
                                      (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr))
                                      sparse.id.«v»
                                      (tptr tulong))
                                    (.Etempvar (idOf 720) (tptr Tvoid))))
                                (.Ssequence
                                  (.Ssequence
                                    (sk
                                      (za
                                        (idOf 721)
                                        (.Ebinop .Omul
                                          (.Ecast (tv sparse.id.«n») tulong)
                                          (.Esizeof tint tulong)
                                          tulong)))
                                    (.Sassign
                                      (.Efield
                                        (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr))
                                        sparse.id.«d»
                                        (tptr tint))
                                      (.Etempvar (idOf 721) (tptr Tvoid))))
                                  (.Ssequence
                                    (sk (.Sset sparse.id.«nde» (.Ecast (ci 0 tint) tulong)))
                                    (.Ssequence
                                      (.Ssequence
                                        (sk
                                          (.Scall
                                            (some (idOf 722))
                                            (.Evar sparse.id.«nv_read_ints»
                                              (tfun [tlong, (tptr tint), tlong] tlong))
                                            [(.Etempvar sparse.id.«st» tlong),
                                             (.Efield
                                               (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr))
                                               sparse.id.«d»
                                               (tptr tint)),
                                             (tv sparse.id.«n»)]))
                                        (.Sset sparse.id.«st» (.Etempvar (idOf 722) tlong)))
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
                                                        (idOf 723)
                                                        (.Ecast (.Etempvar sparse.id.«nde» tulong) tulong)))
                                                    (sk
                                                      (.Sset (idOf 723) (.Ecast (ci 1 tint) tulong)))))
                                                (za
                                                  (idOf 724)
                                                  (.Ebinop .Omul
                                                    (.Etempvar (idOf 723) tulong)
                                                    (.Esizeof tint tulong)
                                                    tulong)))
                                              (.Sassign
                                                (.Efield
                                                  (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr))
                                                  sparse.id.«e»
                                                  (tptr tint))
                                                (.Etempvar (idOf 724) (tptr Tvoid))))
                                            (.Ssequence
                                              (.Ssequence
                                                (sk
                                                  (.Scall
                                                    (some (idOf 725))
                                                    (.Evar sparse.id.«nv_read_ints»
                                                      (tfun [tlong, (tptr tint), tlong] tlong))
                                                    [(.Etempvar sparse.id.«st» tlong),
                                                     (.Efield
                                                       (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr))
                                                       sparse.id.«e»
                                                       (tptr tint)),
                                                     (.Ecast (.Etempvar sparse.id.«nde» tulong) tlong)]))
                                                (.Sset sparse.id.«st» (.Etempvar (idOf 725) tlong)))
                                              (.Ssequence
                                                (sk (.Sset sparse.id.«pos» (ci 0 tint)))
                                                (.Ssequence
                                                  (.Ssequence
                                                    (sk (.Sset sparse.id.«c» (ci 0 tint)))
                                                    cellLoop)
                                                  (.Ssequence
                                                    (.Ssequence
                                                      (sk (.Sset sparse.id.«i» (ci 0 tint)))
                                                      endLoop)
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
                                                                  (tptr
                                                                    (Tstruct sparse.id.«_IO_FILE» noattr)))
                                                                (.Ecast
                                                                  (.Eaddrof
                                                                    (.Evar sparse.id.«sparse_main:dummyfile» tschar)
                                                                    (tptr tschar))
                                                                  (tptr
                                                                    (Tstruct sparse.id.«_IO_FILE» noattr)))))
                                                            (.Ssequence
                                                              (sk
                                                                (.Scall none
                                                                  (.Evar sparse.id.«sparsenauty»
                                                                    (tfun
                                                                      [(tptr
                                                                         (Tstruct sparse.id.«_1406» noattr)),
                                                                       (tptr tint),
                                                                       (tptr tint),
                                                                       (tptr tint),
                                                                       (tptr
                                                                         (Tstruct sparse.id.«optionstruct» noattr)),
                                                                       (tptr
                                                                         (Tstruct sparse.id.«_1024» noattr)),
                                                                       (tptr
                                                                         (Tstruct sparse.id.«_1406» noattr))]
                                                                      Tvoid))
                                                                  [(.Eaddrof
                                                                     (.Evar sparse.id.«sg»
                                                                       (Tstruct sparse.id.«_1406» noattr))
                                                                     (tptr
                                                                       (Tstruct sparse.id.«_1406» noattr))),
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
                                                                     (tptr
                                                                       (Tstruct sparse.id.«_1024» noattr))),
                                                                   (.Eaddrof
                                                                     (.Evar sparse.id.«canong»
                                                                       (Tstruct sparse.id.«_1406» noattr))
                                                                     (tptr
                                                                       (Tstruct sparse.id.«_1406» noattr)))]))
                                                              (.Ssequence
                                                                (sk (.Sset sparse.id.«op» (ci 0 tint)))
                                                                (.Ssequence
                                                                  (.Ssequence
                                                                    (sk
                                                                      (.Scall
                                                                        (some (idOf 727))
                                                                        (.Evar sparse.id.«nv_put»
                                                                          (tfun [tint, tlong] tint))
                                                                        [(tv sparse.id.«op»), (ci 2 tint)]))
                                                                    (.Sset sparse.id.«op» (tv (idOf 727))))
                                                                  (.Ssequence
                                                                    (.Ssequence
                                                                      (sk
                                                                        (.Scall
                                                                          (some (idOf 728))
                                                                          (.Evar sparse.id.«nv_put_ints»
                                                                            (tfun
                                                                              [tint,
                                                                               (tptr tint),
                                                                               tlong]
                                                                              tint))
                                                                          [(tv sparse.id.«op»),
                                                                           (pi sparse.id.«lab»),
                                                                           (tv sparse.id.«n»)]))
                                                                      (.Sset sparse.id.«op»
                                                                        (tv (idOf 728))))
                                                                    (.Ssequence
                                                                      (.Ssequence
                                                                        (sk
                                                                          (.Scall
                                                                            (some (idOf 729))
                                                                            (.Evar sparse.id.«nv_put»
                                                                              (tfun
                                                                                [tint, tlong]
                                                                                tint))
                                                                            [(tv sparse.id.«op»),
                                                                             (ci 3 tint)]))
                                                                        (.Sset sparse.id.«op»
                                                                          (tv (idOf 729))))
                                                                      (.Ssequence
                                                                        (.Ssequence
                                                                          (sk
                                                                            (.Scall
                                                                              (some (idOf 730))
                                                                              (.Evar sparse.id.«nv_put_ints»
                                                                                (tfun
                                                                                  [tint,
                                                                                   (tptr tint),
                                                                                   tlong]
                                                                                  tint))
                                                                              [(tv sparse.id.«op»),
                                                                               (pi sparse.id.«orbits»),
                                                                               (tv sparse.id.«n»)]))
                                                                          (.Sset sparse.id.«op»
                                                                            (tv (idOf 730))))
                                                                        (.Ssequence
                                                                          (.Ssequence
                                                                            (sk
                                                                              (.Scall
                                                                                (some (idOf 731))
                                                                                (.Evar sparse.id.«nv_put»
                                                                                  (tfun
                                                                                    [tint, tlong]
                                                                                    tint))
                                                                                [(tv sparse.id.«op»),
                                                                                 (ci 4 tint)]))
                                                                            (.Sset sparse.id.«op»
                                                                              (tv (idOf 731))))
                                                                          (.Ssequence
                                                                            (.Ssequence
                                                                              (sk
                                                                                (.Sset sparse.id.«i»
                                                                                  (ci 0 tint)))
                                                                              rowOut)
                                                                            (.Ssequence
                                                                              (.Ssequence
                                                                                (sk
                                                                                  (.Scall
                                                                                    (some
                                                                                      (idOf 734))
                                                                                    (.Evar sparse.id.«nv_put»
                                                                                      (tfun
                                                                                        [tint,
                                                                                         tlong]
                                                                                        tint))
                                                                                    [(tv sparse.id.«op»),
                                                                                     (ci 5 tint)]))
                                                                                (.Sset sparse.id.«op»
                                                                                  (tv (idOf 734))))
                                                                              (.Ssequence
                                                                                (.Ssequence
                                                                                  (sk
                                                                                    (.Scall
                                                                                      (some
                                                                                        (idOf 735))
                                                                                      (.Evar sparse.id.«nv_put»
                                                                                        (tfun
                                                                                          [tint,
                                                                                           tlong]
                                                                                          tint))
                                                                                      [(tv sparse.id.«op»),
                                                                                       (.Efield
                                                                                         (.Evar sparse.id.«stats»
                                                                                           (Tstruct sparse.id.«_1024» noattr))
                                                                                         sparse.id.«numorbits»
                                                                                         tint)]))
                                                                                  (.Sset sparse.id.«op»
                                                                                    (tv (idOf 735))))
                                                                                (.Ssequence
                                                                                  (.Ssequence
                                                                                    (sk
                                                                                      (.Scall
                                                                                        (some
                                                                                          (idOf 736))
                                                                                        (.Evar sparse.id.«nv_put»
                                                                                          (tfun
                                                                                            [tint,
                                                                                             tlong]
                                                                                            tint))
                                                                                        [(tv sparse.id.«op»),
                                                                                         (.Efield
                                                                                           (.Evar sparse.id.«stats»
                                                                                             (Tstruct sparse.id.«_1024» noattr))
                                                                                           sparse.id.«numgenerators»
                                                                                           tint)]))
                                                                                    (.Sset sparse.id.«op»
                                                                                      (tv
                                                                                        (idOf 736))))
                                                                                  (.Ssequence
                                                                                    (.Ssequence
                                                                                      (sk
                                                                                        (.Scall
                                                                                          (some
                                                                                            (idOf 737))
                                                                                          (.Evar sparse.id.«nv_put»
                                                                                            (tfun
                                                                                              [tint,
                                                                                               tlong]
                                                                                              tint))
                                                                                          [(tv sparse.id.«op»),
                                                                                           (.Ecast
                                                                                             (.Efield
                                                                                               (.Evar sparse.id.«stats»
                                                                                                 (Tstruct sparse.id.«_1024» noattr))
                                                                                               sparse.id.«numnodes»
                                                                                               tulong)
                                                                                             tlong)]))
                                                                                      (.Sset sparse.id.«op»
                                                                                        (tv
                                                                                          (idOf 737))))
                                                                                    (.Ssequence
                                                                                      (.Ssequence
                                                                                        (sk
                                                                                          (.Scall
                                                                                            (some
                                                                                              (idOf 738))
                                                                                            (.Evar sparse.id.«nv_put»
                                                                                              (tfun
                                                                                                [tint,
                                                                                                 tlong]
                                                                                                tint))
                                                                                            [(tv sparse.id.«op»),
                                                                                             (.Ecast
                                                                                               (.Efield
                                                                                                 (.Evar sparse.id.«stats»
                                                                                                   (Tstruct sparse.id.«_1024» noattr))
                                                                                                 sparse.id.«numbadleaves»
                                                                                                 tulong)
                                                                                               tlong)]))
                                                                                        (.Sset sparse.id.«op»
                                                                                          (tv
                                                                                            (idOf 738))))
                                                                                      (.Ssequence
                                                                                        (.Ssequence
                                                                                          (sk
                                                                                            (.Scall
                                                                                              (some
                                                                                                (idOf 739))
                                                                                              (.Evar sparse.id.«nv_put»
                                                                                                (tfun
                                                                                                  [tint,
                                                                                                   tlong]
                                                                                                  tint))
                                                                                              [(tv sparse.id.«op»),
                                                                                               (.Efield
                                                                                                 (.Evar sparse.id.«stats»
                                                                                                   (Tstruct sparse.id.«_1024» noattr))
                                                                                                 sparse.id.«maxlevel»
                                                                                                 tint)]))
                                                                                          (.Sset sparse.id.«op»
                                                                                            (tv
                                                                                              (idOf 739))))
                                                                                        (.Ssequence
                                                                                          (.Ssequence
                                                                                            (sk
                                                                                              (.Scall
                                                                                                (some
                                                                                                  (idOf 740))
                                                                                                (.Evar sparse.id.«nv_put»
                                                                                                  (tfun
                                                                                                    [tint,
                                                                                                     tlong]
                                                                                                    tint))
                                                                                                [(tv sparse.id.«op»),
                                                                                                 (.Ecast
                                                                                                   (.Efield
                                                                                                     (.Evar sparse.id.«stats»
                                                                                                       (Tstruct sparse.id.«_1024» noattr))
                                                                                                     sparse.id.«tctotal»
                                                                                                     tulong)
                                                                                                   tlong)]))
                                                                                            (.Sset sparse.id.«op»
                                                                                              (tv
                                                                                                (idOf 740))))
                                                                                          (.Ssequence
                                                                                            (.Ssequence
                                                                                              (sk
                                                                                                (.Scall
                                                                                                  (some
                                                                                                    (idOf 741))
                                                                                                  (.Evar sparse.id.«nv_put»
                                                                                                    (tfun
                                                                                                      [tint,
                                                                                                       tlong]
                                                                                                      tint))
                                                                                                  [(tv sparse.id.«op»),
                                                                                                   (.Ecast
                                                                                                     (.Efield
                                                                                                       (.Evar sparse.id.«stats»
                                                                                                         (Tstruct sparse.id.«_1024» noattr))
                                                                                                       sparse.id.«canupdates»
                                                                                                       tulong)
                                                                                                     tlong)]))
                                                                                              (.Sset sparse.id.«op»
                                                                                                (tv
                                                                                                  (idOf 741))))
                                                                                            (.Ssequence
                                                                                              (.Ssequence
                                                                                                (sk
                                                                                                  (.Scall
                                                                                                    (some
                                                                                                      (idOf 742))
                                                                                                    (.Evar sparse.id.«nv_put»
                                                                                                      (tfun
                                                                                                        [tint,
                                                                                                         tlong]
                                                                                                        tint))
                                                                                                    [(tv sparse.id.«op»),
                                                                                                     (.Efield
                                                                                                       (.Evar sparse.id.«stats»
                                                                                                         (Tstruct sparse.id.«_1024» noattr))
                                                                                                       sparse.id.«errstatus»
                                                                                                       tint)]))
                                                                                                (.Sset sparse.id.«op»
                                                                                                  (tv
                                                                                                    (idOf 742))))
                                                                                              (.Ssequence
                                                                                                (sk
                                                                                                  (.Scall none
                                                                                                    (.Evar sparse.id.«nv_flush»
                                                                                                      (tfun
                                                                                                        [tint]
                                                                                                        Tvoid))
                                                                                                    [(tv sparse.id.«op»)]))
                                                                                                (sk
                                                                                                  (.Sreturn
                                                                                                    (some
                                                                                                      (ci 0 tint))))))))))))))))))))))))))))))))))))))))))))))))))
    (sk (.Sreturn (some (ci 0 tint)))))


kernel_rfl body_eq : sparse.body.main = body

/-- The partition's cell loop is the dense harness's. -/
theorem cellLoop_dense : cellLoop = Harness.cellLoop := rfl

end NautyVerified.Proofs.SparseHarness
