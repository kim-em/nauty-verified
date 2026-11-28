import NautyVerified.Proofs.Refine.Syntax
import NautyVerified.Proofs.Set.Bit
import NautyVerified.Proofs.Alloc.Dyn
import NautyVerified.Source.Sparse

/-!
# `sparsenauty`, factored

The Clight of nausparse.c's `sparsenauty`, cut by `scripts/factor_clight.py`
with `scripts/factor/sparsenauty.py`; `body_eq` pins it to
`sparse.body.sparsenauty`. `vde` is `SG_VDE(sg, v, d, e)` (a `do { ... }
while (0)`), `scanLoop` looks for a loop (`*ei == i` for an `ei` in row `i`,
`innerLoop`), which makes the graph a digraph; `nautyCall` is the call of
`nauty` with the workspace `snwork` of `2 * 500 * m` setwords.
-/

namespace NautyVerified.Proofs.Sparsenauty

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt)
open NautyVerified.Proofs.Set (sk pv)
open NautyVerified.Proofs.Refine (tv pi)
open NautyVerified.Proofs.Alloc (dynalloc1)

abbrev vde : statement :=
  (.Sloop
    (.Ssequence
      (sk
        (.Sset sparse.id.«v»
          (.Efield
            (.Ederef
              (.Ecast
                (.Etempvar sparse.id.«sg» (tptr (Tstruct sparse.id.«_1406» noattr)))
                (tptr (Tstruct sparse.id.«_1406» noattr)))
              (Tstruct sparse.id.«_1406» noattr))
            sparse.id.«v»
            (tptr tulong))))
      (.Ssequence
        (sk
          (.Sset sparse.id.«d»
            (.Efield
              (.Ederef
                (.Ecast
                  (.Etempvar sparse.id.«sg» (tptr (Tstruct sparse.id.«_1406» noattr)))
                  (tptr (Tstruct sparse.id.«_1406» noattr)))
                (Tstruct sparse.id.«_1406» noattr))
              sparse.id.«d»
              (tptr tint))))
        (sk
          (.Sset sparse.id.«e»
            (.Efield
              (.Ederef
                (.Ecast
                  (.Etempvar sparse.id.«sg» (tptr (Tstruct sparse.id.«_1406» noattr)))
                  (tptr (Tstruct sparse.id.«_1406» noattr)))
                (Tstruct sparse.id.«_1406» noattr))
              sparse.id.«e»
              (tptr tint))))))
    (sk .Sbreak))

abbrev innerLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (pi sparse.id.«ei») (pi sparse.id.«eilim») tint) .Sskip .Sbreak))
      (sk (.Sifthenelse (.Ebinop .Oeq (.Ederef (pi sparse.id.«ei») tint) (tv sparse.id.«i») tint) .Sbreak .Sskip)))
    (sk (.Sset sparse.id.«ei» (.Ebinop .Oadd (pi sparse.id.«ei») (ci 1 tint) (tptr tint)))))

abbrev scanLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint) .Sskip .Sbreak))
      (.Ssequence
        (sk
          (.Sset sparse.id.«eilim»
            (.Ebinop .Oadd
              (pi sparse.id.«e»)
              (.Ebinop .Oadd
                (.Ederef (.Ebinop .Oadd (pv sparse.id.«v») (tv sparse.id.«i») (tptr tulong)) tulong)
                (.Ederef (.Ebinop .Oadd (pi sparse.id.«d») (tv sparse.id.«i») (tptr tint)) tint)
                tulong)
              (tptr tint))))
        (.Ssequence
          (.Ssequence
            (sk
              (.Sset sparse.id.«ei»
                (.Ebinop .Oadd
                  (pi sparse.id.«e»)
                  (.Ederef (.Ebinop .Oadd (pv sparse.id.«v») (tv sparse.id.«i») (tptr tulong)) tulong)
                  (tptr tint))))
            innerLoop)
          (sk (.Sifthenelse (.Ebinop .Olt (pi sparse.id.«ei») (pi sparse.id.«eilim») tint) .Sbreak .Sskip)))))
    (sk (.Sset sparse.id.«i» (.Ebinop .Oadd (tv sparse.id.«i») (ci 1 tint) tint))))

abbrev nautyCall : statement :=
  (.Scall none
    (.Evar sparse.id.«nauty»
      (tfun
        [(tptr tulong),
         (tptr tint),
         (tptr tint),
         (tptr tulong),
         (tptr tint),
         (tptr (Tstruct sparse.id.«optionstruct» noattr)),
         (tptr (Tstruct sparse.id.«_1024» noattr)),
         (tptr tulong),
         tint,
         tint,
         tint,
         (tptr tulong)]
        Tvoid))
    [(.Ecast (.Etempvar sparse.id.«sg» (tptr (Tstruct sparse.id.«_1406» noattr))) (tptr tulong)),
     (pi sparse.id.«lab»),
     (pi sparse.id.«ptn»),
     (.Ecast (ci 0 tint) (tptr Tvoid)),
     (pi sparse.id.«orbits»),
     (.Etempvar sparse.id.«options» (tptr (Tstruct sparse.id.«optionstruct» noattr))),
     (.Etempvar sparse.id.«stats» (tptr (Tstruct sparse.id.«_1024» noattr))),
     (.Evar sparse.id.«nausparse:snwork» (tptr tulong)),
     (.Ebinop .Omul (.Ebinop .Omul (ci 2 tint) (ci 500 tint) tint) (tv sparse.id.«m») tint),
     (tv sparse.id.«m»),
     (tv sparse.id.«n»),
     (.Ecast (.Etempvar sparse.id.«h» (tptr (Tstruct sparse.id.«_1406» noattr))) (tptr tulong))])

abbrev body : statement :=
  (.Ssequence
    (sk
      (.Sifthenelse
        (.Ebinop .One
          (.Efield
            (.Ederef
              (.Etempvar sparse.id.«options» (tptr (Tstruct sparse.id.«optionstruct» noattr)))
              (Tstruct sparse.id.«optionstruct» noattr))
            sparse.id.«dispatch»
            (tptr (Tstruct sparse.id.«_1027» noattr)))
          (.Eaddrof
            (.Evar sparse.id.«dispatch_sparse» (Tstruct sparse.id.«_1027» noattr))
            (tptr (Tstruct sparse.id.«_1027» noattr)))
          tint)
        (.Ssequence
          (sk
            (.Scall none
              (.Evar sparse.id.«fprintf»
                (.Tfunction
                  [(tptr (Tstruct sparse.id.«_IO_FILE» noattr)), (tptr tschar)]
                  tint
                  ⟨
                  (some (zOfInt 2))
                  ,
                  false
                  ,
                  false⟩))
              [(.Evar sparse.id.«stderr» (tptr (Tstruct sparse.id.«_IO_FILE» noattr))),
               (.Evar sparse.id.«nausparse:__stringlit_18» (tarray tschar 51))]))
          (sk (.Scall none (.Evar sparse.id.«exit» (tfun [tint] Tvoid)) [(ci 1 tint)])))
        .Sskip))
    (.Ssequence
      (sk
        (.Sset sparse.id.«n»
          (.Efield
            (.Ederef
              (.Etempvar sparse.id.«sg» (tptr (Tstruct sparse.id.«_1406» noattr)))
              (Tstruct sparse.id.«_1406» noattr))
            sparse.id.«nv»
            tint)))
      (.Ssequence
        (sk
          (.Sset sparse.id.«m»
            (.Ebinop .Oadd
              (.Ebinop .Oshr (.Ebinop .Osub (tv sparse.id.«n») (ci 1 tint) tint) (ci 6 tint) tint)
              (ci 1 tint)
              tint)))
        (.Ssequence
          (sk
            (.Sset sparse.id.«digraph»
              (.Efield
                (.Ederef
                  (.Etempvar sparse.id.«options» (tptr (Tstruct sparse.id.«optionstruct» noattr)))
                  (Tstruct sparse.id.«optionstruct» noattr))
                sparse.id.«digraph»
                tint)))
          (.Ssequence
            (sk
              (.Sifthenelse
                (.Eunop .Onotbool (tv sparse.id.«digraph») tint)
                (.Ssequence vde
                  (.Ssequence
                    (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) scanLoop)
                    (sk
                      (.Sifthenelse
                        (.Ebinop .Olt (tv sparse.id.«i») (tv sparse.id.«n») tint)
                        (sk
                          (.Sassign
                            (.Efield
                              (.Ederef
                                (.Etempvar sparse.id.«options» (tptr (Tstruct sparse.id.«optionstruct» noattr)))
                                (Tstruct sparse.id.«optionstruct» noattr))
                              sparse.id.«digraph»
                              tint)
                            (ci 1 tint)))
                        .Sskip))))
                .Sskip))
            (.Ssequence
              (dynalloc1 sparse.id.«nausparse:snwork_sz» sparse.id.«nausparse:snwork» tulong
                (.Ebinop .Omul (.Ebinop .Omul (ci 2 tint) (ci 500 tint) tint) (tv sparse.id.«m») tint)
                (idOf 703)
                (idOf 704)
                sparse.id.«nausparse:__stringlit_19»
                18)
              (.Ssequence
                (sk nautyCall)
                (sk
                  (.Sassign
                    (.Efield
                      (.Ederef
                        (.Etempvar sparse.id.«options» (tptr (Tstruct sparse.id.«optionstruct» noattr)))
                        (Tstruct sparse.id.«optionstruct» noattr))
                      sparse.id.«digraph»
                      tint)
                    (tv sparse.id.«digraph»))))))))))

kernel_rfl body_eq : sparse.body.sparsenauty = body

end NautyVerified.Proofs.Sparsenauty
