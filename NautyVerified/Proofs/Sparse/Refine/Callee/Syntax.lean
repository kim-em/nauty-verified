import NautyVerified.Proofs.Sparse.Refine.Syntax
import NautyVerified.Proofs.DoWhile

/-!
# `refine_sg`'s outlined neighbour loops, factored

The Clight of nausparse.c's `refine_sg_hits` (the hit counts of a nontrivial
splitter cell) and `refine_sg_trivhits` (the neighbour scan of a singleton
splitter), in named pieces; `hits_body_eq` and `trivhits_body_eq` pin them to
`sparse.body`. Both read the work and mark arrays and the mark values through
the locals `cst`, `hts`, `hcl`, `vm`/`vm1`/`vm2` and `mv`/`mv1`/`mv2`, and
walk each row with the pointer `ep`, counting the degree `di` down.
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk pv)

namespace id
abbrev «cst» : Common.AST.ident := sparse.id.«cst»
abbrev «hts» : Common.AST.ident := sparse.id.«hts»
abbrev «hcl» : Common.AST.ident := sparse.id.«hcl»
abbrev «vm» : Common.AST.ident := sparse.id.«vm»
abbrev «mv» : Common.AST.ident := sparse.id.«mv»
abbrev «ep» : Common.AST.ident := sparse.id.«ep»
abbrev «vm1» : Common.AST.ident := sparse.id.«vm1»
abbrev «vm2» : Common.AST.ident := sparse.id.«vm2»
abbrev «mv1» : Common.AST.ident := sparse.id.«mv1»
abbrev «mv2» : Common.AST.ident := sparse.id.«mv2»
end id

/-- `p[a]` for a `short *` temporary `p`. -/
abbrev sx (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar p (tptr tshort)) a (tptr tshort)) tshort

/-- `ep = e + v[x];` -/
abbrev setEp (x : expr) : statement :=
  sk (.Sset id.«ep» (.Ebinop .Oadd (pi id.«e»)
    (.Ederef (.Ebinop .Oadd (pv id.«v») x (tptr tulong)) tulong) (tptr tint)))

/-- `j = *ep; ++ep;` -/
abbrev readEp : statement :=
  .Ssequence (sk (.Sset id.«j» (.Ederef (pi id.«ep») tint)))
    (sk (.Sset id.«ep» (.Ebinop .Oadd (pi id.«ep») (ci 1 tint) (tptr tint))))

/-- `for (; di > 0; --di) { j = *ep; ++ep; body }` -/
abbrev downLoop (body : statement) : statement :=
  .Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ogt (tv id.«di») (ci 0 tint) tint) .Sskip .Sbreak))
      (.Ssequence (sk (.Sset id.«j» (.Ederef (pi id.«ep») tint)))
        (.Ssequence (sk (.Sset id.«ep» (.Ebinop .Oadd (pi id.«ep») (ci 1 tint) (tptr tint)))) body)))
    (sk (.Sset id.«di» (.Ebinop .Osub (tv id.«di») (ci 1 tint) tint)))

/-! ## `refine_sg_hits` -/

/-- `do hts[lab[k]] = 0; while (ptn[k++] > level);` -/
abbrev clearLoopH : statement :=
  (.Sloop
    (sk (.Sassign (ix id.«hts» (ix id.«lab» (tv id.«k»))) (ci 0 tint)))
    (.Ssequence
      (.Ssequence
        (sk (.Sset (idOf 705) (tv id.«k»)))
        (.Sset id.«k» (.Ebinop .Oadd (tv (idOf 705)) (ci 1 tint) tint)))
      (.Sifthenelse
        (.Ebinop .Ogt (ix id.«ptn» (tv (idOf 705))) (tv id.«level») tint)
        .Sskip
        .Sbreak)))

/-- One neighbour `j` of the splitter cell. -/
abbrev edgeBodyH : statement :=
  .Ssequence
    (sk (.Sset id.«k» (ix id.«cst» (tv id.«j»))))
    (sk
      (.Sifthenelse
        (.Ebinop .One (tv id.«k») (tv id.«n») tint)
        (.Ssequence
          (sk
            (.Sifthenelse
              (.Ebinop .One (sx id.«vm» (tv id.«k»)) (.Etempvar id.«mv» tshort) tint)
              (.Ssequence
                (sk (.Sassign (sx id.«vm» (tv id.«k»)) (.Etempvar id.«mv» tshort)))
                (.Ssequence
                  (.Ssequence
                    (.Ssequence
                      (sk (.Sset (idOf 704) (tv id.«hitcells»)))
                      (.Sset id.«hitcells» (.Ebinop .Oadd (tv (idOf 704)) (ci 1 tint) tint)))
                    (.Sassign (ix id.«hcl» (tv (idOf 704))) (tv id.«k»)))
                  clearLoopH))
              .Sskip))
          (sk
            (.Sassign
              (ix id.«hts» (tv id.«j»))
              (.Ebinop .Oadd (ix id.«hts» (tv id.«j»)) (ci 1 tint) tint))))
        .Sskip))

/-- `do { ep = e + v[lab[isplit]]; for (di = d[lab[isplit]]; ...) ... } while (ptn[isplit++] > level);` -/
abbrev countLoopH : statement :=
  (.Sloop
    (.Ssequence
      (setEp (ix id.«lab» (tv id.«isplit»)))
      (.Ssequence
        (sk (.Sset id.«di» (ix id.«d» (ix id.«lab» (tv id.«isplit»)))))
        (downLoop edgeBodyH)))
    (.Ssequence
      (.Ssequence
        (sk (.Sset (idOf 703) (tv id.«isplit»)))
        (.Sset id.«isplit» (.Ebinop .Oadd (tv (idOf 703)) (ci 1 tint) tint)))
      (.Sifthenelse
        (.Ebinop .Ogt (ix id.«ptn» (tv (idOf 703))) (tv id.«level») tint)
        .Sskip
        .Sbreak)))

abbrev hitsBody : statement :=
  .Ssequence (sk (.Sset id.«hitcells» (ci 0 tint)))
    (.Ssequence (sk (.Sset id.«cst» (.Evar id.«nausparse:work1» (tptr tint))))
      (.Ssequence (sk (.Sset id.«hts» (.Evar id.«nausparse:work3» (tptr tint))))
        (.Ssequence (sk (.Sset id.«hcl» (.Evar id.«nausparse:work4» (tptr tint))))
          (.Ssequence (sk (.Sset id.«vm» (.Evar id.«nausparse:vmark1» (tptr tshort))))
            (.Ssequence
              (sk (.Sset id.«mv» (.Ecast (.Evar id.«nausparse:vmark1_val» tshort) tshort)))
              (.Ssequence countLoopH (sk (.Sreturn (some (tv id.«hitcells»))))))))))

kernel_rfl hits_body_eq : sparse.body.«nausparse:refine_sg_hits» = hitsBody

/-! ## `refine_sg_trivhits` -/

/-- One neighbour `j` of the singleton splitter. -/
abbrev edgeBodyT : statement :=
  .Ssequence
    (sk (.Sassign (sx id.«vm2» (tv id.«j»)) (.Etempvar id.«mv2» tshort)))
    (.Ssequence
      (sk (.Sset id.«k» (ix id.«cst» (tv id.«j»))))
      (sk
        (.Sifthenelse
          (.Ebinop .One (tv id.«k») (tv id.«n») tint)
          (sk
            (.Sifthenelse
              (.Ebinop .One (sx id.«vm1» (tv id.«k»)) (.Etempvar id.«mv1» tshort) tint)
              (.Ssequence
                (sk (.Sassign (sx id.«vm1» (tv id.«k»)) (.Etempvar id.«mv1» tshort)))
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset (idOf 704) (tv id.«hitcells»)))
                    (.Sset id.«hitcells» (.Ebinop .Oadd (tv (idOf 704)) (ci 1 tint) tint)))
                  (.Sassign (ix id.«hcl» (tv (idOf 704))) (tv id.«k»))))
              .Sskip))
          .Sskip)))

/-- `j = *ep; ++ep; <body>` -/
abbrev epBody (body : statement) : statement :=
  .Ssequence (sk (.Sset id.«j» (.Ederef (pi id.«ep») tint)))
    (.Ssequence (sk (.Sset id.«ep» (.Ebinop .Oadd (pi id.«ep») (ci 1 tint) (tptr tint)))) body)

/-- `if (di > 0) do { j = *ep; ++ep; edgeBodyT } while (--di > 0);` -/
abbrev edgeLoopT : statement := DoWhile.doDown id.«di» (idOf 703) (epBody edgeBodyT)

abbrev trivhitsBody : statement :=
  .Ssequence (sk (.Sset id.«hitcells» (ci 0 tint)))
    (.Ssequence (sk (.Sset id.«cst» (.Evar id.«nausparse:work1» (tptr tint))))
      (.Ssequence (sk (.Sset id.«hcl» (.Evar id.«nausparse:work4» (tptr tint))))
        (.Ssequence (sk (.Sset id.«vm1» (.Evar id.«nausparse:vmark1» (tptr tshort))))
          (.Ssequence
            (sk (.Sset id.«mv1» (.Ecast (.Evar id.«nausparse:vmark1_val» tshort) tshort)))
            (.Ssequence (sk (.Sset id.«vm2» (.Evar id.«nausparse:vmark2» (tptr tshort))))
              (.Ssequence
                (sk (.Sset id.«mv2» (.Ecast (.Evar id.«nausparse:vmark2_val» tshort) tshort)))
                (.Ssequence (sk (.Sset id.«splitv» (ix id.«lab» (tv id.«isplit»))))
                  (.Ssequence (setEp (tv id.«splitv»))
                    (.Ssequence (sk (.Sset id.«di» (ix id.«d» (tv id.«splitv»))))
                      (.Ssequence edgeLoopT (sk (.Sreturn (some (tv id.«hitcells»))))))))))))))

kernel_rfl trivhits_body_eq : sparse.body.«nausparse:refine_sg_trivhits» = trivhitsBody

end NautyVerified.Proofs.Sparse.Refine
