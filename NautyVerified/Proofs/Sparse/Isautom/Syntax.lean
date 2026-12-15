import NautyVerified.Proofs.Sparse.Marks

/-!
# `isautom_sg`, factored

The Clight of nausparse.c's `isautom_sg`; `body_eq` pins it to `sparse.body.isautom_sg`.
The named pieces `vde` to `row` are the Clight of the loop `isautom_sg` ran before it called
`isautom_sg_core`; `Loops.lean` proves its two do-while loops, which `bestcell_sg` and others
share in form.
-/

namespace NautyVerified.Proofs.Sparse.Isautom

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source NautyVerified.Proofs.Sparse

namespace id
abbrev g : Common.AST.ident := sparse.id.g
abbrev p : Common.AST.ident := sparse.id.p
abbrev digraph : Common.AST.ident := sparse.id.digraph
abbrev m : Common.AST.ident := sparse.id.m
abbrev n : Common.AST.ident := sparse.id.n
abbrev v : Common.AST.ident := sparse.id.v
abbrev d : Common.AST.ident := sparse.id.d
abbrev e : Common.AST.ident := sparse.id.e
abbrev i : Common.AST.ident := sparse.id.i
abbrev pi : Common.AST.ident := sparse.id.pi
abbrev di : Common.AST.ident := sparse.id.di
abbrev vi : Common.AST.ident := sparse.id.vi
abbrev vpi : Common.AST.ident := sparse.id.vpi
abbrev j : Common.AST.ident := sparse.id.j
abbrev ij : Common.AST.ident := sparse.id.ij
abbrev wp : Common.AST.ident := sparse.id.wp
abbrev mark : Common.AST.ident := sparse.id.mark
abbrev tv : Common.AST.ident := sparse.id.tv
abbrev t1 : Common.AST.ident := idOf 703
abbrev t3 : Common.AST.ident := idOf 704
abbrev t4 : Common.AST.ident := idOf 705
abbrev t2 : Common.AST.ident := idOf 706
end id

abbrev sk (s : statement) : statement := .Ssequence .Sskip s
abbrev tv (x : Common.AST.ident) : expr := .Etempvar x tint
abbrev tl (x : Common.AST.ident) : expr := .Etempvar x tulong

/-- `q[a]` for an `int *` temporary `q`. -/
abbrev iat (q : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar q (tptr tint)) a (tptr tint)) tint
/-- `v[a]`. -/
abbrev lat (q : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar q (tptr tulong)) a (tptr tulong)) tulong
/-- `vmark1[a]`. -/
abbrev mat (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Evar Sparse.id.vmark1 (tptr tshort)) a (tptr tshort)) tshort
/-- `mark[a]`, for the `short *` temporary `mark`. -/
abbrev kat (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar id.mark (tptr tshort)) a (tptr tshort)) tshort
/-- `*wp`. -/
abbrev wat : expr := .Ederef (.Etempvar id.wp (tptr tint)) tint

/-- `SG_VDE(g, v, d, e)`. -/
abbrev vde : statement :=
  .Sloop
    (.Ssequence
      (sk (.Sset id.v (sgField id.g sparse.id.v (tptr tulong))))
      (.Ssequence
        (sk (.Sset id.d (sgField id.g sparse.id.d (tptr tint))))
        (sk (.Sset id.e (sgField id.g sparse.id.e (tptr tint))))))
    (sk .Sbreak)

/-- `++wp;` -/
abbrev bump : statement :=
  sk (.Sset id.wp (.Ebinop .Oadd (.Etempvar id.wp (tptr tint)) (ci 1 tint) (tptr tint)))

/-- `while (--di > 0)`, through the temporary `t`. -/
abbrev dec (t : Common.AST.ident) : statement :=
  .Ssequence
    (.Ssequence
      (sk (.Sset t (.Ecast (.Ebinop .Osub (tv id.di) (ci 1 tint) tint) tint)))
      (.Sset id.di (tv t)))
    (.Sifthenelse (.Ebinop .Ogt (tv t) (ci 0 tint) tint) .Sskip .Sbreak)

/-- `do { mark[p[*wp]] = tv; ++wp; } while (--di > 0);` -/
abbrev markLoop : statement :=
  .Sloop (.Ssequence (sk (.Sassign (kat (iat id.p wat)) (.Etempvar id.tv tshort))) bump) (dec id.t3)

/-- `do { if (mark[*wp] != tv) return FALSE; ++wp; } while (--di > 0);` -/
abbrev checkLoop : statement :=
  .Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .One (kat wat) (.Etempvar id.tv tshort) tint)
        (sk (.Sreturn (some (ci 0 tint)))) .Sskip))
      bump)
    (dec id.t4)

/-- `if (di > 0) { mark = vmark1; tv = vmark1_val; wp = e + vi; <markLoop>;
wp = e + vpi; di = d[pi]; <checkLoop> }` -/
abbrev loops : statement :=
  sk (.Sifthenelse (.Ebinop .Ogt (tv id.di) (ci 0 tint) tint)
    (.Ssequence (sk (.Sset id.mark (.Evar Sparse.id.vmark1 (tptr tshort))))
      (.Ssequence (sk (.Sset id.tv (.Ecast (.Evar Sparse.id.vmark1Val tshort) tshort)))
        (.Ssequence
          (sk (.Sset id.wp (.Ebinop .Oadd (.Etempvar id.e (tptr tint)) (tl id.vi) (tptr tint))))
          (.Ssequence markLoop
            (.Ssequence
              (sk (.Sset id.wp (.Ebinop .Oadd (.Etempvar id.e (tptr tint)) (tl id.vpi) (tptr tint))))
              (.Ssequence (sk (.Sset id.di (iat id.d (tv id.pi)))) checkLoop))))))
    .Sskip)

/-- The body for a moved vertex `i`. -/
abbrev moved : statement :=
  .Ssequence (sk (.Sset id.pi (iat id.p (tv id.i))))
    (.Ssequence (sk (.Sset id.di (iat id.d (tv id.i))))
      (.Ssequence
        (sk (.Sifthenelse (.Ebinop .One (iat id.d (tv id.pi)) (tv id.di) tint)
          (sk (.Sreturn (some (ci 0 tint)))) .Sskip))
        (.Ssequence (sk (.Sset id.vi (lat id.v (tv id.i))))
          (.Ssequence (sk (.Sset id.vpi (lat id.v (tv id.pi))))
            (.Ssequence (resetmarks1 id.t1 id.ij) loops)))))

/-- The body of the loop over `i`. -/
abbrev row : statement :=
  .Ssequence
    (sk (.Sifthenelse (.Ebinop .One (iat id.p (tv id.i)) (tv id.i) tint)
      (.Sset id.t2 (ci 1 tint))
      (sk (.Sset id.t2 (.Ecast (tv id.digraph) tbool)))))
    (.Sifthenelse (tv id.t2) moved .Sskip)

/-- `isautom_sg`: `preparemarks1(n)`, the stores into `nv_iasg_arg` (`SG_VDE`, `elen` with the
`nv_sg_e0` fix, `p`, `mark`, `marksz`, `digraph`, `n`, `val`), `r = isautom_sg_core(&nv_iasg_arg)`,
`vmark1_val = (short)nv_iasg_arg.val` and `return (boolean)r`. -/
abbrev body : statement :=
  (.Ssequence
    (.Ssequence
      .Sskip
      (.Scall none (.Evar sparse.id.«nausparse:preparemarks1» (tfun [tulong] .Tvoid)) [(.Etempvar sparse.id.«n» tint)]))
    (.Ssequence
      (.Sloop
        (.Ssequence
          (.Ssequence
            .Sskip
            (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«v» (tptr tulong)) (.Efield (.Ederef (.Ecast (.Etempvar sparse.id.«g» (tptr tulong)) (tptr (.Tstruct sparse.id.«_1406» noattr))) (.Tstruct sparse.id.«_1406» noattr)) sparse.id.«v» (tptr tulong))))
          (.Ssequence
            (.Ssequence
              .Sskip
              (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«d» (tptr tint)) (.Efield (.Ederef (.Ecast (.Etempvar sparse.id.«g» (tptr tulong)) (tptr (.Tstruct sparse.id.«_1406» noattr))) (.Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint))))
            (.Ssequence
              .Sskip
              (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«e» (tptr tint)) (.Efield (.Ederef (.Ecast (.Etempvar sparse.id.«g» (tptr tulong)) (tptr (.Tstruct sparse.id.«_1406» noattr))) (.Tstruct sparse.id.«_1406» noattr)) sparse.id.«e» (tptr tint))))))
        (.Ssequence
          .Sskip
          .Sbreak))
      (.Ssequence
        (.Ssequence
          .Sskip
          (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«elen» tulong) (.Efield (.Ederef (.Ecast (.Etempvar sparse.id.«g» (tptr tulong)) (tptr (.Tstruct sparse.id.«_1406» noattr))) (.Tstruct sparse.id.«_1406» noattr)) sparse.id.«nde» tulong)))
        (.Ssequence
          (.Ssequence
            .Sskip
            (.Sifthenelse (.Ebinop .Oeq (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«elen» tulong) (ci 0 tint) tint)
              (.Ssequence
                (.Ssequence
                  .Sskip
                  (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«e» (tptr tint)) (.Evar sparse.id.«nausparse:nv_sg_e0» (tarray tint 1))))
                (.Ssequence
                  .Sskip
                  (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«elen» tulong) (ci 1 tint))))
              .Sskip))
          (.Ssequence
            (.Ssequence
              .Sskip
              (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«p» (tptr tint)) (.Etempvar sparse.id.«p» (tptr tint))))
            (.Ssequence
              (.Ssequence
                .Sskip
                (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«mark» (tptr tshort)) (.Evar sparse.id.«nausparse:vmark1» (tptr tshort))))
              (.Ssequence
                (.Ssequence
                  .Sskip
                  (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«marksz» tulong) (.Evar sparse.id.«nausparse:vmark1_sz» tulong)))
                (.Ssequence
                  (.Ssequence
                    .Sskip
                    (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«digraph» tint) (.Etempvar sparse.id.«digraph» tint)))
                  (.Ssequence
                    (.Ssequence
                      .Sskip
                      (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«n» tint) (.Etempvar sparse.id.«n» tint)))
                    (.Ssequence
                      (.Ssequence
                        .Sskip
                        (.Sassign (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«val» tint) (.Evar sparse.id.«nausparse:vmark1_val» tshort)))
                      (.Ssequence
                        (.Ssequence
                          (.Ssequence
                            .Sskip
                            (.Scall (some (idOf 703)) (.Evar sparse.id.«isautom_sg_core» (tfun [(tptr (.Tstruct sparse.id.«nv_iasg» noattr))] tlong)) [(.Eaddrof (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) (tptr (.Tstruct sparse.id.«nv_iasg» noattr)))]))
                          (.Sset sparse.id.«r» (.Etempvar (idOf 703) tlong)))
                        (.Ssequence
                          (.Ssequence
                            .Sskip
                            (.Sassign (.Evar sparse.id.«nausparse:vmark1_val» tshort) (.Ecast (.Efield (.Evar sparse.id.«nausparse:nv_iasg_arg» (.Tstruct sparse.id.«nv_iasg» noattr)) sparse.id.«val» tint) tshort)))
                          (.Ssequence
                            .Sskip
                            (.Sreturn (some (.Ecast (.Etempvar sparse.id.«r» tlong) tint))))))))))))))))

kernel_rfl body_eq : sparse.body.isautom_sg = body

end NautyVerified.Proofs.Sparse.Isautom
