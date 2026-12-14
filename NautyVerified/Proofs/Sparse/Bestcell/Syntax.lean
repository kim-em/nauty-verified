import NautyVerified.Proofs.Sparse.Testcanlab.Syntax
import NautyVerified.Proofs.Sparse.Freedyn
import NautyVerified.Proofs.DoWhile

/-!
# `bestcell_sg`, factored

The Clight of nausparse.c's `bestcell_sg`, in named pieces; `body_eq` pins
it to `sparse.body.«nausparse:bestcell_sg»`. `START` is `work1`, `SIZE` is
`work1b = work1 + n/2`, `NNTCELL` is `work2`, `HITS` is `work3` and
`COUNT` is `work4` (zeroed, no longer read). The cells a row hits are listed in `stack = work3 + n/2`,
`hitcells` of them (`c_source.sparse_hitlist_source`). Both passes over a row
are in the static `bestcell_sg_count` (`c_source.sparse_bc_out_source`), which
reads `NNTCELL`, `HITS`, `stack` and `SIZE` through its parameters `nn`, `hts`,
`stack` and `sz`, walks the row with `ep` and counts `di` down; its body is
`countBody`, pinned by `count_body_eq`.
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source NautyVerified.Proofs.Sparse
open NautyVerified.Proofs.Sparse.Isautom (sk tv tl iat lat)
open NautyVerified.Proofs.Sparse.Testcanlab (vde jloop)

namespace id
abbrev g : Common.AST.ident := sparse.id.g
abbrev lab : Common.AST.ident := sparse.id.lab
abbrev ptn : Common.AST.ident := sparse.id.ptn
abbrev level : Common.AST.ident := sparse.id.level
abbrev n : Common.AST.ident := sparse.id.n
abbrev v : Common.AST.ident := sparse.id.v
abbrev d : Common.AST.ident := sparse.id.d
abbrev e : Common.AST.ident := sparse.id.e
abbrev i : Common.AST.ident := sparse.id.i
abbrev j : Common.AST.ident := sparse.id.j
abbrev k : Common.AST.ident := sparse.id.k
abbrev di : Common.AST.ident := sparse.id.di
abbrev vi : Common.AST.ident := sparse.id.vi
abbrev nnt : Common.AST.ident := sparse.id.nnt
abbrev maxcnt : Common.AST.ident := sparse.id.maxcnt
abbrev work1b : Common.AST.ident := sparse.id.work1b
abbrev work1 : Common.AST.ident := sparse.id.«nausparse:work1»
abbrev work1Sz : Common.AST.ident := sparse.id.«nausparse:work1_sz»
abbrev work2 : Common.AST.ident := sparse.id.«nausparse:work2»
abbrev work2Sz : Common.AST.ident := sparse.id.«nausparse:work2_sz»
abbrev work3 : Common.AST.ident := sparse.id.«nausparse:work3»
abbrev work3Sz : Common.AST.ident := sparse.id.«nausparse:work3_sz»
abbrev work4 : Common.AST.ident := sparse.id.«nausparse:work4»
abbrev work4Sz : Common.AST.ident := sparse.id.«nausparse:work4_sz»
abbrev t0 : Common.AST.ident := idOf 711
abbrev tj : Common.AST.ident := idOf 712
abbrev tz : Common.AST.ident := idOf 713
abbrev stack : Common.AST.ident := sparse.id.stack
abbrev hitcells : Common.AST.ident := sparse.id.hitcells
abbrev h : Common.AST.ident := sparse.id.h
abbrev nn : Common.AST.ident := sparse.id.nn
abbrev hts : Common.AST.ident := sparse.id.hts
abbrev sz : Common.AST.ident := sparse.id.sz
abbrev cnt : Common.AST.ident := sparse.id.cnt
abbrev ep : Common.AST.ident := sparse.id.ep
/-- The call's result in `bestcell_sg`. -/
abbrev tc : Common.AST.ident := idOf 714
/-- `hitcells++`'s old value in `bestcell_sg_count`. -/
abbrev ch : Common.AST.ident := idOf 704
abbrev td : Common.AST.ident := idOf 703
abbrev th : Common.AST.ident := idOf 705
end id

/-- `w[a]` for the `int *` global `w`. -/
abbrev gat (w : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Evar w (tptr tint)) a (tptr tint)) tint

/-- `NNTCELL[e[vi+j]]`. -/
abbrev nntAt : expr := gat id.work2 (iat id.e (.Ebinop .Oadd (tl id.vi) (tl id.j) tulong))

/-- `lab[START[i]]`. -/
abbrev firstV : expr := iat id.lab (gat id.work1 (tv id.i))

/-- The nontrivial cell at `i`: `START[nnt] = i; j = i;
do NNTCELL[lab[j]] = nnt; while (ptn[j++] > level); SIZE[nnt] = j-i; ++nnt; i = j;` -/
abbrev nontriv : statement :=
  .Ssequence
    (sk (.Sassign (gat id.work1 (tv id.nnt)) (tv id.i)))
    (.Ssequence
      (sk (.Sset id.j (.Ecast (tv id.i) tulong)))
      (.Ssequence
        (.Sloop
          (sk (.Sassign (gat id.work2 (.Ederef (.Ebinop .Oadd (.Etempvar id.lab (tptr tint)) (tl id.j)
            (tptr tint)) tint)) (tv id.nnt)))
          (.Ssequence
            (.Ssequence
              (sk (.Sset id.tj (tl id.j)))
              (.Sset id.j (.Ebinop .Oadd (tl id.tj) (ci 1 tint) tulong)))
            (.Sifthenelse (.Ebinop .Ogt (.Ederef (.Ebinop .Oadd (.Etempvar id.ptn (tptr tint)) (tl id.tj)
              (tptr tint)) tint) (tv id.level) tint) .Sskip .Sbreak)))
        (.Ssequence
          (sk (.Sassign (iat id.work1b (tv id.nnt)) (.Ebinop .Osub (tl id.j) (tv id.i) tulong)))
          (.Ssequence
            (sk (.Sset id.nnt (.Ebinop .Oadd (tv id.nnt) (ci 1 tint) tint)))
            (sk (.Sset id.i (.Ecast (tl id.j) tint)))))))

/-- A singleton at `i`: `NNTCELL[lab[i]] = n; ++i;` -/
abbrev single : statement :=
  .Ssequence
    (sk (.Sassign (gat id.work2 (iat id.lab (tv id.i))) (tv id.n)))
    (sk (.Sset id.i (.Ebinop .Oadd (tv id.i) (ci 1 tint) tint)))

/-- `while (i < n) { if (ptn[i] > level) nontriv else single }` -/
abbrev cellLoop : statement :=
  .Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv id.i) (tv id.n) tint) .Sskip .Sbreak))
      (sk (.Sifthenelse (.Ebinop .Ogt (iat id.ptn (tv id.i)) (tv id.level) tint) nontriv single)))
    .Sskip

/-- `for (i = 0; i < nnt; ++i) <s>` -/
abbrev cloop (s : statement) : statement :=
  .Ssequence
    (sk (.Sset id.i (ci 0 tint)))
    (.Sloop
      (.Ssequence (sk (.Sifthenelse (.Ebinop .Olt (tv id.i) (tv id.nnt) tint) .Sskip .Sbreak)) s)
      (sk (.Sset id.i (.Ebinop .Oadd (tv id.i) (ci 1 tint) tint))))

/-- `HITS[i] = COUNT[i] = 0;` -/
abbrev zero : statement :=
  .Ssequence
    (.Ssequence
      (sk (.Sset id.tz (.Ecast (ci 0 tint) tint)))
      (.Sassign (gat id.work4 (tv id.i)) (tv id.tz)))
    (.Sassign (gat id.work3 (tv id.i)) (tv id.tz))

/-- `int *` temporary `p`. -/
abbrev pi (p : Common.AST.ident) : expr := .Etempvar p (tptr tint)

/-- `hts[cnt] += h;` -/
abbrev addRun : statement :=
  .Sassign (iat id.hts (tv id.cnt)) (.Ebinop .Oadd (iat id.hts (tv id.cnt)) (tv id.h) tint)

/-- `if (cnt != n) hts[cnt] += h;`: the run of hits on cell `cnt` so far, `h` of them, added
to its count. -/
abbrev flush : statement :=
  sk (.Sifthenelse (.Ebinop .One (tv id.cnt) (tv id.n) tint) (sk addRun) .Sskip)

/-- `if (hts[k] == 0) stack[hitcells++] = k;` -/
abbrev push : statement :=
  sk (.Sifthenelse (.Ebinop .Oeq (iat id.hts (tv id.k)) (ci 0 tint) tint)
    (.Ssequence
      (.Ssequence
        (sk (.Sset id.ch (tv id.hitcells)))
        (.Sset id.hitcells (.Ebinop .Oadd (tv id.ch) (ci 1 tint) tint)))
      (.Sassign (iat id.stack (tv id.ch)) (tv id.k)))
    .Sskip)

/-- `k = nn[*ep]; ++ep; if (k != n) { if (k == cnt) ++h; else { flush; push; cnt = k; h = 1; } }`:
`cnt` is the cell of the current run of hits (`n` for none) and `h` its length. -/
abbrev hitBody : statement :=
  .Ssequence
    (sk (.Sset id.k (iat id.nn (.Ederef (pi id.ep) tint))))
    (.Ssequence
      (sk (.Sset id.ep (.Ebinop .Oadd (pi id.ep) (ci 1 tint) (tptr tint))))
      (sk (.Sifthenelse (.Ebinop .One (tv id.k) (tv id.n) tint)
        (sk (.Sifthenelse (.Ebinop .Oeq (tv id.k) (tv id.cnt) tint)
          (sk (.Sset id.h (.Ebinop .Oadd (tv id.h) (ci 1 tint) tint)))
          (.Ssequence flush
            (.Ssequence push
              (.Ssequence (sk (.Sset id.cnt (tv id.k))) (sk (.Sset id.h (ci 1 tint))))))))
        .Sskip)))

/-- `if (di > 0) do body while (--di > 0);` -/
abbrev downLoop (body : statement) : statement := DoWhile.doDown id.di id.td body

/-- `k = stack[h]; if (hts[k] < sz[k]) ++cnt; hts[k] = 0;` -/
abbrev listBody : statement :=
  .Ssequence
    (sk (.Sset id.k (iat id.stack (tv id.h))))
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (iat id.hts (tv id.k)) (iat id.sz (tv id.k)) tint)
        (sk (.Sset id.cnt (.Ebinop .Oadd (tv id.cnt) (ci 1 tint) tint)))
        .Sskip))
      (sk (.Sassign (iat id.hts (tv id.k)) (ci 0 tint))))

/-- `if (hitcells > 0) do s while (++h < hitcells);` -/
abbrev hloop (s : statement) : statement := DoWhile.doUp id.h id.th id.hitcells s

/-- `bestcell_sg_count(e, vi, di, n, nn, hts, stack, sz)`: `hitcells = 0; ep = e + vi;
cnt = n; h = 0; downLoop hitBody; flush; cnt = 0; h = 0; hloop listBody; return cnt;` -/
abbrev countBody : statement :=
  .Ssequence (sk (.Sset id.hitcells (ci 0 tint)))
    (.Ssequence (sk (.Sset id.ep (.Ebinop .Oadd (pi id.e) (tl id.vi) (tptr tint))))
      (.Ssequence (sk (.Sset id.cnt (tv id.n)))
        (.Ssequence (sk (.Sset id.h (ci 0 tint)))
          (.Ssequence (downLoop hitBody)
            (.Ssequence flush
              (.Ssequence (sk (.Sset id.cnt (ci 0 tint)))
                (.Ssequence (sk (.Sset id.h (ci 0 tint)))
                  (.Ssequence (hloop listBody) (sk (.Sreturn (some (tv id.cnt))))))))))))

/-- The call type of `bestcell_sg_count`. -/
abbrev countTy : Cfrontend.Ctypes.type :=
  .Tfunction [tptr tint, tulong, tint, tint, tptr tint, tptr tint, tptr tint, tptr tint] tint
    Common.AST.cc_default

/-- `k = bestcell_sg_count(e,vi,di,n,NNTCELL,HITS,stack,SIZE);` -/
abbrev countCall : statement :=
  .Ssequence
    (sk (.Scall (some id.tc) (.Evar sparse.id.«nausparse:bestcell_sg_count» countTy)
      [pi id.e, tl id.vi, tv id.di, tv id.n, .Evar id.work2 (tptr tint), .Evar id.work3 (tptr tint),
        pi id.stack, pi id.work1b]))
    (.Sset id.k (tv id.tc))

/-- `if (k > maxcnt) { j = i; maxcnt = k; }` -/
abbrev better : statement :=
  sk (.Sifthenelse (.Ebinop .Ogt (tv id.k) (tv id.maxcnt) tint)
    (.Ssequence
      (sk (.Sset id.j (.Ecast (tv id.i) tulong)))
      (sk (.Sset id.maxcnt (tv id.k))))
    .Sskip)

/-- Cell `i` of the pruned loop: `if (maxcnt >= nnt) break; k = lab[START[i]]; di = d[k];
if (di > maxcnt) { vi = v[k]; k = bestcell_sg_count(...); if (k > maxcnt) { j = i; maxcnt = k; } }` -/
abbrev pruneBody : statement :=
  .Ssequence (sk (.Sifthenelse (.Ebinop .Oge (tv id.maxcnt) (tv id.nnt) tint) .Sbreak .Sskip))
    (.Ssequence (sk (.Sset id.k firstV))
      (.Ssequence (sk (.Sset id.di (iat id.d (tv id.k))))
        (sk (.Sifthenelse (.Ebinop .Ogt (tv id.di) (tv id.maxcnt) tint)
          (.Ssequence (sk (.Sset id.vi (lat id.v (tv id.k)))) (.Ssequence countCall better))
          .Sskip))))

/-- `DYNALLOC1(int, work<k>, work<k>_sz, n, "bestcell_sg")`. -/
abbrev dyn (gs gp t1 t2 : Common.AST.ident) : statement :=
  Alloc.dynalloc1 gs gp tint (tv id.n) t1 t2 sparse.id.«nausparse:__stringlit_7» 12

abbrev body : statement :=
  .Ssequence (vde id.g id.v id.d id.e)
    (.Ssequence (dyn id.work1Sz id.work1 (idOf 703) (idOf 704))
      (.Ssequence (dyn id.work2Sz id.work2 (idOf 705) (idOf 706))
        (.Ssequence (dyn id.work3Sz id.work3 (idOf 707) (idOf 708))
          (.Ssequence (dyn id.work4Sz id.work4 (idOf 709) (idOf 710))
            (.Ssequence
              (sk (.Sset id.work1b (.Ebinop .Oadd (.Evar id.work1 (tptr tint))
                (.Ebinop .Odiv (tv id.n) (ci 2 tint) tint) (tptr tint))))
              (.Ssequence
               (sk (.Sset id.stack (.Ebinop .Oadd (.Evar id.work3 (tptr tint))
                 (.Ebinop .Odiv (tv id.n) (ci 2 tint) tint) (tptr tint))))
               (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset id.t0 (.Ecast (ci 0 tint) tint)))
                    (.Sset id.nnt (tv id.t0)))
                  (.Sset id.i (tv id.t0)))
                (.Ssequence cellLoop
                  (.Ssequence
                    (sk (.Sifthenelse (.Ebinop .Oeq (tv id.nnt) (ci 0 tint) tint)
                      (sk (.Sreturn (some (tv id.n)))) .Sskip))
                    (.Ssequence (cloop zero)
                      (.Ssequence
                        (sk (.Sset id.j (.Ecast (ci 0 tint) tulong)))
                        (.Ssequence
                          (sk (.Sset id.maxcnt (.Eunop .Oneg (ci 1 tint) tint)))
                          (.Ssequence (cloop pruneBody)
                            (sk (.Sreturn (some (.Ecast (.Ederef (.Ebinop .Oadd
                              (.Evar id.work1 (tptr tint)) (tl id.j) (tptr tint)) tint)
                              tint)))))))))))))))))

kernel_rfl body_eq : sparse.body.«nausparse:bestcell_sg» = body

kernel_rfl count_body_eq : sparse.body.«nausparse:bestcell_sg_count» = countBody

end NautyVerified.Proofs.Sparse.Bestcell
