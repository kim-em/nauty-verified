import NautyVerified.Proofs.Updatecan.Syntax
import NautyVerified.Proofs.Set.Global
import NautyVerified.Proofs.Set.Elem
import NautyVerified.Logic.ForFrom
import NautyVerified.Proofs.Refine.Syntax
import NautyVerified.Proofs.Refine.DialectT

/-!
# `bestcell` and `bestcell_core`, factored

The Clight of naugraph.c's `bestcell_core` (`long bestcell_core(struct nv_bc *a)`), in named
pieces; `coreBody_eq` pins it to `dense.body.bestcell_core`. It loads its arguments from the
struct into temporaries (`coreLoads`), so `workperm`, `workset` and `bucket` are the
temporaries `id.wp`, `id.ws`, `id.bk`, zeroes `workperm[0..n)` and `bucket[0..n)` (`zeroLoop`:
four `int`s of each by two 8-byte stores per pass, `zeroQuad`, then one of each, `zeroTail`;
check39 BZ, moved from `bestcell`), and sets bits by shifts (`NV_ADD`). The static
`bestcell` (`body_eq`) keeps its three `DYNALLOC1`s, stores the struct `nv_bc_arg`'s fields (`bcArgs`), clears
`workset` (`wsClear`), so the regions `bestcell_core` reads hold plain bytes, and calls
`bestcell_core` (`coreCall`).
-/

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk pv)
open NautyVerified.Proofs.Updatecan (tv labAt row)


namespace id
abbrev g : Common.AST.ident := dense.id.g
abbrev lab : Common.AST.ident := dense.id.lab
abbrev ptn : Common.AST.ident := dense.id.ptn
abbrev level : Common.AST.ident := dense.id.level
abbrev tc_level : Common.AST.ident := dense.id.tc_level
abbrev m : Common.AST.ident := dense.id.m
abbrev n : Common.AST.ident := dense.id.n
abbrev i : Common.AST.ident := dense.id.i
abbrev gp : Common.AST.ident := dense.id.gp
abbrev sw1 : Common.AST.ident := dense.id.setword1
abbrev sw2 : Common.AST.ident := dense.id.setword2
abbrev v1 : Common.AST.ident := dense.id.v1
abbrev v2 : Common.AST.ident := dense.id.v2
abbrev nnt : Common.AST.ident := dense.id.nnt
abbrev es : Common.AST.ident := dense.id.es_
/-- `bestcell_core`'s argument `a`. -/
abbrev a : Common.AST.ident := dense.id.a
/-- `bestcell_core`'s local copies of `workperm`, `workset` and `bucket`. -/
abbrev wp : Common.AST.ident := dense.id.workperm__1
abbrev ws : Common.AST.ident := dense.id.workset__1
abbrev bk : Common.AST.ident := dense.id.bucket__1
/-- naugraph.c's `DYNALLSTAT` globals, which `bestcell` allocates. -/
abbrev gwp : Common.AST.ident := dense.id.«naugraph:workperm»
abbrev wsz : Common.AST.ident := dense.id.«naugraph:workperm_sz»
abbrev gws : Common.AST.ident := dense.id.«naugraph:workset»
abbrev wssz : Common.AST.ident := dense.id.«naugraph:workset_sz»
abbrev gbk : Common.AST.ident := dense.id.«naugraph:bucket»
abbrev bksz : Common.AST.ident := dense.id.«naugraph:bucket_sz»
/-- `bestcell`'s local copies `wp` and `b` of `workperm` and `bucket`. -/
abbrev zwp : Common.AST.ident := dense.id.wp
abbrev zb : Common.AST.ident := dense.id.b
abbrev msg : Common.AST.ident := dense.id.«naugraph:__stringlit_5»
/-- `bestcell`'s temporaries. -/
abbrev t3 : Common.AST.ident := idOf 703
abbrev t4 : Common.AST.ident := idOf 704
abbrev t5 : Common.AST.ident := idOf 705
abbrev t6 : Common.AST.ident := idOf 706
abbrev t7 : Common.AST.ident := idOf 707
abbrev t8 : Common.AST.ident := idOf 708
abbrev tE : Common.AST.ident := idOf 709
abbrev res : Common.AST.ident := idOf 710
/-- `bestcell_core`'s temporaries. -/
abbrev t9 : Common.AST.ident := idOf 703
abbrev t10 : Common.AST.ident := idOf 704
abbrev t11 : Common.AST.ident := idOf 705
abbrev t12 : Common.AST.ident := idOf 706
abbrev t13 : Common.AST.ident := idOf 707
abbrev t14 : Common.AST.ident := idOf 708
abbrev t15 : Common.AST.ident := idOf 709
end id

abbrev lv (x : Common.AST.ident) : expr := .Etempvar x tulong

/-- `ptn[e]`. -/
abbrev ptnAt (e : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar id.ptn (tptr tint)) e (tptr tint)) tint

/-- `ptn[i] > level`. -/
abbrev ptnGt : expr := .Ebinop .Ogt (ptnAt (tv id.i)) (tv id.level) tint

/-- `p[e]` for an `int *` temporary `p`. -/
abbrev tat (p : Common.AST.ident) (e : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar p (tptr tint)) e (tptr tint)) tint

/-- `workperm[e]`. -/
abbrev wat (e : expr) : expr := tat id.wp e

/-- `bucket[e]`. -/
abbrev bat (e : expr) : expr := tat id.bk e

/-- `workset[e]`. -/
abbrev wsAt (e : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar id.ws (tptr tulong)) e (tptr tulong)) tulong

/-- `workset[e] == 0`. -/
abbrev wsZero (e : expr) : expr := .Ebinop .Oeq (wsAt e) (ci 0 tint) tint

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

/-- `++i` until `i` holds the cell end: `while (ptn[i] > level) ++i;` -/
abbrev skipCell : statement :=
  .Sloop
    (.Ssequence (sk (.Sifthenelse ptnGt .Sskip .Sbreak))
      (sk (.Sset id.i (.Ebinop .Oadd (tv id.i) (ci 1 tint) tint))))
    .Sskip

/-- `if (ptn[i] > level) { workperm[nnt++] = i; skipCell }` -/
abbrev startBody : statement :=
  sk (.Sifthenelse ptnGt
    (.Ssequence
      (.Ssequence
        (.Ssequence (sk (.Sset id.t10 (tv id.nnt)))
          (.Sset id.nnt (.Ebinop .Oadd (tv id.t10) (ci 1 tint) tint)))
        (.Sassign (wat (tv id.t10)) (tv id.i)))
      skipCell)
    .Sskip)

/-- `while (i < n) { startBody; ++i; }` -/
abbrev starts : statement :=
  .Sloop
    (.Ssequence (sk (.Sifthenelse (.Ebinop .Olt (tv id.i) (tv id.n) tint) .Sskip .Sbreak))
      (.Ssequence startBody (sk (.Sset id.i (.Ebinop .Oadd (tv id.i) (ci 1 tint) tint)))))
    .Sskip

/-- `i = nnt = 0;` -/
abbrev init : statement :=
  .Ssequence
    (.Ssequence (sk (.Sset id.t9 (.Ecast (ci 0 tint) tint))) (.Sset id.nnt (tv id.t9)))
    (.Sset id.i (tv id.t9))

/-- `if (nnt == 0) return n;` -/
abbrev ret0 : statement :=
  sk (.Sifthenelse (.Ebinop .Oeq (tv id.nnt) (ci 0 tint) tint) (sk (.Sreturn (some (tv id.n))))
    .Sskip)

/-- `for (i = nnt; --i >= 0;) bucket[i] = 0;` -/
abbrev clear : statement :=
  .Ssequence (sk (.Sset id.i (tv id.nnt)))
    (.Sloop
      (.Ssequence
        (.Ssequence
          (.Ssequence (sk (.Sset id.t11 (.Ecast (.Ebinop .Osub (tv id.i) (ci 1 tint) tint) tint)))
            (.Sset id.i (tv id.t11)))
          (.Sifthenelse (.Ebinop .Oge (tv id.t11) (ci 0 tint) tint) .Sskip .Sbreak))
        (sk (.Sassign (bat (tv id.i)) (ci 0 tint))))
      .Sskip)

/-- `workperm[nnt + e]`: the representative row index stored by `reps`. -/
abbrev repAt (e : expr) : expr := wat (.Ebinop .Oadd (tv id.nnt) e tint)

/-- `for (i = 0; i < nnt; ++i) workperm[nnt+i] = lab[workperm[i]];` -/
abbrev reps : statement :=
  NautyVerified.Logic.forLoop id.i id.nnt
    (sk (.Sassign (repAt (tv id.i)) (labAt (wat (tv id.i)))))

/-- `EMPTYSET(workset, m)` -/
abbrev clearWS : statement := Set.emptySet id.ws id.m id.es id.t12

/-- `NV_ADD(workset, lab[i])` -/
abbrev addLab : statement := Refine.nvAdd id.ws (labAt (tv id.i))

/-- `do { ++i; ADDELEMENT(workset, lab[i]); } while (ptn[i] > level);` -/
abbrev addCell : statement :=
  .Sloop
    (.Ssequence (sk (.Sset id.i (.Ebinop .Oadd (tv id.i) (ci 1 tint) tint))) addLab)
    (sk (.Sifthenelse ptnGt .Sskip .Sbreak))

/-- `gp[e]`. -/
abbrev gpAt (e : expr) : expr :=
  .Ederef (.Ebinop .Oadd (pv id.gp) e (tptr tulong)) tulong

/-- `for (i = wn; --i >= wlo;) { setword1 |= …; setword2 |= …; }`: the word loop over the
cell set's window `[wlo, wn)` (`scanLo`, `scanHi`). -/
abbrev orLoop : statement :=
  .Ssequence (sk (.Sset id.i (tv dense.id.wn)))
    (.Sloop
      (.Ssequence
        (.Ssequence
          (.Ssequence (sk (.Sset id.t14 (.Ecast (.Ebinop .Osub (tv id.i) (ci 1 tint) tint) tint)))
            (.Sset id.i (tv id.t14)))
          (.Sifthenelse (.Ebinop .Oge (tv id.t14) (tv dense.id.wlo) tint) .Sskip .Sbreak))
        (.Ssequence
          (sk (.Sset id.sw1 (.Ebinop .Oor (lv id.sw1)
            (.Ebinop .Oand (wsAt (tv id.i)) (gpAt (tv id.i)) tulong) tulong)))
          (sk (.Sset id.sw2 (.Ebinop .Oor (lv id.sw2)
            (.Ebinop .Oand (wsAt (tv id.i)) (.Eunop .Onotint (gpAt (tv id.i)) tulong) tulong) tulong)))))
      .Sskip)

/-- `++bucket[e]`. -/
abbrev bump (e : expr) : statement :=
  sk (.Sassign (bat e) (.Ebinop .Oadd (bat e) (ci 1 tint) tint))

/-- `if (setword1 != 0 && setword2 != 0) { ++bucket[v1]; ++bucket[v2]; }` -/
abbrev test : statement :=
  .Ssequence
    (sk (.Sifthenelse (.Ebinop .One (lv id.sw1) (ci 0 tint) tint)
      (sk (.Sset id.t15 (.Ecast (.Ebinop .One (lv id.sw2) (ci 0 tint) tint) tbool)))
      (.Sset id.t15 (ci 0 tint))))
    (.Sifthenelse (tv id.t15) (.Ssequence (bump (tv id.v1)) (bump (tv id.v2))) .Sskip)

/-- The body of the `v1` loop. -/
abbrev pair : statement :=
  .Ssequence (sk (.Sset id.gp (row id.g (repAt (tv id.v1)))))
    (.Ssequence
      (.Ssequence
        (.Ssequence (sk (.Sset id.t13 (.Ecast (ci 0 tint) tulong))) (.Sset id.sw2 (lv id.t13)))
        (.Sset id.sw1 (lv id.t13)))
      (.Ssequence orLoop test))

/-- `for (v1 = 0; v1 < v2; ++v1) pair` -/
abbrev pairs : statement := NautyVerified.Logic.forLoop id.v1 id.v2 pair

/-- The window path of the `v2` loop: build the cell's set, find its window, test each row. -/
abbrev rowWin : statement :=
  .Ssequence clearWS
    (.Ssequence (sk (.Sset id.i (.Ebinop .Osub (wat (tv id.v2)) (ci 1 tint) tint)))
      (.Ssequence addCell (.Ssequence scanLo (.Ssequence scanHi pairs))))

/-- `(gp[wlo] >> setword1) ^ (gp[wn] >> setword2)) & 1` -/
abbrev testBE : expr :=
  .Ebinop .Oand
    (.Ebinop .Oxor (.Ebinop .Oshr (gpAt (tv dense.id.wlo)) (lv id.sw1) tulong)
      (.Ebinop .Oshr (gpAt (tv dense.id.wn)) (lv id.sw2) tulong) tulong)
    (ci 1 tint) tulong

/-- `if (((gp[wlo] >> setword1) ^ (gp[wn] >> setword2)) & 1) { ++bucket[v1]; ++bucket[v2]; }` -/
abbrev testB : statement :=
  sk (.Sifthenelse testBE (.Ssequence (bump (tv id.v1)) (bump (tv id.v2))) .Sskip)

/-- The body of the `v1` loop for a two-member cell. -/
abbrev pairB : statement :=
  .Ssequence (sk (.Sset id.gp (row id.g (repAt (tv id.v1))))) testB

/-- `for (v1 = 0; v1 < v2; ++v1) pairB` -/
abbrev pairsB : statement := NautyVerified.Logic.forLoop id.v1 id.v2 pairB

/-- The two-member path: `wlo = lab[i]; wn = lab[i+1];`, the shifts and word indices, and the
`v1` loop. -/
abbrev rowPair : statement :=
  .Ssequence (sk (.Sset dense.id.wlo (labAt (tv id.i))))
    (.Ssequence (sk (.Sset dense.id.wn (labAt (.Ebinop .Oadd (tv id.i) (ci 1 tint) tint))))
      (.Ssequence (sk (.Sset id.sw1 (.Ecast (.Ebinop .Osub (ci 63 tint)
          (.Ebinop .Oand (tv dense.id.wlo) (ci 63 tint) tint) tint) tulong)))
        (.Ssequence (sk (.Sset id.sw2 (.Ecast (.Ebinop .Osub (ci 63 tint)
            (.Ebinop .Oand (tv dense.id.wn) (ci 63 tint) tint) tint) tulong)))
          (.Ssequence (sk (.Sset dense.id.wlo (.Ebinop .Oshr (tv dense.id.wlo) (ci 6 tint) tint)))
            (.Ssequence (sk (.Sset dense.id.wn (.Ebinop .Oshr (tv dense.id.wn) (ci 6 tint) tint)))
              pairsB)))))

/-- The body of the `v2` loop: `i = workperm[v2]; if (ptn[i+1] <= level) rowPair else rowWin`. -/
abbrev rowBody : statement :=
  .Ssequence (sk (.Sset id.i (wat (tv id.v2))))
    (sk (.Sifthenelse (.Ebinop .Ole (ptnAt (.Ebinop .Oadd (tv id.i) (ci 1 tint) tint)) (tv id.level) tint)
      rowPair rowWin))

/-- `for (v2 = 1; v2 < nnt; ++v2) rowBody` -/
abbrev rows : statement := NautyVerified.Logic.forLoopFrom 1 id.v2 id.nnt rowBody

/-- `if (bucket[i] > v2) { v1 = i; v2 = bucket[i]; }` -/
abbrev amBody : statement :=
  sk (.Sifthenelse (.Ebinop .Ogt (bat (tv id.i)) (tv id.v2) tint)
    (.Ssequence (sk (.Sset id.v1 (tv id.i))) (sk (.Sset id.v2 (bat (tv id.i)))))
    .Sskip)

/-- `for (i = 1; i < nnt; ++i) amBody` -/
abbrev amLoop : statement := NautyVerified.Logic.forLoopFrom 1 id.i id.nnt amBody

/-- The argmax and `return workperm[v1];` -/
abbrev argmax : statement :=
  .Ssequence (sk (.Sset id.v1 (ci 0 tint)))
    (.Ssequence (sk (.Sset id.v2 (bat (ci 0 tint))))
      (.Ssequence amLoop (sk (.Sreturn (some (.Ecast (wat (tv id.v1)) tint))))))

/-- `a->f` in `bestcell_core`. -/
abbrev afld (f : Common.AST.ident) (ty : type) : expr :=
  .Efield (.Ederef (.Etempvar id.a (tptr (Tstruct dense.id.«nv_bc» noattr))) (Tstruct dense.id.«nv_bc» noattr))
    f ty

/-- `bestcell_core`'s nine loads of its arguments, then `rest`. -/
abbrev coreLoads (rest : statement) : statement :=
  .Ssequence (sk (.Sset id.g (afld dense.id.«g» (tptr tulong))))
  (.Ssequence (sk (.Sset id.lab (afld dense.id.«lab» (tptr tint))))
  (.Ssequence (sk (.Sset id.ptn (afld dense.id.«ptn» (tptr tint))))
  (.Ssequence (sk (.Sset id.wp (afld dense.id.«workperm» (tptr tint))))
  (.Ssequence (sk (.Sset id.ws (afld dense.id.«workset» (tptr tulong))))
  (.Ssequence (sk (.Sset id.bk (afld dense.id.«bucket» (tptr tint))))
  (.Ssequence (sk (.Sset id.level (afld dense.id.«level» tint)))
  (.Ssequence (sk (.Sset id.m (afld dense.id.«m» tint)))
  (.Ssequence (sk (.Sset id.n (afld dense.id.«n» tint))) rest))))))))

/-- `bestcell_core`'s scan, after the loads. -/
abbrev coreScan : statement :=
  .Ssequence init
    (.Ssequence starts
      (.Ssequence ret0
        (.Ssequence clear (.Ssequence reps (.Ssequence rows argmax)))))

/-- The union `nv_arg`. -/
abbrev bcU : expr := .Evar dense.id.«naugraph:nv_arg» (Tunion dense.id.«nv_args» noattr)

/-- The type of `nv_bc_arg`. -/
abbrev bcTy : type := Tstruct dense.id.«nv_bc» noattr

/-- `nv_bc_arg`, the union's member `nv_arg.bc`. -/
abbrev bcArg : expr := .Efield bcU dense.id.«bc» bcTy

/-- `nv_bc_arg.f = e;` -/
abbrev setFieldB (f : Common.AST.ident) (ty : type) (e : expr) : statement :=
  sk (.Sassign (.Efield bcArg f ty) e)

/-- The nine stores of `bestcell_core`'s arguments into `nv_bc_arg`, then `rest`. -/
abbrev bcArgs (rest : statement) : statement :=
  .Ssequence (setFieldB dense.id.«g» (tptr tulong) (.Etempvar id.g (tptr tulong)))
  (.Ssequence (setFieldB dense.id.«lab» (tptr tint) (.Etempvar id.lab (tptr tint)))
  (.Ssequence (setFieldB dense.id.«ptn» (tptr tint) (.Etempvar id.ptn (tptr tint)))
  (.Ssequence (setFieldB dense.id.«workperm» (tptr tint) (.Evar id.gwp (tptr tint)))
  (.Ssequence (setFieldB dense.id.«workset» (tptr tulong) (.Evar id.gws (tptr tulong)))
  (.Ssequence (setFieldB dense.id.«bucket» (tptr tint) (.Evar id.gbk (tptr tint)))
  (.Ssequence (setFieldB dense.id.«level» tint (tv id.level))
  (.Ssequence (setFieldB dense.id.«m» tint (tv id.m))
  (.Ssequence (setFieldB dense.id.«n» tint (tv id.n)) rest))))))))

/-- `EMPTYSET(workset,m);` for the global `workset`. -/
abbrev wsClear : statement := Set.emptySetG id.gws id.m id.es id.tE

/-- `return (int)bestcell_core(&nv_bc_arg);` -/
abbrev coreCall : statement :=
  .Ssequence
    (sk (.Scall (some id.res) (.Evar dense.id.bestcell_core (tfun [tptr bcTy] tlong))
      [.Eaddrof bcArg (tptr bcTy)]))
    (.Sreturn (some (.Ecast (.Etempvar id.res tlong) tint)))

/-- `*(long *)(e) = 0;` -/
abbrev lzero (e : expr) : statement :=
  sk (.Sassign (.Ederef (.Ecast e (tptr tlong)) tlong) (ci 0 tint))

/-- `p + e` for an `int *` temporary `p`. -/
abbrev padd (p : Common.AST.ident) (e : expr) : expr :=
  .Ebinop .Oadd (.Etempvar p (tptr tint)) e (tptr tint)

/-- `p + i + 2` for an `int *` temporary `p`. -/
abbrev padd2 (p : Common.AST.ident) : expr :=
  .Ebinop .Oadd (padd p (tv id.i)) (ci 2 tint) (tptr tint)

/-- `for (i = 0; i < n - 3; i += 4) { *(long *)(wp + i) = 0; *(long *)(wp + i + 2) = 0;
    *(long *)(b + i) = 0; *(long *)(b + i + 2) = 0; }` -/
abbrev zeroQuad : statement :=
  .Ssequence
    (.Ssequence .Sskip (.Sset id.i (ci 0 tint)))
    (.Sloop
      (.Ssequence
        (.Ssequence .Sskip
          (.Sifthenelse (.Ebinop .Olt (tv id.i) (.Ebinop .Osub (tv id.n) (ci 3 tint) tint) tint)
            .Sskip .Sbreak))
        (.Ssequence (lzero (padd id.zwp (tv id.i)))
          (.Ssequence (lzero (padd2 id.zwp))
            (.Ssequence (lzero (padd id.zb (tv id.i))) (lzero (padd2 id.zb))))))
      (.Ssequence .Sskip (.Sset id.i (.Ebinop .Oadd (tv id.i) (ci 4 tint) tint))))

/-- `for (; i < n; ++i) { wp[i] = 0; b[i] = 0; }` -/
abbrev zeroTail : statement :=
  .Sloop
    (.Ssequence
      (.Ssequence .Sskip
        (.Sifthenelse (.Ebinop .Olt (tv id.i) (tv id.n) tint) .Sskip .Sbreak))
      (.Ssequence (sk (.Sassign (tat id.zwp (tv id.i)) (ci 0 tint)))
        (sk (.Sassign (tat id.zb (tv id.i)) (ci 0 tint)))))
    (.Ssequence .Sskip (.Sset id.i (.Ebinop .Oadd (tv id.i) (ci 1 tint) tint)))

/-- `wp = workperm; b = bucket;` (the temporaries `bestcell_core` loaded), the two loops
    zeroing `workperm[0..n)` and `bucket[0..n)`, then `rest`. -/
abbrev zeroLoop (rest : statement) : statement :=
  .Ssequence (sk (.Sset id.zwp (.Etempvar id.wp (tptr tint))))
    (.Ssequence (sk (.Sset id.zb (.Etempvar id.bk (tptr tint))))
      (.Ssequence zeroQuad (.Ssequence zeroTail rest)))

abbrev coreBody : statement := coreLoads (zeroLoop coreScan)

kernel_rfl coreBody_eq : dense.body.bestcell_core = coreBody

abbrev body : statement :=
  .Ssequence (Alloc.dynalloc1 id.wsz id.gwp tint (tv id.n) id.t3 id.t4 id.msg 9)
    (.Ssequence (Alloc.dynalloc1 id.wssz id.gws tulong (tv id.m) id.t5 id.t6 id.msg 9)
      (.Ssequence
        (Alloc.dynalloc1 id.bksz id.gbk tint (.Ebinop .Oadd (tv id.n) (ci 2 tint) tint) id.t7 id.t8 id.msg 9)
        (bcArgs (.Ssequence wsClear coreCall))))

kernel_rfl body_eq : dense.body.«naugraph:bestcell» = body

end NautyVerified.Proofs.Bestcell
