import Track4.Sp.Fn.Search.Firstpath.LeafView
import Track4.Sp.Fn.Search.Firstpath.BodyPure

/-!
# `firstpathnode0`'s leaf path: the model side

* `hexNode_leaf`, `emWords_leaf`: at `numcells == n` the node is
  `(.unwind (level - 1) false, firstterminal level ct)` and emits nothing;
* `sinv_ft`: `firstterminal` keeps `SInv`;
* `ftB`, `ftT`, `ftCC`: the statics, `statsblk` members and `canoncode` cells the leaf path
  writes, and `lv_ft`: with them `LV` is `firstterminal`'s.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)

section pure
variable {n : Nat} (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n)

theorem hexNode_leaf (hl : level ≤ n) (hnc : (vP ctx level nc st).1 = n) :
    hexNode true ctx level nc st =
      (.unwind (level - 1) false, Hex.GraphIso.Nauty.firstterminal level (ctP ctx level nc st).2.2.2) := by
  rw [hexNode_true_eq ctx level nc st hl, Track4SpSweep.node_true_succ]
  simp only [vP, ctP] at hnc ⊢
  simp only [hnc, if_true]

theorem emWords_leaf (h1 : 1 ≤ level) (hl : level ≤ n) (hnc : (vP ctx level nc st).1 = n) :
    emWords ctx true level nc st = [] := by
  rw [Track4SpEmit.emLawFirst ctx level nc st h1 hl]
  simp only [vP] at hnc
  simp only [hnc, if_true]

end pure

theorem sinv_ft {n : Nat} {st : Search n} (hs : SInv st) {level : Nat} (hl : level ≤ n)
    (hn : n < 1073741824) : SInv (Hex.GraphIso.Nauty.firstterminal level st) := by
  have hr := hs.rest.firstterminal hl hn hs.labSize
  rw [NautyVerified.Spec.firstterminal_eq] at hr ⊢
  exact ⟨hs.labSize, hs.labSmall, hs.labSurj, hs.ptnSize, hs.ptnVals, hs.ptnLast, hs.orbitsSmall,
    hr.codesSmall, hr.firsttcRange, hr.workpermSmall, hr.samerows, hs.orbitsSize, hr.workpermSize,
    hr.firstlabSize, hr.canonlabSize, hr.firstcodeSize, hr.canoncodeSize, hr.firsttcSize,
    hr.canongSize, hr.scalars, hr.wsCap, hr.maxlevelLe, hr.numorbitsLe, hr.orbitsDesc⟩

/-- The statics the leaf path stores, in its order (indices 387–392, 442–448). -/
def ftB (B : NautyF → Int) (level : Nat) : NautyF → Int :=
  setF (setF (setF (setF (setF (setF (setF (setF B .eqlevFirst (level : Int)) .allsamelevel
    (level : Int)) .gcaFirst (level : Int)) .gcaCanon (level : Int)) .eqlevCanon (level : Int))
    .canonlevel (level : Int)) .compCanon 0) .samerows 0

/-- The `statsblk` members it stores: `maxlevel` (391), `canupdates` (545). -/
def ftT (T : StatsF → Int) (level : Nat) : StatsF → Int :=
  setF (setF T .maxlevel (level : Int)) .canupdates 1

/-- `firstcode` after `firstcode[level + 1] = 0x7fff` (393). -/
abbrev ftFC (fc : Nat → Int) (level : Nat) : Nat → Int := upd fc (level + 1) 32767

/-- `canoncode` after the copy (483–539) and `canoncode[level + 1] = 0x7fff` (544). -/
abbrev ftCC (fc cc : Nat → Int) (level : Nat) : Nat → Int :=
  upd (lcp (ftFC fc level) cc (level + 1)) (level + 1) 32767

theorem ftB_eq {n : Nat} (S : SLoc) (st : Search n) (nsp : Bool) (head : BitVec 64)
    (fr : NautyF → Int) (level : Nat) :
    ftB (bssOf S n st nsp head fr) level =
      bssOf S n (Hex.GraphIso.Nauty.firstterminal level st) nsp head fr := by
  rw [NautyVerified.Spec.firstterminal_eq]
  funext g; cases g <;> rfl

theorem ftT_eq {n : Nat} (st : Search n) (frs : StatsF → Int) (level : Nat) :
    ftT (statsOf st true frs) level =
      statsOf (Hex.GraphIso.Nauty.firstterminal level st) false frs := by
  rw [NautyVerified.Spec.firstterminal_eq]
  funext g; cases g <;> rfl

theorem arrInt_ccCopy (fc cc : Array Nat) (k : Nat) (hk : k ≤ cc.size) :
    arrInt (NautyVerified.Spec.ccCopy fc k cc) = lcp (arrInt fc) (arrInt cc) k := by
  funext j
  simp only [arrInt, lcp, NautyVerified.Spec.ccCopy_get fc k cc hk j]
  split <;> rfl

theorem canonAt_zero {n : Nat} {c : BitVec 64} {cl : Track4.SparseDispatch.SgLoc}
    {ctx : Hex.SparseGraph n} {R : Hex.GraphIso.Nauty.Sparse.Rows n} {sr : Nat}
    {m : Mem 64} (h : CanonAt c cl ctx R sr m) : CanonAt c cl ctx R 0 m := by
  obtain ⟨hsz, nde, nv, lens, vv, dv, ev, -, h⟩ := h
  have hb : Track4.SparseDispatch.baseRows R 0 = 0 := by simp [Track4.SparseDispatch.baseRows]
  refine ⟨hsz, nde, nv, lens, vv, dv, ev, ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
    fun j hj => absurd hj (by rw [hb]; exact Nat.not_lt_zero _), by rw [hb]; exact Nat.zero_le _,
    fun i hi => absurd hi (Nat.not_lt_zero _),
    fun j hj => absurd hj (by rw [hb]; exact Nat.not_lt_zero _)⟩, h⟩

theorem lOth_ft {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    {chain : List TcNode} (level : Nat) {m : Mem 64} (h : LOth S ctx st chain m) :
    LOth S ctx (Hex.GraphIso.Nauty.firstterminal level st) chain m := by
  rw [NautyVerified.Spec.firstterminal_eq]
  unfold LOth at h ⊢
  exact sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => sep_mono
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => canonAt_zero h) h) (fun _ h => h) h)
    (fun _ h => h) h) (fun _ h => h) h) (fun _ h => h) h

/-- **The leaf path's writes are `firstterminal`'s**: `LV` with them, from `st`'s, is `LV` of
`firstterminal level st`. -/
theorem lv_ft {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    (hs : SInv st) {nsp : Bool} {head : BitVec 64} {fr : NautyF → Int} {frs : StatsF → Int}
    {chain : List TcNode} {R : Mem 64 → Prop} {level : Nat} (hl : level ≤ n) {m : Mem 64}
    (h : m =⋆ LV S n (ftB (bssOf S n st nsp head fr) level) (ftT (statsOf st true frs) level)
      (arrInt st.lab) (lcp (arrInt st.lab) (arrInt st.firstlab) n)
      (lcp (arrInt st.lab) (arrInt st.canonlab) n) (ftFC (arrInt st.firstcode) level)
      (ftCC (arrInt st.firstcode) (arrInt st.canoncode) level)
      (upd (intsZ st.firsttc) (level + 1) (-1)) (LOth S ctx st chain ⋆ R)) :
    let st' := Hex.GraphIso.Nauty.firstterminal level st
    m =⋆ LV S n (bssOf S n st' nsp head fr) (statsOf st' false frs) (arrInt st'.lab)
      (arrInt st'.firstlab) (arrInt st'.canonlab) (arrInt st'.firstcode) (arrInt st'.canoncode)
      (intsZ st'.firsttc) (LOth S ctx st' chain ⋆ R) := by
  intro st'
  have hfc := hs.firstcodeSize
  have hcc := hs.canoncodeSize
  have htc := hs.firsttcSize
  have eB := ftB_eq S st nsp head fr level
  have eT := ftT_eq st frs level
  have eO : ∀ m, (LOth S ctx st chain ⋆ R) m → (LOth S ctx st' chain ⋆ R) m :=
    fun _ h => sep_mono (fun _ h => lOth_ft level h) (fun _ h => h) h
  have efc : arrInt st'.firstcode = ftFC (arrInt st.firstcode) level := by
    simp only [st', NautyVerified.Spec.firstterminal_eq]
    exact arrInt_set! _ (by omega) _
  have etz : intsZ st'.firsttc = upd (intsZ st.firsttc) (level + 1) (-1) := by
    simp only [st', NautyVerified.Spec.firstterminal_eq]
    exact intsZ_set _ (by omega) _
  have ecc : arrInt st'.canoncode = ftCC (arrInt st.firstcode) (arrInt st.canoncode) level := by
    simp only [st', NautyVerified.Spec.firstterminal_eq]
    rw [arrInt_set! _ (by rw [NautyVerified.Spec.ccCopy_size]; omega),
      arrInt_ccCopy _ _ _ (by omega), arrInt_set! _ (by omega)]
    rfl
  have elb : st'.lab = st.lab := by simp only [st', NautyVerified.Spec.firstterminal_eq]
  have efl : st'.firstlab = st.lab := by simp only [st', NautyVerified.Spec.firstterminal_eq]
  have ecl : st'.canonlab = st.lab := by simp only [st', NautyVerified.Spec.firstterminal_eq]
  rw [efc, etz, ecc, elb, efl, ecl, ← eB, ← eT]
  unfold LV at h ⊢
  rw [lcp_full, lcp_full] at h
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) eO h) h) h) h) h) h) h) h

end Track4.Sp.Search.Firstpath
