import Track4.Sp.Fn.Search.Firstpath.Code

/-!
# `othernode0`: helpers for the code comparisons

* 16-bit signed comparisons of codes `< 2^15` (`cmp %ax, mem16`): `cmp_z16`, `cmp_le16`,
  `cmp_ge16`; a 32-bit `je` of a small `Nat` against a small `Int` (`cmp_zi32`).
* `store_mod` (a store only sees the value modulo `2^(8k)`), `addr_disp0` (`(%reg)`).
* `CCRest`, `statics_cc`, `statics_cc_load`, `statics_cc_store`: `NautyStatics` focused on
  `canoncode` (as `Firstpath/Focus.lean` does for `firstcode`).
* `sinv_ofRest`: `SInv` of a state with the old partition and `SRest`.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)

/-! ## 16-bit comparisons of small codes (`cmp %ax, mem16`) -/

theorem toInt16_small {a : Nat} (ha : a < 32768) : (BitVec.ofNat 16 a).toInt = a := by
  rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega

theorem sub16_toInt {a c : Nat} (ha : a < 32768) (hc : c < 32768) :
    (BitVec.ofNat 16 a - BitVec.ofNat 16 c).toInt = (a : Int) - c := by
  rw [BitVec.toInt_sub, toInt16_small ha, toInt16_small hc, Int.bmod_def]; split <;> omega

/-- `cmp c, a; je` on 16 bits. -/
theorem cmp_z16 {a c : Nat} (ha : a < 32768) (hc : c < 32768) :
    ((BitVec.ofNat 16 a - BitVec.ofNat 16 c) == BitVec.zero 16) = decide (a = c) := by
  by_cases h : a = c
  · subst h; simp [BitVec.zero]
  · have : BitVec.ofNat 16 a - BitVec.ofNat 16 c ≠ 0#16 := by
      intro he; apply h; have := congrArg BitVec.toInt he
      simp [sub16_toInt ha hc] at this; omega
    simp [h, BitVec.zero, this]

/-- `cmp c, a; jle` on 16 bits: `a ≤ c`. -/
theorem cmp_le16 {a c : Nat} (ha : a < 32768) (hc : c < 32768) :
    (((BitVec.ofNat 16 a - BitVec.ofNat 16 c).msb !=
      ((BitVec.ofNat 16 a - BitVec.ofNat 16 c).toInt !=
        (BitVec.ofNat 16 a).toInt - (BitVec.ofNat 16 c).toInt)) ||
      (BitVec.ofNat 16 a - BitVec.ofNat 16 c) == BitVec.zero 16) = decide (a ≤ c) := by
  rw [cmp_z16 ha hc, BitVec.msb_eq_toInt, sub16_toInt ha hc, toInt16_small ha, toInt16_small hc]
  by_cases hh : a ≤ c <;> by_cases he : a = c <;> simp [hh, he] <;> omega

/-- `cmp c, a; jge` on 16 bits: `c ≤ a`. -/
theorem cmp_ge16 {a c : Nat} (ha : a < 32768) (hc : c < 32768) :
    ((BitVec.ofNat 16 a - BitVec.ofNat 16 c).msb ==
      ((BitVec.ofNat 16 a - BitVec.ofNat 16 c).toInt !=
        (BitVec.ofNat 16 a).toInt - (BitVec.ofNat 16 c).toInt)) = decide (c ≤ a) := by
  rw [BitVec.msb_eq_toInt, sub16_toInt ha hc, toInt16_small ha, toInt16_small hc]
  by_cases hh : c ≤ a <;> simp [hh] <;> omega

/-- A store depends only on the stored value modulo `2 ^ (8 k)`. -/
theorem store_mod {m : Mem 64} {a : BitVec 64} {k : Nat} {x y : Int} {Q : Mem 64 → Prop}
    (h : x % 2 ^ (8 * k) = y % 2 ^ (8 * k)) (H : m.storeInt a k y =⋆ Q) : m.storeInt a k x =⋆ Q := by
  unfold Mem.storeInt at H ⊢
  rw [Track4.Sp.Search.Firstpath.toBytes_congr h]; exact H

/-- A memory operand `(%reg)` with no index and displacement `0`. -/
theorem addr_disp0 (a : BitVec 64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 0)) = a := by
  simp [BitVec.ofNat_toNat, BitVec.ofInt_toInt]


/-- `cmp x, a; je` on 32 bits, with `a` a small `Nat` and `x` a small `Int`. -/
theorem cmp_zi32 {a : Nat} {x : Int} (ha : a < 2147483648) (hx1 : -1 ≤ x)
    (hx2 : x < 2147483648) :
    ((BitVec.ofNat 32 a - BitVec.ofInt 32 x) == BitVec.zero 32) = decide (x = a) := by
  rw [cond_z32]
  refine decide_eq_decide.2 ⟨fun he => ?_, fun h => by rw [h, BitVec.ofInt_natCast]⟩
  have := congrArg BitVec.toInt he
  rw [BitVec.toInt_ofInt, BitVec.toInt_eq_toNat_of_msb (by simp [BitVec.msb_eq_decide]; omega),
    BitVec.toNat_ofNat, Int.bmod_def] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  split at this <;> omega



/-! ## The statics, focused on `canoncode` (as `Firstpath/Focus.lean` does for `firstcode`) -/

/-- Everything `NautyStatics` holds besides the cells of `canoncode`. -/
def CCRest {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool)
    (chain : List TcNode) : Mem 64 → Prop :=
  BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆
    ((CellsAt 4 S.lab (arrInt st.lab) n ⋆ CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
      CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
      (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
      ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
      ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
      Owned (2 * (S.capCC - (n + 2))) (cellAddr 2 S.pCC (n + 2)) ⋆
      ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
      CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆
      AutosAt S.ws S.M S.capD st.autos ⋆
      SgAt S.g S.gl ctx) ⋆ (WorkAt S ⋆ TcChainAt S.M chain)))

section
variable {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n} {pre nsp : Bool}
  {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}

theorem statics_cc :
    (m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) ↔ SInv st ∧ S.Ok n ∧
      m =⋆ CellsAt 2 S.pCC (arrInt st.canoncode) (n + 2) ⋆ (CCRest S ctx st pre nsp chain ⋆ R) := by
  unfold NautyStatics
  rw [sep_pure, sep_pure]
  have e : (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
      (WorkAt S ⋆ TcChainAt S.M chain)))) ⋆ R =
      CellsAt 2 S.pCC (arrInt st.canoncode) (n + 2) ⋆ (CCRest S ctx st pre nsp chain ⋆ R) := by
    unfold ArraysAt CCRest
    conv => lhs; rw [show ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC =
      (CellsAt 2 S.pCC (arrInt st.canoncode) (n + 2) ⋆
        Owned (2 * (S.capCC - (n + 2))) (cellAddr 2 S.pCC (n + 2))) from rfl]
    ac_rfl
  rw [e]

theorem statics_cc_load (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) {i : Nat}
    (hi : i < n + 2) :
    ∃ F, m =⋆ Eq ((Int.toBytes 2 (arrInt st.canoncode i)).At (cellAddr 2 S.pCC i)) ⋆ F :=
  CellsAt.load (statics_cc.1 h).2.2 hi

theorem statics_cc_store (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) {i : Nat}
    (hi : i < n + 2) (v : Nat) (hs : SInv { st with canoncode := st.canoncode.set! i v }) :
    m.storeInt (cellAddr 2 S.pCC i) 2 (v : Int) =⋆
      NautyStatics S ctx { st with canoncode := st.canoncode.set! i v } pre nsp chain ⋆ R := by
  obtain ⟨hs0, hok, h'⟩ := statics_cc.1 h
  have h2 := CellsAt.store h' hi (v : Int)
  rw [← Track4.Sp.Search.Firstpath.arrInt_set! _ (by rw [hs0.canoncodeSize]; exact hi)] at h2
  exact statics_cc.2 ⟨hs, hok, h2⟩

end

/-- `SInv` of a state with the partition of `st` and `SRest`. -/
theorem sinv_ofRest {n : Nat} {st st' : Search n} (h : SInv st) (hr : SRest st')
    (hlab : st'.lab = st.lab) (hptn : st'.ptn = st.ptn) : SInv st' where
  labSize := hlab ▸ h.labSize
  labSmall := hlab ▸ h.labSmall
  labSurj := hlab ▸ h.labSurj
  ptnSize := hptn ▸ h.ptnSize
  ptnVals := hptn ▸ h.ptnVals
  ptnLast := hptn ▸ h.ptnLast
  orbitsSmall := fun i hi => Nat.lt_of_le_of_lt (hr.orbitsDesc.2 i hi) hi
  codesSmall := hr.codesSmall
  firsttcRange := hr.firsttcRange
  workpermSmall := hr.workpermSmall
  samerows := hr.samerows
  orbitsSize := hr.orbitsDesc.1
  workpermSize := hr.workpermSize
  firstlabSize := hr.firstlabSize
  canonlabSize := hr.canonlabSize
  firstcodeSize := hr.firstcodeSize
  canoncodeSize := hr.canoncodeSize
  firsttcSize := hr.firsttcSize
  canongSize := hr.canongSize
  scalars := hr.scalars
  wsCap := hr.wsCap
  maxlevelLe := hr.maxlevelLe
  numorbitsLe := hr.numorbitsLe
  orbitsDesc := hr.orbitsDesc

end Track4.Sp.Search.Othernode
