import NautyVerified.Proofs.Refine.Posp
import NautyVerified.Proofs.RefineCells.Model

/-!
# Each cell's end, on the models' decoded contents

`PospI p ptn level n`: every cell start `c < n` of `ptn` has its end at `p c`, where `p` is
the decoded contents of `posp = bucket + (n + 2)` (`RefineCells.St.posp`,
`RefineTrivial.St.posp`). It is `Refine.PospOk` on `int`s (`pospOk_iff`).

`PospI.split` is the trivial split (`refine_trivial`'s `posp[cell1] = c2; posp[c1] =
cell2`), `PospI.cell` a cell redone on its own positions (`refine_cells`' group scan).
-/

namespace NautyVerified.RefineCells

open NautyVerified.Proofs.Refine NautyVerified.Proofs.Refine.CellList NautyVerified.Word

/-- Every cell start `c < n` of `ptn` has its end at `p c`. -/
def PospI (p : Nat → Int) (ptn : Array Nat) (level n : Nat) : Prop :=
  ∀ c < n, Start ptn level c → ∃ e : Nat, p c = (e : Int) ∧ IsEnd ptn level c e

theorem PospI.isEnd {p : Nat → Int} {ptn : Array Nat} {level n c : Nat}
    (h : PospI p ptn level n) (hc : c < n) (hs : Start ptn level c) :
    0 ≤ p c ∧ IsEnd ptn level c (p c).toNat := by
  obtain ⟨e, he, hie⟩ := h c hc hs
  rw [he, Int.toNat_natCast]; exact ⟨by omega, hie⟩

/-- `ptn` changed off the starts only, keeping the same cells. -/
theorem PospI.congr {p p' : Nat → Int} {ptn ptn' : Array Nat} {level n : Nat}
    (h : PospI p ptn level n) (hp : ∀ c < n, p' c = p c) (hpt : ptn' = ptn) :
    PospI p' ptn' level n := by
  subst hpt; intro c hc hs; rw [hp c hc]; exact h c hc hs

private theorem ir_inj' {a b : Int} (ha : -2147483648 ≤ a ∧ a < 2147483648)
    (hb : -2147483648 ≤ b ∧ b < 2147483648) (h : ir a = ir b) : a = b := by
  have := congrArg (fun x => (bv32 x).toInt) h
  rwa [toInt_ir ⟨ha.1, ha.2⟩, toInt_ir ⟨hb.1, hb.2⟩] at this

/-- `PospOk` on the values `ir (p c)` is `PospI p`, for `int`-ranged `p` and `ptn` of size
below `2^31`. -/
theorem pospOk_iff {pv : Nat → CompCert4Lean.Common.Values.val} {p : Nat → Int}
    {ptn : Array Nat} {level n : Nat} (hsz : ptn.size < 2147483648)
    (hpv : ∀ c < n, pv c = .Vint (ir (p c)))
    (hp : ∀ c < n, -2147483648 ≤ p c ∧ p c < 2147483648) :
    PospOk pv ptn level n ↔ PospI p ptn level n := by
  constructor
  · intro h c hc hs
    obtain ⟨e, he, hie⟩ := h c hc hs
    have he' : ir (p c) = ir (e : Int) := by
      rw [hpv c hc] at he; exact CompCert4Lean.Common.Values.val.Vint.inj he
    have hes := hie.size
    exact ⟨e, ir_inj' (hp c hc) ⟨by omega, by omega⟩ he', hie⟩
  · intro h c hc hs
    obtain ⟨e, he, hie⟩ := h c hc hs
    exact ⟨e, by rw [hpv c hc, he], hie⟩

/-- A trivial split of the cell `[c, en]` at `k` (`ptn[k] := level`, `c ≤ k < en`): `c` now
ends at `k` and `k + 1` at `en`. -/
theorem PospI.split {p : Nat → Int} {ptn : Array Nat} {level n c k en : Nat}
    (h : PospI p ptn level n) (hs : Start ptn level c) (he : IsEnd ptn level c en)
    (hck : c ≤ k) (hke : k < en) :
    PospI (upd (upd p c (k : Int)) (k + 1) (en : Int)) (ptn.set! k level) level n := by
  have hsz := he.size
  have hset : ∀ j, j ≠ k → (ptn.set! k level)[j]! = ptn[j]! := fun j hj => by
    rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hj)]
  have hk : (ptn.set! k level)[k]! = level := Array.getElem!_set!_self _ _ _ (by omega)
  intro j hj hsj
  by_cases hjk : j = k + 1
  · subst hjk
    refine ⟨en, by simp [upd], ⟨by omega, ?_, fun i h1 h2 => ?_, by rw [Array.size_set!]; omega⟩⟩
    · rw [hset _ (by omega)]; exact he.stop
    · rw [hset _ (by omega)]; exact he.run i (by omega) h2
  · by_cases hjc : j = c
    · subst hjc
      refine ⟨k, by simp [upd, hjk], ⟨hck, by rw [hk]; exact Nat.le_refl _,
        fun i h1 h2 => ?_, by rw [Array.size_set!]; omega⟩⟩
      rw [hset _ (by omega)]; exact he.run i h1 (by omega)
    · have hso : Start ptn level j := by
        rcases hsj with h0 | h0
        · exact .inl h0
        · right; rw [hset _ (by omega)] at h0; exact h0
      obtain ⟨e, hpe, hje⟩ := h j hj hso
      have hout : k < j ∨ e < k := by
        rcases Nat.lt_or_gt_of_ne hjc with hlt | hgt
        · have := hje.apart hs hlt; omega
        · have := he.apart hso hgt; omega
      refine ⟨e, by simp [upd, hjk, hjc, hpe],
        ⟨hje.le, ?_, fun i h1 h2 => ?_, by rw [Array.size_set!]; exact hje.size⟩⟩
      · rw [hset _ (by have := hje.le; omega)]; exact hje.stop
      · rw [hset _ (by omega)]; exact hje.run i h1 h2

/-- A cell `[cell1, cell2]` redone: `ptn` and the ends `p'` may change on the cell only, and
on the cell every start has its end at `p'`. -/
theorem PospI.cell {p p' : Nat → Int} {ptn ptn' : Array Nat} {level n cell1 cell2 : Nat}
    (h : PospI p ptn level n) (hs : Start ptn level cell1)
    (hsz : ptn'.size = ptn.size)
    (hpt : ∀ i, (i < cell1 ∨ cell2 ≤ i) → ptn'[i]! = ptn[i]!)
    (hpv : ∀ c, c < n → (c < cell1 ∨ cell2 < c) → p' c = p c)
    (hin : ∀ c, cell1 ≤ c → c ≤ cell2 → Start ptn' level c →
      ∃ e : Nat, p' c = (e : Int) ∧ IsEnd ptn' level c e) :
    PospI p' ptn' level n := by
  intro c hcn hst
  by_cases hc1 : c < cell1
  · have hst0 : Start ptn level c := by
      rcases hst with h0 | h0
      · exact .inl h0
      · right; rw [hpt _ (.inl (by omega))] at h0; exact h0
    obtain ⟨e, hpe, hie⟩ := h c hcn hst0
    have hec := hie.apart hs hc1
    refine ⟨e, by rw [hpv c hcn (.inl hc1)]; exact hpe, ⟨hie.le, ?_, fun i i1 i2 => ?_, ?_⟩⟩
    · rw [hpt _ (.inl hec)]; exact hie.stop
    · rw [hpt _ (.inl (by omega))]; exact hie.run i i1 i2
    · rw [hsz]; exact hie.size
  · by_cases hc2 : c ≤ cell2
    · exact hin c (by omega) hc2 hst
    · have hst0 : Start ptn level c := by
        rcases hst with h0 | h0
        · exact .inl h0
        · right; rw [hpt _ (.inr (by omega))] at h0; exact h0
      obtain ⟨e, hpe, hie⟩ := h c hcn hst0
      refine ⟨e, by rw [hpv c hcn (.inr (by omega))]; exact hpe, ⟨hie.le, ?_, fun i i1 i2 => ?_, ?_⟩⟩
      · rw [hpt _ (.inr (by have := hie.le; omega))]; exact hie.stop
      · rw [hpt _ (.inr (by omega))]; exact hie.run i i1 i2
      · rw [hsz]; exact hie.size

/-- The group scan's record of the cell `[cell1, cell2]` so far: below `c1` every start has
its end at `pu`, from `c1` to `cell2` the old cell's run is intact. -/
structure ScanPosI (ptn : Array Nat) (level cell1 cell2 c1 : Nat) (pu : Nat → Int) : Prop where
  run : ∀ i, c1 ≤ i → i < cell2 → level < ptn[i]!
  stop : ptn[cell2]! ≤ level
  size : cell2 < ptn.size
  done : ∀ c, cell1 ≤ c → c < c1 → Start ptn level c → ∃ e : Nat, pu c = (e : Int) ∧
    IsEnd ptn level c e ∧ e < c1

theorem ScanPosI.init {ptn : Array Nat} {level cell1 cell2 : Nat} {pu : Nat → Int}
    (h : IsEnd ptn level cell1 cell2) : ScanPosI ptn level cell1 cell2 cell1 pu :=
  ⟨h.run, h.stop, h.size, fun _ h1 h2 => absurd h2 (by omega)⟩

/-- One group `[c1, c2)`: `ptn[c2 - 1] := level` if `c2 ≤ cell2`, and `pu[c1] := c2 - 1`. -/
theorem ScanPosI.step {ptn : Array Nat} {level cell1 cell2 c1 c2 : Nat} {pu : Nat → Int}
    (h : ScanPosI ptn level cell1 cell2 c1 pu) (h1 : cell1 ≤ c1) (h12 : c1 < c2)
    (h2 : c2 ≤ cell2 + 1) :
    ScanPosI (if c2 ≤ cell2 then ptn.set! (c2 - 1) level else ptn) level cell1 cell2 c2
      (upd pu c1 ((c2 - 1 : Nat) : Int)) := by
  have hsz := h.size
  have hoff : ∀ i, i ≠ c2 - 1 → (if c2 ≤ cell2 then ptn.set! (c2 - 1) level else ptn)[i]! = ptn[i]! :=
    fun i hi => by
      split
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi)]
      · rfl
  have hat : (if c2 ≤ cell2 then ptn.set! (c2 - 1) level else ptn)[c2 - 1]! ≤ level := by
    split
    · rw [Array.getElem!_set!_self _ _ _ (by omega)]; exact Nat.le_refl _
    · rw [show c2 - 1 = cell2 by omega]; exact h.stop
  have hsz' : (if c2 ≤ cell2 then ptn.set! (c2 - 1) level else ptn).size = ptn.size := by
    split
    · exact Array.size_set! ..
    · rfl
  refine ⟨fun i hi1 hi2 => by rw [hoff i (by omega)]; exact h.run i (by omega) hi2,
    by
      by_cases hc : c2 ≤ cell2
      · rw [hoff cell2 (by omega)]; exact h.stop
      · rw [ite_eq_right hc]; exact h.stop, by rw [hsz']; exact hsz, fun c hc1 hc2 hst => ?_⟩
  by_cases hcc : c < c1
  · have hst0 : Start ptn level c := by
      rcases hst with h0 | h0
      · exact .inl h0
      · right; rw [hoff _ (by omega)] at h0; exact h0
    obtain ⟨e, hpe, hie, hec⟩ := h.done c hc1 hcc hst0
    refine ⟨e, by simp only [upd]; rw [ite_eq_right (by omega)]; exact hpe,
      ⟨hie.le, ?_, fun i i1 i2 => ?_, ?_⟩, by omega⟩
    · rw [hoff _ (by omega)]; exact hie.stop
    · rw [hoff _ (by omega)]; exact hie.run i i1 i2
    · rw [hsz']; exact hie.size
  · by_cases hce : c = c1
    · subst hce
      refine ⟨c2 - 1, by simp [upd], ⟨by omega, hat, fun i i1 i2 => ?_, by rw [hsz']; omega⟩,
        by omega⟩
      rw [hoff _ (by omega)]; exact h.run i i1 (by omega)
    · exfalso
      rcases hst with h0 | h0
      · omega
      · rw [hoff _ (by omega)] at h0
        have := h.run (c - 1) (by omega) (by omega)
        omega

/-- At the end of the scan (`c1 = cell2 + 1`), every start of the cell has its end at `pu`. -/
theorem ScanPosI.all {ptn : Array Nat} {level cell1 cell2 : Nat} {pu : Nat → Int}
    (h : ScanPosI ptn level cell1 cell2 (cell2 + 1) pu) :
    ∀ c, cell1 ≤ c → c ≤ cell2 → Start ptn level c → ∃ e : Nat, pu c = (e : Int) ∧
      IsEnd ptn level c e := fun c h1 h2 hs =>
  let ⟨e, he, hie, _⟩ := h.done c h1 (by omega) hs
  ⟨e, he, hie⟩

/-- A listed start (`CellList.PassL`) starts a cell. -/
theorem _root_.NautyVerified.Proofs.Refine.CellList.PassL.start {cv : Nat → Nat}
    {ptn : Array Nat} {level n prev c : Nat} (h : PassL cv ptn level n prev c) :
    Start ptn level c := by
  rcases h.link with ⟨-, rfl⟩ | ⟨-, hs⟩
  · exact .inl rfl
  · exact .inr hs.start

end NautyVerified.RefineCells
