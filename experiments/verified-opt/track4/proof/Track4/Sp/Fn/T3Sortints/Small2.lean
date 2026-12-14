import Track4.Sp.Fn.T3Sortints.Small
import Track4.Sp.Fn.Sortints

/-!
# `t3s_sortints`: the `k = 2` path (any layout)

`small2_spec`: `k = 2` loads both entries, swaps them when `a > b` (`Z = splice X start [b, a]`)
and returns; otherwise returns with `Z = X`.
-/

namespace Track3.SpSortints

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr arrInt)
open Track4.SparseDispatch (sortD)
open Hex.GraphIso.Nauty.Sparse (sortCells)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
open Track4.Fn (ofNat32_toNat ofNat_toNat_u64 ofInt_toInt_mul ofInt_zero64 ofNat_toNat_bv ofInt_disp_zero)

theorem rot3 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ D))) :
    m =⋆ C ⋆ (A ⋆ (B ⋆ D)) := by
  have e : (A ⋆ (B ⋆ (C ⋆ D))) = C ⋆ (A ⋆ (B ⋆ D)) := by ac_rfl
  rw [e] at h; exact h

theorem rot3' {A B C D : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ C ⋆ (A ⋆ (B ⋆ D))) :
    m =⋆ A ⋆ (B ⋆ (C ⋆ D)) := by
  have e : (A ⋆ (B ⋆ (C ⋆ D))) = C ⋆ (A ⋆ (B ⋆ D)) := by ac_rfl
  rw [e]; exact h

theorem rot3_ex {A B C D : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ D))) :
    ∃ Q, (m =⋆ C ⋆ Q) ∧ ∀ (C' : Mem 64 → Prop) (m' : Mem 64), (m' =⋆ C' ⋆ Q) → m' =⋆ A ⋆ (B ⋆ (C' ⋆ D)) :=
  ⟨A ⋆ (B ⋆ D), rot3 h, fun _ _ h' => rot3' h'⟩

theorem store_eq' {m : Mem 64} {a a' : BitVec 64} {k : Nat} {v : Int} {Q : Mem 64 → Prop}
    (h : m.storeInt a k v =⋆ Q) (e : a' = a) : m.storeInt a' k v =⋆ Q := e ▸ h

theorem val32 {b : Nat} (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64 b).toNat).toNat).toInt = (b : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [if_pos (by omega)]; omega

theorem upd2_splice (X : Array Nat) (start : Nat) (h : start + 2 ≤ X.size) :
    Track4.upd (Track4.upd (arrInt X) start (X[start + 1]! : Int)) (start + 1) (X[start]! : Int) =
      arrInt (splice X start [X[start + 1]!, X[start]!]) := by
  funext q
  simp only [Track4.upd, arrInt]
  by_cases hq : q < X.size
  · rw [splice_get X start _ hq]
    by_cases h1 : q = start + 1
    · subst h1; simp
    · by_cases h0 : q = start
      · subst h0; simp
      · simp only [h1, h0, if_false, List.length_cons, List.length_nil]
        rw [if_neg (by omega)]
  · have h1 : q ≠ start + 1 := by omega
    have h0 : q ≠ start := by omega
    simp only [h1, h0, if_false]
    have h' : ¬ q < (splice X start [X[start + 1]!, X[start]!]).size := by rw [splice_size]; exact hq
    simp [getElem!_neg, h', hq]

theorem extract2 (X : Array Nat) (start : Nat) (h : start + 2 ≤ X.size) :
    X.extract start (start + 2) = #[X[start]!, X[start + 1]!] := by
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp only [Array.size_extract] at h1
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [getElem!_pos, show start < X.size by omega,
      show start + 1 < X.size by omega]

theorem sort2_le {a b : Nat} (h : a ≤ b) : sortCells #[a, b] = #[a, b] := by
  rw [Hex.GraphIso.Nauty.Sparse.sortCells_eq_fast]; simp [Hex.GraphIso.Nauty.Sparse.sortCellsFast, h]

theorem sort2_gt {a b : Nat} (h : b < a) : sortCells #[a, b] = #[b, a] := by
  rw [Hex.GraphIso.Nauty.Sparse.sortCells_eq_fast]
  simp [Hex.GraphIso.Nauty.Sparse.sortCellsFast, show ¬ a ≤ b by omega]

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 2000000 in
theorem small2_spec (P : Par) (hok : P.Ok) (hl : P.len = 2) (tgt : Int64) :
    Eventually (step1 siProg.toExecutable) (fun st => Done P st ∨ Old P tgt st)
      ⟨P.t, siProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨⟨-, hdf, hm⟩, hrdi, hrsi, hb, hl31, hx, hp4, hp⟩ := hok
  have hlen32 : P.t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.len := hrsi
  sym => kstep 1; tactic =>
  rename_i v st0
  have hcf : st0.cf = decide (P.len < 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrsi, cf_sub32, BitVec.toNat_ofNat]
    try (simp only [decide_eq_decide]; omega)
  have hzf : st0.zf = decide (P.len = 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrsi, zf_sub32, decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value st0 v
  sym => kstep 1; tactic =>
  simp only [hcf, hzf, show decide (P.len < 2) = false by simp; omega,
    show decide (P.len = 2) = true by simp; omega, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  simp only [hcf, show decide (P.len < 2) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F0, h0⟩ := ld_entry hm (i := P.start) (by omega)
  obtain ⟨F1, h1⟩ := ld_entry hm (i := P.start + 1) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hrdi]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h1 ?_
    kaddr
    rw [hrdi]; simp only [cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i v1 st1
  have ha : P.X[P.start]! < 2 ^ 31 := hx _ (by omega) (by omega)
  have hb' : P.X[P.start + 1]! < 2 ^ 31 := hx _ (by omega) (by omega)
  have hcf1 : st1.cf = decide (P.X[P.start]! < P.X[P.start + 1]!) := by
    simp (config := { zetaDelta := true }) only [arrInt, zx_nat (show P.X[P.start]! < 2 ^ 32 by omega),
      zx_nat (show P.X[P.start + 1]! < 2 ^ 32 by omega), Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, cf_sub64, BitVec.toNat_ofNat]
    simp only [decide_eq_decide]; omega
  have hzf1 : st1.zf = decide (P.X[P.start]! = P.X[P.start + 1]!) := by
    simp (config := { zetaDelta := true }) only [arrInt, zx_nat (show P.X[P.start]! < 2 ^ 32 by omega),
      zx_nat (show P.X[P.start + 1]! < 2 ^ 32 by omega), Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, zf_sub64, decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value st1 v1
  sym => kstep 1; tactic =>
  simp only [hcf1, hzf1]
  by_cases hab : P.X[P.start]! ≤ P.X[P.start + 1]!
  · rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    sym => kstep 0; kstep 1; tactic =>
    refine .done _ (.inl ⟨?_, P.X, rfl, ?_, fun _ _ => rfl, ?_, hdf, ?_, ?_⟩)
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · rw [hl, extract2 P.X P.start (by omega), sort2_le hab]
    · simp (config := { zetaDelta := true })
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Owned.intro hm (Int.toBytes_length _ _)
  · rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine Track4.sep_at_eq h0 ?_
      kaddr
      rw [hrdi]; simp [cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    obtain ⟨Q, hm', hQ⟩ := rot3_ex hm
    generalize hdm : Mem.storeInt _ _ _ _ = dm1
    have hm1 : dm1 =⋆ CellsAt 4 P.p (Track4.upd (arrInt P.X) P.start (P.X[P.start + 1]! : Int))
        P.X.size ⋆ Q := by
      rw [← hdm, show arrInt P.X (P.start + 1) = (P.X[P.start + 1]! : Int) from rfl,
        zx_nat (show P.X[P.start + 1]! < 2 ^ 32 by omega), val32 hb']
      refine store_eq' (Track4.CellsAt.store hm' (i := P.start) (by omega) _) ?_
      kaddr
      rw [hrdi]; simp [cellAddr]
    clear hdm
    obtain ⟨F2, h2⟩ := Track4.CellsAt.load hm1 (i := P.start + 1) (by omega)
    rw [show Track4.upd (arrInt P.X) P.start (P.X[P.start + 1]! : Int) (P.start + 1) =
      arrInt P.X (P.start + 1) by simp [Track4.upd]] at h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine Track4.sep_at_eq h2 ?_
      kaddr
      rw [hrdi]; simp only [cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hdm : Mem.storeInt _ _ _ _ = dm2
    have hm2 : dm2 =⋆ CellsAt 4 P.p (Track4.upd (Track4.upd (arrInt P.X) P.start
        (P.X[P.start + 1]! : Int)) (P.start + 1) (P.X[P.start]! : Int)) P.X.size ⋆ Q := by
      rw [← hdm, show arrInt P.X P.start = (P.X[P.start]! : Int) from rfl,
        zx_nat (show P.X[P.start]! < 2 ^ 32 by omega), val32 ha]
      refine store_eq' (Track4.CellsAt.store hm1 (i := P.start + 1) (by omega) _) ?_
      kaddr
      rw [hrdi]; simp only [cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    clear hdm
    rw [upd2_splice P.X P.start (by omega)] at hm2
    have hm3 := hQ _ _ hm2
    sym => kstep 0; kstep 1; tactic =>
    refine .done _ (.inl ⟨?_, splice P.X P.start [P.X[P.start + 1]!, P.X[P.start]!],
      splice_size _ _ _, ?_, fun q hq => splice_out _ _ _ q (by simp; omega), ?_, hdf, ?_, ?_⟩)
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · rw [hl, extract2 P.X P.start (by omega), sort2_gt (by omega)]
      exact splice_extract P.X P.start [_, _] (by simp; omega)
    · simp (config := { zetaDelta := true })
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Owned.intro hm3 (Int.toBytes_length _ _)

end
end Track3.SpSortints
