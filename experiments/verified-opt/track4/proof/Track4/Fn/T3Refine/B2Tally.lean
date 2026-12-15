import Track4.Fn.T3Refine.B2Sum

/-!
# DN-B2 (`t3_rb2`): the two bucket stores (14 to 23)

`size = cell2 + 1 - cell1`, `nb = sum - bmin * size`; `bucket[bmin+1] = nb`, `bucket[bmin] = size - nb`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- The bucket after the two stores of `t3_rb2`. -/
def b2T (B : Nat → Int) (bmin nb size : Nat) : Nat → Int :=
  upd (upd B (bmin + 1) (nb : Int)) bmin ((size - nb : Nat) : Int)

variable [WellFormedLayout t3rb2Prog]

set_option maxHeartbeats 4000000 in
/-- **14 to `.Lb2_groups` (23)**: the two bucket stores. -/
theorem b2_tally (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (cell1 cell2 bmin S nb : Nat)
    (hm : d.dmem =⋆ Body P s fr) (hnlt : P.n < 1073741824) (hc12 : cell1 ≤ cell2) (hc2 : cell2 < P.n)
    (hbm : bmin ≤ P.n) (hS : S < 2 ^ 62) (hnb : S = bmin * (cell2 + 1 - cell1) + nb)
    (hnbs : nb ≤ cell2 + 1 - cell1)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 S)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin)
    (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 (bmin + 1)) (hdi : d.regs.rdi.toBitVec = P.pB) :
    Eventually (step1 t3rb2Prog.toExecutable) (fun st => st.pc = bA 23 ∧
      (st.data.dmem =⋆ Body P { s with bucket := b2T s.bucket bmin nb (cell2 + 1 - cell1) } fr) ∧
      st.data.rom = d.rom ∧ st.data.df = d.df ∧ RegK [.rax, .rcx, .rdx] d st.data)
      ⟨d, bA 14⟩ := by
  -- `movq %r9, %rcx; subq %r8, %rcx; incq %rcx; movq %rcx, %rdx; imulq %r10, %rdx; subq %rdx, %rax`
  have hsz : cell2 + 1 - cell1 = cell2 - cell1 + 1 := by omega
  generalize hsd : cell2 + 1 - cell1 = size at hnb hnbs hsz
  have hSm : bmin * size ≤ S := by omega
  sym =>
  kstep 6
  tactic =>
  rename_i w1 f1 w2 f2 w3 cf b1 b2 b3 b4 w4 f4
  have hw1 : w1 = BitVec.ofNat 64 (cell2 - cell1) := by
    simp (config := { zetaDelta := true }) only [w1, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, h8, h9]
    exact t7_sub _ _ hc12 (by omega)
  have hw2 : w2 = BitVec.ofNat 64 size := by
    simp (config := { zetaDelta := true }) only [w2, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hw1]
    rw [nc_succ, hsz]
  have hw3 : w3 = BitVec.ofNat 64 (size * bmin) := by
    simp (config := { zetaDelta := true }) only [w3, hw2, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, h10, BitVec.ofInt_natCast, nc_mul]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hw4 : w4 = BitVec.ofNat 64 nb := by
    simp (config := { zetaDelta := true }) only [w4, hw3, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, hax]
    rw [t7_sub _ _ (by rw [Nat.mul_comm]; exact hSm) (by omega)]
    congr 1; rw [Nat.mul_comm]; omega
  clear_value w1 f1 w2 f2 w3 cf w4 f4
  subst hw1 hw2 hw3 hw4
  have hbm1 : bmin + 1 < P.n + 2 := by omega
  obtain ⟨Fa, hFa⟩ := bucket_load hm hbm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFa ?_
    tsimp
    rw [hdi, h11, idx_addrK 4 (bmin + 1) (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P { s with bucket := upd s.bucket (bmin + 1) (nb : Int) } fr := by
    rw [← hdm]
    tsimp
    rw [hdi, h11, idx_addrK 4 (bmin + 1) (by omega), b2_lo32 (show nb < 2147483648 by omega)]
    exact bucket_store hm hbm1 _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  rename_i w5 f5
  have hw5 : w5 = BitVec.ofNat 64 (size - nb) := by
    simp (config := { zetaDelta := true }) only [w5, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv]
    exact t7_sub _ _ hnbs (by omega)
  clear_value w5 f5
  subst hw5
  obtain ⟨Fb, hFb⟩ := bucket_load hm1 (show bmin < P.n + 2 by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp
    rw [hdi, h10, idx_addrK 4 bmin (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P { s with bucket := b2T s.bucket bmin nb size } fr := by
    rw [← hdm]
    tsimp
    rw [hdi, h10, idx_addrK 4 bmin (by omega), b2_lo32 (show size - nb < 2147483648 by omega)]
    exact bucket_store hm1 (show bmin < P.n + 2 by omega) _
  clear hdm
  exact .done _ ⟨rfl, hm2, rfl, rfl, by regk⟩

end Track3.Refine.Nc
