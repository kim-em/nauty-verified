import Track4.Fn.T3Refine.B2Sum

/-!
# DN-B2 (`t3_rb2`): the placement loop, its setup (70) and its end (89)

`b2_place_loop`: from 76 at `i`, the two-position loop runs `place2` (B2Pure.lean) and keeps
`PlaceInv` (NcSplitPure.lean) of the model's state `b2B B bmin pa pb`; `b2_grouped` (70 to 76)
loads `pa = bucket[bmin]`, `pb = bucket[bmax]`; `b2_pend` (89 to `.Ln_placed`) stores them back.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- `place2` from nonnegative positions ends at nonnegative positions. -/
theorem place2_nat (count lab : Nat → Int) (bmin : Nat) : ∀ k i (pa pb : Nat) (W : Nat → Int),
    ∃ pa' pb' : Nat, ∃ W', place2 count lab bmin k i pa pb W = ((pa' : Int), (pb' : Int), W')
  | 0, i, pa, pb, W => ⟨pa, pb, W, rfl⟩
  | k + 1, i, pa, pb, W => by
    rw [place2]
    split
    · have := place2_nat count lab bmin k (i + 1) (pa + 1) pb (upd W (pa : Int).toNat (lab i))
      simpa using this
    · have := place2_nat count lab bmin k (i + 1) pa (pb + 1) (upd W (pb : Int).toNat (lab i))
      simpa using this

variable [WellFormedLayout t3rb2Prog]

set_option maxHeartbeats 4000000 in
/-- **The two-position placement loop** from 76 at `i` to 89. -/
theorem b2_place_loop (P : TP) (s : St) (fr : SF → Int) (cell1 cell2 bmin : Nat)
    (S0 : Nat → Int) (Q : MachineState → Prop)
    (hnlt : P.n < 1073741824) (hc2 : cell2 < P.n) (hbm : bmin ≤ P.n)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → s.count j = bmin ∨ s.count j = bmin + 1)
    (hS : ∀ v, bmin ≤ v → v ≤ bmin + 1 → 0 < N s.count cell1 cell2 v →
      (cell1 : Int) ≤ S0 v ∧ S0 v + N s.count cell1 cell2 v ≤ cell2 + 1)
    (hlab : ∀ j < P.n, 0 ≤ s.lab j ∧ s.lab j < P.n) :
    ∀ k i (pa pb : Nat) (W : Nat → Int) (d : MachineData), cell2 + 1 - i = k → cell1 ≤ i → i ≤ cell2 →
      pa + (cell2 + 1 - i) < 2 ^ 62 → pb + (cell2 + 1 - i) < 2 ^ 62 →
      (d.dmem =⋆ Body P { s with workperm := W } fr) →
      PlaceInv P.n s.count cell1 cell2 bmin (bmin + 1) S0 i (b2B s.bucket bmin pa pb) W →
      d.regs.r10.toBitVec = BitVec.ofNat 64 i → d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
      d.regs.r8.toBitVec = BitVec.ofNat 64 bmin →
      d.regs.rdi.toBitVec = BitVec.ofNat 64 pa → d.regs.r11.toBitVec = BitVec.ofNat 64 pb →
      d.regs.rsi.toBitVec = P.pW → d.regs.r12.toBitVec = P.pl → d.regs.r14.toBitVec = P.pcnt →
      (∀ (d' : MachineData) (pa' pb' : Nat) (W' : Nat → Int),
        place2 s.count s.lab bmin k i pa pb W = ((pa' : Int), (pb' : Int), W') →
        d'.rom = d.rom → d'.df = d.df → RegK [.rax, .rcx, .rdx, .rdi, .r10, .r11] d d' →
        (d'.dmem =⋆ Body P { s with workperm := W' } fr) →
        PlaceInv P.n s.count cell1 cell2 bmin (bmin + 1) S0 (cell2 + 1) (b2B s.bucket bmin pa' pb') W' →
        d'.regs.rdi.toBitVec = BitVec.ofNat 64 pa' → d'.regs.r11.toBitVec = BitVec.ofNat 64 pb' →
        Eventually (step1 t3rb2Prog.toExecutable) Q ⟨d', bA 89⟩) →
      Eventually (step1 t3rb2Prog.toExecutable) Q ⟨d, bA 76⟩
  | 0, i, pa, pb, W, d, hk0, hlo, hi, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | k + 1, i, pa, pb, W, d, hk0, hlo, hi, hpaB, hpbB, hm, hI, h10, h9, h8, hdi, h11, hsi, h12, h14, hk => by
    have hk' := Wrap.mk hk
    clear hk
    have hcn : ∀ j, cell1 ≤ j → j ≤ cell2 → bmin ≤ (s.count j).toNat ∧ (s.count j).toNat ≤ bmin + 1 :=
      fun j h1 h2 => by rcases hcnt j h1 h2 with e | e <;> omega
    obtain ⟨hp1, hp2, hI'⟩ := hI.step s.lab hlo hi hcn hS (hlab i (by omega))
    have hcases := hcnt i hlo hi
    obtain ⟨e, he, hce⟩ : ∃ e, e ≤ 1 ∧ s.count i = ((bmin + e : Nat) : Int) := by
      rcases hcases with h | h
      · exact ⟨0, by omega, by rw [h]; simp⟩
      · exact ⟨1, by omega, by rw [h]; push_cast; rfl⟩
    have hbe : (s.count i).toNat = bmin + e := by omega
    rw [hbe] at hp1 hp2 hI'
    have hlI : I32 (s.lab i) := ⟨by have := (hlab i (by omega)).1; omega,
      by have := (hlab i (by omega)).2; omega⟩
    have hpos : b2B s.bucket bmin pa pb (bmin + e) = ((if e = 0 then pa else pb : Nat) : Int) := by
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · simp [b2B_lo]
      · simp [b2B_hi]
    rw [hpos] at hp1 hp2 hI'
    refine b2_place_step P { s with workperm := W } fr d i cell2 bmin e (bmin + e) pa pb Q hm hnlt hi hc2 he
      hce rfl hbm (by have h := hp2; revert h; split <;> intro h <;> omega) (by omega) (by omega) hlI h10 h9 h8 hdi h11 hsi h12 h14 ?_
    intro d1 hro1 hdf1 hreg1 hm1 h101 hdi1 h111
    have hnext : place2 s.count s.lab bmin (k + 1) i pa pb W =
        place2 s.count s.lab bmin k (i + 1) ((pa + 1 - e : Nat) : Int) ((pb + e : Nat) : Int)
          (upd W (if e = 0 then pa else pb) (s.lab i)) := by
      rw [place2]
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · rw [if_pos (by rw [hce]; rfl)]
        congr 1 <;> simp
      · rw [if_neg (by rw [hce]; push_cast; omega)]
        congr 1 <;> simp
    have hB' : upd (b2B s.bucket bmin pa pb) (bmin + e) (((if e = 0 then pa else pb : Nat) : Int) + 1) =
        b2B s.bucket bmin (pa + 1 - e) (pb + e) := by
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · simp only [ite_true, Nat.add_zero, Nat.add_sub_cancel]; exact b2B_incA _ _ _ _
      · simp only [show (1 : Nat) ≠ 0 by omega, ite_false, Nat.add_sub_cancel]; exact b2B_incB _ _ _ _
    rw [hB', Int.toNat_natCast] at hI'
    constructor
    · intro hlt
      refine b2_place_loop P s fr cell1 cell2 bmin S0 Q hnlt hc2 hbm hcnt hS hlab k (i + 1) _ _ _ d1
        (by omega) (by omega) hlt (by omega) (by omega) hm1 hI' h101 (hreg1.v .r9 (by simp) h9) (hreg1.v .r8 (by simp) h8)
        hdi1 h111 (hreg1.v .rsi (by simp) hsi) (hreg1.v .r12 (by simp) h12) (hreg1.v .r14 (by simp) h14) ?_
      intro d' pa' pb' W' hpl hro hdf hreg hm' hI2 hdi' h11'
      exact hk'.out d' pa' pb' W' (hnext.trans hpl) (hro.trans hro1) (hdf.trans hdf1)
        (RegK.trans hreg1 hreg) hm' hI2 hdi' h11'
    · intro hgt
      have hk0' : k = 0 := by omega
      subst hk0'
      have hie : i + 1 = cell2 + 1 := by omega
      rw [hie] at hI'
      exact hk'.out d1 (pa + 1 - e) (pb + e) _ (by rw [hnext]; rfl) hro1 hdf1 hreg1 hm1 hI' hdi1 h111

end Track3.Refine.Nc
