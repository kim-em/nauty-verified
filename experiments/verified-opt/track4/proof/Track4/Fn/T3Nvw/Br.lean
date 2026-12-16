import Track4.Fn.T3Nvw.Tail

/-!
# `t3_nvw`: the branch on the chunk count (70..73), `.Lnw_one` (97..98) and `.Lnw_old` (127..128)
-/

namespace Track3.Nvw
open Kraken (WellFormedLayout Layout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Fn (zf_sub64)
open Track3.NvWrite (Hid Fx bv_ofNat_toNat)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

section
variable {kq kh kt kc km kd kw kM kA kp kr : Int64}
  [WellFormedLayout (nvwProgK kq kh kt kc km kd kw kM kA kp kr)]
local notation "NP" => nvwProgK kq kh kt kc km kd kw kM kA kp kr
local notation "nA " k:max => nvA kq kh kt kc km kd kw kM kA kp kr k

theorem v_old (d : MachineData) (Q : MachineState → Prop) (K : Q ⟨d, nA 129 + -42340⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 127⟩ := by
  sym =>
  kstep 0
  kstep 1
  tactic =>

  exact .done _ K

set_option maxHeartbeats 4000000 in
theorem v_one (d : MachineData) (Q : MachineState → Prop)
    (K : Hid <| Eventually (step1 (NP).toExecutable) Q
      ⟨{ d with regs := { d.regs with rsi := d.regs.r10 } }, nA 99⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 97⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact K.out

set_option maxHeartbeats 4000000 in
theorem v_br (d : MachineData) (c : Nat) (hc : c ≤ 2) (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (Q : MachineState → Prop)
    (K0 : Hid <| ∀ st : StatusFlags, c = 0 → Eventually (step1 (NP).toExecutable) Q ⟨{ d with status := st }, nA 122⟩)
    (K1 : Hid <| ∀ st : StatusFlags, c = 1 → Eventually (step1 (NP).toExecutable) Q ⟨{ d with status := st }, nA 97⟩)
    (K2 : Hid <| ∀ st : StatusFlags, c = 2 → Eventually (step1 (NP).toExecutable) Q ⟨{ d with status := st }, nA 74⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 70⟩ := by
  sym =>
  kstep 1
  tactic =>
  nws [hr8, BitVec.and_self, zf_ofNat c (by omega)]
  by_cases h0 : c = 0
  · have hd : decide (c = 0) = true := by simp [h0]
    rw [hd]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    exact K0.out _ h0
  · have hd : decide (c = 0) = false := by simp [h0]
    rw [hd]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    sym => kstep 1; tactic =>
    nws [hr8, zf_sub64, bv_ofNat_toNat c (by omega), show (1#64).toNat = 1 from rfl]
    by_cases h1 : c = 1
    · have hd : decide (c = 1) = true := by simp [h1]
      rw [hd]
      sym => kstep 1; tactic =>
      simp only [↓reduceIte]
      exact K1.out _ h1
    · have hd : decide (c = 1) = false := by simp [h1]
      rw [hd]
      sym => kstep 1; tactic =>
      simp only [↓reduceIte]
      exact K2.out _ (by omega)

end
end Track3.Nvw
