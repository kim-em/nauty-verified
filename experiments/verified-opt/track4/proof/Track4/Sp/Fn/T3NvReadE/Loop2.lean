import Track4.Sp.Fn.T3NvReadE.Loop

/-!
# `t3s_nv_read_e`: `.Lre_loop`'s tests and the store of `e[k]` (any layout)
-/

namespace Track3.SpNvReadE

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell CellsAt cellAddr upd)
open Track4.Sp.IO Track4.Sp.Fn
open Track3.SpNvRead (Hid In Fix Old cf_sub64 zf_sub64 add8 disp_eq addr_k c_inpos c8)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

theorem ge_small {c d : Nat} (hc : c < 2 ^ 31) (hd : d < 2 ^ 31) :
    ((BitVec.ofNat 64 c - BitVec.ofNat 64 d).msb ==
      ((BitVec.ofNat 64 c - BitVec.ofNat 64 d).toInt !=
        (BitVec.ofNat 64 c).toInt - (BitVec.ofNat 64 d).toInt)) = decide (d ≤ c) := by
  rw [Track4.Sp.cond_ge64, toInt_small (by omega), toInt_small (by omega)]
  exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

section
variable [WellFormedLayout neProg]

set_option maxHeartbeats 20000000 in
/-- 77..82 (`.Lre_loop`): `cmp %r10, %r8; jge .Lre_done; lea 8(%rcx), %rdx; cmp %r11, %rdx;
ja .Lre_done`. -/
theorem ne_head (s : MachineData) (c nde p len : Nat) (hc : c < 2 ^ 31) (hn1 : 1 ≤ nde)
    (hn2 : nde < 2 ^ 31) (hp : p < 2 ^ 32) (hl : len < 2 ^ 32)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (nde - 1))
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 len) (Q : MachineState → Prop)
    (KD : Hid <| ∀ s', Keep s s' → s'.regs.rax = s.regs.rax → s'.regs.rcx = s.regs.rcx →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 156⟩)
    (KC : Hid <| ∀ s', Keep s s' → s'.regs.rax = s.regs.rax → s'.regs.rcx = s.regs.rcx →
      c + 1 < nde → p + 8 ≤ len →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 83⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf 77⟩ := by
  sym =>
  kstep 0
  kstep 2
  tactic =>
  simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, hr8, hr10, ge_small hc (show nde - 1 < 2 ^ 31 by omega)]
  by_cases h1 : nde - 1 ≤ c
  · rw [if_pos (by simp only [decide_eq_true_eq]; omega)]
    sym => kstep 0; tactic =>
    exact KD.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  rw [if_neg (by simp only [decide_eq_true_eq]; omega)]
  sym => kstep 0; kstep 3; tactic =>
  simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, c8, ofNat_toNat_u64, ofInt_zero64,
    BitVec.add_zero, hrcx, hr11, add8, cf_sub64,
    zf_sub64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p + 8 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]
  by_cases h8 : p + 8 ≤ len
  · rw [if_neg (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact KC.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      (by omega) h8
  · rw [if_pos (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact KD.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl

end
end Track3.SpNvReadE
