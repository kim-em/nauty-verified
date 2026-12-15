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

theorem ge_small {c d : Nat} (hc : c < 2 ^ 63) (hd : d < 2 ^ 63) :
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
theorem ne_head (s : MachineData) (c nde p len : Nat) (hc : c < 2 ^ 62) (hn1 : 1 ≤ nde)
    (hn2 : nde ≤ 2 ^ 32) (hp : p < 2 ^ 32) (hl : len < 2 ^ 32)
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
    BitVec.ofNat_toNat, BitVec.setWidth_eq, hr8, hr10, ge_small (show c < 2 ^ 63 by omega) (show nde - 1 < 2 ^ 63 by omega)]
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

theorem idx_addrE (p x k : Nat) (hp : p < 2 ^ 62) (hx : x < 2 ^ 62) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 (BitVec.ofNat 64 p).toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 x).toNat).toInt * ((k : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = BitVec.ofNat 64 (p + k * x) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    toInt_small (by omega), toInt_small (by omega),
    show Int64.toInt 0 = 0 from rfl, BitVec.setWidth_eq,
    show ((x : Int) * ((k : Nat) : Int)) = ((k * x : Nat) : Int) by push_cast; exact Int.mul_comm _ _,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero, BitVec.ofNat_add]

theorem toInt32_ofNat {x : Nat} (h : x < 2 ^ 31) : (BitVec.ofNat 32 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

theorem idx_cellE (p : BitVec 64) (k c : Nat) :
    p + BitVec.ofNat 64 c * BitVec.ofInt 64 ((k : Nat) : Int) = cellAddr k p c := by
  rw [cellAddr, BitVec.ofInt_natCast, ← BitVec.ofNat_mul, Nat.mul_comm]

set_option maxHeartbeats 3000000 in
/-- 151..155 (`L40ed6c`): `movl %eax, (%r9,%r8,4); add $1, %r8; movl %esi, %eax; jmp .Lre_loop`. -/
theorem ne_store (s : MachineData) (pe nde c V V' : Nat) (ev : Nat → Int) (F : Mem 64 → Prop)
    (hc : c < nde) (hpe : pe + 4 * nde ≤ 2 ^ 47) (hV : V < 2 ^ 31) (hV' : V' < 2 ^ 32)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 pe) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 V) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 V')
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ F) (Q : MachineState → Prop)
    (K : Hid <| ∀ s', s'.regs.rsp = s.regs.rsp → s'.df = s.df → SavedRegs s s' → s'.rom = s.rom →
      s'.regs.rcx = s.regs.rcx → s'.regs.r9 = s.regs.r9 → s'.regs.r10 = s.regs.r10 →
      s'.regs.r11 = s.regs.r11 → s'.regs.r8.toBitVec = BitVec.ofNat 64 (c + 1) →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 V' →
      (s'.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 pe) (upd ev c (V : Int)) nde ⋆ F) →
      SameKeys s.dmem s'.dmem →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 77⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf 151⟩ := by
  obtain ⟨F', hF⟩ := Track4.Sp.CellsAt.load hm hc
  have hca : cellAddr 4 (BitVec.ofNat 64 pe) c = BitVec.ofNat 64 (pe + 4 * c) := by
    simp only [cellAddr, BitVec.ofNat_add]
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.sep_at_eq hF ?_
    kaddr
    simp only [hr9, hr8, idx_cellE]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  simp only [hr9, hr8, idx_cellE]
  have hsk : ∀ v, SameKeys s.dmem (s.dmem.storeInt (cellAddr 4 (BitVec.ofNat 64 pe) c) 4 v) :=
    fun v => sameKeys_storeBytes hF (by simp [Int.toBytes_length])
  have hm2 := Track4.Sp.CellsAt.store hm hc (V : Int)
  generalize hA : Mem.storeInt s.dmem (cellAddr 4 (BitVec.ofNat 64 pe) c) 4 _ = dm1
  have hraxN : s.regs.rax.toNat = V := by
    rw [← UInt64.toNat_toBitVec, hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hraxN, toInt32_ofNat hV] at hA
  have hsk1 := hsk (V : Int)
  rw [hA] at hm2 hsk1
  clear hA hF F' hsk
  sym =>
  kstep 3
  tactic =>
  refine K.out _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl ?_ ?_ hm2 hsk1
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8]
    apply BitVec.eq_of_toNat_eq; simp; omega
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrsi]
    have hrsiN : s.regs.rsi.toNat = V' := by
      rw [← UInt64.toNat_toBitVec, hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq; simp [hrsiN]; omega

end
end Track3.SpNvReadE
