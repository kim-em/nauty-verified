import Track4.Sp.Fn.T3NvReadE.Frame
import Track4.Sp.Lib.Nauty

/-!
# `t3s_nv_read_e`: the loop's blocks (any layout)

`ne_l73` (73..76: `r8 = k`, `r9 = e`, `r10 = r14 - 1`), `ne_head` (77..82: `.Lre_loop`'s two
tests), `ne_store` (151..155: `e[k] = eax; k += 1; eax = esi`), `ne_done` (156..159: `24(%rsp) =
r8; inpos = rcx; ret`) and `ne_old` (160..161: the jump to the old `nv_read`).
-/

namespace Track3.SpNvReadE

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell CellsAt cellAddr upd)
open Track4.Sp.IO Track4.Sp.Fn
open Track3.SpNvRead (Hid In Fix Old cf_sub64 zf_sub64 add8 disp_eq addr_k c_inpos c8 imem_front
  imem_back)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- The frame facts: `rsp`, `df`, the callee-saved registers, `dmem` and `rom`. -/
structure Base (s s' : MachineData) : Prop where
  rsp : s'.regs.rsp = s.regs.rsp
  df : s'.df = s.df
  saved : SavedRegs s s'
  dmem : s'.dmem = s.dmem
  rom : s'.rom = s.rom

theorem cm1 : BitVec.ofInt 64 (Int64.toInt (-1)) = 18446744073709551615#64 := rfl

theorem ofNat_m1 {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 63) :
    BitVec.ofNat 64 n + BitVec.ofInt 64 (Int64.toInt (-1)) = BitVec.ofNat 64 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [cm1, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc,
    show (BitVec.ofNat 64 1 + 18446744073709551615#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]

theorem toInt_small {x : Nat} (h : x < 2 ^ 63) : (BitVec.ofNat 64 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

section
variable [WellFormedLayout neProg]

set_option maxHeartbeats 4000000 in
/-- 73..76: `mov 24(%rsp), %r8; mov 104(%rsp), %r9; lea -1(%r14), %r10`. -/
theorem ne_l73 (s : MachineData) (k pe nde : Nat) (hk : k < 2 ^ 63) (hpe : pe < 2 ^ 63)
    (hn1 : 1 ≤ nde) (hn2 : nde < 2 ^ 63) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 nde)
    {F1 F2 : Mem 64 → Prop}
    (hmk : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 24) (k : Int) ⋆ F1)
    (hmp : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 104) (pe : Int) ⋆ F2) (Q : MachineState → Prop)
    (K : Hid <| ∀ s', Base s s' → s'.regs.rax = s.regs.rax → s'.regs.rcx = s.regs.rcx →
      s'.regs.r11 = s.regs.r11 → s'.regs.r8.toBitVec = BitVec.ofNat 64 k →
      s'.regs.r9.toBitVec = BitVec.ofNat 64 pe → s'.regs.r10.toBitVec = BitVec.ofNat 64 (nde - 1) →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 77⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf 73⟩ := by
  have hm0 : s.dmem =⋆ Eq ((Int.toBytes 8 (k : Int)).At (s.regs.rsp.toBitVec + 24)) ⋆ F1 := hmk
  have hm1 : s.dmem =⋆ Eq ((Int.toBytes 8 (pe : Int)).At (s.regs.rsp.toBitVec + 104)) ⋆ F2 := hmp
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.sep_at_eq hm0 (by simp (config := { zetaDelta := true }))
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.sep_at_eq hm1 (by simp (config := { zetaDelta := true }))
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  generalize hA : BitVec.setWidth 64 _ = A
  have eA : A = BitVec.ofNat 64 (nde - 1) := by
    rw [← hA]
    simp only [address_size, ofNat_toNat_bv, BitVec.ofInt_toInt, BitVec.setWidth_eq,
      ofInt_zero64, BitVec.add_zero, hr14]
    rw [ofNat_toNat_u64, hr14]
    exact ofNat_m1 hn1 hn2
  clear hA
  subst eA
  refine K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ rfl rfl rfl ?_ ?_ rfl
  · exact ofInt_cell8 k
  · exact ofInt_cell8 pe

end
end Track3.SpNvReadE
