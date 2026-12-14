import Track4.Sp.Fn.Nauty.Seg3
import Track4.Sp.Fn.Nauty.Dyn
import Track4.Sp.Fn.Nauty.BackDefs

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

/-!
# `nauty()` after `firstpathnode0`: the result tests and the `updatecan` call

Indices 599 to 612 (`0x404814`..`0x40485d`) of chunk 25: `b599` (the `NAUTY_ABORTED` and
`NAUTY_KILLED` tests, `n`, `getcanon`) and `b607` (the arguments of `updatecan`, `call *`).
-/

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn
open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

theorem bk_cmp11 (k : Nat) (hk : k ≤ 1) :
    (BitVec.ofNat 32 k - 4294967285#32 == BitVec.zero 32) = false := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide

theorem bk_cmp12 (k : Nat) (hk : k ≤ 1) :
    (BitVec.ofNat 32 k - 4294967284#32 == BitVec.zero 32) = false := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide

theorem bk_lo (x : BitVec 64) (k : Nat) (h : x.setWidth 32 = BitVec.ofNat 32 k) :
    BitVec.ofNat 32 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) = BitVec.ofNat 32 k := by
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact h

theorem bk_q8 (p : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr p))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl]; simp [ptr]

set_option maxHeartbeats 1000000 in
/-- Indices 599 to 607: `firstpathnode0`'s result is neither `NAUTY_ABORTED` (-11) nor
`NAUTY_KILLED` (-12) (it is `k ≤ 1`), so the `je 404b68` (0x404817) and `je 404d98`
(0x404827) arms are not taken; `n` into `r9d`; `getcanon = 1`, so `je 4048b0` is not taken. -/
theorem b599 (s : MachineData) (b : NautyF → Int) (X : Mem 64 → Prop) (k n : Nat) (hk : k ≤ 1)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hm : s.dmem =⋆ nautyR.At b ⋆ X)
    (hbn : b .n = n) (hbgc : b .getcanon = 1) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 607 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧ st.data.dmem = s.dmem)
      ⟨s, A 599⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hz : st.zf = false := by
    simp (config := { zetaDelta := true }) only [st, v, bk_lo _ _ hrax, bk_cmp11 k hk]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  have h1 := nautyR.load hm .n
  rw [hbn] at h1
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.n = 4 from rfl, lo32_val n hn]
  sym =>
  kstep 1
  tactic =>
  rename_i v2 st2
  have hz2 : st2.zf = false := by
    simp (config := { zetaDelta := true }) only [st2, v2, bk_lo _ _ hrax, bk_cmp12 k hk]
  clear_value st2 v2
  sym =>
  kstep 1
  tactic =>
  simp only [hz2, Bool.false_eq_true, ↓reduceIte]
  have h2 := nautyR.load hm .getcanon
  rw [hbgc] at h2
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.getcanon = 4 from rfl,
    show BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 1))) = 1#64 by decide]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = 1#32 := by
    simp (config := { zetaDelta := true }) only [vt]
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  simp only [show (1#32 == BitVec.zero 32) = false by decide, Bool.false_eq_true, ↓reduceIte]
  exact .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    by simp [BitVec.setWidth_ofNat_of_le], rfl⟩

set_option maxHeartbeats 1000000 in
/-- Indices 607 to 612: the arguments of `updatecan(g, canong, canonlab, samerows, m, n)` from
nauty.c's statics, then `call *dispatch.updatecan` (slot `updatecan`). -/
theorem b607 (s : MachineData) (b : NautyF → Int) (X : Mem 64 → Prop) (sp : BitVec 64)
    (M sr : Nat) (g pc pCL : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At b ⋆ (Owned 8 (sp - 144) ⋆ X))
    (hsp : s.regs.rsp.toBitVec = sp - 136)
    (hbm : b .m = M) (hbsr : b .samerows = sr)
    (hbcl : b .canonlab = ptr pCL) (hbcg : b .canong = ptr pc) (hbg : b .g = ptr g)
    (hbu : b .dUpdatecan = updatecanA) (hM : M < 2 ^ 31) (hsr : sr < 2 ^ 31) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = Int64.ofInt updatecanA ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toBitVec = g ∧ st.data.regs.rsi.toBitVec = pc ∧
      st.data.regs.rdx.toBitVec = pCL ∧
      st.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 sr ∧
      st.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      st.data.regs.r9 = s.regs.r9 ∧
      (st.data.dmem =⋆ RetCell (A 613) (sp - 144) ⋆ (nautyR.At b ⋆ X))) ⟨s, A 607⟩ := by
  have h1 := nautyR.load hm .m
  rw [hbm] at h1
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.m = 4 from rfl, lo32_val M hM]
  have h2 := nautyR.load hm .samerows
  rw [hbsr] at h2
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.samerows = 4 from rfl, lo32_val sr hsr]
  have h3 := nautyR.load hm .canonlab
  rw [hbcl] at h3
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.canonlab = 8 from rfl, bk_q8]
  have h4 := nautyR.load hm .canong
  rw [hbcg] at h4
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h4 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.canong = 8 from rfl, bk_q8]
  have h5 := nautyR.load hm .g
  rw [hbg] at h5
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h5 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.g = 8 from rfl, bk_q8]
  have h6 := nautyR.load hm .dUpdatecan
  rw [hbu] at h6
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at_eq hm3 (by simp (config := { zetaDelta := true }) only [hsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = sp - 144 := by simp (config := { zetaDelta := true }) only [hsp]; bv_omega
  clear_value r; subst hr'
  exact .done _ ⟨(by show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 4231680))) = Int64.ofInt 4231680; decide), rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, by simp [BitVec.setWidth_ofNat_of_le],
    by simp [BitVec.setWidth_ofNat_of_le], rfl, Mem.storeInt_sep _ 8 bs _ _ ⟨hm3, hbs⟩ _⟩

end
end Track4.Sp.Fn.NautyBody
