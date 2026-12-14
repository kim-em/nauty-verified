import Track4.Sp.Fn.Nauty.Seg3
import Track4.Sp.Fn.Nauty.Dyn
import Track4.Sp.Fn.Nauty.BackDefs
import Track4.Sp.Fn.Nauty.Freedyn
import Track4.Sp.Fn.Nauty.NautyFreedyn

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn
open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The low 32 bits of a register, as the semantics reads them. -/
theorem bk_lo' (x : BitVec 64) (k : Nat) (h : x.setWidth 32 = BitVec.ofNat 32 k) :
    BitVec.ofNat 32 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) = BitVec.ofNat 32 k := by
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact h

theorem fg_zf (n : Nat) (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n - 319#32 == BitVec.zero 32) = decide (n = 319) := by
  by_cases h : n = 319
  · subst h; decide
  · rw [decide_eq_false h]; simp only [beq_eq_false_iff_ne, ne_eq]; intro e
    have := congrArg BitVec.toNat e
    simp [BitVec.zero, BitVec.toNat_sub] at this; omega

theorem fg_sf (n : Nat) (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n - 319#32).msb = decide (n < 319) := by
  rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_sub]; omega

theorem fg_of (n : Nat) (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 32 n - 319#32).toInt != (BitVec.ofNat 32 n).toInt - 319) = false := by
  simp only [bne_eq_false_iff_eq, BitVec.toInt_eq_toNat_cond]
  simp [BitVec.toNat_sub]; omega

/-- `nautil_freedyn`'s entry. -/
theorem bk_nautilFA : NautilFreedyn.sparseNautilFreedyn = 0x4078c0 := by
  rw [NautilFreedyn.sparseNautilFreedyn, ← chunk043_addrOf' 0 (by decide)]; decide

/-- `nauty_freedyn`'s entry. -/
theorem bk_nautyFA : NautyFreedyn.sparseNautyFreedyn = 0x403c40 := by
  rw [NautyFreedyn.sparseNautyFreedyn, ← chunk024_addrOf' 0 (by decide)]; decide

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- Indices 664 to 666: `cmp $0x13f,%r9d; jg 404bb0` (0x404938): to 667 if `n ≤ 319`, else to
the `freedyn` calls at 851. -/
theorem f664 (s : MachineData) (n : Nat) (hn : n < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (Ks : ∀ d, d.regs = s.regs → d.df = s.df → d.dmem = s.dmem → n ≤ 319 →
      Eventually (step1 chunk025.toExecutable) Q ⟨d, A 667⟩)
    (Kl : ∀ d, d.regs = s.regs → d.df = s.df → d.dmem = s.dmem → 319 < n →
      Eventually (step1 chunk025.toExecutable) Q ⟨d, A 851⟩) :
    Eventually (step1 chunk025.toExecutable) Q ⟨s, A 664⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 n - 319#32 := by
    simp (config := { zetaDelta := true }) only [v, bk_lo' _ _ hr9]
  have hz : st.zf = decide (n = 319) := by
    simp (config := { zetaDelta := true }) only [st, hv, fg_zf n hn]
  have hs : st.sf = decide (n < 319) := by
    simp (config := { zetaDelta := true }) only [st, hv, fg_sf n hn]
  have ho : st.of = false := by
    simp (config := { zetaDelta := true }) only [st, hv, bk_lo' _ _ hr9, fg_of n hn]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  simp only [hz, hs, ho]
  by_cases h : n ≤ 319
  · rw [if_neg (by simp; omega)]; exact Ks _ rfl rfl rfl h
  · rw [if_pos (by simp; omega)]; exact Kl _ rfl rfl rfl (by omega)

set_option maxHeartbeats 1000000 in
/-- Indices 851 to 852: `call nautil_freedyn` (`n ≥ 320`). -/
theorem f851 (s : MachineData) (X : Mem 64 → Prop) (sp : BitVec 64)
    (hm : s.dmem =⋆ Owned 8 (sp - 144) ⋆ X) (hsp : s.regs.rsp.toBitVec = sp - 136) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = NautilFreedyn.sparseNautilFreedyn ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      (st.data.dmem =⋆ RetCell (A 853) (sp - 144) ⋆ X)) ⟨s, A 851⟩ := by
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hm3 (by simp (config := { zetaDelta := true }) only [hsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = sp - 144 := by simp (config := { zetaDelta := true }) only [hsp]; bv_omega
  clear_value r; subst hr'
  exact .done _ ⟨by rw [bk_nautilFA]; aval, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hm3, hbs⟩ _⟩

set_option maxHeartbeats 1000000 in
/-- Indices 853 to 856: `dispatch.freedyn` is `nausparse_freedyn` (not `NULL`: `je 404bc3` at
0x404c0f is not taken), `call *%rax`. -/
theorem f853 (s : MachineData) (b : NautyF → Int) (X : Mem 64 → Prop) (sp : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At b ⋆ (Owned 8 (sp - 144) ⋆ X)) (hsp : s.regs.rsp.toBitVec = sp - 136)
    (hbf : b .dFreedyn = nausparseFreedynA) :
    Eventually (step1 chunk025.toExecutable) (fun st =>
      st.pc = Int64.ofInt nausparseFreedynA ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      (st.data.dmem =⋆ RetCell (A 857) (sp - 144) ⋆ (nautyR.At b ⋆ X))) ⟨s, A 853⟩ := by
  have h1 := nautyR.load hm .dFreedyn
  rw [hbf] at h1
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.dFreedyn)
    nausparseFreedynA)) = 0x4090e0#64 by decide]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = 0x4090e0#64 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  simp only [show ((0x4090e0#64) == BitVec.zero 64) = false by decide]
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 1
  tactic =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm3 (by simp (config := { zetaDelta := true }) only [hsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = sp - 144 := by simp (config := { zetaDelta := true }) only [hsp]; bv_omega
  clear_value r; subst hr'
  exact .done _ ⟨(by show Int64.ofBitVec 4231392#64 = Int64.ofInt 4231392; decide), rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hm3, hbs⟩ _⟩

set_option maxHeartbeats 1000000 in
/-- Indices 857 to 858: `call nauty_freedyn`. -/
theorem f857 (s : MachineData) (X : Mem 64 → Prop) (sp : BitVec 64)
    (hm : s.dmem =⋆ Owned 8 (sp - 144) ⋆ X) (hsp : s.regs.rsp.toBitVec = sp - 136) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = NautyFreedyn.sparseNautyFreedyn ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      (st.data.dmem =⋆ RetCell (A 859) (sp - 144) ⋆ X)) ⟨s, A 857⟩ := by
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hm3 (by simp (config := { zetaDelta := true }) only [hsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = sp - 144 := by simp (config := { zetaDelta := true }) only [hsp]; bv_omega
  clear_value r; subst hr'
  exact .done _ ⟨by rw [bk_nautyFA]; aval, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hm3, hbs⟩ _⟩

/-- Index 859: `jmp 4048ee`. -/
theorem f859 (s : MachineData) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 667 ∧ st.data = s)
      ⟨s, A 859⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

end

end Track4.Sp.Fn.NautyBody
