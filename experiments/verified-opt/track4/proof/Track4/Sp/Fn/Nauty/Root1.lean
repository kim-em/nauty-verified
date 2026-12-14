import Track4.Sp.Fn.Nauty.Top5

/-!
# `nauty()`: indices 473 to 514

`dispatch.init` is `NULL` (`je 404b08` taken at `0x404611`), so the `init` call at `0x404645`
is not reached; `g = g_arg`, `canong = canong_arg`; `doschreier = 0` (`jne 404b88` at
`0x404684` not taken), so `newgroup` (`0x404be5`) is not reached; `n > 0`; `eax = n - 1`,
`rcx = orbits`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem rt_setF4 (b : NautyF → Int) (v1 v2 x y : Int) :
    setF (setF (setF (setF b .canong v1) .g v2) .g x) .canong y = setF (setF b .g x) .canong y := by
  funext f; unfold setF
  by_cases h1 : f = .canong <;> by_cases h2 : f = .g <;> simp_all

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- **Indices 473 to 511.** -/
theorem g473 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp gv : BitVec 64) (n : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ Q))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hdi : b .dInit = 0) (hds : b .doschreier = 0)
    (hl18 : fv .l18 = gv.toInt) (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn0 : 0 < n) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 511 ∧
      st.data.status.zf = false ∧ st.data.status.sf = false ∧ st.data.status.of = false ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.r8 = s.regs.r8 ∧
      (st.data.dmem =⋆ nautyR.At (setF (setF b .g gv.toInt) .canong s.regs.r15.toBitVec.toInt) ⋆
        ((frR (sp - 136)).At (setF fv .l4c 0) ⋆ Q))) ⟨s, A 473⟩ := by
  have h1 := nautyR.load hm .dInit
  rw [hdi] at h1
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.dInit) 0)) = 0#64
    by decide]
  have hf := frame_load (sep_swap hm) .l4c
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hf (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := slot_st (sep_swap hm) .l4c hd1 (by naddrs hsp) rfl
  clear hd1
  have hn1 := sep_swap hn1
  have h2 := nautyR.load hn1 .canong
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .canong hn1 hd2 (by aval) rfl
  clear hd2
  have h3 := nautyR.load hn2 .g
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ _ _ = dm3
  have hn3 := nr_st .g hn2 hd3 (by aval) rfl
  clear hd3
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
  have hn3' := sep_swap hn3
  have hl := frame_load hn3' .l18
  rw [setF_ne _ _ (by decide), hl18] at hl
  sym =>
  kstep 0
  kstep 2
  case h_mem => tactic => exact sep_at_eq hl (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show FrF.width .l18 = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  have h4 := nautyR.load hn3 .g
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h4 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd4 : Mem.storeInt dm3 _ _ _ = dm4
  have hn4 := nr_st .g hn3 hd4 (by aval) rfl
  clear hd4
  have h5 := nautyR.load hn4 .canong
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h5 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd5 : Mem.storeInt dm4 _ _ _ = dm5
  have hn5 := nr_st .canong hn4 hd5 (by aval) rfl
  clear hd5
  have h6 := nautyR.load hn5 .doschreier
  rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide),
    setF_ne _ _ (by decide), hds] at h6
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq h6 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes
    (nautyR.width NautyF.doschreier) 0))) = 0#64 by decide]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#32 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  simp only [show ((0#32) == BitVec.zero 32) = true from rfl, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  sym =>
  kstep 0
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.and_self]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide)]; exact hr8
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e
    have := congrArg BitVec.toNat e; simp [BitVec.zero] at this; omega
  have hms : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, rt_setF4] at hn5
  exact .done _ ⟨rfl, hz, hms, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hn5⟩

theorem rt_lea (x : BitVec 64) (n : Nat) (hx : x.setWidth 32 = BitVec.ofNat 32 n) (hn0 : 0 < n) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (x + BitVec.ofInt 64 (-1 : Int64).toInt))) =
      BitVec.ofNat 32 (n - 1) := by
  have e1 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := rfl
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), e1, BitVec.setWidth_add _ _ (by omega), hx,
    show BitVec.setWidth 32 (-1#64) = -1#32 from rfl,
    show n = (n - 1) + 1 by omega, BitVec.ofNat_add, show n - 1 + 1 - 1 = n - 1 by omega,
    BitVec.add_assoc, show (BitVec.ofNat 32 1) + -1#32 = 0#32 from rfl, BitVec.add_zero,
    BitVec.setWidth_eq]

set_option maxHeartbeats 1000000 in
/-- **Index 511**: `n > 0`, so `jle 4046c7` is not taken. -/
theorem g511a (s : MachineData) (hzf : s.status.zf = false) (hsf : s.status.sf = false)
    (hof : s.status.of = false) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 512 ∧ st.data = s) ⟨s, A 511⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [hzf, hsf, hof, Bool.false_eq_true, Bool.or_false, Bool.false_or, bne_self_eq_false,
    Bool.bne_false, ↓reduceIte, Bool.not_false, ite_false]
  sym =>
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **Index 512**: `eax = n - 1` (32-bit `lea`). The post names the new state, so that no later
step carries the `lea`'s unnormalised value (the kernel overflows on it otherwise). -/
theorem g512 (s : MachineData) (n : Nat) (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn0 : 0 < n) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 513 ∧
      ∃ v : UInt64, st.data = { s with regs := { s.regs with rax := v } } ∧
        v.toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1)) ⟨s, A 512⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  exact .done _ ⟨rfl, _, rfl, rt_lea _ n hr8 hn0⟩

/-- **Indices 511 to 513.** -/
theorem g511 (s : MachineData) (n : Nat) (hzf : s.status.zf = false) (hsf : s.status.sf = false)
    (hof : s.status.of = false) (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn0 : 0 < n) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 513 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.r8 = s.regs.r8 ∧
      st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1) ∧
      st.data.dmem = s.dmem) ⟨s, A 511⟩ := by
  refine eventually_trans _ _ _ _ (g511a s hzf hsf hof) fun σ ⟨hpc, hd⟩ => ?_
  obtain ⟨s1, pc1⟩ := σ
  simp only at hpc hd
  subst hpc hd
  refine eventually_weaken _ _ _ _ (fun σ ⟨hpc, v, hd, hv⟩ => ?_) (g512 _ n hr8 hn0)
  rw [hd]
  exact ⟨hpc, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hv, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **Index 513**: `rcx = orbits`. -/
theorem g513 (s : MachineData) (b : NautyF → Int) (Q : Mem 64 → Prop)
    (hm : s.dmem =⋆ nautyR.At b ⋆ Q) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 514 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rax = s.regs.rax ∧
      st.data.regs.rcx.toBitVec = BitVec.ofInt 64 (b .orbits) ∧
      st.data.dmem = s.dmem) ⟨s, A 513⟩ := by
  have h7 := nautyR.load hm .orbits
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h7 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_, rfl⟩
  rw [show nautyR.width NautyF.orbits = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]

/-- **Indices 473 to 514.** -/
theorem g473_514 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp gv : BitVec 64) (n : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ Q))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hdi : b .dInit = 0) (hds : b .doschreier = 0)
    (hl18 : fv .l18 = gv.toInt) (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn0 : 0 < n) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 514 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.r8 = s.regs.r8 ∧
      st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1) ∧
      st.data.regs.rcx.toBitVec = BitVec.ofInt 64 (b .orbits) ∧
      (st.data.dmem =⋆ nautyR.At (setF (setF b .g gv.toInt) .canong s.regs.r15.toBitVec.toInt) ⋆
        ((frR (sp - 136)).At (setF fv .l4c 0) ⋆ Q))) ⟨s, A 473⟩ := by
  refine eventually_trans _ _ _ _ (g473 s b fv Q sp gv n hm hsp hdi hds hl18 hr8 hn0 hn)
    fun σ ⟨hpc, hz, hs, ho, k1, k2, ⟨k3, k4, k5, k6, k7, k8⟩, k9, k10, hm1⟩ => ?_
  obtain ⟨s1, pc1⟩ := σ
  simp only at hpc hz hs ho k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 hm1
  subst hpc
  refine eventually_trans _ _ _ _ (g511 s1 n hz hs ho (by rw [k10]; exact hr8) hn0)
    fun σ ⟨hpc, j1, j2, ⟨j3, j4, j5, j6, j7, j8⟩, j9, j10, hax, hd⟩ => ?_
  obtain ⟨s2, pc2⟩ := σ
  simp only at hpc j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 hax hd
  subst hpc
  rw [← hd] at hm1
  refine eventually_weaken _ _ _ _ (fun σ ⟨hpc, i1, i2, ⟨i3, i4, i5, i6, i7, i8⟩, i9, i10, i11, hcx,
    hd'⟩ => ⟨hpc, i1.trans (j1.trans k1), i2.trans (j2.trans k2),
      ⟨i3.trans (j3.trans k3), i4.trans (j4.trans k4), i5.trans (j5.trans k5),
        i6.trans (j6.trans k6), i7.trans (j7.trans k7), i8.trans (j8.trans k8)⟩,
      i9.trans (j9.trans k9), i10.trans (j10.trans k10), by rw [i11]; exact hax, ?_,
      by rw [hd']; exact hm1⟩) (g513 s2 _ _ hm1)
  rw [hcx, setF_ne _ _ (by decide), setF_ne _ _ (by decide)]

end
end Track4.Sp.Fn.NautyBody
