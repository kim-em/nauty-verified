import Track4.Sp.Fn.Nauty.Root1

/-!
# `nauty()`: the `init_sg` call (sparse only; spNautyA, not a port)

In the sparse image `dispatch.init = init_sg` (`dispatch_sparse` slot 9), so the `je 404b58` at
`0x404611` is not taken and `nauty()` calls `init(g_arg, &g, canong_arg, &canong, lab, ptn,
active, options, &initstatus, m, n)` through `call *%rax` (`0x404645`) with five stack arguments.

* `gi473`: indices 473 to the `init_sg` entry: `initstatus = 0` (frame slot `l4c`), the statics
  `canong = g = NULL`, `sub $8` and the five pushes (`n`, `m`, `&initstatus`, `options`, `active`)
  into the cells at `sp - 184`, the register arguments, the return address `A 494` at `sp - 192`.
* `gi494`: indices 494 to 511 after the call: `initstatus == 0` (`jne 404b30` not taken),
  `g == NULL` (`je 404ed0` taken: `g = g_arg`), `canong == NULL` (`je 404b64` taken:
  `canong = canong_arg`), `doschreier = 0`, `test n`. `init_sg` never writes `*gout`/`*hout`
  (`InitSgC`), so the statics stay `NULL` across the call.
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

theorem ni_pull4 {X Y Z P W : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ X ⋆ (Y ⋆ (Z ⋆ (P ⋆ W)))) :
    m =⋆ P ⋆ (X ⋆ (Y ⋆ (Z ⋆ W))) := by
  rw [sep_comm_l Z, sep_comm_l Y, sep_comm_l X] at h; exact h

theorem ni_pull5 {X Y Z U P W : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ X ⋆ (Y ⋆ (Z ⋆ (U ⋆ (P ⋆ W))))) : m =⋆ P ⋆ (X ⋆ (Y ⋆ (Z ⋆ (U ⋆ W)))) := by
  rw [sep_comm_l U, sep_comm_l Z, sep_comm_l Y, sep_comm_l X] at h; exact h

theorem ni_push4 {X Y Z P W : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ P ⋆ (X ⋆ (Y ⋆ (Z ⋆ W)))) :
    m =⋆ X ⋆ (Y ⋆ (Z ⋆ (P ⋆ W))) := by
  rw [sep_comm_l Z, sep_comm_l Y, sep_comm_l X]; exact h

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 2000000 in
theorem gi473 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (vs : Nat → Int)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆
      (CellsAt 8 (sp - 184) vs 5 ⋆ (Owned 8 (sp - 192) ⋆ Q)))))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hdi : b .dInit = initA) :
    Eventually (step1 chunk025.toExecutable) (fun st =>
      st.pc = Int64.ofInt Track4.SparseDispatch.initSgA ∧
      st.data.regs.rsp.toBitVec = sp - 192 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧
      st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (fv .l18) ∧
      st.data.regs.rsi.toBitVec = 0x4342d0#64 ∧ st.data.regs.rdx.toBitVec = s.regs.r15.toBitVec ∧
      st.data.regs.rcx.toBitVec = 0x4342c8#64 ∧ st.data.regs.r8.toBitVec = s.regs.rbp.toBitVec ∧
      st.data.regs.r9.toBitVec = s.regs.rbx.toBitVec ∧
      ∃ x0 x2 : Int, BitVec.ofInt 64 x0 = BitVec.ofInt 64 (b .active) ∧
        BitVec.ofInt 64 x2 = sp - 60 ∧
        (st.data.dmem =⋆ RetCell (A 494) (sp - 192) ⋆ (CellsAt 8 (sp - 184)
          (upd (upd (upd (upd (upd vs 4 s.regs.r8.toBitVec.toInt) 3 s.regs.r9.toBitVec.toInt) 2 x2)
            1 s.regs.r14.toBitVec.toInt) 0 x0) 5 ⋆
          (nautyR.At (setF (setF b .canong 0) .g 0) ⋆ ((frR (sp - 136)).At (setF fv .l4c 0) ⋆
            (Owned 8 (sp - 144) ⋆ Q)))))) ⟨s, A 473⟩ := by
  have h1 := nautyR.load hm .dInit
  rw [hdi] at h1
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.dInit) initA)) = 0x409420#64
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
  have hvt : vt = 0x409420#64 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  simp only [show ((0x409420#64) == BitVec.zero 64) = false from rfl, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 0
  kstep 3
  tactic =>
  rename_i vr _
  have hvr : vr = sp - 144 := by
    simp (config := { zetaDelta := true }) only [vr, hsp]; bv_omega
  clear_value vr; subst hvr
  obtain ⟨F4, hc4⟩ := CellsAt.load (ni_pull4 hn3) (i := 4) (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc4 (by simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r4
  have hr4 : r4 = cellAddr 8 (sp - 184) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r4; subst hr4
  have hm4 := CellsAt.store (ni_pull4 hn3) (i := 4) (by decide) s.regs.r8.toBitVec.toInt
  clear hc4 hn3
  obtain ⟨F3, hc3⟩ := CellsAt.load hm4 (i := 3) (by decide)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hc3 (by simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r3
  have hr3 : r3 = cellAddr 8 (sp - 184) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r3; subst hr3
  have hm5 := CellsAt.store hm4 (i := 3) (by decide) s.regs.r9.toBitVec.toInt
  clear hc3 hm4
  obtain ⟨F2, hc2⟩ := CellsAt.load hm5 (i := 2) (by decide)
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq hc2 (by simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r2
  have hr2 : r2 = cellAddr 8 (sp - 184) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r2; subst hr2
  generalize hd6 : Mem.storeInt _ (cellAddr 8 (sp - 184) 2) 8 _ = dm6
  have hm6 := hd6 ▸ CellsAt.store hm5 (i := 2) (by decide) _
  clear hc2 hm5 hd6
  obtain ⟨F1, hc1⟩ := CellsAt.load hm6 (i := 1) (by decide)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hc1 (by simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r1
  have hr1 : r1 = cellAddr 8 (sp - 184) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r1; subst hr1
  have hm7 := CellsAt.store hm6 (i := 1) (by decide) s.regs.r14.toBitVec.toInt
  clear hc1 hm6
  have ha := nautyR.load (sep_swap hm7) .active
  obtain ⟨F0, hc0⟩ := CellsAt.load hm7 (i := 0) (by decide)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ha (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at_eq hc0 (by simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r0
  have hr0 : r0 = cellAddr 8 (sp - 184) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r0; subst hr0
  have hm8 := CellsAt.store hm7 (i := 0) (by decide)
    (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.active)
      (setF (setF b NautyF.canong 0) NautyF.g 0 NautyF.active)))).toInt
  clear hc0 hm7 ha
  have hl := frame_load (pull3 hm8) .l18
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hl (by naddrs cellAddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨bs, hbs, hm9⟩ := Owned.elim (ni_pull5 hm8)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm9 (by simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = sp - 192 := by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r; subst hr'
  have hmf := Mem.storeInt_sep _ 8 bs _ _ ⟨hm9, hbs⟩ (A 494).toBitVec.toInt
  refine .done _ ⟨(by show Int64.ofBitVec 4232224#64 = Int64.ofInt 0x409420; decide), rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, _, _, ?_, ?_, hmf⟩
  · rw [setF_ne _ _ (by decide), show FrF.width .l18 = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]
  · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), show nautyR.width .active = 8 from rfl,
      ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  · naddrs cellAddr
set_option maxHeartbeats 2000000 in
theorem gi494 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp gv : BitVec 64) (n : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ Q))
    (hsp : s.regs.rsp.toBitVec = sp - 184) (hl4c : fv .l4c = 0) (hg : b .g = 0)
    (hc : b .canong = 0) (hds : b .doschreier = 0) (hbn : b .n = n)
    (hl18 : fv .l18 = gv.toInt) (hn0 : 0 < n) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 511 ∧
      st.data.status.zf = false ∧ st.data.status.sf = false ∧ st.data.status.of = false ∧
      st.data.regs.rsp.toBitVec = sp - 136 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 n ∧
      (st.data.dmem =⋆ nautyR.At (setF (setF b .g gv.toInt) .canong s.regs.r15.toBitVec.toInt) ⋆
        ((frR (sp - 136)).At fv ⋆ Q))) ⟨s, A 494⟩ := by
  have hf := frame_load (sep_swap hm) .l4c
  rw [hl4c] at hf
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hf (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i vr _
  have hvr : vr = sp - 136 := by
    simp (config := { zetaDelta := true }) only [vr, hsp]; bv_omega
  clear_value vr; subst hvr
  rw [show BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes FrF.l4c.width 0))) = 0#64
    by decide]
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
  have h1 := nautyR.load hm .g
  rw [hg] at h1
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i st0
  have hz : st0.zf = true := by
    simp (config := { zetaDelta := true }) only [st0]
    decide
  clear_value st0
  have h2 := nautyR.load hm .canong
  rw [hc] at h2
  have h3 := nautyR.load hm .n
  rw [hbn] at h3
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.canong) 0)) = 0#64
    by decide]
  sym =>
  kstep 1
  tactic =>
  simp only [hz, ↓reduceIte]
  have hl := frame_load (sep_swap hm) .l18
  rw [hl18] at hl
  sym =>
  kstep 0
  kstep 2
  case h_mem => tactic => exact sep_at_eq hl (by naddrs cellAddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h4 := nautyR.load hm .g
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h4 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd4 : Mem.storeInt s.dmem _ _ _ = dm4
  have hn4 := nr_st .g hm hd4 (by aval) rfl
  clear hd4
  sym =>
  kstep 4
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
  have h5 := nautyR.load hn4 .canong
  sym =>
  kstep 0
  kstep 2
  case h_mem => tactic => exact sep_at_eq h5 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd5 : Mem.storeInt dm4 _ _ _ = dm5
  have hn5 := nr_st .canong hn4 hd5 (by aval) rfl
  clear hd5
  have h6 := nautyR.load hn5 .doschreier
  rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), hds] at h6
  rw [show nautyR.width NautyF.n = 4 from rfl, lo32_val n hn]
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
    apply BitVec.eq_of_toNat_eq; simp
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e
    have := congrArg BitVec.toNat e; simp [BitVec.zero] at this; omega
  have hms : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  simp only [show FrF.width .l18 = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] at hn5
  exact .done _ ⟨rfl, hz, hms, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hn5⟩
/-- **Indices 494 to 514** (after `init_sg` returns): `gi494`, then `g511` and `g513`. -/
theorem gi494_514 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp gv : BitVec 64) (n : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ Q))
    (hsp : s.regs.rsp.toBitVec = sp - 184) (hl4c : fv .l4c = 0) (hg : b .g = 0)
    (hc : b .canong = 0) (hds : b .doschreier = 0) (hbn : b .n = n)
    (hl18 : fv .l18 = gv.toInt) (hn0 : 0 < n) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 514 ∧
      st.data.regs.rsp.toBitVec = sp - 136 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 n ∧
      st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1) ∧
      st.data.regs.rcx.toBitVec = BitVec.ofInt 64 (b .orbits) ∧
      (st.data.dmem =⋆ nautyR.At (setF (setF b .g gv.toInt) .canong s.regs.r15.toBitVec.toInt) ⋆
        ((frR (sp - 136)).At fv ⋆ Q))) ⟨s, A 494⟩ := by
  refine eventually_trans _ _ _ _ (gi494 s b fv Q sp gv n hm hsp hl4c hg hc hds hbn hl18 hn0 hn)
    fun σ ⟨hpc, hz, hs, ho, k1, k2, ⟨k3, k4, k5, k6, k7, k8⟩, k9, k10, hm1⟩ => ?_
  obtain ⟨s1, pc1⟩ := σ
  simp only at hpc hz hs ho k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 hm1
  subst hpc
  have hr8 : s1.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
    rw [k10]; apply BitVec.eq_of_toNat_eq; simp
  refine eventually_trans _ _ _ _ (g511 s1 n hz hs ho hr8 hn0)
    fun σ ⟨hpc, j1, j2, ⟨j3, j4, j5, j6, j7, j8⟩, j9, j10, hax, hd⟩ => ?_
  obtain ⟨s2, pc2⟩ := σ
  simp only at hpc j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 hax hd
  subst hpc
  rw [← hd] at hm1
  refine eventually_weaken _ _ _ _ (fun σ ⟨hpc, i1, i2, ⟨i3, i4, i5, i6, i7, i8⟩, i9, i10, i11, hcx,
    hd'⟩ => ⟨hpc, by rw [i1, j1]; exact k1, i2.trans (j2.trans k2),
      ⟨i3.trans (j3.trans k3), i4.trans (j4.trans k4), i5.trans (j5.trans k5),
        i6.trans (j6.trans k6), i7.trans (j7.trans k7), i8.trans (j8.trans k8)⟩,
      i9.trans (j9.trans k9), by rw [i10, j10]; exact k10, by rw [i11]; exact hax, ?_,
      by rw [hd']; exact hm1⟩) (g513 s2 _ _ hm1)
  rw [hcx, setF_ne _ _ (by decide), setF_ne _ _ (by decide)]

end
end Track4.Sp.Fn.NautyBody
