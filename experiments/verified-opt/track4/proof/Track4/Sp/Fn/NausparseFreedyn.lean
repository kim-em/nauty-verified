import Track4.Sp.Fn.Nauty.Common
import Track4.Lib.SparseDispatch

/-!
# `nausparse_freedyn`

`nausparse_freedyn()` (chunk 47, `0x4090e0`): `DYNFREE` of `vmark1`, `vmark2`, `work1`, `work2`,
`work3`, `work4` and `snwork` (nausparse.c's statics), i.e. for each `if (p) free(p); p = NULL;
p_sz = 0;`. `free` is `ret`, so memory changes only in the fourteen statics, which all become
`0`. Generated from the dense `Track4.Fn.Nauty.NaugraphFreedyn` (four `DYNFREE`s) by
`gen_fd.py` (spSmall's scratch); then `sparse_nausparse_freedyn_spec` derives the dispatch
contract `NausparseFreedynC`: the old blocks and the caller's workspace `W` go to the heap's
`Junk`, the stamps stay.

Segments (chunk indices): `seg0` from the entry to the first `call` (index 4) or its label (5);
`seg_k` (k = 5, 12, …, 40) from label `k` to the next `call` (`k + 6`) or label (`k + 7`);
`segE` from label 47 to the `ret`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.SparseDispatch (nausparseR NausparseF)
open Track4.NautyState (setF)
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn

open Track4.Sparse

namespace NausparseFreedyn

open NautyCommon

/-- The frame below the statics: the return address and the 16 reserved bytes. -/
abbrev Fr (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ R)

/-- The state after `sub $8, %rsp` with the statics `b`. -/
structure At (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8
  df : s.df = false
  saved : SavedRegs t s
  mem : s.dmem =⋆ nausparseR.At b ⋆ Fr t ra R

/-- The state at `free`'s entry, with the return address `r` pushed. -/
structure CallSt (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop)
    (r : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16
  df : s.df = false
  saved : SavedRegs t s
  mem : s.dmem =⋆ RetCell r (t.regs.rsp.toBitVec - 16) ⋆ (nausparseR.At b ⋆
    (RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ R)))

/-- The frame of `At` with its first reserved word split off, for the `call`'s push. -/
theorem fr_split (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop) :
    (nausparseR.At b ⋆ Fr t ra R) = (Owned 8 (t.regs.rsp.toBitVec - 16) ⋆ (nausparseR.At b ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ R)))) := by
  rw [Fr, owned16, show t.regs.rsp.toBitVec - 16 + 8#64 = t.regs.rsp.toBitVec - 8 by bv_omega]
  ac_rfl

/-- A `call free` from `CallSt` returns to `r` in `At`. -/
theorem call (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (r : Int64) (s : MachineData)
    (hs : CallSt t ra b R r s) :
    Eventually (step1 sparseProg.toExecutable)
      (fun st => st.pc = r ∧ At t ra b R st.data) ⟨s, freeEntry⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (free_call r _ _ s hs.rsp (by bv_omega) hs.df hs.mem)
  rintro st ⟨hpc, hrsp, hdf, hsv, hm⟩
  refine ⟨hpc, ⟨?_, hdf, savedRegs_trans hs.saved hsv, ?_⟩⟩
  · rw [hrsp]; bv_omega
  · rw [fr_split]; exact hm

section
attribute [local instance] chunk047_layout

noncomputable abbrev A (k : Nat) : Int64 := chunk047.toExecutable.addrOf k

/-- The statics after the first `k` of the seven `DYNFREE`s. -/
abbrev clr (b : NausparseF → Int) (f g : NausparseF) : NausparseF → Int := setF (setF b f 0) g 0

/-- From the entry to the first `call` (`vmark1 ≠ NULL`) or past it. -/
theorem seg0 (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop)
    (hcall : SysV.Call 16 (nausparseR.At b ⋆ R) ra t) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => (st.pc = A 5 ∧ At t ra b R st.data) ∨
        (st.pc = A 5 + (-29317 : Int64) ∧ CallSt t ra b R (A 5) st.data))
      ⟨t, A 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  have hm' : t.dmem =⋆ nausparseR.At b ⋆ Fr t ra R := by
    have e : (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 16 t.regs.rsp.toBitVec ⋆
        (nausparseR.At b ⋆ R))) = (nausparseR.At b ⋆ Fr t ra R) := by
      unfold Reserve Fr; ac_rfl
    rw [← e]; exact hm
  have hF := nausparseR.load hm' .vmark1
  sym =>
  kstep 1
  tactic =>
  rename_i vr _
  have hvr : vr = t.regs.rsp.toBitVec - 8 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq] <;> bv_omega
  clear_value vr; subst hvr
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nausparseR.width NausparseF.vmark1)
    (b NausparseF.vmark1))) = w
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hm'⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at hm'
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim hm'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 16 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩⟩)
    have := Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 5).toBitVec.toInt)
    exact this

/-- From label 5: load `vmark2`, clear `vmark1` and `vmark1_sz`, then the `call` at 11 or the label 12. -/
theorem seg_5 (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b R s) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => (st.pc = A 12 ∧ At t ra (clr b .vmark1 .vmark1Sz) R st.data) ∨
        (st.pc = A 12 + (-29356 : Int64) ∧ CallSt t ra (clr b .vmark1 .vmark1Sz) R (A 12) st.data))
      ⟨s, A 5⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hF := nausparseR.load hm .vmark2
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nausparseR.width NausparseF.vmark2)
    (b NausparseF.vmark2))) = w
  have hF1 := nausparseR.load hm .vmark1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 8) + 176913).toBitVec = nausparseR.addr .vmark1 by decide]
  have h1 := nausparseR.store hm .vmark1 0
  rw [show nausparseR.width .vmark1 = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nausparseR.addr .vmark1) 8 0 = dm1 at h1 ⊢
  have hF2 := nausparseR.load h1 .vmark1Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 9) + 176894).toBitVec = nausparseR.addr .vmark1Sz by decide]
  have h2 := nausparseR.store h1 .vmark1Sz 0
  rw [show nausparseR.width .vmark1Sz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nausparseR.addr .vmark1Sz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 16 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 12).toBitVec.toInt)

/-- From label 12: load `work1`, clear `vmark2` and `vmark2_sz`, then the `call` at 18 or the label 19. -/
theorem seg_12 (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b R s) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => (st.pc = A 19 ∧ At t ra (clr b .vmark2 .vmark2Sz) R st.data) ∨
        (st.pc = A 19 + (-29395 : Int64) ∧ CallSt t ra (clr b .vmark2 .vmark2Sz) R (A 19) st.data))
      ⟨s, A 12⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hF := nausparseR.load hm .work1
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nausparseR.width NausparseF.work1)
    (b NausparseF.work1))) = w
  have hF1 := nausparseR.load hm .vmark2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 15) + 176858).toBitVec = nausparseR.addr .vmark2 by decide]
  have h1 := nausparseR.store hm .vmark2 0
  rw [show nausparseR.width .vmark2 = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nausparseR.addr .vmark2) 8 0 = dm1 at h1 ⊢
  have hF2 := nausparseR.load h1 .vmark2Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 16) + 176839).toBitVec = nausparseR.addr .vmark2Sz by decide]
  have h2 := nausparseR.store h1 .vmark2Sz 0
  rw [show nausparseR.width .vmark2Sz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nausparseR.addr .vmark2Sz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 16 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 19).toBitVec.toInt)

/-- From label 19: load `work2`, clear `work1` and `work1_sz`, then the `call` at 25 or the label 26. -/
theorem seg_19 (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b R s) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => (st.pc = A 26 ∧ At t ra (clr b .work1 .work1Sz) R st.data) ∨
        (st.pc = A 26 + (-29434 : Int64) ∧ CallSt t ra (clr b .work1 .work1Sz) R (A 26) st.data))
      ⟨s, A 19⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hF := nausparseR.load hm .work2
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nausparseR.width NausparseF.work2)
    (b NausparseF.work2))) = w
  have hF1 := nausparseR.load hm .work1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 22) + 176803).toBitVec = nausparseR.addr .work1 by decide]
  have h1 := nausparseR.store hm .work1 0
  rw [show nausparseR.width .work1 = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nausparseR.addr .work1) 8 0 = dm1 at h1 ⊢
  have hF2 := nausparseR.load h1 .work1Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 23) + 176784).toBitVec = nausparseR.addr .work1Sz by decide]
  have h2 := nausparseR.store h1 .work1Sz 0
  rw [show nausparseR.width .work1Sz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nausparseR.addr .work1Sz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 16 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 26).toBitVec.toInt)

/-- From label 26: load `work3`, clear `work2` and `work2_sz`, then the `call` at 32 or the label 33. -/
theorem seg_26 (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b R s) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => (st.pc = A 33 ∧ At t ra (clr b .work2 .work2Sz) R st.data) ∨
        (st.pc = A 33 + (-29473 : Int64) ∧ CallSt t ra (clr b .work2 .work2Sz) R (A 33) st.data))
      ⟨s, A 26⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hF := nausparseR.load hm .work3
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nausparseR.width NausparseF.work3)
    (b NausparseF.work3))) = w
  have hF1 := nausparseR.load hm .work2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 29) + 176748).toBitVec = nausparseR.addr .work2 by decide]
  have h1 := nausparseR.store hm .work2 0
  rw [show nausparseR.width .work2 = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nausparseR.addr .work2) 8 0 = dm1 at h1 ⊢
  have hF2 := nausparseR.load h1 .work2Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 30) + 176729).toBitVec = nausparseR.addr .work2Sz by decide]
  have h2 := nausparseR.store h1 .work2Sz 0
  rw [show nausparseR.width .work2Sz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nausparseR.addr .work2Sz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 16 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 33).toBitVec.toInt)

/-- From label 33: load `work4`, clear `work3` and `work3_sz`, then the `call` at 39 or the label 40. -/
theorem seg_33 (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b R s) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => (st.pc = A 40 ∧ At t ra (clr b .work3 .work3Sz) R st.data) ∨
        (st.pc = A 40 + (-29512 : Int64) ∧ CallSt t ra (clr b .work3 .work3Sz) R (A 40) st.data))
      ⟨s, A 33⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hF := nausparseR.load hm .work4
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nausparseR.width NausparseF.work4)
    (b NausparseF.work4))) = w
  have hF1 := nausparseR.load hm .work3
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 36) + 176693).toBitVec = nausparseR.addr .work3 by decide]
  have h1 := nausparseR.store hm .work3 0
  rw [show nausparseR.width .work3 = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nausparseR.addr .work3) 8 0 = dm1 at h1 ⊢
  have hF2 := nausparseR.load h1 .work3Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 37) + 176674).toBitVec = nausparseR.addr .work3Sz by decide]
  have h2 := nausparseR.store h1 .work3Sz 0
  rw [show nausparseR.width .work3Sz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nausparseR.addr .work3Sz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 16 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 40).toBitVec.toInt)

/-- From label 40: load `snwork`, clear `work4` and `work4_sz`, then the `call` at 46 or the label 47. -/
theorem seg_40 (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b R s) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => (st.pc = A 47 ∧ At t ra (clr b .work4 .work4Sz) R st.data) ∨
        (st.pc = A 47 + (-29551 : Int64) ∧ CallSt t ra (clr b .work4 .work4Sz) R (A 47) st.data))
      ⟨s, A 40⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hF := nausparseR.load hm .snwork
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nausparseR.width NausparseF.snwork)
    (b NausparseF.snwork))) = w
  have hF1 := nausparseR.load hm .work4
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 43) + 176638).toBitVec = nausparseR.addr .work4 by decide]
  have h1 := nausparseR.store hm .work4 0
  rw [show nausparseR.width .work4 = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nausparseR.addr .work4) 8 0 = dm1 at h1 ⊢
  have hF2 := nausparseR.load h1 .work4Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 44) + 176619).toBitVec = nausparseR.addr .work4Sz by decide]
  have h2 := nausparseR.store h1 .work4Sz 0
  rw [show nausparseR.width .work4Sz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nausparseR.addr .work4Sz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 16 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1,
      hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 47).toBitVec.toInt)

/-- The statics after all seven `DYNFREE`s. -/
abbrev freed (b : NausparseF → Int) : NausparseF → Int :=
  clr (clr (clr (clr (clr (clr (clr b .vmark1 .vmark1Sz) .vmark2 .vmark2Sz) .work1 .work1Sz)
    .work2 .work2Sz) .work3 .work3Sz) .work4 .work4Sz) .snwork .snworkSz

/-- From label 47 to the return: clear `snwork` and `snwork_sz`, `add`, `ret`. -/
theorem segE (t : MachineData) (ra : Int64) (b : NausparseF → Int) (R : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b R s) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 16 (nausparseR.At (clr b .snwork .snworkSz) ⋆ R) ra t st.data)
      ⟨s, A 47⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hF1 := nausparseR.load hm .snwork
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 49) + 176590).toBitVec = nausparseR.addr .snwork by decide]
  have h1 := nausparseR.store hm .snwork 0
  rw [show nausparseR.width .snwork = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nausparseR.addr .snwork) 8 0 = dm1 at h1 ⊢
  have hF2 := nausparseR.load h1 .snworkSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 50) + 176571).toBitVec = nausparseR.addr .snworkSz by decide]
  have h2 := nausparseR.store h1 .snworkSz 0
  rw [show nausparseR.width .snworkSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nausparseR.addr .snworkSz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i vr _
  have hvr : vr = t.regs.rsp.toBitVec := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.shiftRight_zero, hrsp] <;> bv_omega
  clear_value vr; subst hvr
  have h3 : dm2 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ (nausparseR.At (clr b .snwork .snworkSz) ⋆ R)) := by
    have e : (nausparseR.At (clr b .snwork .snworkSz) ⋆ Fr t ra R) = (RetCell ra t.regs.rsp.toBitVec ⋆
        (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ (nausparseR.At (clr b .snwork .snworkSz) ⋆ R))) := by
      unfold Fr; ac_rfl
    rw [← e]; exact h2
  sym =>
  kstep
  tactic =>
  rename_i rsp
  have hr : rsp = t.regs.rsp.toBitVec := rfl
  clear_value rsp; subst hr
  refine .done _ ⟨?_, rfl, hdf, ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1, hsv.2.2.2.2.1,
    hsv.2.2.2.2.2⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · exact Owned.intro h3 (Int.toBytes_length _ _)

theorem tgt5 : A 5 + (-29317 : Int64) = freeEntry := by decide
theorem tgt12 : A 12 + (-29356 : Int64) = freeEntry := by decide
theorem tgt19 : A 19 + (-29395 : Int64) = freeEntry := by decide
theorem tgt26 : A 26 + (-29434 : Int64) = freeEntry := by decide
theorem tgt33 : A 33 + (-29473 : Int64) = freeEntry := by decide
theorem tgt40 : A 40 + (-29512 : Int64) = freeEntry := by decide
theorem tgt47 : A 47 + (-29551 : Int64) = freeEntry := by decide

/-- A segment ending at the label `q` or at a `call free` returning there, then `hk` from `q`. -/
theorem join {t : MachineData} {ra : Int64} {b : NausparseF → Int} {R : Mem 64 → Prop}
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) {init : MachineState} {q : Nat} {d : Int64}
    {P : MachineState → Prop}
    (hseg : Eventually (step1 chunk047.toExecutable)
      (fun st => (st.pc = A q ∧ At t ra b R st.data) ∨
        (st.pc = A q + d ∧ CallSt t ra b R (A q) st.data)) init)
    (htgt : A q + d = freeEntry)
    (hk : ∀ s, At t ra b R s → Eventually (step1 sparseProg.toExecutable) P ⟨s, A q⟩) :
    Eventually (step1 sparseProg.toExecutable) P init := by
  refine eventually_trans _ _ _ _ (chunk047_eventually' hseg) ?_
  rintro ⟨s, pc⟩ (⟨hpc, ha⟩ | ⟨hpc, hc⟩) <;> simp only at hpc <;> subst hpc
  · exact hk s ha
  · rw [htgt]
    refine eventually_trans _ _ _ _ (call t ra b R hal (A q) s hc) ?_
    rintro ⟨s', pc'⟩ ⟨hpc', ha'⟩
    simp only at hpc'; subst hpc'
    exact hk s' ha'

theorem entry : Int64.ofInt Track4.SparseDispatch.nausparseFreedynA = A 0 := by decide

end

/-- **`nausparse_freedyn()` in the sparse image** (code level): the fourteen statics become `0`;
nothing else changes (`free` is `ret`). -/
theorem freedyn_code (b : NausparseF → Int) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage (Int64.ofInt Track4.SparseDispatch.nausparseFreedynA) ra
      (fun _ t => SysV.Call 16 (nausparseR.At b ⋆ R) ra t)
      (fun os t os' s => os' = os ∧
        SysV.Ret 16 (nausparseR.At (freed b) ⋆ R) ra t s) := by
  refine ProcSpec.of_step1 fun t hcall => ?_
  have hal := hcall.1
  rw [sparseImage_exe, entry]
  refine join hal (seg0 t ra b R hcall) tgt5 fun s1 h1 => ?_
  refine join hal (seg_5 t ra b R s1 h1) tgt12 fun s2 h2 => ?_
  refine join hal (seg_12 t ra _ R s2 h2) tgt19 fun s3 h3 => ?_
  refine join hal (seg_19 t ra _ R s3 h3) tgt26 fun s4 h4 => ?_
  refine join hal (seg_26 t ra _ R s4 h4) tgt33 fun s5 h5 => ?_
  refine join hal (seg_33 t ra _ R s5 h5) tgt40 fun s6 h6 => ?_
  refine join hal (seg_40 t ra _ R s6 h6) tgt47 fun s7 h7 => ?_
  exact chunk047_eventually' (segE t ra _ R s7 h7)

end NausparseFreedyn

/-! ## The dispatch contract -/

section contract
open Track4.SparseDispatch
open Track4.NautyState (DynBlock)

/-- The heap absorbs memory handed back to it. -/
theorem heapS_absorb {P : Mem 64 → Prop} {m : Mem 64} (h : (HeapS ⋆ P) m) : HeapS m := by
  obtain ⟨m1, m2, hu, hd, ⟨a, e, h1, h2, h3, h4, hA⟩, hP⟩ := h
  refine ⟨a, e, h1, h2, h3, h4, ?_⟩
  have hA' : (HeapAtS a e ⋆ P) m := ⟨m1, m2, hu, hd, hA, hP⟩
  unfold HeapAtS at hA' ⊢
  rw [sep_assoc] at hA'
  exact sep_mono (fun _ h => h) (fun _ _ => trivial) hA'

/-- What `freed` leaves of a mark array: its stamp; the marks become junk. -/
theorem marks_drop {valA : BitVec 64} {cap p : Int} {m : Mem 64} (h : MarksAt valA cap p m) :
    (MarksAt valA 0 0 ⋆ Track4.Junk) m := by
  obtain ⟨val, mk, h1, h2, -, -, -, hc⟩ := h
  refine sep_mono (fun m' hc' => ?_) (fun _ _ => trivial) hc
  refine ⟨val, mk, h1, h2, by simp, Int.le_refl _, .inl rfl, ?_⟩
  simp only [Int.toNat_zero, CellsAt, sep_emp]; exact hc'

theorem dyn_drop {k : Nat} {cap p : Int} {m : Mem 64} (_h : DynBlock k cap p m) :
    (DynBlock k 0 0 ⋆ Track4.Junk) m := by
  have h' : (emp ⋆ Track4.Junk) m := by rw [emp_sep]; exact trivial
  refine sep_mono (fun m' hm' => ?_) (fun _ _ => trivial) h'
  refine ⟨Int.le_refl _, .inl rfl, ?_⟩
  simp only [Int.toNat_zero, Nat.mul_zero, Owned.zero]; exact hm'

theorem dyn16_drop {k : Nat} {cap p : Int} {m : Mem 64} (_h : DynBlock16 k cap p m) :
    (DynBlock16 k 0 0 ⋆ Track4.Junk) m := by
  rw [DynBlock16.zero, emp_sep]; exact trivial

theorem hits_drop {cap p : Int} {m : Mem 64} (_h : HitsAt cap p m) :
    (HitsAt 0 0 ⋆ Track4.Junk) m := by
  have h' : (emp ⋆ Track4.Junk) m := by rw [emp_sep]; exact trivial
  refine sep_mono (fun m' hm' => ?_) (fun _ _ => trivial) h'
  refine ⟨fun _ => 0, by simp, Int.le_refl _, .inl rfl, ?_⟩
  simp only [Int.toNat_zero, CellsAt]; exact hm'

theorem junk_any {W : Mem 64 → Prop} {m : Mem 64} (_h : W m) : Track4.Junk m := trivial

theorem freed_zero (b : NausparseF → Int) (f : NausparseF) : NausparseFreedyn.freed b f = 0 := by
  cases f <;> simp [NausparseFreedyn.freed, NausparseFreedyn.clr, setF]

theorem pre_eq (P Q A M1 M2 D1 D2 H3 D4 E : Mem 64 → Prop) :
    (P ⋆ (Q ⋆ ((A ⋆ M1 ⋆ M2 ⋆ D1 ⋆ D2 ⋆ H3 ⋆ D4) ⋆ E))) =
      (P ⋆ (Q ⋆ (A ⋆ (M1 ⋆ (M2 ⋆ (D1 ⋆ (D2 ⋆ (H3 ⋆ (D4 ⋆ E))))))))) := by
  ac_rfl

theorem post_eq (A M1 M2 D1 D2 H3 D4 J E H R : Mem 64 → Prop) :
    (A ⋆ ((M1 ⋆ J) ⋆ ((M2 ⋆ J) ⋆ ((D1 ⋆ J) ⋆ ((D2 ⋆ J) ⋆ ((H3 ⋆ J) ⋆ ((D4 ⋆ J) ⋆
      (E ⋆ (H ⋆ R))))))))) =
      ((A ⋆ M1 ⋆ M2 ⋆ D1 ⋆ D2 ⋆ H3 ⋆ D4) ⋆
        ((H ⋆ (J ⋆ (J ⋆ (J ⋆ (J ⋆ (J ⋆ (J ⋆ E))))))) ⋆ R)) := by
  ac_rfl

/-- **`nausparse_freedyn`** meets its dispatch contract `NausparseFreedynC`: every pair becomes
`(NULL, 0)`, the stamps are kept, the old blocks and `W` go to the heap's junk. -/
theorem sparse_nausparse_freedyn_spec (snSz sn : Int) (W R : Mem 64 → Prop) (ra : Int64) :
    NausparseFreedynC (Int64.ofInt nausparseFreedynA) snSz sn W R ra := by
  intro os t ⟨hal, hdf, hm⟩
  obtain ⟨m1, m2, hu, hd, h1, m3, m4, hu3, hd3, h3, m5, m6, hu5, hd5, ⟨b, -, -, h5⟩, h6⟩ := hm
  have hm0 : (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve nausparseFreedynD t.regs.rsp.toBitVec ⋆
      ((nausparseR.At b ⋆ MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
        MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆
        DynBlock 4 (b .work2Sz) (b .work2) ⋆ HitsAt (b .work3Sz) (b .work3) ⋆
        DynBlock16 4 (b .work4Sz) (b .work4)) ⋆ (W ⋆ (HeapS ⋆ R))))) t.dmem :=
    ⟨m1, m2, hu, hd, h1, m3, m4, hu3, hd3, h3, m5, m6, hu5, hd5, h5, h6⟩
  rw [pre_eq] at hm0
  refine eventually_trans _ _ _ _ (NausparseFreedyn.freedyn_code b _ ra os t ⟨hal, hdf, hm0⟩) ?_
  rintro σ ⟨he, hpc, hos, hr1, hr2, hr3, hr4⟩
  refine .done _ ⟨he, hpc, hos, hr1, hr2, hr3, ?_⟩
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun m h => ?_) h) hr4
  have h' := sep_mono (fun _ h => h) (fun _ h =>
    sep_mono (fun _ h => marks_drop h) (fun _ h =>
    sep_mono (fun _ h => marks_drop h) (fun _ h =>
    sep_mono (fun _ h => dyn_drop h) (fun _ h =>
    sep_mono (fun _ h => dyn_drop h) (fun _ h =>
    sep_mono (fun _ h => hits_drop h) (fun _ h =>
    sep_mono (fun _ h => dyn16_drop h) (fun _ h =>
    sep_mono (fun _ h => junk_any h) (fun _ h => h) h) h) h) h) h) h) h) h
  rw [post_eq] at h'
  refine sep_mono (fun m h => ⟨NausparseFreedyn.freed b, freed_zero b _, freed_zero b _, ?_⟩)
    (fun _ h => sep_mono (fun _ h => heapS_absorb (P := _) h) (fun _ h => h) h) h'
  simp only [freed_zero] at h ⊢
  exact h

end contract

end Track4.Sp.Fn
