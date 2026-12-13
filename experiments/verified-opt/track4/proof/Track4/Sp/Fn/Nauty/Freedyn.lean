import Track4.Sp.Fn.Nauty.Small
import Track4.Sp.Lib.IO

/-!
# `nautil_freedyn`

`nautil_freedyn()` (chunk 43, `0x4078c0`): `DYNFREE(workperm, workperm_sz)`, i.e.
`if (workperm) free(workperm); workperm = NULL; workperm_sz = 0;`. `free` is `ret`
(`sparse_free_spec`), so memory changes only in the two statics.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.NautyState (nautilR NautilF)
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense

namespace NautilFreedyn

section
attribute [local instance] chunk043_layout

noncomputable abbrev A (k : Nat) : Int64 := chunk043.toExecutable.addrOf k

/-- The state after `sub $8, %rsp`, at index `k`, with the frame `F`. -/
structure At (t : MachineData) (F : Mem 64 → Prop) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8
  df : s.df = false
  saved : SavedRegs t s
  mem : s.dmem =⋆ F

/-- From the entry to the `call` (`workperm ≠ NULL`) or past it. -/
theorem seg1 (t : MachineData) (ra : Int64) (b : NautilF → Int) (R : Mem 64 → Prop)
    (hcall : SysV.Call 16 (nautilR.At b ⋆ R) ra t) :
    Eventually (step1 chunk043.toExecutable)
      (fun st => (st.pc = A 5 ∧ At t (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆
          (RetCell ra t.regs.rsp.toBitVec ⋆ (nautilR.At b ⋆ R))) st.data) ∨
        (st.pc = A 5 + (-0x5a65 : Int64) ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16 ∧
          st.data.df = false ∧ SavedRegs t st.data ∧
          st.data.dmem =⋆ RetCell (A 5) (t.regs.rsp.toBitVec - 16) ⋆
            (Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
              (nautilR.At b ⋆ R)))))
      ⟨t, A 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  have hm' : t.dmem =⋆ nautilR.At b ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ R)) := by
    have e : (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 16 t.regs.rsp.toBitVec ⋆
        (nautilR.At b ⋆ R))) = (nautilR.At b ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ R))) := by
      unfold Reserve; ac_rfl
    rw [← e]; exact hm
  have hF := nautilR.load hm' .workperm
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
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautilR.width NautilF.workperm)
    (b NautilF.workperm))) = w
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  have hm0 : t.dmem =⋆ Owned 16 (t.regs.rsp.toBitVec - 16) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (nautilR.At b ⋆ R)) := by
    have e : (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 16 t.regs.rsp.toBitVec ⋆
        (nautilR.At b ⋆ R))) = (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (nautilR.At b ⋆ R))) := by
      unfold Reserve; ac_rfl
    rw [← e]; exact hm
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hm0⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by decide), sep_assoc] at hm0
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim hm0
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
    refine .done _ (.inr ⟨rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩)
    have := Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩
      ((A 5).toBitVec.toInt)
    rw [show t.regs.rsp.toBitVec - 16 + 8#64 = t.regs.rsp.toBitVec - 8 by bv_omega] at this
    exact this

/-- The statics after `DYNFREE`. -/
abbrev freed (b : NautilF → Int) : NautilF → Int :=
  Track4.Sp.NautyState.setF (Track4.Sp.NautyState.setF b .workperm 0) .workpermSz 0

/-- From past the `call` to the return: the two stores, `add`, `ret`. -/
theorem seg2 (t : MachineData) (ra : Int64) (b : NautilF → Int) (R : Mem 64 → Prop)
    (s : MachineData)
    (ha : At t (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (nautilR.At b ⋆ R))) s) :
    Eventually (step1 chunk043.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 16 (nautilR.At (freed b) ⋆ R) ra t st.data)
      ⟨s, A 5⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hm' : s.dmem =⋆ nautilR.At b ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ R)) := by
    have e : (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (nautilR.At b ⋆ R))) = (nautilR.At b ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ R))) := by
      ac_rfl
    rw [← e]; exact hm
  have hF := nautilR.load hm' .workperm
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 7) + 182984).toBitVec = nautilR.addr .workperm by decide]
  have h1 : Mem.storeInt s.dmem (nautilR.addr .workperm) 8 0 =⋆
      nautilR.At (Track4.Sp.NautyState.setF b .workperm 0) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ R)) :=
    nautilR.store hm' .workperm 0
  generalize Mem.storeInt s.dmem (nautilR.addr .workperm) 8 0 = dm1 at h1 ⊢
  have hF2 := nautilR.load h1 .workpermSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 8) + 182965).toBitVec = nautilR.addr .workpermSz by decide]
  have h2 : Mem.storeInt dm1 (nautilR.addr .workpermSz) 8 0 =⋆
      nautilR.At (freed b) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ R)) :=
    nautilR.store h1 .workpermSz 0
  generalize Mem.storeInt dm1 (nautilR.addr .workpermSz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i vr _
  have hvr : vr = t.regs.rsp.toBitVec := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.shiftRight_zero, hrsp] <;> bv_omega
  clear_value vr; subst hvr
  have h3 : dm2 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ (nautilR.At (freed b) ⋆ R)) := by
    have e : (nautilR.At (freed b) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ R))) = (RetCell ra t.regs.rsp.toBitVec ⋆
        (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ (nautilR.At (freed b) ⋆ R))) := by ac_rfl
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

theorem free_target : A 5 + (-0x5a65 : Int64) = (letI := chunk008_layout; chunk008.toExecutable.addrOf 0) := by
  decide

/-- The call to `free` and its return. -/
theorem call (t : MachineData) (ra : Int64) (b : NautilF → Int) (R : Mem 64 → Prop)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16) (hdf : s.df = false)
    (hsv : SavedRegs t s)
    (hm : s.dmem =⋆ RetCell (A 5) (t.regs.rsp.toBitVec - 16) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (nautilR.At b ⋆ R)))) :
    Eventually (step1 sparseProg.toExecutable)
      (fun st => st.pc = A 5 ∧ At t (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆
          (RetCell ra t.regs.rsp.toBitVec ⋆ (nautilR.At b ⋆ R))) st.data)
      ⟨s, A 5 + (-0x5a65 : Int64)⟩ := by
  rw [free_target]
  have hc : SysV.Call 0 (Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (nautilR.At b ⋆ R))) (A 5) s := by
    refine ⟨?_, hdf, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hrsp]; bv_omega
    · simp only [Reserve, Owned.zero, emp_sep]; rw [hrsp]; exact hm
  refine eventually_weaken _ _ _ _ ?_ (chunk008_eventually'
    (@Free.free_spec chunk008_layout _ (A 5) s hc))
  rintro st ⟨hpc, ⟨hrsp', hdf', hsv', hm'⟩, -, -⟩
  refine ⟨hpc, ⟨?_, hdf', ?_, ?_⟩⟩
  · rw [hrsp', hrsp]; bv_omega
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsv
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv'
    exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩
  · simp only [Reserve, Owned.zero, emp_sep] at hm'
    rw [hrsp, ← sep_assoc, show t.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 16 +
      BitVec.ofNat 64 8 by bv_omega, ← Owned.split 8 8 _ (by decide)] at hm'
    exact hm'

end

/-- `nautil_freedyn`'s entry in the sparse image (chunk 43, `0x4078c0`). -/
noncomputable def sparseNautilFreedyn : Int64 := sparseProg.toExecutable.addrOf 7276

/-- **`nautil_freedyn()` in the sparse image**: `workperm` and `workperm_sz` become `0`; nothing
else changes (`free` is `ret`). -/
theorem sparse_nautil_freedyn_spec (b : NautilF → Int) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseNautilFreedyn ra
      (fun _ t => SysV.Call 16 (nautilR.At b ⋆ R) ra t)
      (fun os t os' s => os' = os ∧ SysV.Ret 16 (nautilR.At (freed b) ⋆ R) ra t s) := by
  refine ProcSpec.of_step1 fun t hcall => ?_
  rw [sparseImage_exe, sparseNautilFreedyn, ← chunk043_addrOf' 0 (by decide)]
  refine eventually_trans _ _ _ _ (chunk043_eventually' (seg1 t ra b R hcall)) ?_
  rintro ⟨s, pc⟩ (⟨hpc, ha⟩ | ⟨hpc, hrsp, hdf, hsv, hm⟩) <;> simp only at hpc <;> subst hpc
  · exact chunk043_eventually' (seg2 t ra b R s ha)
  · refine eventually_trans _ _ _ _ (call t ra b R hcall.1 s hrsp hdf hsv hm) ?_
    rintro ⟨s', pc'⟩ ⟨hpc', ha'⟩
    simp only at hpc'; subst hpc'
    exact chunk043_eventually' (seg2 t ra b R s' ha')

end NautilFreedyn

end Track4.Sp.Fn
