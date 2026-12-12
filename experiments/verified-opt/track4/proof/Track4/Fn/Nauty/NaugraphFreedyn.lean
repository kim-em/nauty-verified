import Track4.Fn.Nauty.Common

/-!
# `naugraph_freedyn`

`naugraph_freedyn()` (chunk 45, `0x407980`): `DYNFREE` of `workset`, `workperm`, `bucket` and
`dnwork` (naugraph.c's statics), i.e. for each `if (p) free(p); p = NULL; p_sz = 0;`. `free` is
`ret`, so memory changes only in the eight statics, which all become `0`.

Segments (chunk indices): `seg0` from the entry to the first `call` (index 4) or its label (5);
`segW`, `segB`, `segD` from the labels 5, 12, 19 to the next `call` (11, 18, 25) or label
(12, 19, 26); `segE` from label 26 to the `ret`. Each `call free` is `NautyCommon.free_call`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState (naugraphR NaugraphF setF)
open Track4.IO (rip_addr)

namespace Track4.Fn

open Track4.Dense

namespace NaugraphFreedyn

open NautyCommon

/-- The frame below the statics: the return address and the 16 reserved bytes. -/
abbrev Fr (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ R)

/-- The state after `sub $8, %rsp` with the statics `b`. -/
structure At (t : MachineData) (ra : Int64) (b : NaugraphF → Int) (R : Mem 64 → Prop)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8
  df : s.df = false
  saved : SavedRegs t s
  mem : s.dmem =⋆ naugraphR.At b ⋆ Fr t ra R

/-- The state at `free`'s entry, with the return address `r` pushed. -/
structure CallSt (t : MachineData) (ra : Int64) (b : NaugraphF → Int) (R : Mem 64 → Prop)
    (r : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16
  df : s.df = false
  saved : SavedRegs t s
  mem : s.dmem =⋆ RetCell r (t.regs.rsp.toBitVec - 16) ⋆ (naugraphR.At b ⋆
    (RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ R)))

/-- The frame of `At` with its first reserved word split off, for the `call`'s push. -/
theorem fr_split (t : MachineData) (ra : Int64) (b : NaugraphF → Int) (R : Mem 64 → Prop) :
    (naugraphR.At b ⋆ Fr t ra R) = (Owned 8 (t.regs.rsp.toBitVec - 16) ⋆ (naugraphR.At b ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ R)))) := by
  rw [Fr, owned16, show t.regs.rsp.toBitVec - 16 + 8#64 = t.regs.rsp.toBitVec - 8 by bv_omega]
  ac_rfl

/-- A `call free` from `CallSt` returns to `r` in `At`. -/
theorem call (t : MachineData) (ra : Int64) (b : NaugraphF → Int) (R : Mem 64 → Prop)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (r : Int64) (s : MachineData)
    (hs : CallSt t ra b R r s) :
    Eventually (step1 denseProg.toExecutable)
      (fun st => st.pc = r ∧ At t ra b R st.data) ⟨s, freeEntry⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (free_call r _ _ s hs.rsp (by bv_omega) hs.df hs.mem)
  rintro st ⟨hpc, hrsp, hdf, hsv, hm⟩
  refine ⟨hpc, ⟨?_, hdf, savedRegs_trans hs.saved hsv, ?_⟩⟩
  · rw [hrsp]; bv_omega
  · rw [fr_split]; exact hm

section
attribute [local instance] chunk045_layout

noncomputable abbrev A (k : Nat) : Int64 := chunk045.toExecutable.addrOf k

/-- The statics after the first `k` of the four `DYNFREE`s. -/
abbrev clr (b : NaugraphF → Int) (f g : NaugraphF) : NaugraphF → Int := setF (setF b f 0) g 0

/-- From the entry to the first `call` (`workset ≠ NULL`) or past it. -/
theorem seg0 (t : MachineData) (ra : Int64) (b : NaugraphF → Int) (R : Mem 64 → Prop)
    (hcall : SysV.Call 16 (naugraphR.At b ⋆ R) ra t) :
    Eventually (step1 chunk045.toExecutable)
      (fun st => (st.pc = A 5 ∧ At t ra b R st.data) ∨
        (st.pc = A 5 + (-23413 : Int64) ∧ CallSt t ra b R (A 5) st.data))
      ⟨t, A 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  have hm' : t.dmem =⋆ naugraphR.At b ⋆ Fr t ra R := by
    have e : (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 16 t.regs.rsp.toBitVec ⋆
        (naugraphR.At b ⋆ R))) = (naugraphR.At b ⋆ Fr t ra R) := by
      unfold Reserve Fr; ac_rfl
    rw [← e]; exact hm
  have hF := naugraphR.load hm' .workset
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
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (naugraphR.width NaugraphF.workset)
    (b NaugraphF.workset))) = w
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

/-- From label 5: load `workperm`, clear `workset` and `worksetSz`, then the `call` at 11 (`workperm ≠ NULL`)
or the label 12. -/
theorem seg_5 (t : MachineData) (ra : Int64) (b : NaugraphF → Int) (R : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b R s) :
    Eventually (step1 chunk045.toExecutable)
      (fun st => (st.pc = A 12 ∧ At t ra (clr b .workset .worksetSz) R st.data) ∨
        (st.pc = A 12 + (-23452 : Int64) ∧ CallSt t ra (clr b .workset .worksetSz) R (A 12) st.data))
      ⟨s, A 5⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hF := naugraphR.load hm .workperm
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (naugraphR.width NaugraphF.workperm)
    (b NaugraphF.workperm))) = w
  have hF1 := naugraphR.load hm .workset
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 8) + 166433).toBitVec = naugraphR.addr .workset by decide]
  have h1 := naugraphR.store hm .workset 0
  rw [show naugraphR.width .workset = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (naugraphR.addr .workset) 8 0 = dm1 at h1 ⊢
  have hF2 := naugraphR.load h1 .worksetSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 9) + 166414).toBitVec = naugraphR.addr .worksetSz by decide]
  have h2 := naugraphR.store h1 .worksetSz 0
  rw [show naugraphR.width .worksetSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (naugraphR.addr .worksetSz) 8 0 = dm2 at h2 ⊢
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

/-- From label 12: load `bucket`, clear `workperm` and `workpermSz`, then the `call` at 18 (`bucket ≠ NULL`)
or the label 19. -/
theorem seg_12 (t : MachineData) (ra : Int64) (b : NaugraphF → Int) (R : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b R s) :
    Eventually (step1 chunk045.toExecutable)
      (fun st => (st.pc = A 19 ∧ At t ra (clr b .workperm .workpermSz) R st.data) ∨
        (st.pc = A 19 + (-23491 : Int64) ∧ CallSt t ra (clr b .workperm .workpermSz) R (A 19) st.data))
      ⟨s, A 12⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hF := naugraphR.load hm .bucket
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (naugraphR.width NaugraphF.bucket)
    (b NaugraphF.bucket))) = w
  have hF1 := naugraphR.load hm .workperm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 15) + 166378).toBitVec = naugraphR.addr .workperm by decide]
  have h1 := naugraphR.store hm .workperm 0
  rw [show naugraphR.width .workperm = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (naugraphR.addr .workperm) 8 0 = dm1 at h1 ⊢
  have hF2 := naugraphR.load h1 .workpermSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 16) + 166359).toBitVec = naugraphR.addr .workpermSz by decide]
  have h2 := naugraphR.store h1 .workpermSz 0
  rw [show naugraphR.width .workpermSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (naugraphR.addr .workpermSz) 8 0 = dm2 at h2 ⊢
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

/-- From label 19: load `dnwork`, clear `bucket` and `bucketSz`, then the `call` at 25 (`dnwork ≠ NULL`)
or the label 26. -/
theorem seg_19 (t : MachineData) (ra : Int64) (b : NaugraphF → Int) (R : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b R s) :
    Eventually (step1 chunk045.toExecutable)
      (fun st => (st.pc = A 26 ∧ At t ra (clr b .bucket .bucketSz) R st.data) ∨
        (st.pc = A 26 + (-23530 : Int64) ∧ CallSt t ra (clr b .bucket .bucketSz) R (A 26) st.data))
      ⟨s, A 19⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hF := naugraphR.load hm .dnwork
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (naugraphR.width NaugraphF.dnwork)
    (b NaugraphF.dnwork))) = w
  have hF1 := naugraphR.load hm .bucket
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 22) + 166323).toBitVec = naugraphR.addr .bucket by decide]
  have h1 := naugraphR.store hm .bucket 0
  rw [show naugraphR.width .bucket = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (naugraphR.addr .bucket) 8 0 = dm1 at h1 ⊢
  have hF2 := naugraphR.load h1 .bucketSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 23) + 166304).toBitVec = naugraphR.addr .bucketSz by decide]
  have h2 := naugraphR.store h1 .bucketSz 0
  rw [show naugraphR.width .bucketSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (naugraphR.addr .bucketSz) 8 0 = dm2 at h2 ⊢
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

/-- The statics after all four `DYNFREE`s. -/
abbrev freed (b : NaugraphF → Int) : NaugraphF → Int :=
  clr (clr (clr (clr b .workset .worksetSz) .workperm .workpermSz) .bucket .bucketSz)
    .dnwork .dnworkSz

/-- From label 26 to the return: clear `dnwork` and `dnwork_sz`, `add`, `ret`. -/
theorem segE (t : MachineData) (ra : Int64) (b : NaugraphF → Int) (R : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b R s) :
    Eventually (step1 chunk045.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 16 (naugraphR.At (clr b .dnwork .dnworkSz) ⋆ R) ra t st.data)
      ⟨s, A 26⟩ := by
  obtain ⟨hrsp, hdf, hsv, hm⟩ := ha
  have hF1 := naugraphR.load hm .dnwork
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 28) + 166275).toBitVec = naugraphR.addr .dnwork by decide]
  have h1 := naugraphR.store hm .dnwork 0
  rw [show naugraphR.width .dnwork = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (naugraphR.addr .dnwork) 8 0 = dm1 at h1 ⊢
  have hF2 := naugraphR.load h1 .dnworkSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 29) + 166256).toBitVec = naugraphR.addr .dnworkSz by decide]
  have h2 := naugraphR.store h1 .dnworkSz 0
  rw [show naugraphR.width .dnworkSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (naugraphR.addr .dnworkSz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i vr _
  have hvr : vr = t.regs.rsp.toBitVec := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.shiftRight_zero, hrsp] <;> bv_omega
  clear_value vr; subst hvr
  have h3 : dm2 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ (naugraphR.At (clr b .dnwork .dnworkSz) ⋆ R)) := by
    have e : (naugraphR.At (clr b .dnwork .dnworkSz) ⋆ Fr t ra R) = (RetCell ra t.regs.rsp.toBitVec ⋆
        (Owned 16 (t.regs.rsp.toBitVec - 16) ⋆ (naugraphR.At (clr b .dnwork .dnworkSz) ⋆ R))) := by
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

theorem tgt5 : A 5 + (-23413 : Int64) = freeEntry := by decide
theorem tgt12 : A 12 + (-23452 : Int64) = freeEntry := by decide
theorem tgt19 : A 19 + (-23491 : Int64) = freeEntry := by decide
theorem tgt26 : A 26 + (-23530 : Int64) = freeEntry := by decide

/-- A segment ending at the label `q` or at a `call free` returning there, then `hk` from `q`. -/
theorem join {t : MachineData} {ra : Int64} {b : NaugraphF → Int} {R : Mem 64 → Prop}
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) {init : MachineState} {q : Nat} {d : Int64}
    {P : MachineState → Prop}
    (hseg : Eventually (step1 chunk045.toExecutable)
      (fun st => (st.pc = A q ∧ At t ra b R st.data) ∨
        (st.pc = A q + d ∧ CallSt t ra b R (A q) st.data)) init)
    (htgt : A q + d = freeEntry)
    (hk : ∀ s, At t ra b R s → Eventually (step1 denseProg.toExecutable) P ⟨s, A q⟩) :
    Eventually (step1 denseProg.toExecutable) P init := by
  refine eventually_trans _ _ _ _ (chunk045_eventually' hseg) ?_
  rintro ⟨s, pc⟩ (⟨hpc, ha⟩ | ⟨hpc, hc⟩) <;> simp only at hpc <;> subst hpc
  · exact hk s ha
  · rw [htgt]
    refine eventually_trans _ _ _ _ (call t ra b R hal (A q) s hc) ?_
    rintro ⟨s', pc'⟩ ⟨hpc', ha'⟩
    simp only at hpc'; subst hpc'
    exact hk s' ha'

theorem entry : Int64.ofInt Track4.NautyState.naugraphFreedynA = A 0 := by decide

end

/-- **`naugraph_freedyn()` in the dense image**: the eight statics become `0`; nothing else
changes (`free` is `ret`). -/
theorem dense_naugraph_freedyn_spec (b : NaugraphF → Int) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage (Int64.ofInt Track4.NautyState.naugraphFreedynA) ra
      (fun _ t => SysV.Call 16 (naugraphR.At b ⋆ R) ra t)
      (fun os t os' s => os' = os ∧ SysV.Ret 16 (naugraphR.At (freed b) ⋆ R) ra t s) := by
  refine ProcSpec.of_step1 fun t hcall => ?_
  have hal := hcall.1
  rw [denseImage_exe, entry]
  refine join hal (seg0 t ra b R hcall) tgt5 fun s1 h1 => ?_
  refine join hal (seg_5 t ra b R s1 h1) tgt12 fun s2 h2 => ?_
  refine join hal (seg_12 t ra _ R s2 h2) tgt19 fun s3 h3 => ?_
  refine join hal (seg_19 t ra _ R s3 h3) tgt26 fun s4 h4 => ?_
  exact chunk045_eventually' (segE t ra _ R s4 h4)

end NaugraphFreedyn

end Track4.Fn
