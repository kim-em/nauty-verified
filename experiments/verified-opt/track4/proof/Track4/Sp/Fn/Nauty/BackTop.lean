import Track4.Sp.Fn.Nauty.BackEpi
import Track4.Sp.Fn.Nauty.BackFree
import Track4.Sp.Fn.Nauty.BackCopy
import Track4.Sp.Fn.Nauty.BackStats
import Track4.Sp.Fn.Nauty.BackCall
import HexGraphIso.Nauty.Sparse.Store
import Track4.Sp.Fn.Nauty.Proc

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn
open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (OutState)
open Track4.Sp.Dispatch (dispatchDepth)
open Track4.SparseDispatch (NausparseAt HeapS CanonSgAt SgLoc)

set_option maxRecDepth 100000


theorem bk_bytes8 (v : Int) : Int.toBytes 8 (BitVec.ofInt 64 v).toInt = Int.toBytes 8 v := by
  rw [← Int.toBytes_emod 8 v, ← Int.toBytes_emod 8 (BitVec.ofInt 64 v).toInt]
  congr 1
  simp only [Int.take, BitVec.toInt_ofInt]
  exact Int.bmod_emod

theorem bk_argInt {a : BitVec 64} {v : Int} {x : Nat} {m : Mem 64}
    (hv : (BitVec.ofInt 64 v).setWidth 32 = BitVec.ofInt 32 (x : Int)) (h : cell 8 a v m) :
    ArgInt a x m :=
  ⟨BitVec.ofInt 64 v, hv, by unfold cell at h ⊢; rw [bk_bytes8]; exact h⟩

/-- At the exit: the frame gives back the body's 136 bytes, the return-address slot and the
stack arguments. -/
theorem bk_exit_frame {t0 : MachineData} {ra : Int64} {sp sb ws pc : BitVec 64} {M n : Nat}
    {fv : FrF → Int} {Y : Mem 64 → Prop} {m : Mem 64} (hfv : BackFr t0 ra sb ws pc M n fv)
    (h : m =⋆ (frR (sp - 136)).At fv ⋆ Y) :
    m =⋆ Owned 136 (sp - 136) ⋆ (Owned 8 sp ⋆ (NautyArgs sp sb ws pc M n ⋆ Y)) := by
  obtain ⟨mA, mB, hu, hdj, hA, hB⟩ := h
  have hA' : (frR (sp - 136)).cells (FrF.pre ++ FrF.post) fv mA := hA
  rw [cells_append, cells_post,
    show sp - 136 + 0x88#64 = sp by bv_omega, show sp - 136 + 0x90#64 = sp + 8 by bv_omega,
    show sp - 136 + 0x98#64 = sp + 16 by bv_omega, show sp - 136 + 0xa0#64 = sp + 24 by bv_omega,
    show sp - 136 + 0xa8#64 = sp + 32 by bv_omega, show sp - 136 + 0xb0#64 = sp + 40 by bv_omega,
    show sp - 136 + 0xb8#64 = sp + 48 by bv_omega] at hA'
  obtain ⟨mo, mr, u1, d1, ho, mr1, mr2, u2, d2, hret, mx1, mx2, u3, d3, hsb, my1, my2, u4, d4,
    hws, mz1, mz2, u5, d5, h3, mw1, mw2, u6, d6, h4, mq1, mq2, u7, d7, h5, hpc⟩ := hA'
  have e : ((Owned 136 (sp - 136) ⋆ (Owned 8 sp ⋆ NautyArgs sp sb ws pc M n)) ⋆ Y) =
      (Owned 136 (sp - 136) ⋆ (Owned 8 sp ⋆ (NautyArgs sp sb ws pc M n ⋆ Y))) := by ac_rfl
  rw [← e]
  refine ⟨mA, mB, hu, hdj, ?_, hB⟩
  rw [hfv.aSb] at hsb; rw [hfv.aWs] at hws; rw [hfv.aPc] at hpc
  exact ⟨mo, mr, u1, d1, owned_of_pre ho, mr1, mr2, u2, d2, owned_of_cell hret, mx1, mx2, u3, d3,
    hsb, my1, my2, u4, d4, hws, mz1, mz2, u5, d5, bk_argInt hfv.aWsz h3, mw1, mw2, u6, d6,
    bk_argInt hfv.aM h4, mq1, mq2, u7, d7, bk_argInt hfv.aN h5, hpc⟩

/-- At the exit: the body's 136 bytes, the call slot and the callees' reservation are
`nauty()`'s reservation. -/
theorem bk_exit_stack (sp : BitVec 64) (d : Nat) (hd : 144 + d < 2 ^ 32) :
    (Owned 136 (sp - 136) ⋆ (Owned 8 (sp - 144) ⋆ Reserve d (sp - 144))) =
      Reserve (144 + d) sp := by
  rw [reserve_split sp (144 + d) (by omega) (by omega), show 144 + d - 136 = d + 8 by omega,
    Owned.split d 8 _ (by omega), Reserve]
  have a1 : sp - BitVec.ofNat 64 (144 + d) = sp - 144 - BitVec.ofNat 64 d := by
    rw [show BitVec.ofNat 64 (144 + d) = 144#64 + BitVec.ofNat 64 d by
      rw [show (144#64 : BitVec 64) = BitVec.ofNat 64 144 from rfl, ← BitVec.ofNat_add]]
    generalize BitVec.ofNat 64 d = y; bv_omega
  have a2 : sp - 144 - BitVec.ofNat 64 d + BitVec.ofNat 64 d = sp - 144 := by
    generalize BitVec.ofNat 64 d = y; bv_omega
  rw [a1, a2]
  ac_rfl

/-- A rearrangement. -/
theorem bk_conv {X Y : Mem 64 → Prop} {m : Mem 64} (e : X = Y) (h : X m) : Y m := e ▸ h

/-- `Reserve D` is `Reserve d` and the rest below it. -/
theorem bk_res_split (r : BitVec 64) (d D : Nat) (h : d ≤ D) (hD : D < 2 ^ 64) :
    Reserve D r = (Reserve d r ⋆ Owned (D - d) (r - BitVec.ofNat 64 D)) := by
  unfold Reserve
  have e := Owned.split (D - d) d (r - BitVec.ofNat 64 D) (by omega)
  rw [show D - d + d = D by omega] at e
  have a : r - BitVec.ofNat 64 D + BitVec.ofNat 64 (D - d) = r - BitVec.ofNat 64 d := by
    have : BitVec.ofNat 64 D = BitVec.ofNat 64 (D - d) + BitVec.ofNat 64 d := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [this]; generalize BitVec.ofNat 64 (D - d) = x; generalize BitVec.ofNat 64 d = y; bv_omega
  rw [e, a, sep_comm]

section
attribute [local instance] chunk025_layout

/-- **A `chunk025` segment in the process, keeping `Tabs`.** -/
theorem bk_run025 {Q : MachineState → Prop} {G : Proc → Prop} {m : MachineState} {os : OS}
    (h : Eventually (step1 chunk025.toExecutable) Q m)
    (hs : Tabs m.data)
    (hQ : ∀ m', Q m' → Tabs m'.data → Eventually (Proc.step sparseImage) G ⟨m', os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨m, os, none⟩ := by
  have h0 := lift (img := sparseImage) (P := fun σ => σ.exit = none ∧ σ.os = os ∧ Q σ.m)
    (by rw [sparseImage_exe]; exact chunk025_eventually' h) fun m' hm' => .done _ ⟨rfl, rfl, hm'⟩
  obtain ⟨t1, t2, t3, t4⟩ := hs
  have h1 := eventually_romInv sparse_revMask_inRom (eventually_romInv sparse_sparseBit_inRom
    (eventually_romInv sparse_nautilBit_inRom (eventually_romInv sparse_nautyBit_inRom h0 t1) t2)
      t3) t4
  refine eventually_trans _ _ _ _ h1 fun ⟨m', os', e⟩ ⟨⟨⟨⟨⟨he, hos, hq⟩, r1⟩, r2⟩, r3⟩, r4⟩ => ?_
  simp only at he hos hq r1 r2 r3 r4
  subst he hos
  exact hQ m' hq ⟨r1, r2, r3, r4⟩

/-- **From index 667 to `nauty()`'s return**, in the process (`e667`), with the frame given
back as `nauty()`'s reservation and stack arguments. -/
theorem bk_t5 (s : MachineData) (os : OS) (t0 : MachineData) (ra : Int64) (b : NautyF → Int)
    (fv : FrF → Int) (E : Mem 64 → Prop) (sp sb ws pc : BitVec 64) (M n D : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆
      (Reserve D (sp - 144) ⋆ E))))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hdf : s.df = false)
    (hfv : BackFr t0 ra sb ws pc M n fv) (hsp0 : t0.regs.rsp.toBitVec = sp)
    (hcl : b .dCleanup = 0) (hds : b .doschreier = 0) (hD : 144 + D < 2 ^ 32) (hT : Tabs s) :
    Eventually (Proc.step sparseImage) (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧ σ.os = os ∧
      SysV.Ret (144 + D) (NautyArgs sp sb ws pc M n ⋆ (nautyR.At b ⋆ E)) ra t0 σ.m.data ∧
      Tabs σ.m.data) ⟨⟨s, A 667⟩, os, none⟩ := by
  refine bk_run025 (e667 s t0 ra b fv _ sp sb ws pc M n hm hsp hfv hcl hds) hT ?_
  rintro ⟨d, pc'⟩ ⟨hpc, hrsp, hdf', hsv, hdm⟩ hT'
  simp only at hpc hrsp hdf' hsv hdm hT'
  subst hpc
  refine .done _ ⟨rfl, rfl, rfl, ⟨by rw [hrsp, hsp0], by rw [hdf', hdf], hsv, ?_⟩, hT'⟩
  rw [hdm, hsp0]
  have h1 := bk_exit_frame (Y := nautyR.At b ⋆ (Owned 8 (sp - 144) ⋆ (Reserve D (sp - 144) ⋆ E)))
    hfv (sep_swap hm)
  rw [← bk_exit_stack sp D hD]
  exact bk_conv (by ac_rfl) h1

/-- The callee's 8-byte slot and reservation `d` inside the body's `D`, at `sp - 144`. -/
theorem bk_callee {ra : Int64} {sp : BitVec 64} {D d : Nat} {X : Mem 64 → Prop} {m : Mem 64} (hd : d ≤ D)
    (hD : D < 2 ^ 64) (h : m =⋆ RetCell ra (sp - 144) ⋆ (Reserve D (sp - 144) ⋆ X)) :
    m =⋆ RetCell ra (sp - 144) ⋆ (Reserve d (sp - 144) ⋆
      (Owned (D - d) (sp - 144 - BitVec.ofNat 64 D) ⋆ X)) := by
  rw [bk_res_split (sp - 144) d D hd hD] at h; exact bk_conv (by ac_rfl) h

/-- Back from a callee: its slot and reservation are the body's again. -/
theorem bk_uncallee {sp : BitVec 64} {D d : Nat} {X : Mem 64 → Prop} {m : Mem 64} (hd : d ≤ D)
    (hD : D < 2 ^ 64) (h : m =⋆ Owned 8 (sp - 144) ⋆ (Reserve d (sp - 144) ⋆
      (Owned (D - d) (sp - 144 - BitVec.ofNat 64 D) ⋆ X))) :
    m =⋆ Owned 8 (sp - 144) ⋆ (Reserve D (sp - 144) ⋆ X) := by
  rw [bk_res_split (sp - 144) d D hd hD]; exact bk_conv (by ac_rfl) h

/-- **The `freedyn` calls for `n ≥ 320`** (indices 851 to 859, then 667): `nautil_freedyn`,
`nausparse_freedyn` through `dispatch.freedyn`, `nauty_freedyn`. -/
theorem bk_t4 {UA : Prop} (hDB : Track4.SparseDispatch.SparseDispatchBundle UA) (s : MachineData)
    (os : OS) (b : NautyF → Int) (bl : NautilF → Int) (snSz sn : Int) (W : Mem 64 → Prop) (chain : List TcNode) (fv : FrF → Int) (E : Mem 64 → Prop)
    (sp : BitVec 64) (M D : Nat) (G : Proc → Prop)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆
      (Reserve D (sp - 144) ⋆ (nautilR.At bl ⋆ (NausparseAt snSz sn ⋆ (W ⋆ (HeapS ⋆ (TcChainAt M chain ⋆ E)))))))))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hdf : s.df = false) (hal : sp.toNat % 16 = 8)
    (hbf : b .dFreedyn = nausparseFreedynA) (htc : b .tc0next = ptr (chainHead chain))
    (hD : 32 ≤ D) (hD' : D < 2 ^ 32) (hT : Tabs s)
    (k : ∀ s', (s'.dmem =⋆ nautyR.At (NautyFreedyn.freed b) ⋆ ((frR (sp - 136)).At fv ⋆
      (Owned 8 (sp - 144) ⋆ (Reserve D (sp - 144) ⋆ (nautilR.At (NautilFreedyn.freed bl) ⋆
        (NausparseAt 0 0 ⋆ (HeapS ⋆ (TcChainAt M chain ⋆ E)))))))) →
      s'.regs.rsp.toBitVec = sp - 136 → s'.df = false → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', A 667⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, A 851⟩, os, none⟩ := by
  have hal' : (sp - 144).toNat % 16 = 8 := by bv_omega
  generalize (frR (sp - 136)).At fv = Fr at hm k
  generalize hO : Owned (D - 16) (sp - 144 - BitVec.ofNat 64 D) = O16
  generalize hO32 : Owned (D - 32) (sp - 144 - BitVec.ofNat 64 D) = O32
  -- nautil_freedyn
  refine bk_run025 (f851 s (nautyR.At b ⋆ (Fr ⋆ (Reserve D (sp - 144) ⋆ (nautilR.At bl ⋆
    (NausparseAt snSz sn ⋆ (W ⋆ (HeapS ⋆ (TcChainAt M chain ⋆ E)))))))) sp (bk_conv (by ac_rfl) hm) hsp) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hdf1, -, hm1⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hm1 hT1
  subst hpc1
  have hm1' := bk_callee (d := 16) (D := D) (sp := sp) (X := nautilR.At bl ⋆ (nautyR.At b ⋆ (Fr ⋆
    (NausparseAt snSz sn ⋆ (W ⋆ (HeapS ⋆ (TcChainAt M chain ⋆ E))))))) (by omega) (by omega) (bk_conv (by ac_rfl) hm1)
  rw [hO] at hm1'
  refine ProcSpec.call (ProcSpec.tabs (NautilFreedyn.sparse_nautil_freedyn_spec bl
    (O16 ⋆ (nautyR.At b ⋆ (Fr ⋆ (NausparseAt snSz sn ⋆ (W ⋆ (HeapS ⋆ (TcChainAt M chain ⋆ E))))))) (A 853)))
    ⟨⟨by show t1.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp1]; exact hal', by rw [hdf1, hdf],
      by rw [hrsp1]; exact bk_conv (by ac_rfl) hm1'⟩, hT1⟩ ?_
  rintro os2 t2 ⟨⟨rfl, hrsp2, hdf2, -, hm2⟩, hT2⟩
  rw [hrsp1] at hrsp2 hm2
  have hsp2 : t2.regs.rsp.toBitVec = sp - 136 := by rw [hrsp2]; bv_omega
  rw [← hO] at hm2
  have hm2' := bk_uncallee (d := 16) (D := D) (sp := sp) (X := nautyR.At b ⋆ (Fr ⋆ (nautilR.At (NautilFreedyn.freed bl) ⋆
    (NausparseAt snSz sn ⋆ (W ⋆ (HeapS ⋆ (TcChainAt M chain ⋆ E))))))) (by omega) (by omega) (bk_conv (by ac_rfl) hm2)
  -- nausparse_freedyn through dispatch.freedyn
  refine bk_run025 (f853 t2 b (Fr ⋆ (Reserve D (sp - 144) ⋆ (nautilR.At (NautilFreedyn.freed bl) ⋆
    (NausparseAt snSz sn ⋆ (W ⋆ (HeapS ⋆ (TcChainAt M chain ⋆ E))))))) sp (bk_conv (by ac_rfl) hm2') hsp2 hbf) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, hrsp3, hdf3, -, hm3⟩ hT3
  simp only at hpc3 hrsp3 hdf3 hm3 hT3
  subst hpc3
  have hm3' := bk_callee (d := 16) (D := D) (sp := sp) (X := NausparseAt snSz sn ⋆ (W ⋆ (HeapS ⋆ (nautyR.At b ⋆ (Fr ⋆
    (nautilR.At (NautilFreedyn.freed bl) ⋆ (TcChainAt M chain ⋆ E))))))) (by omega) (by omega)
    (bk_conv (by ac_rfl) hm3)
  rw [hO] at hm3'
  refine ProcSpec.call (ProcSpec.tabs (hDB.freedyn snSz sn W
    (O16 ⋆ (nautyR.At b ⋆ (Fr ⋆ (nautilR.At (NautilFreedyn.freed bl) ⋆ (TcChainAt M chain ⋆ E)))))
    (A 857)))
    ⟨⟨by show t3.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp3]; exact hal',
      by rw [hdf3, hdf2], by rw [hrsp3]; exact bk_conv (by ac_rfl) hm3'⟩, hT3⟩ ?_
  rintro os4 t4 ⟨⟨rfl, hrsp4, hdf4, -, hm4⟩, hT4⟩
  rw [hrsp3] at hrsp4 hm4
  have hsp4 : t4.regs.rsp.toBitVec = sp - 136 := by rw [hrsp4]; bv_omega
  rw [← hO] at hm4
  have hm4' := bk_uncallee (d := 16) (D := D) (sp := sp) (X := nautyR.At b ⋆ (Fr ⋆ (nautilR.At (NautilFreedyn.freed bl) ⋆
    (NausparseAt 0 0 ⋆ (HeapS ⋆ (TcChainAt M chain ⋆ E)))))) (by omega) (by omega)
    (bk_conv (by ac_rfl) hm4)
  -- nauty_freedyn
  refine bk_run025 (f857 t4 (nautyR.At b ⋆ (Fr ⋆ (Reserve D (sp - 144) ⋆
    (nautilR.At (NautilFreedyn.freed bl) ⋆ (NausparseAt 0 0 ⋆ (HeapS ⋆
      (TcChainAt M chain ⋆ E))))))) sp (bk_conv (by ac_rfl) hm4') hsp4) hT4 ?_
  rintro ⟨t5, pc5⟩ ⟨hpc5, hrsp5, hdf5, -, hm5⟩ hT5
  simp only at hpc5 hrsp5 hdf5 hm5 hT5
  subst hpc5
  have hm5' := bk_callee (d := 32) (D := D) (sp := sp) (X := nautyR.At b ⋆ (TcChainAt M chain ⋆ (Fr ⋆
    (nautilR.At (NautilFreedyn.freed bl) ⋆ (NausparseAt 0 0 ⋆ (HeapS ⋆ E))))))
    (by omega) (by omega) (bk_conv (by ac_rfl) hm5)
  rw [hO32] at hm5'
  refine ProcSpec.call (ProcSpec.tabs (NautyFreedyn.sparse_nauty_freedyn_spec b M chain
    (O32 ⋆ (Fr ⋆ (nautilR.At (NautilFreedyn.freed bl) ⋆ (NausparseAt 0 0 ⋆ (HeapS ⋆ E)))))
    (A 859)))
    ⟨⟨⟨by show t5.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp5]; exact hal',
      by rw [hdf5, hdf4], by rw [hrsp5]; exact bk_conv (by ac_rfl) hm5'⟩, htc⟩, hT5⟩ ?_
  rintro os6 t6 ⟨⟨rfl, hrsp6, hdf6, -, hm6⟩, hT6⟩
  rw [hrsp5] at hrsp6 hm6
  have hsp6 : t6.regs.rsp.toBitVec = sp - 136 := by rw [hrsp6]; bv_omega
  rw [← hO32] at hm6
  have hm6' := bk_uncallee (d := 32) (D := D) (sp := sp) (X := nautyR.At (NautyFreedyn.freed b) ⋆ (Fr ⋆
    (nautilR.At (NautilFreedyn.freed bl) ⋆ (NausparseAt 0 0 ⋆ (HeapS ⋆
      (TcChainAt M chain ⋆ E)))))) (by omega) (by omega) (bk_conv (by ac_rfl) hm6)
  refine bk_run025 (f859 t6) hT6 ?_
  rintro ⟨t7, pc7⟩ ⟨hpc7, rfl⟩ hT7
  simp only at hpc7 hT7
  subst hpc7
  exact k _ (bk_conv (by ac_rfl) hm6') hsp6 hdf6 hT7

/-- **From `updatecan`'s return to index 667** (613 to 667): the `lab` copy, the `stats` stores,
the `n ≥ 320` test and, then, the `freedyn` calls (`bk_t4`). -/
theorem bk_t3 {UA : Prop} (hDB : Track4.SparseDispatch.SparseDispatchBundle UA) (s : MachineData)
    (os : OS) (b : NautyF → Int) (bl : NautilF → Int) (snSz sn : Int) (W : Mem 64 → Prop) (chain : List TcNode) (fv : FrF → Int) (sv : StatsF → Int)
    (E : Mem 64 → Prop) (sp pl pCL sb : BitVec 64) (C L : List UInt8) (M D n : Nat)
    (G : Proc → Prop)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆
      (Reserve D (sp - 144) ⋆ (Eq (L.At pl) ⋆ (Eq (C.At pCL) ⋆ ((statsR sb).At sv ⋆
        (nautilR.At bl ⋆ (NausparseAt snSz sn ⋆ (W ⋆ (HeapS ⋆ (TcChainAt M chain ⋆ E))))))))))))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hdf : s.df = false) (hal : sp.toNat % 16 = 8)
    (hrbp : s.regs.rbp.toBitVec = pl)
    (hbn : b .n = n) (hbcl : b .canonlab = ptr pCL) (hbs : b .stats = ptr sb)
    (hbf : b .dFreedyn = nausparseFreedynA) (htc : b .tc0next = ptr (chainHead chain))
    (hcl : b .dCleanup = 0) (hds : b .doschreier = 0)
    (hL : L.length = C.length) (hC : C.length = 4 * n) (hn0 : 0 < n) (hn : n < 2 ^ 31)
    (hD : 32 ≤ D) (hD' : D < 2 ^ 32) (hT : Tabs s)
    (k : ∀ s' (b' : NautyF → Int) (sv' : StatsF → Int) (J : Mem 64 → Prop),
      b' .dCleanup = 0 → b' .doschreier = 0 →
      (∀ f, f ≠ .invarsuclevel → f ≠ .invapplics → f ≠ .invsuccesses → sv' f = sv f) →
      (s'.dmem =⋆ nautyR.At b' ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆
        (Reserve D (sp - 144) ⋆ (J ⋆ (HeapS ⋆ (Eq (C.At pl) ⋆ (Eq (C.At pCL) ⋆ ((statsR sb).At sv' ⋆
          E))))))))) →
      s'.regs.rsp.toBitVec = sp - 136 → s'.df = false → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', A 667⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, A 613⟩, os, none⟩ := by
  generalize hFr : (frR (sp - 136)).At fv = Fr at hm k
  refine bk_run025 (cp_seg s b (Fr ⋆ (Owned 8 (sp - 144) ⋆ (Reserve D (sp - 144) ⋆
    ((statsR sb).At sv ⋆ (nautilR.At bl ⋆ (NausparseAt snSz sn ⋆ (W ⋆ (HeapS ⋆ (TcChainAt M chain ⋆ E)))))))))
    n pl pCL C L (bk_conv (by ac_rfl) hm) hbn hbcl hrbp hL hC hn0 hn) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hK1, h91, hm1⟩ hT1
  simp only at hpc1 hK1 h91 hm1 hT1
  subst hpc1
  refine bk_run025 (st654 t1 b sv (Eq (C.At pl) ⋆ (Eq (C.At pCL) ⋆ (Fr ⋆ (Owned 8 (sp - 144) ⋆
    (Reserve D (sp - 144) ⋆ (nautilR.At bl ⋆ (NausparseAt snSz sn ⋆ (W ⋆ (HeapS ⋆ (TcChainAt M chain ⋆ E))))))))))
    sb (bk_conv (by ac_rfl) hm1) hbs) hT1 ?_
  rintro ⟨t2, pc2⟩ ⟨hpc2, hrsp2, hdf2, -, h92, sv', hsv', hm2⟩ hT2
  simp only at hpc2 hrsp2 hdf2 h92 hm2 hT2
  subst hpc2
  have hsp2 : t2.regs.rsp.toBitVec = sp - 136 := by rw [hrsp2, hK1.rsp, hsp]
  have hdf2' : t2.df = false := by rw [hdf2, hK1.df, hdf]
  refine bk_run025 (f664 t2 n hn (by rw [h92]; exact h91)
    (fun m => m.data.regs = t2.regs ∧ m.data.df = t2.df ∧ m.data.dmem = t2.dmem ∧
      ((m.pc = A 667 ∧ n ≤ 319) ∨ (m.pc = A 851 ∧ 319 < n)))
    (fun d h1 h2 h3 h4 => .done _ ⟨h1, h2, h3, .inl ⟨rfl, h4⟩⟩)
    (fun d h1 h2 h3 h4 => .done _ ⟨h1, h2, h3, .inr ⟨rfl, h4⟩⟩)) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hr3, hdf3, hdm3, hpc3⟩ hT3
  simp only at hr3 hdf3 hdm3 hpc3 hT3
  have hsp3 : t3.regs.rsp.toBitVec = sp - 136 := by rw [hr3, hsp2]
  have hdf3' : t3.df = false := by rw [hdf3, hdf2']
  rw [← hdm3] at hm2
  rcases hpc3 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact k t3 b sv' (nautilR.At bl ⋆ (NausparseAt snSz sn ⋆ (W ⋆ TcChainAt M chain))) hcl hds hsv'
      (bk_conv (by ac_rfl) hm2) hsp3 hdf3' hT3
  · refine bk_t4 hDB t3 os b bl snSz sn W chain fv (Eq (C.At pl) ⋆ (Eq (C.At pCL) ⋆ ((statsR sb).At sv' ⋆ E)))
      sp M D G ?_ hsp3 hdf3' hal hbf htc hD hD' hT3 ?_
    · subst hFr; exact bk_conv (by ac_rfl) hm2
    · intro s' hm' hsp' hdf' hT'
      subst hFr
      exact k s' (NautyFreedyn.freed b) sv' (nautilR.At (NautilFreedyn.freed bl) ⋆
        (NausparseAt 0 0 ⋆ TcChainAt M chain)) (by rw [← hcl]; rfl)
        (by rw [← hds]; rfl) hsv' (bk_conv (by ac_rfl) hm') hsp' hdf' hT'

/-- An existential at the head of a separating conjunction. -/
theorem bk_ex {α : Type} {P : α → Mem 64 → Prop} {Q : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (fun m => ∃ x, P x m) ⋆ Q) : ∃ x, m =⋆ P x ⋆ Q := by
  obtain ⟨a, b, hu, hd, ⟨x, hx⟩, hb⟩ := h
  exact ⟨x, a, b, hu, hd, hx, hb⟩

/-- nautil.c's statics, opened. -/
theorem bk_nautil {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ NautilAt ⋆ R) :
    ∃ (bl : NautilF → Int) (K : Mem 64 → Prop), m =⋆ nautilR.At bl ⋆ (K ⋆ R) := by
  obtain ⟨a, b, hu, hd, ⟨bl, hx⟩, hb⟩ := h
  exact ⟨bl, DynBlock 4 (bl .workpermSz) (bl .workperm), bk_conv (by ac_rfl) (show m =⋆ (nautilR.At bl ⋆
      DynBlock 4 (bl .workpermSz) (bl .workperm)) ⋆ R from ⟨a, b, hu, hd, hx, hb⟩)⟩

/-- **The statics at `firstpathnode0`'s return, carved** for `updatecan`, the copy, the `stats`
stores, the `freedyn`s and the result. -/
theorem bk_carve {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n} {nsp : Bool}
    {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st false nsp chain ⋆ R) :
    SInv st ∧ S.Ok n ∧ ∃ (fb : NautyF → Int) (frs : StatsF → Int) (K : Mem 64 → Prop),
      m =⋆ nautyR.At (bssOf S n st nsp (chainHead chain) fb) ⋆ (SgAt S.g S.gl ctx ⋆
        (CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
        (NausparseAt S.capD (ptr S.ws) ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
        ((statsR S.stats).At (statsOf st false frs) ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
        (NautilAt ⋆ (TcChainAt S.M chain ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆ (K ⋆ R))))))))))) := by
  obtain ⟨hsi, hok, fb, h1⟩ := NautyStatics.open h
  refine ⟨hsi, hok, fb, ?_⟩
  obtain ⟨m1, m2, hu, hd, hA, m3, m4, hu2, hd2, ⟨m5, m6, hu3, hd3, ⟨frs, hs⟩, h6⟩, h4⟩ := h1
  have h2 : m =⋆ nautyR.At (bssOf S n st nsp (chainHead chain) fb) ⋆
      (((statsR S.stats).At (statsOf st false frs) ⋆ (ArraysAt S ctx st ⋆
        (WorkAt S ⋆ TcChainAt S.M chain))) ⋆ R) :=
    ⟨m1, m2, hu, hd, hA, m3, m4, hu2, hd2, ⟨m5, m6, hu3, hd3, hs, h6⟩, h4⟩
  unfold ArraysAt WorkAt ArrCap at h2
  exact ⟨frs, CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ (SetCap S.pA S.M S.capA st.active ⋆
    (SetCap S.pF S.M S.capF st.fixedpts ⋆ ((fun m => ∃ vs, (CellsAt 4 S.pWP vs n ⋆
      Owned (4 * (S.capWP - n)) (cellAddr 4 S.pWP n)) m) ⋆
    (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (Owned (4 * (S.capFL - n)) (cellAddr 4 S.pFL n) ⋆
    (Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n) ⋆
    (CellsAt 2 S.pFC (arrInt st.firstcode) (n + 2) ⋆
      (Owned (2 * (S.capFC - (n + 2))) (cellAddr 2 S.pFC (n + 2)) ⋆
    (CellsAt 2 S.pCC (arrInt st.canoncode) (n + 2) ⋆
      (Owned (2 * (S.capCC - (n + 2))) (cellAddr 2 S.pCC (n + 2)) ⋆
    (CellsAt 4 S.pTC (intsZ st.firsttc) (n + 2) ⋆
      Owned (4 * (S.capTC - (n + 2))) (cellAddr 4 S.pTC (n + 2))))))))))))), bk_conv (by ac_rfl) h2⟩

/-- The `statsblk` after the stores: `st`'s counters, the three stored fields free. -/
theorem bk_stats {n : Nat} {st : Search n} {sv sv' : StatsF → Int} {fr : StatsF → Int}
    (hsv : sv = statsOf st false fr)
    (h : ∀ f, f ≠ .invarsuclevel → f ≠ .invapplics → f ≠ .invsuccesses → sv' f = sv f) :
    sv' = statsOf st false sv' := by
  funext f
  cases f <;> first
    | rfl
    | (rw [h _ (by decide) (by decide) (by decide), hsv]; rfl)

/-- **The memory at `nauty()`'s return**, from the body's leftovers. -/
theorem bk_fin {n : Nat} {st : Search n} {S : SLoc}
    {a pl : BitVec 64} {d : Nat} {NA J K R0 Gr Os : Mem 64 → Prop} {b' : NautyF → Int}
    {c : BitVec 64} {cl : SgLoc} {U : Hex.GraphIso.Nauty.Sparse.Rows n}
    {C : List UInt8} {sv' : StatsF → Int} {outf : Int} {fr : OptF → Int} {m : Mem 64}
    (h : m =⋆ Owned 8 a ⋆ (Reserve d a ⋆ (NA ⋆ (nautyR.At b' ⋆ (J ⋆ (HeapS ⋆ (Eq (C.At pl) ⋆
      (Eq (C.At S.pCL) ⋆ ((statsR S.stats).At sv' ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
        (Gr ⋆ (CanonSgAt c cl U n ⋆ (Os ⋆ (optR.At (optVals outf fr) ⋆ (DispAt ⋆
          (Owned 8 stdoutA ⋆ (K ⋆ R0)))))))))))))))))
    (hC : C = cellBytes 4 (arrInt st.canonlab) n) (h4n : 4 * n ≤ 2 ^ 64)
    (hsv : sv' = statsOf st false sv') :
    m =⋆ Owned 8 a ⋆ (Reserve d a ⋆ (NA ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
      (Gr ⋆ (CellsAt 4 pl (arrInt st.canonlab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
        ((fun m => ∃ cl, CanonSgAt c cl U n m) ⋆ (StatsAt S.stats st false ⋆ (Os ⋆ (HeapS ⋆
          (Junk ⋆ R0))))))))))))) := by
  have h1 : m =⋆ Owned 8 a ⋆ (Reserve d a ⋆ (NA ⋆ (optR.At (optVals outf fr) ⋆ (DispAt ⋆
      (Owned 8 stdoutA ⋆ (Gr ⋆ (Eq (C.At pl) ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
        (CanonSgAt c cl U n ⋆ ((statsR S.stats).At sv' ⋆ (Os ⋆ (HeapS ⋆
          ((nautyR.At b' ⋆ (J ⋆ (Eq (C.At S.pCL) ⋆ K))) ⋆ R0))))))))))))) :=
    bk_conv (by ac_rfl) h
  rw [hC, ← CellsAt.eq_bytes 4 pl _ n h4n] at h1
  refine sep_mono (fun _ x => x) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => x) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => x) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => ⟨fr, x⟩) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => x) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => x) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => x) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => x) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => x) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => ⟨cl, x⟩) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => ⟨sv', by rw [← hsv]; exact x⟩) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => x) (fun _ h1 => ?_) h1
  refine sep_mono (fun _ x => x) (fun _ h1 => ?_) h1
  exact sep_mono (fun _ _ => trivial) (fun _ x => x) h1

/-- `CanonAt`'s edge-array fact, in third position. -/
theorem bk_canon3 {n : Nat} {c : BitVec 64} {cl : SgLoc} {ctx : Hex.SparseGraph n}
    {Rw : Hex.GraphIso.Nauty.Sparse.Rows n} {sr : Nat} {A B Q : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ A ⋆ (B ⋆ (CanonAt c cl ctx Rw sr ⋆ Q))) :
    Rw.neighbors.size = ctx.neighbors.size ∧ m =⋆ A ⋆ (B ⋆ (CanonSgAt c cl Rw sr ⋆ Q)) := by
  obtain ⟨m1, m2, hu, hd, hA, m3, m4, hu3, hd3, hB, m5, m6, hu5, hd5, ⟨hs, hc⟩, hQ⟩ := h
  exact ⟨hs, m1, m2, hu, hd, hA, m3, m4, hu3, hd3, hB, m5, m6, hu5, hd5, hc, hQ⟩

/-- A parsed labelling is a permutation of `0 .. n-1`. -/
theorem bk_labOk {n : Nat} {lab : Array Nat} {l : Hex.GraphIso.Label n}
    (hl : Hex.GraphIso.Label.ofArray? n lab = some l) : Track4.SparseDispatch.LabOk n lab where
  size := (Hex.GraphIso.Label.ofArray?_bounds hl).1
  small j hj := by rw [← Hex.GraphIso.Label.ofArray?_get hl j hj]; exact (l.get ⟨j, hj⟩).isLt
  surj p hp := ⟨(l.toPerm.get ⟨p, hp⟩).val, (l.toPerm.get ⟨p, hp⟩).isLt, by
    rw [← Hex.GraphIso.Label.ofArray?_get hl _ (l.toPerm.get ⟨p, hp⟩).isLt]
    simp⟩

/-- An installed store leaves room for the rows `updatecan_sg` writes (Clight
`sparse_store_fits`; copy of Othernode/LeafSpec `ostore_fits`). -/
theorem bk_fits {n : Nat} {G : Hex.SparseGraph n} {st : Search n}
    (h : Hex.GraphIso.Nauty.Sparse.Store G st) :
    Track4.SparseDispatch.Fits G st.canong.toRows st.canonlab st.samerows := by
  obtain ⟨l, hl, hp⟩ := h
  show Track4.SparseDispatch.startRows (.ofGraph G) st.canonlab st.samerows
    (Track4.SparseDispatch.baseRows st.canong.toRows st.samerows) (n - st.samerows) ≤
      st.canong.toRows.neighbors.size
  have hsr := hp.count_le
  have key : ∀ j, st.samerows + j ≤ n →
      Track4.SparseDispatch.startRows (.ofGraph G) st.canonlab st.samerows
        (Track4.SparseDispatch.baseRows st.canong.toRows st.samerows) j =
        (G.relabel l.perm).offsets[st.samerows + j]! := by
    intro j
    induction j with
    | zero =>
      intro _
      show Track4.SparseDispatch.baseRows st.canong.toRows st.samerows = _
      unfold Track4.SparseDispatch.baseRows
      split
      · rename_i h0; rw [h0, Nat.add_zero, Hex.SparseGraph.offset_zero]
      · exact hp.offsets_eq _ (Nat.le_refl _)
    | succ j ih =>
      intro hj
      have hi : st.samerows + j < n := by omega
      rw [Track4.SparseDispatch.startRows, ih (by omega)]
      have hd := (G.degree_relabel l.perm ⟨st.samerows + j, hi⟩)
      have hv : st.canonlab[st.samerows + j]! = (l.get ⟨st.samerows + j, hi⟩).val :=
        (Hex.GraphIso.Label.ofArray?_get hl (st.samerows + j) hi).symm
      have hm := (G.relabel l.perm).offset_mono (i := st.samerows + j) (j := st.samerows + j + 1)
        (by omega) (by omega)
      have hd' : (G.relabel l.perm).offsets[st.samerows + j + 1]! -
          (G.relabel l.perm).offsets[st.samerows + j]! =
          G.offsets[(l.get ⟨st.samerows + j, hi⟩).val + 1]! -
            G.offsets[(l.get ⟨st.samerows + j, hi⟩).val]! :=
        hd
      rw [hv, show st.samerows + (j + 1) = st.samerows + j + 1 by omega]
      show (G.relabel l.perm).offsets[st.samerows + j]! +
        (G.offsets[(l.get ⟨st.samerows + j, hi⟩).val + 1]! -
          G.offsets[(l.get ⟨st.samerows + j, hi⟩).val]!) =
        (G.relabel l.perm).offsets[st.samerows + j + 1]!
      omega
  rw [key _ (by omega), show st.samerows + (n - st.samerows) = n by omega,
    Hex.SparseGraph.offset_last, Hex.SparseGraph.neighbors_size_relabel, hp.neighbors_size,
    Hex.SparseGraph.neighbors_size_relabel]
  exact Nat.le_refl _


/-- **The back half of `nauty()`**: from `firstpathnode0`'s return (index 599, `0x404814`) to
`nauty()`'s return, with `nautyContract`'s result: `lab` the canonical labelling, the orbits,
`canong` from `updatecan_sg` (`hDB.updatecan`; its `Fits`/`LabOk` from the installed store
`hst`), the `statsblk`, the output unchanged, the rest junk. -/
theorem bk_top {UA : Prop} (hDB : Track4.SparseDispatch.SparseDispatchBundle UA) {n : Nat}
    (d : MachineData) (os : OS) (t0 : MachineData) (ra : Int64) (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (nsp : Bool) (chain : List TcNode)
    (O' : List UInt8) (fv : FrF → Int) (outf : Int) (fr : OptF → Int) (Y R0 : Mem 64 → Prop)
    (sp : BitVec 64) (kk : Nat)
    (hm : d.dmem =⋆ (Owned 8 (sp - 144) ⋆ (Reserve (nodeStack n 1 dispatchDepth) (sp - 144) ⋆ (NautyStatics S ctx st false nsp chain ⋆ (OutState os.out O' ⋆ (Heap ⋆ (BackR sp fv outf fr Y R0)))))))
    (hsp : d.regs.rsp.toBitVec = sp - 136) (hdf : d.df = false)
    (hrbp : d.regs.rbp.toBitVec = S.lab)
    (hrax : d.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 kk) (hkk : kk ≤ 1)
    (hfv : BackFr t0 ra S.stats S.ws S.canong S.M n fv) (hsp0 : t0.regs.rsp.toBitVec = sp)
    (hal : sp.toNat % 16 = 8) (hn64 : n ≤ 65536)
    (hst : Hex.GraphIso.Nauty.Sparse.Store ctx st)
    (hT : Tabs d) :
    Eventually (Proc.step sparseImage) (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧ σ.os = os ∧
      SysV.Ret (nautyStack n) (NautyArgs sp S.stats S.ws S.canong S.M n ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (SgAt S.g S.gl ctx ⋆ (CellsAt 4 S.lab (arrInt st.canonlab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ ((fun m => ∃ cl, CanonSgAt S.canong cl (Hex.GraphIso.Nauty.Sparse.updatecan (.ofGraph ctx) st.canong.toRows st.canonlab st.samerows) n m) ⋆ (StatsAt S.stats st false ⋆ (OutState os.out O' ⋆ (Heap ⋆ (Junk ⋆ R0))))))))))))
        ra t0 σ.m.data ∧ Tabs σ.m.data) ⟨⟨d, A 599⟩, os, none⟩ := by
  rw [Dispatch.Heap_eq] at hm ⊢
  unfold BackR at hm
  obtain ⟨hsi, hok, fb, frs, K, hm1⟩ := bk_carve (R := (Owned 8 (sp - 144) ⋆ (Reserve (nodeStack n 1 dispatchDepth) (sp - 144) ⋆ (OutState os.out O' ⋆ (HeapS ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (Y ⋆ R0))))))))))
    (bk_conv (by ac_rfl) hm)
  generalize AutosAt S.ws S.M S.capD st.autos = W at hm1
  obtain ⟨hRw, hm1⟩ := bk_canon3 hm1
  have hfits := bk_fits hst
  obtain ⟨l, hl, -⟩ := hst
  have hlab := bk_labOk hl
  generalize hb : bssOf S n st nsp (chainHead chain) fb = b at hm1
  have hbn : b .n = n := by rw [← hb]; rfl
  have hbgc : b .getcanon = 1 := by rw [← hb]; rfl
  have hbm : b .m = S.M := by rw [← hb]; rfl
  have hbsr : b .samerows = st.samerows := by rw [← hb]; rfl
  have hbcl : b .canonlab = ptr S.pCL := by rw [← hb]; rfl
  have hbcg : b .canong = ptr S.canong := by rw [← hb]; rfl
  have hbg : b .g = ptr S.g := by rw [← hb]; rfl
  have hbu : b .dUpdatecan = updatecanA := by rw [← hb]; rfl
  have hbs : b .stats = ptr S.stats := by rw [← hb]; rfl
  have hbf : b .dFreedyn = nausparseFreedynA := by rw [← hb]; rfl
  have htc : b .tc0next = ptr (chainHead chain) := by rw [← hb]; rfl
  have hcl0 : b .dCleanup = 0 := by rw [← hb]; rfl
  have hds0 : b .doschreier = 0 := by rw [← hb]; rfl
  have hn := hok.nlt
  have hM := hok.Mlt
  have hsr := hsi.samerows
  have hD : 144 + nodeStack n 1 dispatchDepth < 2 ^ 32 := by
    simp only [nodeStack, nodeK, dispatchDepth, Track4.SparseDispatch.refineSgD, Track4.SparseDispatch.sortD]; omega
  have h4n : 4 * n ≤ 2 ^ 64 := by omega
  have hDu : Track4.SparseDispatch.updatecanSgD ≤ nodeStack n 1 dispatchDepth := by
    simp only [nodeStack, nodeK, dispatchDepth, Track4.SparseDispatch.refineSgD, Track4.SparseDispatch.sortD, Track4.SparseDispatch.updatecanSgD]; omega
  have hD64 : nodeStack n 1 dispatchDepth < 2 ^ 64 := by
    simp only [nodeStack, nodeK, dispatchDepth, Track4.SparseDispatch.refineSgD, Track4.SparseDispatch.sortD]; omega
  have hD32 : 32 ≤ nodeStack n 1 dispatchDepth := by
    simp only [nodeStack, nodeK, dispatchDepth, Track4.SparseDispatch.refineSgD, Track4.SparseDispatch.sortD]; omega
  have hD' : nodeStack n 1 dispatchDepth < 2 ^ 32 := by
    simp only [nodeStack, nodeK, dispatchDepth, Track4.SparseDispatch.refineSgD, Track4.SparseDispatch.sortD]; omega
  -- 599 to 607
  refine bk_run025 (b599 d b _ kk n hkk hrax hm1 hbn hbgc (by omega)) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hsv1, h91, hdm1⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hsv1 h91 hdm1 hT1
  subst hpc1
  rw [← hdm1] at hm1
  -- 607 to updatecan
  refine bk_run025 (b607 t1 b (SgAt S.g S.gl ctx ⋆ (CanonSgAt S.canong S.cl st.canong.toRows st.samerows ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ (NausparseAt S.capD (ptr S.ws) ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆ ((statsR S.stats).At (statsOf st false frs) ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ (NautilAt ⋆ (TcChainAt S.M chain ⋆ ((W ⋆ K) ⋆ (Reserve (nodeStack n 1 dispatchDepth) (sp - 144) ⋆ (OutState os.out O' ⋆ (HeapS ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (Y ⋆ R0)))))))))))))))))) sp
    S.M st.samerows S.g S.canong S.pCL (bk_conv (by ac_rfl) hm1) (by rw [hrsp1]; exact hsp)
    hbm hbsr hbcl hbcg hbg hbu (by omega) (by omega)) hT1 ?_
  rintro ⟨t2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hsv2, hrdi2, hrsi2, hrdx2, hrcx2, hr82, hr92, hm2⟩ hT2
  simp only at hpc2 hrsp2 hdf2 hsv2 hrdi2 hrsi2 hrdx2 hrcx2 hr82 hr92 hm2 hT2
  subst hpc2
  have hm2' := bk_callee (ra := A 613) (d := Track4.SparseDispatch.updatecanSgD) (D := nodeStack n 1 dispatchDepth) (sp := sp)
    (X := (SgAt S.g S.gl ctx ⋆ (CanonSgAt S.canong S.cl st.canong.toRows st.samerows ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ (NausparseAt S.capD (ptr S.ws) ⋆ (HeapS ⋆ (nautyR.At b ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆ ((statsR S.stats).At (statsOf st false frs) ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ (NautilAt ⋆ (TcChainAt S.M chain ⋆ ((W ⋆ K) ⋆ (OutState os.out O' ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (Y ⋆ R0))))))))))))))))))) hDu hD64
    (bk_conv (by ac_rfl) hm2)
  refine ProcSpec.call (ProcSpec.tabs (hDB.updatecan ctx S.g S.gl st.canong.toRows S.canong S.cl
    st.canonlab S.pCL st.samerows S.M S.capD (ptr S.ws)
    (Owned (nodeStack n 1 dispatchDepth - Track4.SparseDispatch.updatecanSgD) (sp - 144 - BitVec.ofNat 64 (nodeStack n 1 dispatchDepth)) ⋆ (nautyR.At b ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆ ((statsR S.stats).At (statsOf st false frs) ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ (NautilAt ⋆ (TcChainAt S.M chain ⋆ ((W ⋆ K) ⋆ (OutState os.out O' ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (Y ⋆ R0)))))))))))))) (A 613)))
    ⟨⟨⟨by show t2.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp2]; bv_omega,
      by rw [hdf2, hdf1, hdf],
      by rw [hrsp2]; exact bk_conv (by ac_rfl) hm2'⟩,
      hrdi2, hrsi2, hrdx2, hrcx2, hr82, by rw [hr92]; exact h91, hlab, hsr, hRw, hfits,
      ⟨hok.n0, hok.nlt, hok.nM, hok.M1, hok.Mlt⟩⟩, hT2⟩ ?_
  rintro os3 t3 ⟨⟨hos3, hrsp3, hdf3, hsv3, hm3⟩, hT3⟩
  subst os3
  rw [hrsp2] at hrsp3 hm3
  have hsp3 : t3.regs.rsp.toBitVec = sp - 136 := by rw [hrsp3]; bv_omega
  have hm3' := bk_uncallee (d := Track4.SparseDispatch.updatecanSgD) (D := nodeStack n 1 dispatchDepth) (sp := sp)
    (X := (NausparseAt S.capD (ptr S.ws) ⋆ (SgAt S.g S.gl ctx ⋆ (CanonSgAt S.canong S.cl (Hex.GraphIso.Nauty.Sparse.updatecan (.ofGraph ctx) st.canong.toRows st.canonlab st.samerows) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ (HeapS ⋆ (nautyR.At b ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆ ((statsR S.stats).At (statsOf st false frs) ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ (NautilAt ⋆ (TcChainAt S.M chain ⋆ ((W ⋆ K) ⋆ (OutState os.out O' ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (Y ⋆ R0))))))))))))))))))) hDu hD64
    (bk_conv (by ac_rfl) hm3)
  obtain ⟨bl, KL, hm5⟩ := bk_nautil
    (R := (NausparseAt S.capD (ptr S.ws) ⋆ (Owned 8 (sp - 144) ⋆ (Reserve (nodeStack n 1 dispatchDepth) (sp - 144) ⋆ (SgAt S.g S.gl ctx ⋆ (CanonSgAt S.canong S.cl (Hex.GraphIso.Nauty.Sparse.updatecan (.ofGraph ctx) st.canong.toRows st.canonlab st.samerows) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ (HeapS ⋆ (nautyR.At b ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆ ((statsR S.stats).At (statsOf st false frs) ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ (TcChainAt S.M chain ⋆ ((W ⋆ K) ⋆ (OutState os.out O' ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (Y ⋆ R0)))))))))))))))))))) (bk_conv (by ac_rfl) hm3')
  rw [CellsAt.eq_bytes 4 S.lab _ n h4n, CellsAt.eq_bytes 4 S.pCL _ n h4n] at hm5
  refine bk_t3 hDB t3 os b bl S.capD (ptr S.ws) W chain fv (statsOf st false frs)
    (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ (SgAt S.g S.gl ctx ⋆ (CanonSgAt S.canong S.cl (Hex.GraphIso.Nauty.Sparse.updatecan (.ofGraph ctx) st.canong.toRows st.canonlab st.samerows) n ⋆ (OutState os.out O' ⋆ (optR.At (optVals outf fr) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ ((K ⋆ (KL ⋆ Y)) ⋆ R0)))))))) sp S.lab S.pCL S.stats
    (cellBytes 4 (arrInt st.canonlab) n) (cellBytes 4 (arrInt st.lab) n) S.M
    (nodeStack n 1 dispatchDepth) n _ (bk_conv (by ac_rfl) hm5) hsp3 (by rw [hdf3])
    hal (by rw [hsv3.2.1, hsv2.2.1, hsv1.2.1]; exact hrbp)
    hbn hbcl hbs hbf htc hcl0 hds0 (by rw [cellBytes_length, cellBytes_length])
    (by rw [cellBytes_length]) hok.n0 (by omega) hD32 hD' hT3 ?_
  intro s' b' sv' J hcl' hds' hsv' hm' hsp' hdf' hT'
  refine eventually_weaken _ _ _ _ (fun σ ⟨a1, a2, a3, ⟨r1, r2, r3, r4⟩, a5⟩ =>
    ⟨a1, a2, a3, ⟨r1, r2, r3, bk_fin r4 rfl h4n (bk_stats rfl hsv')⟩, a5⟩)
    (bk_t5 s' os t0 ra b' fv _ sp S.stats S.ws S.canong S.M n (nodeStack n 1 dispatchDepth) hm'
      hsp' hdf' hfv hsp0 hcl' hds' hD hT')

end

end Track4.Sp.Fn.NautyBody
