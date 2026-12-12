import Track4.Fn.Refine1.PlaceBase

/-!
# A cell whose counts are equal

`eqc_spec`: from `L408b6c` (index 220) with `bmin = bmax`, through `L408dc6` (indices 376–384),
to index 360: `longcode = MASH(longcode, bmin + cell1)` and the slot `cell1` set to `cell2`
(`nontrivialCell_eqc`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

/-- The state at index 360 after a cell whose counts are equal. -/
theorem eqc_out (C : PC n) (hC : C.Ok) (s d : MachineData) (hbase : Base C.E s)
    (hm : MemAt C.E C.b0 (Bd C.E (arrInt C.st.lab) (arrInt C.st.ptn) C.st.numcells C.w0 C.cnt
      C.bk0 (DynBlock 4 (C.E.nb .workpermSz) (C.E.nb .workperm))) s)
    (hr14 : s.regs.r14.toBitVec = C.E.bkp) (heq : C.A = C.B) (v1 v2 : Int)
    (hd : d.dmem = (s.dmem.storeInt (C.E.a + BitVec.ofNat 64 FrameF.cell1.off) 4 v1).storeInt
      (C.E.a + BitVec.ofNat 64 FrameF.code.off) 8 v2)
    (hrsp : d.regs.rsp = s.regs.rsp) (hdf : d.df = s.df) (hrom : d.rom = s.rom)
    (hr14' : d.regs.r14 = s.regs.r14) (hv1 : BitVec.ofInt 32 v1 = BitVec.ofNat 32 C.c2)
    (hv2 : BitVec.ofInt 64 v2 = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash C.st.longcode (C.B + C.c1))) :
    NtCellOut C.E C.ws C.st2 C.c2 d := by
  have hst2 : C.st2 = { C.st with
      longcode := Hex.GraphIso.Nauty.mash C.st.longcode (C.A + C.c1) } :=
    nontrivialCell_eqc _ _ _ _ hC.cok.c12 heq
  rw [hst2]
  have hm1 := frame_store hm .cell1 v1
  have hm2 := frame_store hm1 .code v2
  refine cellOut_intro C hC (b := setF (setF C.b0 .cell1 v1) .code v2)
    ⟨by rw [hrsp]; exact hbase.rsp, by rw [hdf]; exact hbase.df, by rw [hrom]; exact hbase.rom.1,
      ?_⟩ ?_ ⟨?_, hC.scal.hint, hC.scal.maxpos⟩ hC.act (by rw [MemAt, hd]; exact hm2)
    (fun _ h => h) (by rw [hr14']; exact hr14) ?_
  · rw [hd]
    exact (hbase.rom.2.store (frame_load hm .cell1) (Int.toBytes_length _ _) v1).store
      (frame_load hm1 .code) (Int.toBytes_length _ _) v2
  · intro f hf
    rw [setF_ne _ _ (fun h => hf (Or.inl h)), setF_ne _ _ (fun h => hf (Or.inr (Or.inr (Or.inr h))))]
  · rw [setF_self, hv2, heq]
  · rw [setF_ne _ _ (by decide), setF_self, hv1]

section Blocks
variable [WellFormedLayout refine1Prog]

/-- `L408b6c` with all counts equal: `MASH(longcode, bmin + cell1)`, `cell1 = cell2`. -/
theorem eqc_spec (C : PC n) (hC : C.Ok) (s : MachineData) (hbase : Base C.E s)
    (hm : MemAt C.E C.b0 (Bd C.E (arrInt C.st.lab) (arrInt C.st.ptn) C.st.numcells C.w0 C.cnt
      C.bk0 (DynBlock 4 (C.E.nb .workpermSz) (C.E.nb .workperm))) s)
    (hr14 : s.regs.r14.toBitVec = C.E.bkp)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 C.A)
    (hrbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 C.B) (heq : C.A = C.B) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 220⟩ := by
  have hrsp := hbase.rsp
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hlc := hC.cok.inv.code
  have hB32 : C.B + C.c1 < 2 ^ 32 := by
    have := B_le C hC; have := hC.cok.c12; omega
  have hc := frame_load hm .code
  have h1 := frame_load hm .cell1
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = 0#32 := by
    knorm
    rw [hrcx, sw_ofNat _ (by decide), hrbp, heq, BitVec.sub_self]
  clear_value v; subst hv
  simp only [show ((0#32) == BitVec.zero 32) = true from rfl, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hc ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i _ v _
  have hv : v = BitVec.ofNat 32 (C.B + C.c1) := by
    knorm
    rw [hC.s1, hrbp, BitVec.add_comm, BitVec.ofNat_add]
  clear_value v; subst hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load (frame_store' hm .cell1 ?_ rfl _) .code) ?_
    · simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
    · simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i _ _ x1 _ x2 _ x3 _
  have h3 : x3 = BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash C.st.longcode (C.B + C.c1)) := by
    knorm
    rw [hC.scal.code, sw_up 64 hB32 (by decide), BitVec.add_comm,
      mash_bv _ _ (by omega) (by omega)]
  clear_value x1 x2 x3; subst h3
  refine .done _ ⟨rfl, eqc_out C hC s _ hbase hm hr14 heq (BitVec.ofNat 32 s.regs.r13.toNat).toInt
    (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32
      (Hex.GraphIso.Nauty.mash C.st.longcode (C.B + C.c1)))).toNat).toNat).toInt ?_ rfl rfl rfl rfl
    ?_ ?_⟩
  · simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  · knorm; exact hr13
  · knorm
    rw [sw_up 64 (Nat.lt_of_lt_of_le (mash_lt32768 _ _) (by decide)) (by decide)]

end Blocks

end Track4.Fn.Refine1.Place
