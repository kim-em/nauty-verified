import Track4.Fn.Refine1.NtWs

/-!
# The nontrivial pass's setup (indices 91 to 108)

`workset[0]` stored (slot `ws0`), `longcode = MASH(longcode, split2 - split1 + 1)` (slot `code`),
`n > 0`, then `workperm` (slot `wperm`) and `bucket` (`r14`) from naugraph.c's statics, the cell
loop's `cell1 = 0` (slot `cell1`) and `level` (slot `level`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000

namespace Track4.Fn.Refine1

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn

/-- The state after the splitter's code. -/
abbrev stN {n : Nat} (st : RefineSt n) (split1 split2 : Nat) : RefineSt n :=
  { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) }

section G
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 10000000 in
/-- `mov %rdx,0x10(%rsp)` … `mov %rax,0x30(%rsp)`: the splitter's word and code stored. -/
theorem blkS1 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (v j : Nat) (hat : At E st w b s) (hinv : StInv n E.level st)
    (hvj : v < j) (hjn : j < n) (hn : n ≤ 64)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 j)
    (hrdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 v) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 99 ∧
        At E (stN st v j) w (setF (setF b .ws0 s.regs.rdx.toBitVec.toInt) .code
          (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (j - v + 1))).toInt) t.data ∧
        t.data.regs.r15 = s.regs.r15)
      ⟨s, refine1Prog.toExecutable.addrOf 91⟩ := by
  obtain ⟨F1, h1⟩ := hat.mem.slot .ws0
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 8 _ = dm1
  have hdm' : dm1 = Mem.storeInt s.dmem (E.a + BitVec.ofNat 64 FrameF.ws0.off) FrameF.ws0.width
      s.regs.rdx.toBitVec.toInt := by
    rw [← hdm]
    congr 1
    all_goals first
      | (simp only [ofNat_toNat_bv]; done)
      | (kaddr; simp only [Int64.reduceToInt, FrameF.off]; rw [hat.base.rsp]; bv_omega)
  have hm1 := hat.mem.setSlot .ws0 s.regs.rdx.toBitVec.toInt
  have hab1 := hat.base.rom.2.store h1 (Int.toBytes_length _ _) s.regs.rdx.toBitVec.toInt
  rw [← hdm'] at hm1 hab1
  clear hdm hdm'
  obtain ⟨F2, h2⟩ := (show MemAt E (setF b .ws0 s.regs.rdx.toBitVec.toInt) (Body E st w)
    { s with dmem := dm1 } from hm1).slot .code
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 5
  tactic =>
  rename_i x1 _ x2 _ x4 _ x5 _ x6 _
  have hL : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes FrameF.code.width
      (setF b FrameF.ws0 s.regs.rdx.toBitVec.toInt FrameF.code))) = BitVec.ofNat 64 st.longcode := by
    simp only [FrameF.width]
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, setF_ne _ _ (by decide)]; exact hat.scal.code
  have hx1 : x1 = BitVec.ofNat 32 (j - v) := by
    simp (config := { zetaDelta := true }) only [ofNat32_toNat, hrax, hrdi, ofNat_toNat_shr0,
      BitVec.setWidth_eq]
    exact Triv.ofNat32_sub' (by omega) (by omega)
  have hx2 : x2 = BitVec.ofNat 32 (j - v + 1) := by
    simp (config := { zetaDelta := true }) only [hx1]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have h6 : BitVec.setWidth 64 x6 = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (j - v + 1)) := by
    simp (config := { zetaDelta := true }) only [hx2, hL, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [Triv.setw64 (by omega), BitVec.add_comm, Triv.mash_bv hinv.code (by omega),
      Triv.setw64 (Nat.lt_of_lt_of_le (Triv.mash_lt _ _) (by decide))]
  clear_value x6 x5 x4 x2 x1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt dm1 _ 8 _ = dm2
  have hdm' : dm2 = Mem.storeInt dm1 (E.a + BitVec.ofNat 64 FrameF.code.off) FrameF.code.width
      (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (j - v + 1))).toInt := by
    rw [← hdm, h6]
    congr 1
    all_goals first
      | (simp only [ofNat_toNat_bv]; done)
      | (kaddr; simp only [Int64.reduceToInt, FrameF.off]; rw [hat.base.rsp]; bv_omega)
  have hm2 := (show MemAt E (setF b .ws0 s.regs.rdx.toBitVec.toInt) (Body E st w)
    { s with dmem := dm1 } from hm1).setSlot .code
      (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (j - v + 1))).toInt
  have hab2 := hab1.store h2 (Int.toBytes_length _ _)
      (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (j - v + 1))).toInt
  rw [← hdm'] at hm2 hab2
  clear hdm hdm'
  refine ckpt fun s3 hs3 => ?_
  have e3 : s3.regs.rsp = s.regs.rsp ∧ s3.df = s.df ∧ s3.rom = s.rom ∧ s3.dmem = dm2 ∧
      s3.regs.r15 = s.regs.r15 := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨er, edf, erom, edm, e15⟩ := e3
  have hsc : Scal (setF (setF b .ws0 s.regs.rdx.toBitVec.toInt) .code
      (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (j - v + 1))).toInt) (stN st v j) :=
    (hat.scal.set (st' := st) _ (by decide) rfl rfl rfl).setCode _
      rfl rfl rfl
  have hBody : Body E (stN st v j) w = Body E st w := rfl
  exact .done _ ⟨by first | trivial | rfl, At.mk' (by rw [er]; exact hat.base.rsp)
      (by rw [edf]; exact hat.base.df) (by rw [erom]; exact hat.base.rom.1)
      (by rw [edm]; exact hab2) ((hat.slots.set _ (by decide)).set _ (by decide)) hsc hat.act
      (by unfold MemAt; rw [edm, hBody]; exact hm2), e15⟩

end G

theorem naugraph_width8 (f : NaugraphF) : naugraphR.width f = 8 := by cases f <;> rfl

theorem MemAt.nb {n : Nat} {E : Env n} {b : FrameF → Int} {st : RefineSt n} {w : BitVec 64}
    {s : MachineData} (h : MemAt E b (Body E st w) s) (f : NaugraphF) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 (E.nb f)).At (naugraphR.addr f)) ⋆ F := by
  unfold MemAt Body BodyS Scratch WorkB at h
  have h' : s.dmem =⋆ naugraphR.At E.nb ⋆ ((frameR E.a).At b ⋆ (Above E ⋆
      (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl (arrInt st.lab) n ⋆
        (CellsAt 4 E.pp (arrInt st.ptn) n ⋆ (cell 4 E.pnc st.numcells ⋆ (cell 8 E.pact w.toInt ⋆
          (Owned (4 * n) E.pcnt ⋆ ((DynBlock 4 (E.nb .bucketSz) (E.nb .bucket) ⋆
            (DynBlock 4 (E.nb .workpermSz) (E.nb .workperm) ⋆
              DynBlock 8 (E.nb .worksetSz) (E.nb .workset))) ⋆ (Owned 4 E.pcode ⋆ E.Rest)))))))))) := by
    ecancel
  have := naugraphR.load h' f
  rw [naugraph_width8] at this
  exact ⟨_, this⟩

theorem nbA_workperm : naugraphR.addr .workperm = 0x4303b8#64 := by decide
theorem nbA_bucket : naugraphR.addr .bucket = 0x4303a8#64 := by decide

/-- The `rip`-relative operands of the setup (naugraph.c's `workperm`, `bucket`). -/
structure RipN (A : Nat → Int64) : Prop where
  r102 : (A 103 + 162326).toBitVec = 0x4303b8#64
  r105 : (A 106 + 162290).toBitVec = 0x4303a8#64

theorem ripN049 : RipN A049 := by
  unfold A049
  rw [chunk049_exe]
  constructor <;> decide +kernel

/-- A block proof with `RipN` in the dense program. -/
theorem liftN {F : (Nat → Int64) → MachineState → Prop} {s : MachineData} {k : Nat}
    (h : ∀ [WellFormedLayout refine1Prog], RipN (fun j => refine1Prog.toExecutable.addrOf j) →
      Eventually (step1 refine1Prog.toExecutable) (F fun j => refine1Prog.toExecutable.addrOf j)
        ⟨s, refine1Prog.toExecutable.addrOf k⟩) :
    Eventually (step1 denseProg.toExecutable) (F A049) ⟨s, A049 k⟩ := by
  have key : ∀ (q : Program), q = refine1Prog → ∀ [WellFormedLayout q],
      RipN (fun j => q.toExecutable.addrOf j) →
      Eventually (step1 q.toExecutable) (F fun j => q.toExecutable.addrOf j)
        ⟨s, q.toExecutable.addrOf k⟩ := by
    intro q hq; subst hq; intro _; exact h
  exact chunk049_eventually (@key chunk049 chunk049_eq chunk049_WF ripN049)

section G2
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 10000000 in
/-- `n > 0`; `workperm`, `bucket`; `cell1 = 0`, the `level` slot. -/
theorem blkS2 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (hrip : RipN fun j => refine1Prog.toExecutable.addrOf j)
    (hat : At E st w b s) (hlev : LevelR15 E s) (hn0 : 0 < n) (hn : n ≤ 64) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 108 ∧ ∃ b', At E st w b' t.data ∧
        BitVec.ofInt 32 (b' .level) = BitVec.ofNat 32 E.level ∧
        BitVec.ofInt 64 (b' .wperm) = E.wpp ∧ b' .ws0 = b .ws0 ∧
        t.data.regs.r14.toBitVec = E.bkp ∧ BitVec.ofInt 32 (b' .cell1) = BitVec.ofNat 32 0)
      ⟨s, refine1Prog.toExecutable.addrOf 99⟩ := by
  obtain ⟨bs, F1, hbl, hbv, h1⟩ := hat.mem.nArg
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    simp only [Int64.reduceToInt]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact hbl
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [hbv, BitVec.and_self, BitVec.ofInt_natCast,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32]
  clear_value vt; subst hvt
  clear h1
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hs : (BitVec.ofNat 32 n).msb = false := Track4.Fn.msb_ofNat32 (by omega)
  refine gen_status _ _ fun sf hsf => ?_
  have hcnd : (sf.sf != sf.of || sf.zf) = false := by
    rw [← hsf]; dsimp only; rw [hz, hs]; rfl
  clear hsf
  sym => kstep 1; tactic =>
  simp only [hcnd, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  have r102 := hrip.r102
  have r105 := hrip.r105
  obtain ⟨Fw, hw⟩ := hat.mem.nb .workperm
  obtain ⟨Fb, hb⟩ := hat.mem.nb .bucket
  obtain ⟨F3, h3⟩ := hat.mem.slot .cell1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hw ?_
    simp only [address_size, Track4.IO.rip_addr, r102]
    exact nbA_workperm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm1
  have hdm' : dm1 = Mem.storeInt s.dmem (E.a + BitVec.ofNat 64 FrameF.cell1.off) FrameF.cell1.width
      0 := by
    rw [← hdm]
    refine congrArg (fun x => Mem.storeInt s.dmem x 4 0) ?_
    kaddr; simp only [Int64.reduceToInt, FrameF.off]; rw [hat.base.rsp]; bv_omega
  have hm1 := hat.mem.setSlot .cell1 0
  have hab1 := hat.base.rom.2.store h3 (Int.toBytes_length _ _) 0
  rw [← hdm'] at hm1 hab1
  clear hdm hdm'
  have hm1' : MemAt E (setF b .cell1 0) (Body E st w) { s with dmem := dm1 } := hm1
  obtain ⟨F4, h4⟩ := hm1'.slot .level
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt dm1 _ 4 _ = dm2
  have hdm' : dm2 = Mem.storeInt dm1 (E.a + BitVec.ofNat 64 FrameF.level.off) FrameF.level.width
      (BitVec.ofNat 32 s.regs.r15.toNat).toInt := by
    rw [← hdm]
    refine congrArg (fun x => Mem.storeInt dm1 x 4 _) ?_
    kaddr; simp only [Int64.reduceToInt, FrameF.off]; rw [hat.base.rsp]; bv_omega
  have hm2 := hm1'.setSlot .level (BitVec.ofNat 32 s.regs.r15.toNat).toInt
  have hab2 := hab1.store h4 (Int.toBytes_length _ _) (BitVec.ofNat 32 s.regs.r15.toNat).toInt
  rw [← hdm'] at hm2 hab2
  clear hdm hdm'
  have hm2' : MemAt E (setF (setF b .cell1 0) .level (BitVec.ofNat 32 s.regs.r15.toNat).toInt)
      (Body E st w) { s with dmem := dm2 } := hm2
  obtain ⟨Fb2, hb2⟩ := hm2'.nb .bucket
  obtain ⟨F5, h5⟩ := hm2'.slot .wperm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hb2 ?_
    simp only [address_size, Track4.IO.rip_addr, r105]
    exact nbA_bucket
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h5 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt dm2 _ 8 _ = dm3
  have hv : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64
      (Int.ofBytes (Int.toBytes 8 (E.nb .workperm)))).toNat).toNat =
      BitVec.ofInt 64 (E.nb .workperm) := by
    rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq,
      Track4.ofInt_ofBytes_toBytes 64 8 rfl]
  rw [hv] at hdm
  have hdm' : dm3 = Mem.storeInt dm2 (E.a + BitVec.ofNat 64 FrameF.wperm.off) FrameF.wperm.width
      (BitVec.ofInt 64 (E.nb .workperm)).toInt := by
    rw [← hdm]
    refine congrArg (fun x => Mem.storeInt dm2 x 8 _) ?_
    kaddr; simp only [Int64.reduceToInt, FrameF.off]; rw [hat.base.rsp]; bv_omega
  have hm3 := hm2'.setSlot .wperm (BitVec.ofInt 64 (E.nb .workperm)).toInt
  have hab3 := hab2.store h5 (Int.toBytes_length _ _) (BitVec.ofInt 64 (E.nb .workperm)).toInt
  rw [← hdm'] at hm3 hab3
  clear hdm hdm' hv
  sym => kstep 1; tactic =>
  refine ckpt fun s3 hs3 => ?_
  have e3 : s3.regs.rsp = s.regs.rsp ∧ s3.df = s.df ∧ s3.rom = s.rom ∧ s3.dmem = dm3 := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl⟩
  have h14 : s3.regs.r14.toBitVec = E.bkp := by
    subst hs3
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (E.nb .bucket))) = _
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl]
  clear hs3
  obtain ⟨er, edf, erom, edm⟩ := e3
  refine .done _ ⟨by first | trivial | rfl, _, At.mk' (by rw [er]; exact hat.base.rsp)
      (by rw [edf]; exact hat.base.df) (by rw [erom]; exact hat.base.rom.1)
      (by rw [edm]; exact hab3)
      (((hat.slots.set (f := .cell1) _ (by decide)).set (f := .level) _ (by decide)).set
        (f := .wperm) _ (by decide))
      (((hat.scal.set (f := .cell1) _ (by decide) rfl rfl rfl).set (f := .level) _ (by decide)
        rfl rfl rfl).set (f := .wperm) _ (by decide) rfl rfl rfl) hat.act
      (by unfold MemAt; rw [edm]; exact hm3), ?_, ?_, ?_, h14, ?_⟩
  · rw [setF_ne _ _ (by decide), setF_self, BitVec.ofInt_toInt, ofNat32_toNat]; exact hlev
  · rw [setF_self, BitVec.ofInt_toInt]
  · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]
  · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self]; rfl

end G2

end Track4.Fn.Refine1
