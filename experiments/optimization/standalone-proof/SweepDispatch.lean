import SweepMachine
namespace NautyVerified.Standalone.Sweep
open Kraken.X64.Parser
set_option maxRecDepth 100000
set_option maxHeartbeats 0
variable {p : Program} [Kraken.WellFormedLayout p]

/-- Extract the branch symbol at the given linked directive. Local label
    spellings can change when the linker relocates the assembly region. -/
def labelAt (p : Program) (k : Nat) : String :=
  match p[k]? with
  | some (.label name) => name
  | _ => ""

structure DispatchCode (p : Program) : Prop where
  op604 : p[604]? = some (.label (labelAt p 604))
  op605 : p[605]? = some ⸨dir| movl $1, %ecx ⸩
  op606 : p[606]? = some (.instr (.regular .W64 .W64
    (.jmp (.rel (.sub (.label (labelAt p 609)) .after_current_instruction)))))
  op607 : p[607]? = some (.label (labelAt p 607))
  op608 : p[608]? = some ⸨dir| xorl %ecx, %ecx ⸩
  label609 : p.findIdx? (·.isLabel (labelAt p 609)) = some 609
  label604 : p.findIdx? (·.isLabel (labelAt p 604)) = some 604
  label607 : p.findIdx? (·.isLabel (labelAt p 607)) = some 607
  op776 : p[776]? = some (.label (labelAt p 776))
  op777 : p[777]? = some ⸨dir| movq %r12, %rdi ⸩
  op778 : p[778]? = some ⸨dir| movl 8(%r13), %esi ⸩
  op779 : p[779]? = some ⸨dir| incl %esi ⸩
  op780 : p[780]? = some ⸨dir| movl 12(%r13), %edx ⸩
  op781 : p[781]? = some ⸨dir| incl %edx ⸩
  op782 : p[782]? = some ⸨dir| cmpl $0, 16(%r13) ⸩
  op783 : p[783]? = some (.instr (.regular .W64 .W64 (.jcc .e (labelAt p 789))))
  op784 : p[784]? = some ⸨dir| movl 32(%r13), %eax ⸩
  op785 : p[785]? = some ⸨dir| cmpl 36(%r13), %eax ⸩
  op786 : p[786]? = some (.instr (.regular .W64 .W64 (.jcc .ne (labelAt p 789))))
  op787 : p[787]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label (labelAt p 604)) .after_current_instruction)))))
  op788 : p[788]? = some (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label (labelAt p 791)) .after_current_instruction)))))
  label789 : p.findIdx? (·.isLabel (labelAt p 789)) = some 789
  op789 : p[789]? = some (.label (labelAt p 789))
  op790 : p[790]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label (labelAt p 607)) .after_current_instruction)))))
  op791 : p[791]? = some (.label (labelAt p 791))
  op792 : p[792]? = some ⸨dir| movl %eax, 52(%r13) ⸩
  label791 : p.findIdx? (·.isLabel (labelAt p 791)) = some 791
  op809 : p[809]? = some (.label (labelAt p 809))
  op810 : p[810]? = some ⸨dir| movl 52(%r13), %eax ⸩
  op811 : p[811]? = some ⸨dir| cmpl 8(%r13), %eax ⸩
  op812 : p[812]? = some (.instr (.regular .W64 .W64 (.jcc .l (labelAt p 840))))
  op840 : p[840]? = some (.label (labelAt p 840))
  op841 : p[841]? = some ⸨dir| leaq -16(%rbp), %rsp ⸩
  op842 : p[842]? = some ⸨dir| popq %r13 ⸩
  op843 : p[843]? = some ⸨dir| popq %r12 ⸩
  op844 : p[844]? = some ⸨dir| popq %rbp ⸩
  op845 : p[845]? = some ⸨dir| retq ⸩
  label840 : p.findIdx? (·.isLabel (labelAt p 840)) = some 840


local macro "read_frame" h:Lean.Parser.Tactic.rwRule : tactic => `(tactic|
  (simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
    BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, Int64.reduceToInt,
    BitVec.ofInt_ofNat, BitVec.add_zero, MachineData.load, Kraken.Effects.All_require_read_access,
    show BitVec.ofInt 64 0 = 0#64 by rfl]
   rw [$h]
   simp only [Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat]))

theorem args (c : DispatchCode p) (s : MachineData) (level cells : BitVec 32)
    (rl : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 8#64) 4 = some (level.toNat : Int))
    (rc : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 12#64) 4 = some (cells.toNat : Int)) :
    At p 776 s fun t => t.pc = p.toExecutable.addrOf 782 ∧
      t.data.regs = {s.regs with rdi := s.regs.r12, rsi := .ofBitVec ((level+1).setWidth 64), rdx := .ofBitVec ((cells+1).setWidth 64)} ∧ t.data.dmem = s.dmem := by
  apply step_at c.op776
  apply step_at c.op777
  apply step_at c.op778
  sym => kstep 0; tactic =>
    read_frame rl
    apply step_at c.op779
    apply step_at c.op780
    sym => kstep 0; tactic =>
      read_frame rc
      apply step_at c.op781
      sym => kstep 0; tactic =>
        apply Eventually.done
        refine ⟨rfl, ?_, rfl⟩
        simp (config := {zetaDelta := true})
        have h := cells.isLt
        simp [Nat.mod_eq_of_lt (show cells.toNat < 18446744073709551616 by omega)]

private def enter (p : Program) [Kraken.WellFormedLayout p] (k : Nat) (s : MachineData) (dest : Nat)
    (t : MachineState) : Prop :=
  t.pc = p.toExecutable.addrOf dest ∧ t.data.regs.rsp = s.regs.rsp - 8 ∧
  t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdx = s.regs.rdx ∧
  t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
  t.data.dmem = Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8
    (p.toExecutable.addrOf (k+1)).toBitVec.toInt

private theorem call_first (c : DispatchCode p) (s : MachineData)
    (slot : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some v) :
    At p 787 s (enter p 787 s 604) := by
  apply eventually_trans _ _ _ _ (direct_call s c.op787 c.label604 slot)
  rintro t ⟨pc, regs, mem⟩
  apply Eventually.done
  simp [enter, pc, regs, mem]

private theorem call_other (c : DispatchCode p) (s : MachineData)
    (slot : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some v) :
    At p 789 s (enter p 790 s 607) := by
  apply step_at c.op789
  apply eventually_trans _ _ _ _ (direct_call s c.op790 c.label607 slot)
  rintro t ⟨pc, regs, mem⟩
  apply Eventually.done
  simp [enter, pc, regs, mem]

private theorem vertex_test (c : DispatchCode p) (s : MachineData) (tv tv1 : BitVec 32)
    (rv : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 32#64) 4 = some (tv.toNat : Int))
    (rv1 : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 36#64) 4 = some (tv1.toNat : Int))
    (slot : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some v) :
    At p 784 s (if tv = tv1 then enter p 787 s 604 else enter p 790 s 607) := by
  apply step_at c.op784
  sym => kstep 0; tactic =>
    read_frame rv
    apply step_at c.op785
    sym => kstep 0; tactic =>
      read_frame rv1
      apply branch _ c.op786 c.label789
      by_cases eq : tv = tv1
      · simp (config := {zetaDelta := true}) [CondCode.interp, eq]
        apply call_first c
        exact slot
      · have ne : tv - tv1 ≠ 0#32 := by bv_decide
        simp (config := {zetaDelta := true}) [CondCode.interp, eq, ne]
        apply call_other c
        exact slot

private theorem select_child (c : DispatchCode p) (s : MachineData) (first : Bool) (tv tv1 : BitVec 32)
    (rf : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 16#64) 4 = some (if first then 1 else 0))
    (rv : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 32#64) 4 = some (tv.toNat : Int))
    (rv1 : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 36#64) 4 = some (tv1.toNat : Int))
    (slot : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some v) :
    At p 782 s (if first && tv == tv1 then enter p 787 s 604 else enter p 790 s 607) := by
  apply step_at c.op782
  sym => kstep 0; tactic =>
    read_frame rf
    apply branch _ c.op783 c.label789
    cases first
    · simp (config := {zetaDelta := true}) [CondCode.interp]
      apply call_other c
      exact slot
    · simp (config := {zetaDelta := true}) [CondCode.interp]
      apply vertex_test c <;> assumption

structure FrameImage (s : MachineData) (first : Bool) (level cells tv tv1 : Nat) : Prop where
  levelRead : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 8#64) 4 = some (level : Int)
  cellsRead : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 12#64) 4 = some (cells : Int)
  firstRead : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 16#64) 4 = some (if first then 1 else 0)
  vertexRead : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 32#64) 4 = some (tv : Int)
  firstVertexRead : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 36#64) 4 = some (tv1 : Int)
  returnSlot : ∃ old, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some old

private theorem widen_inc (x : Nat) (h : x + 1 < 2^32) :
    UInt64.ofBitVec (((BitVec.ofNat 32 x) + 1).setWidth 64) = UInt64.ofNat (x+1) := by
  apply UInt64.toBitVec_inj.mp
  change ((BitVec.ofNat 32 x + BitVec.ofNat 32 1).setWidth 64) = BitVec.ofNat 64 (x+1)
  rw [← BitVec.ofNat_add]
  exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) h

/-- The two linked child calls implement the guard and successor arguments of
    HexGraphIso's sweep. The complete post-call memory includes the pushed PC. -/
theorem dispatch (c : DispatchCode p) (s : MachineData) (first : Bool) (level cells tv tv1 : Nat)
    (frame : FrameImage s first level cells tv tv1) (hl : level+1 < 2^32)
    (hc : cells+1 < 2^32) (hv : tv < 2^32) (hv1 : tv1 < 2^32) :
    let firstChild := first && tv == tv1
    At p 776 s fun t =>
      t.pc = p.toExecutable.addrOf (if firstChild then 604 else 607) ∧
      t.data.regs.rsp = s.regs.rsp - 8 ∧ t.data.regs.rdi = s.regs.r12 ∧
      t.data.regs.rsi = .ofNat (level+1) ∧ t.data.regs.rdx = .ofNat (cells+1) ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.dmem = Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8
        (p.toExecutable.addrOf (if firstChild then 788 else 791)).toBitVec.toInt := by
  have lo : level < 2^32 := by omega
  have co : cells < 2^32 := by omega
  apply eventually_trans _ _ _ _ (args c s (.ofNat 32 level) (.ofNat 32 cells)
    (by simpa [Nat.mod_eq_of_lt lo] using frame.levelRead)
    (by simpa [Nat.mod_eq_of_lt co] using frame.cellsRead))
  rintro ⟨next, pc⟩ ⟨hpc, regs, mem⟩
  change pc = _ at hpc
  dsimp only at regs mem
  subst pc
  apply eventually_trans _ _ _ _ (select_child c next first (.ofNat 32 tv) (.ofNat 32 tv1)
    (by simpa [regs, mem] using frame.firstRead)
    (by simpa [regs, mem, Nat.mod_eq_of_lt hv] using frame.vertexRead)
    (by simpa [regs, mem, Nat.mod_eq_of_lt hv1] using frame.firstVertexRead)
    (by simpa [regs, mem] using frame.returnSlot))
  intro t h
  apply Eventually.done
  have eq : (BitVec.ofNat 32 tv == BitVec.ofNat 32 tv1) = (tv == tv1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv1]
  rw [eq] at h
  cases e : first && tv == tv1 <;>
    simpa only [enter, e, Bool.false_eq_true, ite_false, ite_true, regs, mem, widen_inc _ hl, widen_inc _ hc] using h

private theorem signedNat (v : Nat) (h : v < 2^31) : (BitVec.ofNat 32 v).toInt = (v : Int) := by
  rw [← BitVec.ofInt_natCast]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)


/-- JL agrees with the strict natural-number unwind test on the representable
    return targets of dense search. The false branch falls through to recovery. -/
theorem backjump (c : DispatchCode p) (s : MachineData) (value level : Nat)
    (rv : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 52#64) 4 = some (value : Int))
    (rl : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 8#64) 4 = some (level : Int))
    (vb : value < 2^31) (lb : level < 2^31) :
    At p 809 s fun t => t.pc = p.toExecutable.addrOf (if value < level then 840 else 813) ∧
      t.data.regs = {s.regs with rax := .ofNat value} ∧ t.data.dmem = s.dmem := by
  apply step_at c.op809
  apply step_at c.op810
  sym => kstep 0; tactic =>
    read_frame rv
    apply step_at c.op811
    sym => kstep 0; tactic =>
      read_frame rl
      apply branch _ c.op812 c.label840
      apply Eventually.done
      refine ⟨?_, ?_, rfl⟩
      · have diff : ((value : Int) - level).bmod 4294967296 = value - (level : Int) :=
          Int.bmod_eq_of_le (by omega) (by omega)
        have d : (BitVec.ofNat 32 value - BitVec.ofNat 32 level).toInt = value - (level : Int) := by
          rw [BitVec.toInt_sub, signedNat _ vb, signedNat _ lb]
          exact diff
        have sign : (BitVec.ofNat 32 value - BitVec.ofNat 32 level).msb = decide (value < level) := by
          rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero, d]
          have iff : (value : Int) - level < 0 ↔ value < level := by omega
          simp only [iff]
        simp (config := {zetaDelta := true}) [CondCode.interp, sign, signedNat _ vb,
          signedNat _ lb, diff]
      · simp (config := {zetaDelta := true})
        apply UInt64.toBitVec_inj.mp
        change (BitVec.ofNat 32 value).setWidth 64 = BitVec.ofNat 64 value
        exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)

/-- After a first child returns, its saved continuation jumps past the other
    call. The other child returns directly to the same parent instruction. -/
theorem child_continuation (c : DispatchCode p) (s : MachineData) (firstChild : Bool) :
    At p (if firstChild then 788 else 791) s fun t =>
      t.pc = p.toExecutable.addrOf 791 ∧ t.data = s := by
  cases firstChild
  · exact Eventually.done _ ⟨rfl, rfl⟩
  · apply eventually_of_interp c.op788
    letI := p.toExecutable.labels
    have target : Kraken.label! (labelAt p 791) = p.toExecutable.addrOf 791 :=
      Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf c.label791)
    simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!,
      target, Kraken.Effects.All, Int64.add_sub_cancel_left, Int64.ofBitVec_toBitVec, and_self]

structure SavedFrame (s : MachineData) (r13 r12 rbp : UInt64) (ra : Int64) : Prop where
  savedNode : Mem.loadInt s.dmem (s.regs.rbp.toBitVec - 16#64) 8 = some (r13.toNat : Int)
  savedContext : Mem.loadInt s.dmem (s.regs.rbp.toBitVec - 8#64) 8 = some (r12.toNat : Int)
  savedBase : Mem.loadInt s.dmem s.regs.rbp.toBitVec 8 = some (rbp.toNat : Int)
  savedPC : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + 8#64) 8 = some (ra.toBitVec.toNat : Int)


private theorem stack_restore (c : DispatchCode p) (s : MachineData) {P}
    (go : At p 842 {s with regs := {s.regs with rsp := s.regs.rbp - 16}} P) :
    At p 840 s P := by
  apply step_at c.op840
  apply step_at c.op841
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, Int64.reduceToInt, BitVec.ofInt_ofNat,
      BitVec.add_zero,
      show BitVec.ofInt 64 (-16 : Int) = -16#64 by rfl, ← BitVec.sub_eq_add_neg]
    exact go

private theorem pop_r13 (c : DispatchCode p) (s : MachineData) (v : UInt64) {P}
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (v.toNat : Int))
    (go : At p 843 {s with regs := {s.regs with r13 := v, rsp := s.regs.rsp + 8}} P) :
    At p 842 s P := by
  apply step_at c.op842
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load, Kraken.Effects.All_require_read_access,
      Width.bytes, read, Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_uInt64ToNat,
      Width.bits]
    exact go

private theorem pop_r12 (c : DispatchCode p) (s : MachineData) (v : UInt64) {P}
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (v.toNat : Int))
    (go : At p 844 {s with regs := {s.regs with r12 := v, rsp := s.regs.rsp + 8}} P) :
    At p 843 s P := by
  apply step_at c.op843
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load, Kraken.Effects.All_require_read_access,
      Width.bytes, read, Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_uInt64ToNat,
      Width.bits]
    exact go

private theorem pop_rbp (c : DispatchCode p) (s : MachineData) (v : UInt64) {P}
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (v.toNat : Int))
    (go : At p 845 {s with regs := {s.regs with rbp := v, rsp := s.regs.rsp + 8}} P) :
    At p 844 s P := by
  apply step_at c.op844
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load, Kraken.Effects.All_require_read_access,
      Width.bytes, read, Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_uInt64ToNat,
      Width.bits]
    exact go

private theorem ret (c : DispatchCode p) (s : MachineData) (ra : Int64)
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At p 845 s fun t => t.pc = ra ∧ t.data.regs = {s.regs with rsp := s.regs.rsp + 8} ∧
        t.data.dmem = s.dmem := by
  apply step_at c.op845
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load, Kraken.Effects.All_require_read_access,
      Width.bytes, read, Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      Width.bits, BitVec.setWidth_eq]
    exact Eventually.done _ ⟨by simp, rfl, rfl⟩


/-- The common node epilogue restores the three saved registers and returns
    through the caller's original stack slot. -/
theorem leave (c : DispatchCode p) (s : MachineData) (r13 r12 rbp : UInt64) (ra : Int64)
    (frame : SavedFrame s r13 r12 rbp ra) :
    At p 840 s fun t => t.pc = ra ∧ t.data.regs =
      {s.regs with r13 := r13, r12 := r12, rbp := rbp, rsp := s.regs.rbp + 16} ∧
      t.data.dmem = s.dmem := by
  have sp1 : s.regs.rbp - 16 + 8 = s.regs.rbp - 8 := by bv_decide
  have sp2 : s.regs.rbp - 8 + 8 = s.regs.rbp := by bv_decide
  have sp4 : s.regs.rbp + 8 + 8 = s.regs.rbp + 16 := by bv_decide
  apply stack_restore c
  apply pop_r13 c _ r13
  · exact frame.savedNode
  apply pop_r12 c _ r12
  · simpa [sp1] using frame.savedContext
  apply pop_rbp c _ rbp
  · simpa only [sp1, sp2] using frame.savedBase
  let finalData : MachineData := {s with regs := {s.regs with
    r13 := r13, r12 := r12, rbp := rbp, rsp := s.regs.rbp + 8}}
  have hr := ret c finalData ra (by exact frame.savedPC)
  simp only [sp1, sp2]
  apply eventually_trans _ _ _ _ hr
  rintro t ⟨pc, regs, mem⟩
  apply Eventually.done
  exact ⟨pc, by simpa only [finalData, sp4] using regs, mem⟩


theorem save_child_target (c : DispatchCode p) (s : MachineData) (target : Nat) (tb : target < 2^31)
    (arg : s.regs.rax = UInt64.ofNat target)
    (slot : ∃ old, Mem.loadInt s.dmem (s.regs.r13.toBitVec + 52#64) 4 = some old) :
    At p 791 s fun t => t.pc = p.toExecutable.addrOf 793 ∧ t.data.regs = s.regs ∧
      t.data.dmem = Mem.storeInt s.dmem (s.regs.r13.toBitVec + 52#64) 4 (target : Int) := by
  obtain ⟨old, slot⟩ := slot
  apply step_at c.op791
  apply step_at c.op792
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, Int64.reduceToInt,
      BitVec.ofInt_ofNat, BitVec.add_zero, MachineData.store, Kraken.Effects.All_require_write_access]
    rw [slot]
    simp only [Kraken.Effects.All]
    apply Eventually.done
    refine ⟨rfl, rfl, ?_⟩
    have small : target < 18446744073709551616 := by omega
    simp (config := {zetaDelta := true}) [arg, signedNat _ tb, Nat.mod_eq_of_lt small]

/-- The first and other entries join at the common prologue, with the first
    flag in ECX and all other registers and memory preserved. -/
theorem node_mode (c : DispatchCode p) (s : MachineData) (firstChild : Bool) :
    At p (if firstChild then 604 else 607) s fun t => t.pc = p.toExecutable.addrOf 609 ∧
      t.data.regs = {s.regs with rcx := if firstChild then 1 else 0} ∧
      t.data.dmem = s.dmem := by
  cases firstChild
  · apply step_at c.op607
    apply step_at c.op608
    sym => kstep 0; tactic =>
      apply Eventually.done
      refine ⟨rfl, ?_, rfl⟩
      simp (config := {zetaDelta := true})
  · apply step_at c.op604
    apply step_at c.op605
    apply step_at c.op606
    letI := p.toExecutable.labels
    have target : Kraken.label! (labelAt p 609) = p.toExecutable.addrOf 609 :=
      Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf c.label609)
    simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
      ConstExpr.interp!, target, Kraken.Effects.All, Int64.add_sub_cancel_left, Int64.ofBitVec_toBitVec]
    exact Eventually.done _ ⟨rfl, rfl, rfl⟩
end NautyVerified.Standalone.Sweep
