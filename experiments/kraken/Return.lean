import Frame

namespace KrakenPilot

private theorem resultBit (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData) (ok : Bool) :
    runAt b (if ok then 56 else 47) s fun st => st.pc = (exe b).addrOf 60 ∧
      st.data.regs = {s.regs with rax := if ok then 1 else 0} ∧ st.data.dmem = s.dmem ∧
      st.data.df = s.df := by
  cases b <;> cases ok <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> unfold runAt <;> (sym => kstep 2; tactic =>
    apply Eventually.done
    refine ⟨rfl, ?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}))

def popBase (b : Build) (sp : UInt64) : UInt64 := .ofBitVec (reserve b + sp.toBitVec)

private theorem release (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData) :
    runAt b 60 s fun st => st.pc = (exe b).addrOf 62 ∧
      st.data.regs = {s.regs with rsp := popBase b s.regs.rsp} ∧
      st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  cases b <;> unfold runAt <;> (sym => kstep 1; tactic =>
    apply Eventually.done
    refine ⟨rfl,?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq,popBase,reserve]
    rfl)

def popped (s : MachineData) (r : Reg64) (val : UInt64) : MachineData :=
  let regs := {s.regs with rsp := s.regs.rsp + 8}
  {s with regs := regs.set64 r val.toBitVec}

private theorem popNext (b : Build) [Kraken.WellFormedLayout (program b)] (k : Nat) (r : Reg64)
    (s : MachineData) (val : UInt64) (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (val.toNat : Int))
    (P : MachineState → Prop)
    (op : (program b)[k]? = some (.instr (.regular .W64 .W64 (.pop (.reg (.low r .W64))))))
    (go : runAt b (k+1) (popped s r val) P) : runAt b k s P := by
  apply step_at op
  change (Kraken.require_access .require_read_access _ 8 _).All _
  rw [Kraken.Effects.All_require_read_access]
  change Mem.loadInt s.dmem (s.regs.get64 .rsp) Width.W64.bytes = some (val.toNat : Int) at read
  rw [read]
  have cv : BitVec.ofInt 64 (val.toNat : Int) = val.toBitVec := by
    change BitVec.ofNat 64 val.toNat = val.toBitVec; simp
  simp only [cv, Kraken.Effects.All]
  exact go

def loadSaved (μ : DataMem) (sp : UInt64) (v : UInt64) :=
  Mem.loadInt μ sp.toBitVec 8 = some (v.toNat : Int)

def popSlots (μ : DataMem) (sp : UInt64) : List UInt64 → Prop
  | [] => True
  | v :: vs => loadSaved μ sp v ∧ popSlots μ (sp+8) vs

def stackReads (b : Build) (μ : DataMem) (sp : UInt64) (old : Reg64s) (ra : Int64) :=
  popSlots μ (popBase b sp) [old.rbx,old.r12,old.r13,old.r14,old.r15,old.rbp,.ofBitVec ra.toBitVec]

private theorem ret (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData) (ra : Int64)
    (read : loadSaved s.dmem s.regs.rsp (.ofBitVec ra.toBitVec)) :
    runAt b 68 s fun st => st.pc = ra ∧ st.data.regs = {s.regs with rsp := s.regs.rsp+8} ∧
      st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  have hr : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) := read
  cases b <;> unfold runAt <;> (sym => kstep 1; kstep 0; tactic =>
    apply Eventually.done
    exact ⟨by simp,rfl,rfl,rfl⟩)

structure Restored (before after : Reg64s) : Prop where
  bx : after.rbx = before.rbx
  bp : after.rbp = before.rbp
  r12 : after.r12 = before.r12
  r13 : after.r13 = before.r13
  r14 : after.r14 = before.r14
  r15 : after.r15 = before.r15

def afterPops (sp : UInt64) := sp + 8 + 8 + 8 + 8 + 8 + 8

private abbrev Pop := Reg64 × UInt64

private def popCode (b : Build) (k : Nat) : List Pop → Prop
  | [] => True
  | (r,_) :: rs => (program b)[k]? = some (.instr (.regular .W64 .W64 (.pop (.reg (.low r .W64))))) ∧
      r ≠ .rsp ∧ popCode b (k+1) rs

private def doPops (s : MachineData) (rs : List Pop) := rs.foldl (fun t (r,v) => popped t r v) s

private theorem executePops (b : Build) [Kraken.WellFormedLayout (program b)] (rs : List Pop)
    (k : Nat) (s : MachineData) (code : popCode b k rs)
    (read : popSlots s.dmem s.regs.rsp (rs.map Prod.snd)) (P : MachineState → Prop)
    (go : runAt b (k+rs.length) (doPops s rs) P) : runAt b k s P := by
  induction rs generalizing k s with
  | nil => exact go
  | cons head tail ih =>
    obtain ⟨r,v⟩ := head
    apply popNext b k r s v read.1 P code.1
    have sp : (popped s r v).regs.rsp = s.regs.rsp+8 := by
      have ne := code.2.1
      cases r <;> first | rfl | contradiction
    apply ih (k+1) _ code.2.2
    · rw [sp]; exact read.2
    · simpa only [doPops,List.foldl_cons,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using go

private def restorePlan (r : Reg64s) : List Pop :=
  [(.rbx,r.rbx),(.r12,r.r12),(.r13,r.r13),(.r14,r.r14),(.r15,r.r15),(.rbp,r.rbp)]

private theorem pops (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData) (old : Reg64s)
    (ra : Int64) (read : popSlots s.dmem s.regs.rsp
      [old.rbx,old.r12,old.r13,old.r14,old.r15,old.rbp,.ofBitVec ra.toBitVec]) :
    runAt b 62 s fun st => st.pc = ra ∧ Restored old st.data.regs ∧
      st.data.regs.rax = s.regs.rax ∧ st.data.regs.rsp = afterPops s.regs.rsp + 8 ∧
      st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  let t := doPops s (restorePlan old)
  have regs : t.regs = {s.regs with
      rbx := old.rbx, rbp := old.rbp, r12 := old.r12, r13 := old.r13,
      r14 := old.r14, r15 := old.r15, rsp := afterPops s.regs.rsp} := by
    simp only [t,doPops,restorePlan,List.foldl_cons,List.foldl_nil,popped,Reg64s.set64,
      UInt64.ofBitVec_toBitVec,afterPops]
  have mt : t.dmem = s.dmem := by simp only [t,doPops,restorePlan,List.foldl_cons,List.foldl_nil,popped]
  have dt : t.df = s.df := by simp only [t,doPops,restorePlan,List.foldl_cons,List.foldl_nil,popped]
  apply executePops b (restorePlan old) 62 s (by cases b <;> simp (config := {decide := true}) only [restorePlan,popCode,ne_eq,not_false_eq_true,true_and] <;> repeat' constructor)
  · exact ⟨read.1,read.2.1,read.2.2.1,read.2.2.2.1,read.2.2.2.2.1,read.2.2.2.2.2.1,trivial⟩
  · refine eventually_weaken _ _ _ _ ?_ (ret b t ra (by rw [mt,regs]; exact read.2.2.2.2.2.2.1))
    rintro ⟨z,pc⟩ ⟨rfl,rz,mz,dz⟩
    dsimp only at *
    rw [rz,regs]
    exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,mz.trans mt,dz.trans dt⟩

theorem returnFrame (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData) (old : Reg64s)
    (ra : Int64) (read : stackReads b s.dmem s.regs.rsp old ra) :
    runAt b 60 s fun st => st.pc = ra ∧ Restored old st.data.regs ∧ st.data.regs.rax = s.regs.rax ∧
      st.data.regs.rsp = afterPops (popBase b s.regs.rsp) + 8 ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  refine eventually_trans _ _ _ _ (release b s) ?_
  rintro ⟨u,pc⟩ ⟨rfl,ru,mu,du⟩
  dsimp only at *
  refine eventually_weaken _ _ _ _ ?_ (pops b u old ra (by rw [mu,ru]; exact read))
  rintro ⟨z,pc⟩ ⟨rfl,saved,rz,sp,mz,dz⟩
  dsimp only at *
  exact ⟨rfl,saved,by rw [rz,ru],by rw [sp,ru],mz.trans mu,dz.trans du⟩

theorem leave (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData) (old : Reg64s)
    (ra : Int64) (ok : Bool) (read : stackReads b s.dmem s.regs.rsp old ra) :
    runAt b (if ok then 56 else 47) s fun st => st.pc = ra ∧ Restored old st.data.regs ∧
      st.data.regs.rax = (if ok then 1 else 0) ∧
      st.data.regs.rsp = afterPops (popBase b s.regs.rsp) + 8 ∧
      st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  refine eventually_trans _ _ _ _ (resultBit b s ok) ?_
  rintro ⟨t,pc⟩ ⟨rfl,rt,mt,dt⟩
  dsimp only at *
  refine eventually_weaken _ _ _ _ ?_ (returnFrame b t old ra (by rw [mt,rt]; exact read))
  rintro ⟨z,pc⟩ ⟨rfl,saved,val,sp,mz,dz⟩
  dsimp only at *
  exact ⟨rfl,saved,by rw [val,rt],by rw [sp,rt],mz.trans mt,dz.trans dt⟩

#print axioms leave

end KrakenPilot
