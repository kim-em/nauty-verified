import AutomRows

namespace NautyVerified.Standalone
open Autom
variable [Kraken.WellFormedLayout automProgram]

def pushed (s : MachineData) (r : Reg64) : MachineData :=
  let sp := s.regs.rsp.toBitVec - 8
  {s with regs := {s.regs with rsp := UInt64.ofBitVec sp},
          dmem := Mem.storeInt s.dmem sp 8 (s.regs.get64 r).toInt}

def canPush (s : MachineData) := (Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome = true

private theorem pushNext (k : Nat) (r : Reg64)
    (s : MachineData) (mapped : canPush s) (P : MachineState → Prop)
    (op : automProgram[k]? = some (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low r .W64)))))))
    (go : AutomAt (k+1) (pushed s r) P) : AutomAt k s P := by
  apply step_at op
  change (Kraken.require_access .require_write_access _ 8 _).All _
  rw [Kraken.Effects.All_require_write_access]
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp mapped
  change Mem.loadInt s.dmem (s.regs.get64 .rsp - Width.W64.bytesv) Width.W64.bytes = some v at h
  rw [h]
  have eq : s.regs.get (.low r .W64) = s.regs.get64 r := by
    simp [Reg64s.get, Reg.offset, Reg.base, BitVec.drop, BitVec.take]
  simp only [eq, Kraken.Effects.All]
  exact go

def popped (s : MachineData) (r : Reg64) (val : UInt64) : MachineData :=
  let regs := {s.regs with rsp := s.regs.rsp + 8}
  {s with regs := regs.set64 r val.toBitVec}

private theorem popNext (k : Nat) (r : Reg64)
    (s : MachineData) (val : UInt64) (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (val.toNat : Int))
    (P : MachineState → Prop)
    (op : automProgram[k]? = some (.instr (.regular .W64 .W64 (.pop (.reg (.low r .W64))))))
    (go : AutomAt (k+1) (popped s r val) P) : AutomAt k s P := by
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


def savedState (s : MachineData) := [.rbx,.r12,.r13,.r14].foldl pushed s

def stackRoom (s : MachineData) := canPush s ∧ canPush (pushed s .rbx) ∧
  canPush (pushed (pushed s .rbx) .r12) ∧ canPush (pushed (pushed (pushed s .rbx) .r12) .r13)

def low32 (r : UInt64) := UInt64.ofBitVec ((r.toBitVec.setWidth 32).setWidth 64)

def startedRegs (s : MachineData) := {(savedState s).regs with
  r12 := low32 s.regs.rcx
  r13 := low32 s.regs.rdx
  r14 := low32 s.regs.r8
  r9 := s.regs.rdi
  rbx := 0}

theorem autom_enter (s : MachineData) (room : stackRoom s) :
    AutomAt 1 s fun t => t.pc = automExe.addrOf 10 ∧
      t.data.regs = startedRegs s ∧ t.data.dmem = (savedState s).dmem := by
  apply pushNext 1 .rbx s room.1 _ rfl
  apply pushNext 2 .r12 _ room.2.1 _ rfl
  apply pushNext 3 .r13 _ room.2.2.1 _ rfl
  apply pushNext 4 .r14 _ room.2.2.2 _ rfl
  unfold AutomAt
  sym => kstep 5; tactic =>
    apply Eventually.done
    refine ⟨rfl,?_,rfl⟩
    simp (config := {zetaDelta := true}) only [savedState,List.foldl_cons,List.foldl_nil,
      pushed,Reg64s.get64,startedRegs, low32,Nat.shiftRight_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq,
      BitVec.xor_self]
    rfl

def restoreSlots (mem : DataMem) (sp : UInt64) (r : Reg64s) (ra : Int64) :=
  popSlots mem sp [r.r14,r.r13,r.r12,r.rbx,.ofBitVec ra.toBitVec]

theorem autom_result (s : MachineData) (pass : Bool) :
    AutomAt (if pass then 59 else 62) s fun t => t.pc = automExe.addrOf 63 ∧
      t.data.regs = {s.regs with rax := if pass then 1 else 0} ∧ t.data.dmem = s.dmem := by
  cases pass <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · unfold AutomAt
    sym => kstep 1; tactic =>
      apply Eventually.done
      exact ⟨rfl,by simp (config := {zetaDelta := true}),rfl⟩
  · unfold AutomAt
    sym => kstep 2; tactic =>
      apply Eventually.done
      exact ⟨rfl,rfl,rfl⟩

def returnedRegs (s : MachineData) (old : Reg64s) :=
  {s.regs with
    r14 := old.r14,r13 := old.r13,r12 := old.r12,rbx := old.rbx,
    rsp := s.regs.rsp + 8 + 8 + 8 + 8 + 8}

theorem autom_leave (s : MachineData) (old : Reg64s) (ra : Int64)
    (read : restoreSlots s.dmem s.regs.rsp old ra) :
    AutomAt 64 s fun t => t.pc = ra ∧ t.data.regs = returnedRegs s old ∧ t.data.dmem = s.dmem := by
  let a := popped s .r14 old.r14
  let b := popped a .r13 old.r13
  let c := popped b .r12 old.r12
  apply popNext 64 .r14 s old.r14 read.1 _ rfl
  apply popNext 65 .r13 a old.r13 read.2.1 _ rfl
  apply popNext 66 .r12 b old.r12 read.2.2.1 _ rfl
  apply popNext 67 .rbx c old.rbx read.2.2.2.1 _ rfl
  let t := popped (popped (popped (popped s .r14 old.r14) .r13 old.r13) .r12 old.r12) .rbx old.rbx
  change AutomAt 68 t _
  have ret : Mem.loadInt t.dmem t.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) := read.2.2.2.2.1
  unfold AutomAt
  sym => kstep 1; tactic =>
    autom_access
    rw [ret]
    simp only [Kraken.Effects.All]
    exact Eventually.done _ ⟨by simp,rfl,rfl⟩

end NautyVerified.Standalone
