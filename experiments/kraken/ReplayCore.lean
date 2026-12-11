import Kraken.X64.OmniSemantics
import Cases

private def storeArray (mem : DataMem) (base : BitVec 64) (bytes : Nat) (xs : Array Nat) : DataMem :=
  xs.zipIdx.foldl (fun m (x, i) => m.storeInt (base + .ofNat 64 (bytes*i)) bytes x) mem

private def returnPC : Int64 := 0x700000
private def stack : UInt64 := 0x800008
private def graphBase : UInt64 := 0x100000
private def permBase : UInt64 := 0x200000

private def input (directed : Bool) (table : BitVec 64) (c : AutomCase) : MachineData := Id.run do
  let n := c.rows.size
  let m := (n + 63) / 64
  let mut words := #[]
  for row in c.rows do
    for w in [:m] do
      words := words.push (row.foldl (fun x i =>
        if i / 64 == w then x ||| (1 <<< (63 - i % 64)) else x) 0)
  let mem := (List.replicate 96 (0xa5 : UInt8)).At (stack.toBitVec - 96)
  let mem := Mem.storeInt mem stack.toBitVec 8 returnPC.toInt
  let mem := storeArray mem graphBase.toBitVec 8 words
  let mem := storeArray mem permBase.toBitVec 4 c.perm
  let mem := storeArray mem table 8 ((List.range 64).toArray.map (fun i => 1 <<< (63-i)))
  return { regs := { rdi := graphBase, rsi := permBase, rdx := if directed then 1 else 0, rcx := m.toUInt64, r8 := n.toUInt64,
                     rsp := stack, rbp := 11, rbx := 12, r12 := 13, r13 := 14, r14 := 15, r15 := 16 },
           dmem := mem }

private def replay (exe : Executable) (init : MachineData) (fuel : Nat) : Except String MachineState := do
  let some entry := exe.labels.label? "isautom" | throw "missing isautom"
  let mut s : MachineState := ⟨init, entry⟩
  for _ in [:fuel] do
    if s.pc == returnPC then return s
    s ← (exe.step s .done).run (hash s.data.regs)
  throw "caller exceeded the step bound"

/-- Execute through RET and check the caller-visible ABI frame and memory. -/
def checkedReplay (exe : Executable) (table : BitVec 64) (c : AutomCase) (directed := false) : IO UInt32 := do
  let t := input directed table c
  let .ok s := replay exe t 50000 | throw (IO.userError "Kraken execution failed")
  let r := s.data.regs
  unless r.rsp == stack + 8 && r.rbp == 11 && r.rbx == 12 && r.r12 == 13 &&
      r.r13 == 14 && r.r14 == 15 && r.r15 == 16 && !s.data.df do
    throw (IO.userError "callee failed to restore caller state")
  let restored := Mem.storeBytes s.data.dmem (stack.toBitVec - 96) (List.replicate 96 0xa5)
  unless restored == t.dmem do
    throw (IO.userError "callee changed caller-owned memory")
  return r.rax.toUInt32
