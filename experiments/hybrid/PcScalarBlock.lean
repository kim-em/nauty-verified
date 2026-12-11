import PcScalarImage

namespace NautyVerified.Hybrid.PcScalar.Dispatch

open CompCert4Lean Common.Values Common.Globalenvs Foundation.Numbers.Rocq.Coq

/-- Run exactly n mapped instructions, declining any fetch outside the image. -/
def run (control : UInt32) : Nat → MachineState → Option MachineState
  | 0, s => some s
  | n+1, s => do
    let row ← linkedRows.find? (fun r => r.pc == s.pc)
    let t ← row.run control s.data
    run control n t

theorem run_steps (control : UInt32) (base : Executable) (n : Nat) (s t : MachineState)
    (ok : run control n s = some t) :
    Eventually (step linkedRows control base) (fun last => last = t) s := by
  induction n generalizing s with
  | zero =>
    cases ok
    exact .done _ rfl
  | succ n ih =>
    simp only [run, Option.bind_eq_bind] at ok
    cases fetch : linkedRows.find? (fun r => r.pc == s.pc) <;> simp [fetch] at ok
    rename_i row
    cases atRow : row.run control s.data <;> simp [atRow] at ok
    rename_i mid
    refine .step s (fun x => x = mid) ?_ ?_
    · simp only [step, fetch]
      exact ⟨mid, atRow, rfl⟩
    · rintro _ rfl
      exact ih _ ok

/-- A writable stats field, the linked global pointer to it, and the linked 1e10 constant. -/
private def init (mantissa factor : Nat) : MachineState :=
  let stats := 0x100000#64
  let mem := Mem.storeInt (Mem.storeInt (Mem.storeInt ∅ stats 8 mantissa) 0x40f9a8#64 8 stats.toNat)
    0x40c018#64 8 4756540486875873280
  let s : MachineData := {dmem := mem, regs := {r10 := 0x100000, r14 := UInt64.ofNat factor}}
  ⟨s, entry⟩

private def outcome (n mantissa factor : Nat) : Option (Int64 × _root_.Int) := do
  let last ← run 0x1f80 n (init mantissa factor)
  return (last.pc, ← Mem.loadInt last.data.dmem 0x100000#64 8)

-- Execute both complete paths. The second input reproduces the observed division.
run_cmd do
  unless outcome 8 4607182418800017408 2 == some (exitSmall, 4611686018427387904) do
    throwError "group-size JB path failed"
  unless outcome 14 4753323511810883584 14 == some (exitScaled, 4621097319551797357) do
    throwError "group-size scaled path failed"

end NautyVerified.Hybrid.PcScalar.Dispatch
