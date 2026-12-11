import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.OmniSemantics

namespace NautyVerified.Standalone.Sweep
open Kraken.X64.Parser
variable {p : Program} [Kraken.WellFormedLayout p]

abbrev At (p : Program) [Kraken.WellFormedLayout p] (k : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 p.toExecutable) P ⟨s, p.toExecutable.addrOf k⟩

theorem branch {k dest : Nat} {label : String} {cc : CondCode} (s : MachineData) {P}
    (op : p[k]? = some (.instr (.regular .W64 .W64 (.jcc cc label))))
    (atLabel : p.findIdx? (·.isLabel label) = some dest)
    (go : At p (if cc.interp s.status then dest else k+1) s P) : At p k s P := by
  apply step_at op
  letI := p.toExecutable.labels
  change Kraken.Effects.All _ (if cc.interp s.status then
    .done ⟨s, Kraken.label! label⟩ else .done ⟨s, p.toExecutable.addrOf (k+1)⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf atLabel)]
  cases h : cc.interp s.status <;>
    simpa only [h, Bool.false_eq_true, ite_true, ite_false, Kraken.Effects.All, At] using go

theorem direct_call {k dest : Nat} {label : String} (s : MachineData)
    (op : p[k]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label label) .after_current_instruction))))))
    (atLabel : p.findIdx? (·.isLabel label) = some dest)
    (slot : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some v) :
    At p k s fun t => t.pc = p.toExecutable.addrOf dest ∧
      t.data.regs = {s.regs with rsp := s.regs.rsp - 8} ∧
      t.data.dmem = Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8
        (p.toExecutable.addrOf (k+1)).toBitVec.toInt := by
  obtain ⟨v, hv⟩ := slot
  apply eventually_of_interp op
  letI := p.toExecutable.labels
  have target : Kraken.label! label = p.toExecutable.addrOf dest :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf atLabel)
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!,
    Width.bytes, target, MachineData.store, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
  have present : Mem.loadInt s.dmem (s.regs.get64 .rsp - Width.W64.bytesv) 8 = some v := hv
  rw [present]
  simp only [Kraken.Effects.All, Int64.add_sub_cancel_left, Int64.ofBitVec_toBitVec]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl
end NautyVerified.Standalone.Sweep
