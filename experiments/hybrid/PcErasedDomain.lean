import LinkedPc
import PcErasure

namespace NautyVerified.Hybrid.PcAlignment

open CompCert4Lean Common.AST Foundation.Numbers.Rocq.Coq

def abstractErased : X86.Asm.instruction → Bool
  | .Plabel _ | .Pmovls_rr _ => true
  | _ => false

def erasedMask (f : FunctionMap) : List Bool :=
  f.cuts.toList.zipWith (· == ·) f.cuts.toList.tail

def targetMasks : List (Nat × List Bool) := externalTarget.prog_defs.filterMap fun (id, gd) =>
  match gd with
  | .Gfun (.Internal f) => some (posToNat id, f.fn_code.map abstractErased)
  | _ => none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- Check the erased positions against all 10,290 instructions of the actual
    target. Each true bit is a stuttering case covered by erased_step. -/
theorem linked_erased : linked.map (fun f => (f.id, erasedMask f)) = targetMasks := by
  decide +kernel

theorem abstractErased_spec (op : X86.Asm.instruction) :
    abstractErased op = true ↔ (∃ label, op = .Plabel label) ∨ (∃ rd, op = .Pmovls_rr rd) := by
  cases op <;> simp [abstractErased]

end NautyVerified.Hybrid.PcAlignment
