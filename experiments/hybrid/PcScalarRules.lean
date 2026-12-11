import PcScalarDispatch
import ExternalTarget

namespace NautyVerified.Hybrid.PcScalar.Dispatch

open CompCert4Lean Common.Values Common.Events

/-- The extended COMISD followed by JB tests precisely CompCert's integer CF,
    including the unordered case. Retaining a successor PC preserves these flags. -/
theorem compare_below (a b : BitVec 64) (rs : X86.Asm.regset) :
    X86.Asm.eval_testcond .Cond_b (X86.Asm.nextinstr
      (X86.Asm.compare_floats (.Vfloat ⟨a⟩) (.Vfloat ⟨b⟩) rs)) =
      some (flags a b).cf := by
  have cf : (X86.Asm.nextinstr (X86.Asm.compare_floats
       (.Vfloat ⟨a⟩) (.Vfloat ⟨b⟩) rs)) (.CR .CF) = Val.of_bool (flags a b).cf := by
    change Val.of_bool (!Lib.Floats.cmp_of_comparison .Cge (Lib.Floats.Float.compare ⟨a⟩ ⟨b⟩)) = _
    unfold flags
    cases result : Lib.Floats.Float.compare ⟨a⟩ ⟨b⟩ with
    | none => rfl
    | some ord => cases ord <;> rfl
  unfold X86.Asm.eval_testcond
  generalize h : X86.Asm.nextinstr (X86.Asm.compare_floats (.Vfloat ⟨a⟩) (.Vfloat ⟨b⟩) rs) = next at *
  cases isBelow : (flags a b).cf <;>
    simp only [isBelow] at cf <;>
    change ((match next (.CR .CF) with | .Vint x => some x | _ => none).map _) = _ <;>
    rw [cf] <;> rfl

theorem Row.run_mul (r : Row) (s : MachineData) (c : UInt32) (dst src : RegMm)
    (mode : supportedControl c = true) (fetched : decode r.bytes = some (.mul dst src))
    (ha : nanBits (lane s.zmms dst) = false) (hb : nanBits (lane s.zmms src) = false)
    (hr : nanBits (packed .mul (lane s.zmms dst) (lane s.zmms src)) = false) :
    r.run c s = some ⟨scalarUpdate s .mul dst src, r.pc + Int64.ofNat r.bytes.length⟩ := by
  simp [Row.run, mode, fetched, execute, arith, ha, hb, hr, guard]

theorem Row.run_div (r : Row) (s : MachineData) (c : UInt32) (dst src : RegMm)
    (mode : supportedControl c = true) (fetched : decode r.bytes = some (.div dst src))
    (ha : nanBits (lane s.zmms dst) = false) (hb : nanBits (lane s.zmms src) = false)
    (hr : nanBits (packed .div (lane s.zmms dst) (lane s.zmms src)) = false) :
    r.run c s = some ⟨scalarUpdate s .div dst src, r.pc + Int64.ofNat r.bytes.length⟩ := by
  simp [Row.run, mode, fetched, execute, arith, ha, hb, hr, guard]

end NautyVerified.Hybrid.PcScalar.Dispatch
