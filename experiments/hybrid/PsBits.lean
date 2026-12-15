import IaBits
import NautyVerified.Proofs.PermsetCore.Model

/-!
# Bit facts for `permset_core`

The asm's bit search against the model's: `lzcnt` gives `b = clz x`, which is the C's six-step
search `clzOf x` (`IaAsm.clz_eq_clzOf`); clearing with `x ^ ((1 << 63) >> b)` is
`setw &= BITMASK(b)` (`clear_eq_top`, via `IaAsm.clear_eq`); `(1 << 63) >> (pos & 63)` is
`bit pos` (`top_shr_bit`). The bits loop terminates within the model's 64 rounds (`bits_zero`
here, `IaAsm.bits_step` and `IaAsm.bits_fuel`).
-/

namespace NautyVerified.Hybrid.PsAsm

open NautyVerified.PermsetCore
open NautyVerified.IsautomCore (bitmask)
open NautyVerified.RefineCells (bit)
open NautyVerified.Proofs.Isautom (clzOf clzOf_spec)

theorem top_shr : ∀ c : Fin 64, 0x8000000000000000#64 >>> c.val = 1#64 <<< (63 - c.val) := by decide

/-- Clearing the first element as the asm does: `x ^ ((1 << 63) >> b) = x & BITMASK(b)`. -/
theorem clear_eq_top {x : BitVec 64} (hx : x ≠ 0) :
    x ^^^ (0x8000000000000000#64 >>> clzOf x) = x &&& bitmask (clzOf x) := by
  obtain ⟨hlt, -, -⟩ := clzOf_spec hx
  rw [top_shr ⟨clzOf x, hlt⟩]
  exact IaAsm.clear_eq hx

/-- `ADDELEMENT`'s bit: `(1 << 63) >> (pos & 63)`. -/
theorem top_shr_bit (p : Nat) : 0x8000000000000000#64 >>> (p % 64) = bit p := by
  unfold bit
  rfl

/-- `bits` of `0`. -/
theorem bits_zero (P : Par) (w : Nat) (s : Nat → BitVec 64) : ∀ f, bits P w f 0#64 s = some s
  | 0 => by simp [bits]
  | _ + 1 => by simp [bits]

end NautyVerified.Hybrid.PsAsm
