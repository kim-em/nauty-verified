import ExternalProgram

namespace NautyVerified.Hybrid.PcAlignment

open CompCert4Lean Common.AST Foundation.Numbers.Rocq.Coq

/-- Half-open native instruction ranges for each CompCert offset. The last entry of
    each array is the exclusive endpoint. Repeated cuts represent erased instructions. -/
structure FunctionMap where
  id : Nat
  start : Nat
  stop : Nat
  cuts : Array Nat
  addresses : Array Nat

def FunctionMap.slice (f : FunctionMap) (offset : Nat) : Option (Nat × Nat) := do
  let first ← f.cuts[offset]?
  let last ← f.cuts[offset+1]?
  return (← f.addresses[first]?, ← f.addresses[last]?)

/-- Each pair of consecutive CompCert offsets uses the very same native boundary. -/
theorem FunctionMap.adjacent (f : FunctionMap) (i a b c d : Nat)
    (hi : f.slice i = some (a, b)) (hj : f.slice (i+1) = some (c, d)) : b = c := by
  unfold slice at hi hj
  simp only [Option.bind_eq_bind] at hi hj
  cases h₁ : f.cuts[i]? <;> simp [h₁] at hi
  cases h₂ : f.cuts[i+1]? <;> simp [h₂] at hi hj
  cases h₃ : f.cuts[i+1+1]? <;> simp [h₃] at hj
  rename_i first middle last
  cases h₄ : f.addresses[first]? <;> simp [h₄] at hi
  cases h₅ : f.addresses[middle]? <;> simp [h₅] at hi hj
  cases h₆ : f.addresses[last]? <;> simp_all

/-- Check consecutive pairs in a single traversal. -/
private def neighboring (p : Nat → Nat → Bool) : List Nat → Bool
  | x :: y :: rest => p x y && neighboring p (y :: rest)
  | _ => true

private theorem neighboring_at (p : Nat → Nat → Bool) (xs : List Nat)
    (ok : neighboring p xs = true) (i : Nat) (hi : i+1 < xs.length) :
    p xs[i]! xs[i+1]! = true := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases rest with
    | nil => simp at hi
    | cons y tail =>
      rw [neighboring, Bool.and_eq_true] at ok
      cases i with
      | zero => simpa using ok.1
      | succ i =>
        simpa only [List.getElem!_cons_succ, Nat.succ_add] using ih ok.2 i (by simpa using hi)

/-- Check the concrete array indices, monotonicity and byte lengths for x86-64. -/
def FunctionMap.wellFormed (f : FunctionMap) : Bool :=
  f.cuts[0]? == some 0 && f.cuts.back? == some (f.addresses.size - 1) &&
  f.addresses[0]? == some f.start && f.addresses.back? == some f.stop &&
  neighboring (fun a b => a ≤ b && b < f.addresses.size) f.cuts.toList &&
  neighboring (fun a b => a < b && b ≤ a + 15) f.addresses.toList

/-- Every in-domain abstract offset has a concrete byte slice, including the
    zero-length slices. No range or lookup obligations remain for clients. -/
theorem FunctionMap.total (f : FunctionMap) (ok : f.wellFormed = true)
    (i : Nat) (hi : i < f.cuts.size - 1) : ∃ a b, f.slice i = some (a, b) := by
  simp only [wellFormed, Bool.and_eq_true] at ok
  have h₀ : i < f.cuts.size := by omega
  have h₁ : i+1 < f.cuts.size := by omega
  have h := neighboring_at _ _ ok.1.2 i (by simpa using h₁)
  simp only [Array.getElem!_toList, Bool.and_eq_true, decide_eq_true_eq, h₀, h₁,
    getElem!_pos] at h
  have hb : f.cuts[i] < f.addresses.size := Nat.lt_of_le_of_lt h.1 h.2
  exact ⟨f.addresses[f.cuts[i]], f.addresses[f.cuts[i+1]]'h.2,
    by simp [slice, h₀, h₁, hb, h.2]⟩

/-- Compute the exact domain from the kernel-certified externalized CompCert target. -/
def targetDomain : List (Nat × Nat) := externalTarget.prog_defs.filterMap fun (id, gd) =>
  match gd with
  | .Gfun (.Internal f) => some (posToNat id, f.fn_code.length)
  | _ => none

def FunctionMap.domain (f : FunctionMap) := (f.id, f.cuts.size - 1)

end NautyVerified.Hybrid.PcAlignment
