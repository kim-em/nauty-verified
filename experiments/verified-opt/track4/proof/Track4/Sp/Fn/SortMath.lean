import NautyVerified.Spec.SparseInts

/-!
# Machine-independent facts for `sortints` / `sortindirect`

Shared by the two machine proofs (`Sortints.lean`, `Sortindirect.lean`), which run the same
template (sorttemplates.c, `SORT_OF_SORT` 1 and 3) against HexGraphIso's `Sort.indirect`
(`sortints` with identity keys).

* `iterF` steps (`iterF_yield`, `iterF_done`).
* The work stack: `SInv` (entries of length `> 1` inside the segment, array size kept), the
  measure `cost` (fuel `2 len + 1` of `indirect_eq` is enough and every pass lowers it), and the
  depth bound `Deep` (entry `i` from the bottom has length at most `len / 2^i`; the smaller
  fragment goes on top), hence at most 30 pending entries for `len < 2^31`, below the template's
  40 (`Deep.length_lt`).
-/

namespace Track4.Sp.Fn.SortMath

open Hex.GraphIso.Nauty.Sparse Hex.GraphIso.Nauty.Sparse.Sort NautyVerified.Spec.SortC

/-! ## `iterF` -/

theorem iterF_yield {σ : Type} {body : σ → ForInStep σ} {st st' : σ} (h : body st = .yield st')
    (f : Nat) : iterF body (f + 1) st = iterF body f st' := by
  simp only [iterF, h]

theorem iterF_done {σ : Type} {body : σ → ForInStep σ} {st st' : σ} (h : body st = .done st')
    (f : Nat) : iterF body (f + 1) st = st' := by
  simp only [iterF, h]

/-! ## The work stack -/

/-- Pending work: `2 size - 1` per entry. -/
def cost (stk : List (Nat × Nat)) : Nat := (stk.map fun p => 2 * p.2 - 1).sum

@[simp] theorem cost_nil : cost [] = 0 := rfl

@[simp] theorem cost_cons (p : Nat × Nat) (rest : List (Nat × Nat)) :
    cost (p :: rest) = (2 * p.2 - 1) + cost rest := by simp [cost]

/-- The stack invariant: entries of length `> 1` inside `[lo, hi)`, the array of size `N`. -/
def SInv (N lo hi : Nat) (st : Array Nat × List (Nat × Nat)) : Prop :=
  st.1.size = N ∧ hi ≤ N ∧ ∀ p ∈ st.2, 1 < p.2 ∧ lo ≤ p.1 ∧ p.1 + p.2 ≤ hi

/-- The depth bound, top first: an entry with `k` entries below it has length `* 2^k ≤ len`. -/
def Deep (len : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p :: rest => p.2 * 2 ^ rest.length ≤ len ∧ Deep len rest

theorem Deep.length_lt {len : Nat} (hl : len < 2 ^ 31) :
    ∀ {stk : List (Nat × Nat)}, Deep len stk → (∀ p ∈ stk, 1 < p.2) → stk.length ≤ 30
  | [], _, _ => by simp
  | p :: rest, ⟨h1, _⟩, hp => by
    have h2 : 2 ≤ p.2 := hp p (by simp)
    simp only [List.length_cons]
    refine Nat.le_of_not_lt fun hc => ?_
    have hk : 30 ≤ rest.length := by omega
    have : 2 * 2 ^ 30 ≤ p.2 * 2 ^ rest.length :=
      Nat.mul_le_mul h2 (Nat.pow_le_pow_right (by decide) hk)
    omega

theorem children_deep {len start size left right : Nat} {rest : List (Nat × Nat)}
    (hd : Deep len ((start, size) :: rest)) (hlr : left + right < size) :
    Deep len (children start size left right rest) := by
  obtain ⟨h1, h2⟩ := hd
  simp only at h1
  have hp : ∀ m, m ≤ size → m * 2 ^ rest.length ≤ len := fun m hm =>
    Nat.le_trans (Nat.mul_le_mul_right _ hm) h1
  have hp2 : ∀ m, 2 * m ≤ size → m * 2 ^ (rest.length + 1) ≤ len := fun m hm => by
    rw [show m * 2 ^ (rest.length + 1) = (2 * m) * 2 ^ rest.length by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2, ← Nat.mul_assoc, Nat.mul_comm m 2]]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h1
  unfold children
  split
  · split <;> split
    · exact ⟨by simpa using hp2 right (by omega), hp left (by omega), h2⟩
    · exact ⟨hp left (by omega), h2⟩
    · exact ⟨hp right (by omega), h2⟩
    · exact h2
  · split <;> split
    · exact ⟨by simpa using hp2 left (by omega), hp right (by omega), h2⟩
    · exact ⟨hp right (by omega), h2⟩
    · exact ⟨hp left (by omega), h2⟩
    · exact h2

theorem children_cost (start size left right : Nat) (rest : List (Nat × Nat)) (hlr : left + right < size) (h2 : 2 ≤ size) :
    cost (children start size left right rest) + 2 ≤ (2 * size - 1) + cost rest := by
  unfold children
  split <;> split <;> split <;> simp only [cost_cons] <;> omega

theorem children_inv {lo hi start size left right : Nat} {rest : List (Nat × Nat)}
    (hs : lo ≤ start) (hb : start + size ≤ hi) (hl : left ≤ size) (hr : right ≤ size)
    (h : ∀ p ∈ rest, 1 < p.2 ∧ lo ≤ p.1 ∧ p.1 + p.2 ≤ hi) :
    ∀ p ∈ children start size left right rest, 1 < p.2 ∧ lo ≤ p.1 ∧ p.1 + p.2 ≤ hi := by
  unfold children
  split <;> split <;> split <;> simp_all only [List.mem_cons, forall_eq_or_imp]
  all_goals grind

/-- An insertion pass (`size < 11`). -/
theorem bodyS_ins (y a : Array Nat) (s size : Nat) (rest : List (Nat × Nat)) (h : size < 11) :
    bodyS y (a, (s, size) :: rest) = .yield (insertion a y s size, rest) := by
  simp [bodyS, h]

/-- A partition pass (`11 ≤ size`). -/
theorem bodyS_part (y a : Array Nat) (s size : Nat) (rest : List (Nat × Nat)) (h : 11 ≤ size) :
    bodyS y (a, (s, size) :: rest) = .yield ((partition a y s size).1,
      children s size (partition a y s size).2.1 (partition a y s size).2.2 rest) := by
  simp [bodyS, Nat.not_lt.2 h]

theorem bodyS_nil (y a : Array Nat) : bodyS y (a, []) = .done (a, []) := rfl

/-- The invariant of the stack loop at a pop: `F` steps of `bodyS` from the current state give
the final array, the fuel exceeds the cost, the depth bound holds. -/
def Outer (N lo hi len : Nat) (y : Array Nat) (fin : Array Nat) (a : Array Nat)
    (stk : List (Nat × Nat)) : Prop :=
  ∃ F, (iterF (bodyS y) F (a, stk)).1 = fin ∧ cost stk < F ∧ SInv N lo hi (a, stk) ∧ Deep len stk

theorem outer_init (x y : Array Nat) (s len : Nat) (hb : s + len ≤ x.size) (hl : 1 < len) :
    Outer x.size s (s + len) len y (indirect x y s len) x [(s, len)] := by
  refine ⟨2 * len + 1, ?_, by simp; omega, ⟨rfl, hb, by simp; omega⟩, by simp [Deep]⟩
  rw [indirect_eq, ite_eq_left hl]

theorem outer_nil {N lo hi len : Nat} {y fin a : Array Nat} (h : Outer N lo hi len y fin a []) :
    a = fin := by
  obtain ⟨F, hF, hc, -⟩ := h
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp at hc; omega⟩
  rw [iterF_done (bodyS_nil y a)] at hF
  exact hF

theorem outer_bounds {N lo hi len : Nat} {y fin a : Array Nat} {s size : Nat}
    {rest : List (Nat × Nat)} (h : Outer N lo hi len y fin a ((s, size) :: rest)) :
    a.size = N ∧ hi ≤ N ∧ 1 < size ∧ lo ≤ s ∧ s + size ≤ hi ∧
      (∀ p ∈ rest, 1 < p.2 ∧ lo ≤ p.1 ∧ p.1 + p.2 ≤ hi) ∧ Deep len ((s, size) :: rest) := by
  obtain ⟨-, -, -, ⟨h1, h2, h3⟩, hd⟩ := h
  have := h3 (s, size) (by simp)
  exact ⟨h1, h2, this.1, this.2.1, this.2.2, fun p hp => h3 p (by simp [hp]), hd⟩

theorem outer_ins {N lo hi len : Nat} {y fin a : Array Nat} {s size : Nat}
    {rest : List (Nat × Nat)} (h : Outer N lo hi len y fin a ((s, size) :: rest)) (hs : size < 11) :
    Outer N lo hi len y fin (insertion a y s size) rest := by
  obtain ⟨F, hF, hc, ⟨h1, h2, h3⟩, hd⟩ := h
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp at hc; omega⟩
  rw [iterF_yield (bodyS_ins y a s size rest hs)] at hF
  refine ⟨F, hF, ?_, ⟨by rw [insertion_size, h1], h2, fun p hp => h3 p (by simp [hp])⟩, hd.2⟩
  have := h3 (s, size) (by simp)
  simp at hc this; omega

theorem outer_part {N lo hi len : Nat} {y fin a : Array Nat} {s size : Nat}
    {rest : List (Nat × Nat)} (h : Outer N lo hi len y fin a ((s, size) :: rest)) (hs : 11 ≤ size) :
    Outer N lo hi len y fin (partition a y s size).1
      (children s size (partition a y s size).2.1 (partition a y s size).2.2 rest) := by
  obtain ⟨F, hF, hc, ⟨h1, h2, h3⟩, hd⟩ := h
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp at hc; omega⟩
  rw [iterF_yield (bodyS_part y a s size rest hs)] at hF
  have hp := h3 (s, size) (by simp)
  simp only at hp
  have hpr := (partition_proper a y s size (by rw [h1]; omega) (by omega)).1
  have hpb := partition_bounds a y s size
  refine ⟨F, hF, ?_, ⟨by rw [partition_size, h1], h2, ?_⟩, children_deep hd hpr⟩
  · have := children_cost s size (partition a y s size).2.1 (partition a y s size).2.2 rest hpr (by omega)
    simp at hc; omega
  · exact children_inv hp.2.1 hp.2.2 hpb.1 hpb.2 fun p hq => h3 p (by simp [hq])

end Track4.Sp.Fn.SortMath
