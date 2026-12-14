import Track4.Sp.Fn.RefineSg.Iface

/-!
# `refine_sg`'s start: the model side (`SegStart`)

* `startIdx` field by field (`sti_*`) and `StI` of it (`sti_start`, from HexGraphIso's
  `initial_valid`);
* the active scan (116-142) as the C runs it: `q_init`, `q_some`, `q_none` carry
  `Hex.GraphIso.Nauty.Sparse.Refinement.queue active = (iterF (queueStep active) (n - k) (q, nextElem last)).1` around one
  `nextelement` call (`k = q.size`, `last` the previous result);
* `CELLSTART` (145-174): `cellEnd_of` (the inner loop's exit is `cellEnd`), `ix_init`, `ix_step`,
  `ix_done` carry `startIdx`'s `cellstart` around one cell; `fold_snoc` the inner loop's stores.
-/

namespace Track4.Sp.Fn.RefineSg

open Hex.GraphIso.Nauty (VSet cellEnd)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph indexCells Scratch)
open NautyVerified.Proofs.Sparse.Refine (queueStep indexStep queue_eq indexCells_eq)
open NautyVerified.Spec.SortC (iterF)
open Track4.RefineC Track4.SparseDispatch

variable {n : Nat}

/-! ## `iterF` -/

theorem iterF_succ_yield {σ : Type} {body : σ → ForInStep σ} {st st' : σ} (f : Nat)
    (h : body st = .yield st') : iterF body (f + 1) st = iterF body f st' := by
  simp only [iterF, h]

theorem iterF_succ_done {σ : Type} {body : σ → ForInStep σ} {st st' : σ} (f : Nat)
    (h : body st = .done st') : iterF body (f + 1) st = st' := by
  simp only [iterF, h]

/-! ## `startIdx` -/

theorem indexed_eq (level : Nat) (s : RefineSt n) :
    Hex.GraphIso.Nauty.Sparse.Refinement.indexed level s = { s with
      cellstart := (indexCells n s.lab s.ptn level s.cellstart s.cellend).1,
      cellend := (indexCells n s.lab s.ptn level s.cellstart s.cellend).2, indexed := true } := by
  unfold Hex.GraphIso.Nauty.Sparse.Refinement.indexed
  split
  rename_i a b heq
  rw [heq]

section Fields
variable (level : Nat) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)

theorem sti_lab : (startIdx level lab ptn active numcells).lab = lab := by
  rw [startIdx, indexed_eq]; rfl
theorem sti_ptn : (startIdx level lab ptn active numcells).ptn = ptn := by
  rw [startIdx, indexed_eq]; rfl
theorem sti_active : (startIdx level lab ptn active numcells).active = active := by
  rw [startIdx, indexed_eq]; rfl
theorem sti_queue : (startIdx level lab ptn active numcells).queue = Hex.GraphIso.Nauty.Sparse.Refinement.queue active := by
  rw [startIdx, indexed_eq]; rfl
theorem sti_numcells : (startIdx level lab ptn active numcells).numcells = numcells := by
  rw [startIdx, indexed_eq]; rfl
theorem sti_longcode : (startIdx level lab ptn active numcells).longcode = numcells := by
  rw [startIdx, indexed_eq]; rfl
theorem sti_cellstart : (startIdx level lab ptn active numcells).cellstart =
    (indexCells n lab ptn level (Array.replicate n n) (Array.replicate n 0)).1 := by
  rw [startIdx, indexed_eq]; rfl

end Fields

/-- **The start's working state is admissible.** -/
theorem sti_start (P : RP) (lab ptn : Array Nat) (active : VSet P.n) (numcells : Nat)
    (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hS : SRefinePre P.n P.level lab ptn active numcells)
    (hq : (startIdx P.level lab ptn active numcells).queue.size ≤ P.n) :
    StI P (startIdx P.level lab ptn active numcells) where
  valid := Hex.GraphIso.Nauty.Sparse.Refinement.initial_valid P.level lab ptn active numcells
    (.fresh P.n) hS.perm hR.ptnSize hR.ptnLast hS.starts
    (Scratch.fresh_valid P.n lab ptn P.level).toBounded
  budget := by rw [sti_numcells]; have := hR.ncle; omega
  code := by rw [sti_longcode]; have := hR.ncle; have := hR.nlt; omega
  qle := hq

/-! ## The active scan -/

theorem q_init (active : VSet n) :
    Hex.GraphIso.Nauty.Sparse.Refinement.queue active = (iterF (queueStep active) (n - 0) (#[], active.nextElem none)).1 := by
  rw [Nat.sub_zero]; exact queue_eq active

/-- `nextelement` found `r`: one more queue entry. -/
theorem q_some {active : VSet n} {q : Array Nat} {last : Option Nat} {r : Nat}
    (hl0 : last = none → q.size = 0) (hl : ∀ i, last = some i → q.size ≤ i + 1)
    (hfin : Hex.GraphIso.Nauty.Sparse.Refinement.queue active =
      (iterF (queueStep active) (n - q.size) (q, active.nextElem last)).1)
    (hr : active.nextElem last = some r) :
    r < n ∧ q.size < n ∧ q.size ≤ r ∧
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active =
        (iterF (queueStep active) (n - (q.push r).size) (q.push r, active.nextElem (some r))).1 := by
  have h1 := Hex.GraphIso.Nauty.VSet.nextElem_some hr
  have hrn : r < n := Hex.GraphIso.Nauty.VSet.mem_lt h1.1
  have hkr : q.size ≤ r := by
    rcases last with _ | i
    · have := hl0 rfl; omega
    · have := hl i rfl
      have h2 := h1.2.1
      simp only [Hex.GraphIso.Nauty.VSet.scanStart] at h2
      omega
  refine ⟨hrn, by omega, hkr, ?_⟩
  rw [hfin, Array.size_push, show n - q.size = (n - (q.size + 1)) + 1 by omega, hr]
  rfl

/-- `nextelement` found nothing: the scan is done. -/
theorem q_none {active : VSet n} {q : Array Nat} {last : Option Nat}
    (hfin : Hex.GraphIso.Nauty.Sparse.Refinement.queue active =
      (iterF (queueStep active) (n - q.size) (q, active.nextElem last)).1)
    (hr : active.nextElem last = none) : Hex.GraphIso.Nauty.Sparse.Refinement.queue active = q := by
  rw [hfin, hr]
  cases n - q.size <;> rfl

/-! ## `CELLSTART` -/

/-- The inner loop's exit: the first `j ≥ i` with `ptn[j] ≤ level` is `cellEnd`. -/
theorem cellEnd_of {ptn : Array Nat} {level i j : Nat} (hij : i ≤ j) (hj : j < ptn.size)
    (hlt : ∀ k, i ≤ k → k < j → level < ptn[k]!) (hle : ptn[j]! ≤ level) :
    cellEnd ptn level i = j := by
  unfold cellEnd
  suffices h : ∀ d f i, j = i + d → j < i + f → (∀ k, i ≤ k → k < j → level < ptn[k]!) →
      cellEnd.go ptn level f i = j by
    exact h (j - i) (ptn.size - i) i (by omega) (by omega) hlt
  intro d
  induction d with
  | zero =>
    intro f i hj hf _
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [cellEnd.go]
    subst hj
    rw [if_neg (by simpa using hle)]
  | succ d ih =>
    intro f i hj hf hk
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [cellEnd.go]
    rw [if_pos (hk i (Nat.le_refl _) (by omega))]
    exact ih f (i + 1) (by omega) (by omega) fun k h1 h2 => hk k (by omega) h2

/-- The index loop's invariant: what is left of `indexCells` from the state `(starts, ends, i)`. -/
def IxInv (level : Nat) (lab ptn : Array Nat) (starts : Array Nat) (i : Nat) : Prop :=
  ∃ (ends : Array Nat) (k : Nat), k ≤ i ∧
    (indexCells n lab ptn level (Array.replicate n n) (Array.replicate n 0)).1 =
      (iterF (indexStep n lab ptn level) (n - k) (starts, ends, i)).1

theorem ix_init (level : Nat) (lab ptn : Array Nat) :
    IxInv (n := n) level lab ptn (Array.replicate n n) 0 :=
  ⟨Array.replicate n 0, 0, Nat.le_refl _, by
    rw [indexCells_eq, Nat.sub_zero]⟩

/-- All cells done. -/
theorem ix_done {level : Nat} {lab ptn starts : Array Nat} {i : Nat}
    (h : IxInv (n := n) level lab ptn starts i) (hi : n ≤ i) :
    (indexCells n lab ptn level (Array.replicate n n) (Array.replicate n 0)).1 = starts := by
  obtain ⟨ends, k, -, h⟩ := h
  rw [h]
  rcases hk : n - k with _ | f
  · rfl
  · have : indexStep n lab ptn level (starts, ends, i) = .done (starts, ends, i) := by
      simp only [indexStep, ge_iff_le, hi, ↓reduceIte]
    rw [iterF_succ_done f this]

/-- A singleton cell at `i` (`ptn[i] ≤ level`): `CELLSTART[lab[i]] = n`. -/
theorem ix_single {level : Nat} {lab ptn starts : Array Nat} {i : Nat}
    (h : IxInv (n := n) level lab ptn starts i) (hi : i < n) (hs : ptn.size = n)
    (hle : ptn[i]! ≤ level) :
    IxInv (n := n) level lab ptn (starts.set! lab[i]! n) (i + 1) := by
  obtain ⟨ends, k, hk, h⟩ := h
  have he : cellEnd ptn level i = i :=
    cellEnd_of (Nat.le_refl _) (by omega) (fun _ h1 h2 => by omega) hle
  refine ⟨ends.set! i i, k + 1, by omega, ?_⟩
  rw [h, show n - k = (n - (k + 1)) + 1 by omega]
  refine congrArg Prod.fst (iterF_succ_yield _ ?_)
  simp only [indexStep, ge_iff_le, show ¬ n ≤ i by omega, ↓reduceIte, he, Nat.lt_irrefl]

/-- A nontrivial cell `[i, j]`: `CELLSTART[lab[x]] = i` for `x ∈ [i, j]`. -/
theorem ix_cell {level : Nat} {lab ptn starts : Array Nat} {i j : Nat}
    (h : IxInv (n := n) level lab ptn starts i) (hij : i < j) (hj : j < n) (hs : ptn.size = n)
    (hlt : ∀ k, i ≤ k → k < j → level < ptn[k]!) (hle : ptn[j]! ≤ level) :
    IxInv (n := n) level lab ptn
      ((List.range' i (j + 1 - i)).foldl (fun s x => s.set! lab[x]! i) starts) (j + 1) := by
  obtain ⟨ends, k, hk, h⟩ := h
  have he : cellEnd ptn level i = j := cellEnd_of (by omega) (by omega) hlt hle
  refine ⟨ends.set! i j, k + 1, by omega, ?_⟩
  rw [h, show n - k = (n - (k + 1)) + 1 by omega]
  refine congrArg Prod.fst (iterF_succ_yield _ ?_)
  simp only [indexStep, ge_iff_le, show ¬ n ≤ i by omega, ↓reduceIte, he, hij]

/-- One more store of the inner loop. -/
theorem fold_snoc (lab starts : Array Nat) (i j : Nat) (hij : i ≤ j) :
    (List.range' i (j + 1 - i)).foldl (fun s x => s.set! lab[x]! i) starts =
      ((List.range' i (j - i)).foldl (fun s x => s.set! lab[x]! i) starts).set! lab[j]! i := by
  rw [show j + 1 - i = (j - i) + 1 by omega, List.range'_concat, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul, show i + (j - i) = j by omega]

end Track4.Sp.Fn.RefineSg
