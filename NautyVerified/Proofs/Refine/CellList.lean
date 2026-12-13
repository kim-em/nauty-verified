import NautyVerified.Spec.Fmptn
import HexGraphIso.Nauty.Search.Refine

/-!
# The list of cells that `refine` keeps in `count`

`refine` keeps a singly linked list of cell starts in its `count` work array:
`cv c` is the next listed start after the listed start `c`, or `n` at the end.
Cell `0` is always listed and every nonsingleton cell is, so both splitting
passes walk the list instead of scanning all of `ptn`.

`Seg cv ptn level a b`: following `cv` from the listed start `a` reaches `b`,
and every cell start strictly between two consecutive listed starts is a
singleton. The list is valid when `Seg cv ptn level 0 n`.

`go_skip`: a pass over the cells (HexGraphIso's `refineTrivialFast.go` and
`refineNontrivialFast.go` have this form) does nothing on a run of singleton
cells, so walking the list computes the same result.
-/

namespace NautyVerified.Proofs.Refine.CellList

open Hex.GraphIso.Nauty

/-- `j` starts a cell: `j = 0` or the previous position closes a cell. -/
def Start (ptn : Array Nat) (level j : Nat) : Prop := j = 0 ∨ ptn[j - 1]! ≤ level

/-- Every cell starting in `[a, b)` is a singleton. -/
def AllSingle (ptn : Array Nat) (level a b : Nat) : Prop :=
  ∀ j, a ≤ j → j < b → Start ptn level j → ptn[j]! ≤ level

/-- `b` follows `a` in the list: `a < b`, every cell starting strictly between is a
singleton, and `b` starts a cell. -/
structure Skip (ptn : Array Nat) (level a b : Nat) : Prop where
  lt : a < b
  single : AllSingle ptn level (a + 1) b
  start : ptn[b - 1]! ≤ level

/-- Following `cv` from `a` reaches `b`, with `Skip` between consecutive starts. -/
inductive Seg (cv : Nat → Nat) (ptn : Array Nat) (level : Nat) : Nat → Nat → Prop
  | refl (a : Nat) : Seg cv ptn level a a
  | step {a b : Nat} : Skip ptn level a (cv a) → Seg cv ptn level (cv a) b → Seg cv ptn level a b

/-! ## Basic facts -/

theorem Seg.le {cv : Nat → Nat} {ptn : Array Nat} {level a b : Nat}
    (h : Seg cv ptn level a b) : a ≤ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hs _ ih => exact Nat.le_of_lt (Nat.lt_of_lt_of_le hs.lt ih)

theorem Seg.snoc {cv : Nat → Nat} {ptn : Array Nat} {level a b : Nat}
    (h : Seg cv ptn level a b) (hs : Skip ptn level b (cv b)) : Seg cv ptn level a (cv b) := by
  induction h with
  | refl => exact .step hs (.refl _)
  | step h1 _ ih => exact .step h1 (ih hs)

theorem AllSingle.empty (ptn : Array Nat) (level a : Nat) : AllSingle ptn level a a :=
  fun _ h1 h2 _ => absurd h2 (by omega)

theorem AllSingle.mono {ptn : Array Nat} {level a b a' b' : Nat} (h : AllSingle ptn level a b)
    (ha : a ≤ a') (hb : b' ≤ b) : AllSingle ptn level a' b' :=
  fun j h1 h2 hs => h j (by omega) (by omega) hs

theorem AllSingle.append {ptn : Array Nat} {level a b c : Nat} (h1 : AllSingle ptn level a b)
    (h2 : AllSingle ptn level b c) : AllSingle ptn level a c := fun j hj1 hj2 hs => by
  by_cases hj : j < b
  · exact h1 j hj1 hj hs
  · exact h2 j (by omega) hj2 hs

/-- One more cell at the end of a run: the cell starting at `b` is a singleton. -/
theorem AllSingle.snoc {ptn : Array Nat} {level a b : Nat} (h : AllSingle ptn level a b)
    (hb : ptn[b]! ≤ level) : AllSingle ptn level a (b + 1) := fun j hj1 hj2 hs => by
  by_cases hj : j < b
  · exact h j hj1 hj hs
  · rw [show j = b by omega]; exact hb

/-- A cell `[a, e]` contains no other start. -/
theorem AllSingle.inner {ptn : Array Nat} {level a e : Nat}
    (hgt : ∀ i, a ≤ i → i < e → level < ptn[i]!) : AllSingle ptn level (a + 1) (e + 1) :=
  fun j hj1 hj2 hs => by
    rcases hs with hs | hs
    · omega
    · have := hgt (j - 1) (by omega) (by omega); omega

theorem Skip.trans_single {ptn : Array Nat} {level a b c : Nat} (h : Skip ptn level a b)
    (hb : ptn[b]! ≤ level) (hc : b < c) (hrest : AllSingle ptn level (b + 1) c)
    (hstart : ptn[c - 1]! ≤ level) : Skip ptn level a c where
  lt := by have := h.lt; omega
  single := ((h.single.snoc hb).append hrest)
  start := hstart

/-- Every position of a run of singleton cells after a start closes a cell. -/
theorem AllSingle.all {ptn : Array Nat} {level a b : Nat} (h : AllSingle ptn level a b)
    (ha : Start ptn level a) : ∀ j, a ≤ j → j < b → ptn[j]! ≤ level := by
  intro j hj1 hj2
  obtain ⟨d, rfl⟩ : ∃ d, j = a + d := ⟨j - a, by omega⟩
  induction d with
  | zero => exact h a (Nat.le_refl _) (by omega) ha
  | succ k ih =>
    exact h (a + (k + 1)) (by omega) hj2 (.inr (by simpa using ih (by omega) (by omega)))

/-! ## Frames -/

/-- `Start`, `AllSingle` and `Skip` only read `ptn` on `[a - 1, b)`. -/
theorem AllSingle.congr {ptn ptn' : Array Nat} {level a b : Nat} (h : AllSingle ptn level a b)
    (he : ∀ j, a ≤ j + 1 → j < b → ptn'[j]! = ptn[j]!) : AllSingle ptn' level a b :=
  fun j hj1 hj2 hs => by
    rw [he j (by omega) hj2]
    refine h j hj1 hj2 ?_
    rcases hs with hs | hs
    · exact .inl hs
    · right; rw [← he (j - 1) (by omega) (by omega)]; exact hs

theorem Skip.congr {ptn ptn' : Array Nat} {level a b : Nat} (h : Skip ptn level a b)
    (he : ∀ j, a ≤ j → j < b → ptn'[j]! = ptn[j]!) : Skip ptn' level a b where
  lt := h.lt
  single := h.single.congr fun j h1 h2 => he j (by omega) h2
  start := by have := h.lt; rw [he (b - 1) (by omega) (by omega)]; exact h.start

/-- `Seg a b` only reads `cv` on `[a, b)` and `ptn` on `[a, b)`. -/
theorem Seg.congr {cv cv' : Nat → Nat} {ptn ptn' : Array Nat} {level a b : Nat}
    (h : Seg cv ptn level a b) (hc : ∀ j, a ≤ j → j < b → cv' j = cv j)
    (he : ∀ j, a ≤ j → j < b → ptn'[j]! = ptn[j]!) : Seg cv' ptn' level a b := by
  induction h with
  | refl => exact .refl _
  | @step a b hs hr ih =>
    have hab := hr.le
    have hlt := hs.lt
    have hca : cv' a = cv a := hc a (Nat.le_refl _) (by omega)
    refine .step (cv := cv') ?_ ?_
    · rw [hca]; exact hs.congr fun j h1 h2 => he j h1 (by omega)
    · rw [hca]
      exact ih (fun j h1 h2 => hc j (by omega) h2) (fun j h1 h2 => he j (by omega) h2)

/-- `Seg a b` only reads `cv` at its nodes `j`, where `j < cv j ≤ b`. -/
theorem Seg.congr_node {cv cv' : Nat → Nat} {ptn : Array Nat} {level a b : Nat}
    (h : Seg cv ptn level a b) (hc : ∀ j, a ≤ j → j < cv j → cv j ≤ b → cv' j = cv j) :
    Seg cv' ptn level a b := by
  induction h with
  | refl => exact .refl _
  | @step a b hs hr ih =>
    have hca : cv' a = cv a := hc a (Nat.le_refl _) hs.lt hr.le
    refine .step (cv := cv') ?_ ?_
    · rw [hca]; exact hs
    · rw [hca]
      exact ih fun j h1 h2 h3 => hc j (by have := hs.lt; omega) h2 h3

/-! ## The list is valid -/

/-- The list in `cv` is valid for the partition `ptn` at `level`. -/
def ListOk (cv : Nat → Nat) (ptn : Array Nat) (level n : Nat) : Prop := Seg cv ptn level 0 n

/-! ## Passes skip singleton cells -/

/-- A pass over the cells of the snapshot `ptn0`, one `stepC c (cellEnd ptn0 level c)` per
cell, as HexGraphIso's fused passes are. -/
def passGo {σ : Type} (stepC : Nat → Nat → σ → σ) (ptn0 : Array Nat) (level n : Nat) :
    Nat → Nat → σ → σ
  | 0, _, s => s
  | F + 1, c, s =>
    if c < n then passGo stepC ptn0 level n F (cellEnd ptn0 level c + 1)
      (stepC c (cellEnd ptn0 level c) s)
    else s

/-- A run of singleton cells costs one unit of fuel each and does nothing. -/
theorem passGo_skip {σ : Type} (stepC : Nat → Nat → σ → σ) (hid : ∀ c s, stepC c c s = s)
    {ptn0 : Array Nat} {level n : Nat} (hs : ptn0.size = n) :
    ∀ (k a F : Nat) (s : σ), a + k ≤ n → k ≤ F →
      (∀ j, a ≤ j → j < a + k → ptn0[j]! ≤ level) →
      passGo stepC ptn0 level n F a s = passGo stepC ptn0 level n (F - k) (a + k) s
  | 0, a, F, s, _, _, _ => by simp
  | k + 1, a, F, s, hk, hF, hle => by
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have ha : a < n := by omega
    have hce : cellEnd ptn0 level a = a := by
      unfold cellEnd
      obtain ⟨f, hf⟩ : ∃ f, ptn0.size - a = f + 1 := ⟨ptn0.size - a - 1, by omega⟩
      rw [hf, cellEnd.go, ite_eq_right (by have := hle a (Nat.le_refl _) (by omega); omega)]
    rw [passGo, ite_eq_left ha, hce, hid]
    rw [passGo_skip stepC hid hs k (a + 1) F' s (by omega) (by omega)
      (fun j h1 h2 => hle j (by omega) (by omega))]
    congr 1 <;> omega

/-- After a listed start `c`, the next listed start `b` lies past `c`'s cell, and every
position between closes a singleton cell. -/
theorem Skip.after_cell {ptn : Array Nat} {level n c b : Nat} (hs : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) (hc : c < n) (hsk : Skip ptn level c b) :
    cellEnd ptn level c < b ∧ ∀ j, cellEnd ptn level c < j → j < b → ptn[j]! ≤ level := by
  obtain ⟨h1, h2, h3, h4⟩ := Spec.cellEnd_spec hs hc hlast
  have hlt : cellEnd ptn level c < b := by
    have := hsk.lt
    have hst := hsk.start
    by_cases hne : cellEnd ptn level c < b
    · exact hne
    · have := h4 (b - 1) (by omega) (by omega)
      omega
  refine ⟨hlt, fun j hj1 hj2 => ?_⟩
  have hrun : AllSingle ptn level (cellEnd ptn level c + 1) b :=
    hsk.single.mono (by omega) (Nat.le_refl _)
  exact hrun.all (.inr (by simpa using h3)) j (by omega) hj2

/-- `e` ends the cell starting at `c`. -/
structure IsEnd (ptn : Array Nat) (level c e : Nat) : Prop where
  le : c ≤ e
  stop : ptn[e]! ≤ level
  run : ∀ i, c ≤ i → i < e → level < ptn[i]!
  size : e < ptn.size

theorem isEnd_cellEnd {ptn : Array Nat} {level n c : Nat} (hs : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) (hc : c < n) : IsEnd ptn level c (cellEnd ptn level c) :=
  have h := Spec.cellEnd_spec hs hc hlast
  ⟨h.1, h.2.2.1, h.2.2.2, by omega⟩

theorem Skip.after_end {ptn : Array Nat} {level c e b : Nat} (he : IsEnd ptn level c e)
    (hsk : Skip ptn level c b) : e < b ∧ ∀ j, e < j → j < b → ptn[j]! ≤ level := by
  have hlt : e < b := by
    have := hsk.lt
    have hst := hsk.start
    by_cases hne : e < b
    · exact hne
    · have := he.run (b - 1) (by omega) (by omega)
      omega
  refine ⟨hlt, fun j hj1 hj2 => ?_⟩
  have hrun : AllSingle ptn level (e + 1) b := hsk.single.mono (by have := he.le; omega) (Nat.le_refl _)
  exact hrun.all (.inr (by simpa using he.stop)) j (by omega) hj2

/-- The pass from a listed start `c` with successor `b`: `c`'s cell, then straight to `b`. -/
theorem passGo_node {σ : Type} (stepC : Nat → Nat → σ → σ) (hid : ∀ c s, stepC c c s = s)
    {ptn0 : Array Nat} {level n c b F : Nat} (s : σ) (hs : ptn0.size = n)
    (hlast : ptn0[n - 1]! ≤ level) (hc : c < n) (hsk : Skip ptn0 level c b) (hb : b ≤ n)
    (hF : n - c ≤ F) :
    ∃ F', n - b ≤ F' ∧ passGo stepC ptn0 level n F c s =
        passGo stepC ptn0 level n F' b (stepC c (cellEnd ptn0 level c) s) := by
  obtain ⟨hlt, hrun⟩ := hsk.after_cell hs hlast hc
  have h1 := (Spec.cellEnd_spec hs hc hlast).1
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  rw [passGo, ite_eq_left hc]
  refine ⟨F' - (b - (cellEnd ptn0 level c + 1)), by omega, ?_⟩
  rw [passGo_skip stepC hid hs (b - (cellEnd ptn0 level c + 1)) (cellEnd ptn0 level c + 1) F'
    _ (by omega) (by omega) (fun j h1 h2 => hrun j (by omega) (by omega))]
  rw [show cellEnd ptn0 level c + 1 + (b - (cellEnd ptn0 level c + 1)) = b by omega]

/-! ## Updating the list -/

/-- `upd cv a v`: `cv` with `a ↦ v`. -/
def upd (cv : Nat → Nat) (a v : Nat) : Nat → Nat := fun j => if j = a then v else cv j

@[simp] theorem upd_same (cv : Nat → Nat) (a v : Nat) : upd cv a v a = v := by simp [upd]

theorem upd_ne (cv : Nat → Nat) {a j : Nat} (v : Nat) (h : j ≠ a) : upd cv a v j = cv j := by
  simp [upd, h]

/-- Unlinking a singleton listed cell `c` between `prev` and `b`. -/
theorem Skip.prune {ptn : Array Nat} {level prev c b : Nat} (h1 : Skip ptn level prev c)
    (hc : ptn[c]! ≤ level) (h2 : Skip ptn level c b) : Skip ptn level prev b :=
  h1.trans_single hc h2.lt h2.single h2.start

/-- The cell `[c, e]` with `ptn[e]` closing it lies inside the run to its successor. -/
theorem Skip.inner {ptn : Array Nat} {level c e : Nat} (hce : c ≤ e)
    (hgt : ∀ i, c ≤ i → i < e → level < ptn[i]!) (he : ptn[e]! ≤ level) :
    Skip ptn level c (e + 1) where
  lt := by omega
  single := AllSingle.inner hgt
  start := by simpa using he

/-- The list invariant during a pass, at the listed start `c`: the list is valid up to
`prev` for the current partition, `prev` links to `c` (unless both are `0`), and from `c`
on it is valid for the current partition too. -/
structure PassL (cv : Nat → Nat) (ptn : Array Nat) (level n prev c : Nat) : Prop where
  pre : Seg cv ptn level 0 prev
  link : (prev = 0 ∧ c = 0) ∨ (cv prev = c ∧ Skip ptn level prev c)
  post : Seg cv ptn level c n

theorem PassL.init {cv : Nat → Nat} {ptn : Array Nat} {level n : Nat} (h : ListOk cv ptn level n) :
    PassL cv ptn level n 0 0 := ⟨.refl _, .inl ⟨rfl, rfl⟩, h⟩

theorem PassL.prev_lt {cv : Nat → Nat} {ptn : Array Nat} {level n prev c : Nat}
    (h : PassL cv ptn level n prev c) : prev ≤ c ∧ (prev = c → c = 0) := by
  rcases h.link with ⟨rfl, rfl⟩ | ⟨-, hs⟩
  · exact ⟨Nat.le_refl _, fun _ => rfl⟩
  · exact ⟨Nat.le_of_lt hs.lt, fun h => absurd hs.lt (by omega)⟩

theorem PassL.done {cv : Nat → Nat} {ptn : Array Nat} {level n prev : Nat} (hn : 0 < n)
    (h : PassL cv ptn level n prev n) : ListOk cv ptn level n := by
  rcases h.link with ⟨-, h0⟩ | ⟨he, hs⟩
  · omega
  · have := h.pre.snoc (by rw [he]; exact hs); rwa [he] at this

/-- The listed start `c` (with `c < n`) is followed by `cv c`. -/
theorem PassL.next {cv : Nat → Nat} {ptn : Array Nat} {level n prev c : Nat}
    (h : PassL cv ptn level n prev c) (hc : c < n) :
    Skip ptn level c (cv c) ∧ Seg cv ptn level (cv c) n := by
  cases h.post with
  | refl => omega
  | step hs hr => exact ⟨hs, hr⟩

/-- The prefix up to `c`, when `c` stays listed. -/
theorem PassL.upTo {cv : Nat → Nat} {ptn : Array Nat} {level n prev c : Nat}
    (h : PassL cv ptn level n prev c) : Seg cv ptn level 0 c := by
  rcases h.link with ⟨rfl, rfl⟩ | ⟨he, hs⟩
  · exact .refl _
  · have := h.pre.snoc (by rw [he]; exact hs); rwa [he] at this

/-- `c` stays listed, unchanged: move on to its successor. -/
theorem PassL.keep {cv : Nat → Nat} {ptn : Array Nat} {level n prev c : Nat}
    (h : PassL cv ptn level n prev c) (hc : c < n) : PassL cv ptn level n c (cv c) := by
  obtain ⟨hs, hr⟩ := h.next hc
  exact ⟨h.upTo, .inr ⟨rfl, hs⟩, hr⟩

/-- `c` is a singleton cell other than `0`: unlink it (`cv prev = cv c`). -/
theorem PassL.prune {cv : Nat → Nat} {ptn : Array Nat} {level n prev c : Nat}
    (h : PassL cv ptn level n prev c) (hc : c < n) (hc0 : c ≠ 0) (hsing : ptn[c]! ≤ level) :
    PassL (upd cv prev (cv c)) ptn level n prev (cv c) := by
  obtain ⟨hs, hr⟩ := h.next hc
  rcases h.link with ⟨-, h0⟩ | ⟨he, hp⟩
  · exact absurd h0 hc0
  · have hpc := hp.lt
    have hcn := hs.lt
    refine ⟨h.pre.congr (fun j _ h2 => upd_ne _ _ (by omega)) (fun _ _ _ => rfl),
      .inr ⟨upd_same _ _ _, hp.prune hsing hs⟩,
      hr.congr (fun j h1 _ => upd_ne _ _ (by omega)) (fun _ _ _ => rfl)⟩

/-- A trivial split of the listed cell `[c, e]` at `c2` (`ptn[c2] := level`, `c ≤ c2 < e`):
link `c2 + 1` after `c`, and move on with `prev = c2 + 1`. -/
theorem PassL.split {cv : Nat → Nat} {ptn : Array Nat} {level n prev c c2 : Nat}
    (h : PassL cv ptn level n prev c) (hc : c < n) {e : Nat} (he : IsEnd ptn level c e) (h1 : c ≤ c2) (h2 : c2 < e) :
    PassL (upd (upd cv (c2 + 1) (cv c)) c (c2 + 1)) (ptn.set! c2 level) level n (c2 + 1) (cv c) := by
  obtain ⟨hs, hr⟩ := h.next hc
  obtain ⟨hlt, -⟩ := hs.after_end he
  have hgt := he.run
  have hpc := h.prev_lt
  have hset : ∀ j, j ≠ c2 → (ptn.set! c2 level)[j]! = ptn[j]! := fun j hj => by
    rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hj)]
  have hc2n : c2 < ptn.size := by have := he.size; omega
  have hset2 : (ptn.set! c2 level)[c2]! = level := by
    rw [Array.getElem!_set!_self _ _ _ hc2n]
  let cv' := upd (upd cv (c2 + 1) (cv c)) c (c2 + 1)
  have hcv'c : cv' c = c2 + 1 := upd_same _ _ _
  have hcv'1 : cv' (c2 + 1) = cv c := by
    simp only [cv']; rw [upd_ne _ _ (by omega), upd_same]
  have hpre : Seg cv' (ptn.set! c2 level) level 0 c :=
    h.upTo.congr (fun j _ h2 => by simp only [cv']; rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega)])
      (fun j _ h2 => hset j (by omega))
  have hsk1 : Skip (ptn.set! c2 level) level c (c2 + 1) :=
    Skip.inner (by omega) (fun i h1 h2 => by rw [hset i (by omega)]; exact hgt i h1 (by omega))
      (by rw [hset2]; exact Nat.le_refl _)
  have hsk2 : Skip (ptn.set! c2 level) level (c2 + 1) (cv c) := {
    lt := by omega
    single := by
      have hin : AllSingle (ptn.set! c2 level) level (c2 + 1 + 1) (e + 1) :=
        (AllSingle.inner (ptn := ptn.set! c2 level) (level := level) (a := c2 + 1)
          (e := e)
          (fun i h1 h2 => by rw [hset i (by omega)]; exact hgt i (by omega) h2))
      refine hin.append ((hs.single.mono (by omega) (Nat.le_refl _)).congr fun j h1 h2 => ?_)
      exact hset j (by omega)
    start := by rw [hset _ (by omega)]; exact hs.start }
  refine ⟨?_, .inr ⟨hcv'1, hsk2⟩, ?_⟩
  · have := hpre.snoc (by rw [hcv'c]; exact hsk1); rwa [hcv'c] at this
  · exact hr.congr (fun j h1 _ => by
        rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega)])
      (fun j h1 _ => hset j (by omega))

theorem Seg.append {cv : Nat → Nat} {ptn : Array Nat} {level a b c : Nat}
    (h1 : Seg cv ptn level a b) (h2 : Seg cv ptn level b c) : Seg cv ptn level a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-- A link followed by a run of singletons. -/
theorem Skip.extend {ptn : Array Nat} {level a b d : Nat} (h : Skip ptn level a b)
    (hr : AllSingle ptn level b d) (hbd : b ≤ d) (hd : ptn[d - 1]! ≤ level) :
    Skip ptn level a d where
  lt := by have := h.lt; omega
  single := h.single.append hr
  start := hd

/-! ## Re-linking the fragments of a nontrivial split

After the nontrivial pass splits the listed cell `[c, e]`, `ptn'` is the new partition
(equal to the old one from `e` on), and the C walks the fragments of `[c, e]`, linking
each nonsingleton fragment other than the first after `prev`. -/

/-- The walk at fragment start `p`: the list from `c` reaches `prev`, which links to `nxt`,
and `prev` is followed by `p` (or `prev = p = c`). -/
structure SpliceInv (cv : Nat → Nat) (ptn : Array Nat) (level c nxt prev p : Nat) : Prop where
  seg : Seg cv ptn level c prev
  link : cv prev = nxt
  skip : (prev = c ∧ p = c) ∨ Skip ptn level prev p
  cp : c ≤ p

theorem SpliceInv.init (cv : Nat → Nat) (ptn : Array Nat) (level c nxt : Nat) :
    SpliceInv (upd cv c nxt) ptn level c nxt c c :=
  ⟨.refl _, upd_same _ _ _, .inl ⟨rfl, rfl⟩, Nat.le_refl _⟩

theorem SpliceInv.prev_le {cv : Nat → Nat} {ptn : Array Nat} {level c nxt prev p : Nat}
    (h : SpliceInv cv ptn level c nxt prev p) : c ≤ prev ∧ (prev < p ∨ (prev = c ∧ p = c)) := by
  refine ⟨h.seg.le, ?_⟩
  rcases h.skip with h' | h'
  · exact .inr h'
  · exact .inl h'.lt

/-- The fragment `[p, q]` is linked in after `prev`. -/
theorem SpliceInv.link_in {cv : Nat → Nat} {ptn : Array Nat} {level c nxt prev p q : Nat}
    (h : SpliceInv cv ptn level c nxt prev p) (hpc : p ≠ c) (hpq : p ≤ q)
    (hgt : ∀ i, p ≤ i → i < q → level < ptn[i]!) (hq : ptn[q]! ≤ level) :
    SpliceInv (upd (upd cv p nxt) prev p) ptn level c nxt p (q + 1) := by
  have hsk : Skip ptn level prev p := by
    rcases h.skip with ⟨-, h'⟩ | h'
    · exact absurd h' hpc
    · exact h'
  have hlt := hsk.lt
  have hseg : Seg (upd (upd cv p nxt) prev p) ptn level c prev :=
    h.seg.congr (fun j _ h2 => by rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega)])
      (fun _ _ _ => rfl)
  refine ⟨?_, ?_, .inr (Skip.inner hpq hgt hq), by have := h.cp; omega⟩
  · have := hseg.snoc (cv := upd (upd cv p nxt) prev p) (by rw [upd_same]; exact hsk)
    rwa [upd_same] at this
  · rw [upd_ne _ _ (by omega), upd_same]

/-- The first fragment `[c, q]` stays as it is. -/
theorem SpliceInv.first {cv : Nat → Nat} {ptn : Array Nat} {level c nxt prev q : Nat}
    (h : SpliceInv cv ptn level c nxt prev c) (hpq : c ≤ q)
    (hgt : ∀ i, c ≤ i → i < q → level < ptn[i]!) (hq : ptn[q]! ≤ level) :
    SpliceInv cv ptn level c nxt prev (q + 1) := by
  have hpc : prev = c := by
    rcases h.skip with ⟨h', -⟩ | h'
    · exact h'
    · have := h'.lt; have := h.seg.le; omega
  subst hpc
  exact ⟨h.seg, h.link, .inr (Skip.inner hpq hgt hq), by omega⟩

/-- A singleton fragment `[p, p]` other than the first is skipped. -/
theorem SpliceInv.single {cv : Nat → Nat} {ptn : Array Nat} {level c nxt prev p : Nat}
    (h : SpliceInv cv ptn level c nxt prev p) (hpc : p ≠ c) (hp : ptn[p]! ≤ level) :
    SpliceInv cv ptn level c nxt prev (p + 1) := by
  have hsk : Skip ptn level prev p := by
    rcases h.skip with ⟨-, h'⟩ | h'
    · exact absurd h' hpc
    · exact h'
  exact ⟨h.seg, h.link, .inr (hsk.extend (AllSingle.empty _ _ _ |>.snoc hp) (by omega)
    (by simpa using hp)), by have := h.cp; omega⟩

/-- The walk is done at `e + 1`: back to the pass invariant, with `prev` the last linked
fragment. `ptn'` is the partition after the split, equal to `ptn` from `e` on. -/
theorem PassL.splice {cv cv' : Nat → Nat} {ptn ptn' : Array Nat} {level n prev c prev' : Nat}
    (h : PassL cv ptn level n prev c) (hc : c < n) {e : Nat} (he : IsEnd ptn level c e) (hlow : ∀ j, j < c → ptn'[j]! = ptn[j]!)
    (hhigh : ∀ j, e ≤ j → ptn'[j]! = ptn[j]!)
    (hcvlow : ∀ j, j < c → cv' j = cv j) (hcvhigh : ∀ j, e < j → cv' j = cv j)
    (hsp : SpliceInv cv' ptn' level c (cv c) prev' (e + 1)) :
    PassL cv' ptn' level n prev' (cv c) := by
  obtain ⟨hs, hr⟩ := h.next hc
  obtain ⟨hlt, -⟩ := hs.after_end he
  have hce := he.le
  have hpre : Seg cv' ptn' level 0 c :=
    h.upTo.congr (fun j _ h2 => hcvlow j h2) (fun j _ h2 => hlow j h2)
  have hsk : Skip ptn' level prev' (e + 1) := by
    rcases hsp.skip with ⟨-, h'⟩ | h'
    · omega
    · exact h'
  have hrun : AllSingle ptn' level (e + 1) (cv c) :=
    (hs.single.mono (by omega) (Nat.le_refl _)).congr fun j h1 h2 => hhigh j (by omega)
  refine ⟨hpre.append hsp.seg, .inr ⟨hsp.link, hsk.extend hrun (by omega) ?_⟩, ?_⟩
  · rw [hhigh _ (by omega)]; exact hs.start
  · exact hr.congr (fun j h1 _ => hcvhigh j (by omega)) (fun j h1 _ => hhigh j (by omega))

/-- A nontrivial pass with no split at `c` (its counts are equal) still overwrites `cv` on
`c`'s cell; restoring `cv c` gives `keep`. -/
theorem PassL.restore {cv cv' : Nat → Nat} {ptn : Array Nat} {level n prev c : Nat}
    (h : PassL cv ptn level n prev c) (hc : c < n) {e : Nat} (he : IsEnd ptn level c e) (hcvlow : ∀ j, j < c → cv' j = cv j)
    (hcvhigh : ∀ j, e < j → cv' j = cv j) :
    PassL (upd cv' c (cv c)) ptn level n c (cv c) := by
  obtain ⟨hs, hr⟩ := h.next hc
  obtain ⟨hlt, -⟩ := hs.after_end he
  have := hs.lt
  refine ⟨h.upTo.congr (fun j _ h2 => by rw [upd_ne _ _ (by omega)]; exact hcvlow j h2)
      (fun _ _ _ => rfl), .inr ⟨upd_same _ _ _, hs⟩,
    hr.congr (fun j h1 _ => by rw [upd_ne _ _ (by omega)]; exact hcvhigh j (by omega))
      (fun _ _ _ => rfl)⟩

/-- `refine`'s entry builds the list by the same walk over all of `[0, n)`, starting from
`cv 0 = n`. -/
theorem SpliceInv.built {cv : Nat → Nat} {ptn : Array Nat} {level n prev : Nat} (hn : 0 < n)
    (h : SpliceInv cv ptn level 0 n prev n) : ListOk cv ptn level n := by
  rcases h.skip with ⟨-, h'⟩ | h'
  · omega
  · have := h.seg.snoc (by rw [h.link]; exact h'); rwa [h.link] at this

/-! ## HexGraphIso's fused passes are `passGo` -/

theorem trivialGo_eq {n : Nat} (level : Nat) (gRow : VSet n) (ptn0 : Array Nat) :
    ∀ (F c : Nat) (st : RefineSt n), refineTrivialFast.go level gRow ptn0 F c st =
      passGo (trivialCell level gRow) ptn0 level n F c st
  | 0, _, _ => rfl
  | F + 1, c, st => by
    rw [refineTrivialFast.go, passGo]
    split
    · exact trivialGo_eq level gRow ptn0 F _ _
    · rfl

theorem nontrivialGo_eq {n : Nat} (ctx : Ctx n) (level : Nat) (ws : VSet n) (ptn0 : Array Nat) :
    ∀ (F c : Nat) (st : RefineSt n), refineNontrivialFast.go ctx level ws ptn0 F c st =
      passGo (nontrivialCell ctx level ws) ptn0 level n F c st
  | 0, _, _ => rfl
  | F + 1, c, st => by
    rw [refineNontrivialFast.go, passGo]
    split
    · exact nontrivialGo_eq ctx level ws ptn0 F _ _
    · rfl

theorem trivialCell_id {n : Nat} (level : Nat) (gRow : VSet n) (c : Nat) (st : RefineSt n) :
    trivialCell level gRow c c st = st := by simp [trivialCell]

theorem nontrivialCell_id {n : Nat} (ctx : Ctx n) (level : Nat) (ws : VSet n) (c : Nat)
    (st : RefineSt n) : nontrivialCell ctx level ws c c st = st := by simp [nontrivialCell]

end NautyVerified.Proofs.Refine.CellList
