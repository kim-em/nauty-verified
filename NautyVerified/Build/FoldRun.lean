import NautyVerified.Build.KernelArrays

namespace NautyVerified.Build.FoldRun

open Lean Elab Command

def chunk {α σ : Type} (step : σ → α → Except String σ) (xs : List α) (p : Nat × Nat × σ) :=
  ((xs.drop p.1).take p.2.1).foldlM step p.2.2

def remaining {α σ : Type} (step : σ → α → Except String σ) (xs : List α) (last : σ)
    (i : Nat) (s : σ) := (xs.drop i).foldlM step s = .ok last

theorem prepend {α σ : Type} (step : σ → α → Except String σ) (xs : List α) (last : σ)
    (i n : Nat) (a b : σ) (h : chunk step xs (i,n,a) = .ok b)
    (tail : remaining step xs last (i+n) b) : remaining step xs last i a := by
  unfold remaining at *
  unfold chunk at h
  conv => lhs; rw [← List.take_append_drop n (xs.drop i), List.foldlM_append, h]
  change (List.drop n (List.drop i xs)).foldlM step b = .ok last
  simpa [List.drop_drop, Nat.add_comm] using tail

/-- Emit a checked equality for each segment, then compose them using `foldlM_append`. -/
def verify {α σ : Type} [ToExpr σ] (name : Name) (xs : List α) (step : σ → α → Except String σ)
    (initial : σ) (stepTerm xsTerm initialTerm finalTerm chunkTerm : Term) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let mut states := #[initialTerm]
  let mut proofs := #[]
  let mut offsets := #[]
  let mut state := initial
  let mut i := 0
  let mut left := xs
  while !left.isEmpty do
    let group := left.take 32
    let n := group.length
    let .ok next := group.foldlM step state | throwError "{name} failed at entry {i}"
    left := left.drop n
    let nextTerm : Term ← if left.isEmpty then pure finalTerm else do
      let label := ns ++ name ++ .str `states s!"s{i+n}"
      liftCoreM <| addDecl <| .defnDecl {
        name := label, levelParams := [], type := toTypeExpr σ, value := toExpr next,
        hints := .abbrev, safety := .safe }
      pure (Source.rootIdent label)
    let pr := mkIdent (name ++ .str `chunks s!"c{i}")
    let s := states.back!
    elabCommand (← `(kernel_run $pr using array_for_eq, array_fold_eq, array_get_eq, array_set_eq :
      $chunkTerm ($(quote i), $(quote n), $s) = .ok $nextTerm))
    states := states.push nextTerm
    proofs := proofs.push (Source.rootIdent (ns ++ pr.getId))
    offsets := offsets.push (i, n)
    i := i + n
    state := next
  let mut tail : Term ← `(show remaining $stepTerm $xsTerm $finalTerm $(quote i) $finalTerm from rfl)
  for k in (List.range offsets.size).reverse do
    let (pos, len) := offsets[k]!
    tail ← `(prepend $stepTerm $xsTerm $finalTerm $(quote pos) $(quote len)
      $(states[k]!) $(states[k+1]!) $(proofs[k]!) $tail)
  elabCommand (← `(theorem $(mkIdent name) : List.foldlM $stepTerm $initialTerm $xsTerm = .ok $finalTerm :=
    $tail))

end NautyVerified.Build.FoldRun
