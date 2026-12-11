import CompCert4Lean.Allocator.Spilling

namespace NautyVerified.Build.SpillWork
open CompCert4Lean Allocator

structure Work where
  pending : List (Nat × List Equation)
  visited : IndexSet
  blocks : Array XBlock
  state : SpillState

def next (get : Nat → Option XBlock) (spilled : IndexSet) (age : Nat) (w : Work) : Except String Work := do
  let (index, equations) :: pending := w.pending | return w
  if w.visited.contains index then return { w with pending }
  let some b := get index | throw "invalid block in spill traversal"
  let s := { w.state with equations, code := #[] }
  let (_, s) ← (b.instructions.forM (spillInstruction spilled age)).run s
  let blocks := w.blocks.set! index { b with instructions := s.code.toList }
  let more := b.successors.filterMap fun i =>
    match get i with
    | some block => if block.predecessors.length == 1 then some (i, s.equations) else none
    | none => none
  return ⟨more ++ pending, w.visited.insert index, blocks, s⟩

def run (f : XFunction) (spilled : IndexSet) (age fuel : Nat) (w : Work) :=
  spillTraversal f spilled age fuel w.pending w.visited w.blocks w.state

private theorem one (f : XFunction) (spilled : IndexSet) (age fuel : Nat) (w : Work) (hf : 0 < fuel) :
    run f spilled age (fuel + 1) w =
      (next (fun i => f.blocks[i]?) spilled age w >>= run f spilled age fuel) := by
  rcases w with ⟨ps, vs, bs, s⟩
  cases ps with
  | nil => cases fuel with
           | zero => omega
           | succ => rfl
  | cons p ps =>
    rcases p with ⟨i, eqs⟩
    by_cases seen : vs.contains i = true
    · simp [run, spillTraversal, next, seen, pure, Except.pure, bind, Except.bind]
    · cases h : f.blocks[i]? with
      | none => simp [run, spillTraversal, next, seen, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      | some b =>
        simp only [run, spillTraversal, next, seen, h, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
        rfl

def steps (action : Work → Except String Work) : Nat → Work → Except String Work
  | 0, w => .ok w
  | n+1, w => action w >>= steps action n

theorem many (f : XFunction) (spilled : IndexSet) (age fuel n : Nat) (w : Work) (hf : 0 < fuel) :
    run f spilled age (fuel+n) w =
      (steps (next (fun i => f.blocks[i]?) spilled age) n w >>= run f spilled age fuel) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, one _ _ _ _ _ (by omega), steps, bind_assoc]
    apply congrArg (Bind.bind _)
    funext v
    exact ih v

def start (f : XFunction) (get : Nat → Option XBlock) : Work :=
  let roots := f.entry :: (List.range f.blocks.size).filter fun i =>
    ((get i).map (fun b => b.predecessors.length != 1)).getD false
  let ps := (roots ++ List.range f.blocks.size).map fun i => (i, [])
  ⟨ps, {}, f.blocks, { variables := f.variables }⟩

def limit (f : XFunction) (w : Work) := w.pending.length + f.blocks.foldl (fun a b => a + b.successors.length) 0 + 1

def finish (f : XFunction) (r : Array XBlock × SpillState × IndexSet) : XFunction × Nat :=
  ({ f with blocks := r.1, variables := r.2.1.variables }, r.2.1.reloadsReused)

def ageForRound (r : Nat) := if r <= 10 then 3 else if r <= 20 then 1 else 0

theorem insert_eq (f : XFunction) (s : IndexSet) (r : Nat) :
    insertSpills f s r =
      let w := start f (fun i => f.blocks[i]?)
      let age := ageForRound r
      (do let out ← run f s age (limit f w) w
          return finish f out) := by
  rfl

def outcome (f : XFunction) (spilled : IndexSet) (age fuel : Nat) (w : Work) := do
  let out ← run f spilled age fuel w
  return finish f out

theorem prepend (f : XFunction) (get : Nat → Option XBlock) (hg : (fun i => f.blocks[i]?) = get)
    (s : IndexSet) (age fuel n : Nat) (hf : 0 < fuel) (w v : Work) (r : XFunction × Nat)
    (h : steps (next get s age) n w = .ok v) (tail : outcome f s age fuel v = .ok r) :
    outcome f s age (fuel + n) w = .ok r := by
  unfold outcome
  rw [many _ _ _ _ _ _ hf, hg, h]
  exact tail

theorem insert_of_run (f : XFunction) (get : Nat → Option XBlock) (hg : (fun i => f.blocks[i]?) = get)
    (s : IndexSet) (round : Nat) (w : Work) (k : Nat) (r : XFunction × Nat)
    (hi : start f get = w) (hl : limit f w = k) (hr : outcome f s (ageForRound round) k w = .ok r) :
    insertSpills f s round = .ok r := by
  rw [insert_eq]
  change outcome f s (ageForRound round) (limit f (start f _)) (start f _) = .ok r
  rw [hg, hi, hl]
  exact hr

end NautyVerified.Build.SpillWork
