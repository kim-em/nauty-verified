import CompCert4Lean.Allocator.Analyses

namespace NautyVerified.Build.AllocationDead
open CompCert4Lean Allocator

def filterBlock (f : XFunction) (l : Liveness) (index : Nat) (b : XBlock) (removed : Nat) :
    XBlock × Nat :=
  let code := (b.instructions.foldr (fun instruction s =>
    (liveBefore f instruction s.1, eliminateInstruction f instruction s.1 ++ s.2))
    (l.after[index]?.getD {}, [])).2
  ({ b with instructions := code }, removed + b.instructions.length - code.length)

private def update (fn : Nat → XBlock → Nat → XBlock × Nat) (s : Array XBlock × Nat) (i : Nat) :=
  match s.1[i]? with
  | none => s
  | some b =>
    let (b, n) := fn i b s.2
    (s.1.set! i b, n)

/-- Traverse the original blocks in index order and accumulate the removal count. -/
def walk (fn : Nat → XBlock → Nat → XBlock × Nat) (index removed : Nat) :
    List XBlock → List XBlock × Nat
  | [] => ([], removed)
  | b :: tail =>
    let (newBlock, n) := fn index b removed
    let (rest, n) := walk fn (index+1) n tail
    (newBlock :: rest, n)

private theorem walk_eq (fn : Nat → XBlock → Nat → XBlock × Nat) (pre rest : List XBlock) (n : Nat) :
    (List.range' pre.length rest.length).foldl (update fn) ((pre ++ rest).toArray, n) =
      let (bs, count) := walk fn pre.length n rest
      ((pre ++ bs).toArray, count) := by
  induction rest generalizing pre n with
  | nil => simp [walk]
  | cons b bs ih =>
    rw [List.length_cons, List.range'_succ, List.foldl_cons]
    simp only [update, List.getElem?_toArray, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero]
    generalize eq : fn pre.length b n = out
    rcases out with ⟨b', n'⟩
    have set_eq : (pre ++ b :: bs).toArray.set! pre.length b' =
        ((pre ++ [b']) ++ bs).toArray := by
      apply Array.toList_inj.mp
      simp [List.set_append_right, List.append_assoc]
    simp only [set_eq]
    have ihStep := ih (pre ++ [b']) n'
    simp only [List.length_append, List.length_singleton] at ihStep
    rw [ihStep]
    simp [walk, eq, List.append_assoc]

/-- Earlier writes to the block array preserve every later input block. -/
theorem eliminate_eq (f : XFunction) (l : Liveness) :
    eliminateDeadCode f l =
      let (bs, n) := walk (filterBlock f l) 0 0 f.blocks.toList
      ({ f with blocks := bs.toArray }, n) := by
  have h := walk_eq (filterBlock f l) [] f.blocks.toList 0
  simp only [List.nil_append, List.length_nil, Array.toArray_toList, Array.length_toList] at h
  let finish (s : Array XBlock × Nat) := ({ f with blocks := s.1 }, s.2)
  let body (i : Nat) (s : Array XBlock × Nat) : Id (ForInStep (Array XBlock × Nat)) :=
    pure (.yield (update (filterBlock f l) s i))
  calc
    _ = finish (forIn (m := Id) (List.range' 0 [:f.blocks.size].size) (f.blocks, 0) body) := by
      unfold eliminateDeadCode
      simp only [Std.Legacy.Range.forIn_eq_forIn_range']
      apply congrArg finish
      congr 1
      funext i s
      cases e : s.1[i]? <;> simp [body, update, filterBlock, e]
    _ = _ := by
      simp only [body, List.forIn_pure_yield_eq_foldl]
      simpa [finish, Std.Legacy.Range.size, pure] using congrArg finish h
end NautyVerified.Build.AllocationDead
