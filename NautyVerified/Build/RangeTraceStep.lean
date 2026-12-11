import NautyVerified.Build.AllocationRanges

/-! The production splitter discovers range equalities while merging maps.
Collect those equalities in reverse order, then replay them against the parent array. -/

namespace NautyVerified.Build.RangePlan
open CompCert4Lean Allocator

abbrev Pair := Nat × Nat

def unify (pair : Pair) (p : Array Nat) : Array Nat :=
  let l := rangeRoot p pair.1
  let r := rangeRoot p pair.2
  if l == r then p else p.set! (max l r) (min l r)

def applyPairs (rev : List Pair) (p : Array Nat) := rev.foldr unify p

private def remember (x y : Nat) (rev : List Pair) := if x == y then rev else (x,y) :: rev

private theorem unifying (x y : Nat) (rev : List Pair) (p : Array Nat) :
    unify (x,y) (applyPairs rev p) = applyPairs (remember x y rev) p := by
  by_cases e : x = y
  · subst y; simp [unify, remember]
  · simp [remember, e, applyPairs]

private theorem unify_state (x y : Nat) (s : RangeState) :
    unifyRanges x y s = { s with parents := unify (x,y) s.parents } := by
  by_cases e : rangeRoot s.parents x = rangeRoot s.parents y <;> simp [unifyRanges, unify, e]

private theorem apply_one (x y : Nat) (s : RangeState) (rev : List Pair) :
    unifyRanges x y { s with parents := applyPairs rev s.parents } =
      { s with parents := applyPairs (remember x y rev) s.parents } := by
  rw [unify_state]
  simp only [unifying]

def addPair (acc : IndexMap × List Pair) (k v : Nat) :=
  match acc.1[k]? with
  | none => (acc.1.insert k v, acc.2)
  | some old => (acc.1, remember old v acc.2)

def merge (left right : IndexMap) (rev : List Pair) := right.foldl addPair (left,rev)

private def data (s : RangeState) (r : IndexMap × List Pair) : IndexMap × RangeState :=
  (r.1, { s with parents := applyPairs r.2 s.parents })

private theorem merge_fold (s : RangeState) (xs : List (Nat × Nat)) (r : IndexMap × List Pair) :
    xs.foldl (fun acc kv => match acc.1[kv.1]? with
       | none => (acc.1.insert kv.1 kv.2, acc.2) | some prev => (acc.1, unifyRanges prev kv.2 acc.2)) (data s r) =
      data s (xs.foldl (fun acc x => addPair acc x.1 x.2) r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    rcases r with ⟨m,l⟩
    simp only [List.foldl_cons, data, addPair]
    cases h : m[k]? with
    | none => exact ih (m.insert k v,l)
    | some prev => simp only [apply_one prev v s l]; exact ih (m, remember prev v l)

theorem merge_eq (s : RangeState) (a b : IndexMap) (rev : List Pair) :
    mergeRanges a b { s with parents := applyPairs rev s.parents } = data s (merge a b rev) := by
  unfold mergeRanges merge
  simp only [Std.TreeMap.foldl_eq_foldl_toList]
  exact merge_fold s b.toList (a,rev)

def successors (base : RangeState) (is : List Nat) (a : IndexMap) (rev : List Pair) :=
  is.foldl (fun (m,l) i => merge m (base.entries[i]?.getD {}).before l) (a,rev)

def definitions (after : IndexMap) (ds : List (Nat × Nat)) (rev : List Pair) :=
  ds.foldl (fun ops (k,v) => match after[k]? with
    | none => ops | some live => remember v live ops) rev

private theorem defs_fold (s : RangeState) (a : IndexMap) (ds : List (Nat × Nat)) (rev : List Pair) :
    ds.foldl (fun st (k,v) => match a[k]? with
      | none => st | some r => unifyRanges v r st) { s with parents := applyPairs rev s.parents } =
      { s with parents := applyPairs (definitions a ds rev) s.parents } := by
  induction ds generalizing rev with
  | nil => rfl
  | cons kv ds ih =>
    rcases kv with ⟨k,v⟩
    simp only [List.foldl_cons, definitions]
    cases h : a[k]? with
    | none => exact ih rev
    | some r => simp only [apply_one v r s rev]; exact ih (remember v r rev)

structure Changes where
  before : IndexMap
  after : IndexMap
  pairs : List Pair

def describe (b : RangeInfo) (inputs : List IndexMap) : Changes :=
  let (after, ops) := inputs.foldl (fun s m => merge s.1 m s.2) (b.after, [])
  let ops := definitions after b.definitions.toList ops
  let across := b.definitions.foldl (fun m k _ => m.erase k) after
  let (before, ops) := merge b.before across ops
  let (before, ops) := merge before b.uses ops
  ⟨before, after, ops⟩

def changed (s : RangeState) (i : Nat) (b : RangeInfo) (d : Changes) : RangeState × Bool :=
  ({ s with
      parents := applyPairs d.pairs s.parents
      entries := s.entries.set! i { b with before := d.before, after := d.after } },
    d.before.size != b.before.size)

private def accSucc (i : Nat) (s : RangeState × IndexMap) : RangeState × IndexMap :=
  let p := mergeRanges s.2 (s.1.entries[i]?.getD {}).before s.1
  (p.2,p.1)

private theorem swapped (s : RangeState) (is : List Nat) (m : IndexMap) (l : List Pair) :
    is.foldl (fun acc i => accSucc i acc) (data s (m,l)).swap =
      (data s (successors s is m l)).swap := by
  induction is generalizing m l with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, accSucc, data, Prod.swap, merge_eq, successors]
    apply ih

private def succLoop (s : RangeState) (b : RangeInfo) := forIn (m := Id) b.successors (s,b.after)
  (fun i st => pure (.yield (accSucc i st)))

private theorem succ_eq (s : RangeState) (b : RangeInfo) : succLoop s b =
    (data s (successors s b.successors b.after [])).swap := by
  unfold succLoop
  rw [List.forIn_pure_yield_eq_foldl]
  exact swapped _ _ _ []

private def defLoop (a : IndexMap) (ds : List (Nat × Nat)) (s : RangeState) :=
  forIn (m := Id) ds s (fun x st => match a[x.1]? with
    | some v => pure (.yield (unifyRanges x.2 v st)) | _ => pure (.yield st))

private theorem def_eq (a : IndexMap) (ds : List (Nat × Nat)) (s : RangeState) (l : List Pair) :
    defLoop a ds { s with parents := applyPairs l s.parents } =
      { s with parents := applyPairs (definitions a ds l) s.parents } := by
  let update (k : Nat × Nat) (st : RangeState) := match a[k.1]? with
    | some v => unifyRanges k.2 v st | none => st
  have he (x : Nat × Nat) (st : RangeState) : (match a[x.1]? with
    | some v => pure (.yield (unifyRanges x.2 v st)) | _ => pure (.yield st) : Id (ForInStep RangeState)) =
    pure (.yield (update x st)) := by cases h : a[x.1]? <;> simp [update,h]
  simp only [defLoop, he, List.forIn_pure_yield_eq_foldl]
  have h := defs_fold s a ds l
  -- Exposing the pair projections gives the same fold on the list of definitions.
  have eqF : (fun (st : RangeState) (kv : Nat × Nat) => update kv st) =
      (fun st (k,v) => match a[k]? with | none => st | some r => unifyRanges v r st) := by
    funext st kv
    rcases kv with ⟨k,v⟩
    cases h : a[k]? <;> simp [update, h]
  rw [eqF]
  exact h

/-- The local maps determine both the updated entry and the ordered parent unions. -/
theorem step_eq (s : RangeState) (i : Nat) (b : RangeInfo) (hb : s.entries[i]? = some b) :
    splitStep i s = changed s i b (describe b (b.successors.map fun k => (s.entries[k]?.getD {}).before)) := by
  unfold splitStep
  rw [hb]
  let q := successors s b.successors b.after []
  let hsucc := succ_eq s b
  let hdef := def_eq q.1 b.definitions.toList s q.2
  simp only [Id.run, pure, bind]
  simp only [succLoop, accSucc, pure] at hsucc
  rw [hsucc]
  dsimp only [data, Prod.swap]
  simp only [defLoop, pure] at hdef
  dsimp only [q] at hdef
  rw (config := { transparency := .all }) [hdef]
  simp only [merge_eq, data]
  simp [changed, describe, successors, List.foldl_map]

end NautyVerified.Build.RangePlan
