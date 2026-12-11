import NautyVerified.Build.AllocationIndex
import CompCert4Lean.Allocator.Analyses
import Std.Data.TreeMap.Lemmas

namespace NautyVerified.Build.LiveTrace
open CompCert4Lean Allocator AllocationIndex

deriving instance DecidableEq for AllocationIndex.Tree

private theorem unpack {α : Type} (t : Std.DTreeMap.Internal.Impl Nat (fun _ => α)) :
    (pack t).impl = t := by
  induction t <;> simp [pack, Tree.impl, *]

private def same (a b : IndexSet) : Bool := decide (pack a.inner.inner.inner = pack b.inner.inner.inner)

private theorem same_eq (a b : IndexSet) (h : same a b = true) : a = b := by
  have e := congrArg Tree.impl (of_decide_eq_true h)
  simp only [unpack] at e
  obtain ⟨⟨⟨_, _⟩⟩⟩ := a
  obtain ⟨⟨⟨_, _⟩⟩⟩ := b
  congr

/-- The set identifiers record each read and write by one production worklist step. -/
structure Row where
  node : Nat
  inputs : List Nat
  old : Nat
  after : Nat
  before : Nat
  changed : Bool
  deriving Lean.ToExpr

abbrev Store := Std.TreeMap Nat Nat

structure Work where
  pending : List Nat
  queued : IndexSet
  before : Store := {}
  after : Store := {}

def atId (n : Nat) (s : Store) (i : Nat) := if i < n then s[i]?.getD 0 else 0

def array (d : Nat → IndexSet) (n : Nat) (s : Store) := Array.ofFn (fun i : Fin n => d (atId n s i))

def materialize (d : Nat → IndexSet) (n : Nat) (w : Work) : Liveness :=
  ⟨array d n w.before, array d n w.after⟩

private theorem get_array (d : Nat → IndexSet) (hz : d 0 = {}) (n : Nat) (t : Store) (i : Nat) :
    ((array d n t)[i]?).getD {} = d (atId n t i) := by
  by_cases h : i < n <;> simp [array, atId, h, hz]

private theorem set_array (d : Nat → IndexSet) (n : Nat) (t : Store) (i v : Nat) :
    (array d n t).set! i (d v) = array d n (t.insert i v) := by
  apply Array.ext
  · simp [array]
  · intro k h₁ h₂
    by_cases eq : i = k
    · subst k; simp [array, atId, Std.TreeMap.getElem?_insert]
    · have hk : k < n := by simpa [array] using h₂
      simp [array, atId, Std.TreeMap.getElem?_insert, hk, eq]

private def afterSet (d : Nat → IndexSet) (ids : List Nat) :=
  ids.foldl (fun s i => setUnion s (d i)) {}

def valid (get : Nat → Option XBlock) (transfer : XInstruction → IndexSet → IndexSet)
    (d : Nat → IndexSet) (r : Row) : Bool :=
  match get r.node with
  | none => false
  | some b =>
    same (afterSet d r.inputs) (d r.after) &&
    same (b.instructions.foldr transfer (d r.after)) (d r.before) &&
    ((!sameIndexSet (d r.before) (d r.old)) == r.changed)

def enqueue (ps : List Nat) (qs : IndexSet) (b : XBlock) (changed : Bool) : List Nat × IndexSet :=
  if changed then b.predecessors.foldl (fun (p, q) i => if q.contains i then (p, q)
    else (i :: p, q.insert i)) (ps, qs) else (ps, qs)

def accept (n : Nat) (b : XBlock) (i : Nat) (s : Work) (r : Row) : Bool :=
  i == r.node && b.successors.map (atId n s.before) == r.inputs && atId n s.before i == r.old

def advance (b : XBlock) (r : Row) (rest : List Nat) (s : Work) : Work :=
  let (p, q) := enqueue rest (s.queued.erase r.node) b r.changed
  ⟨p, q, s.before.insert r.node r.before, s.after.insert r.node r.after⟩

def replay (n : Nat) (get : Nat → Option XBlock) : List Row → Work → Option Work
  | [], w => if w.pending.isEmpty then some w else none
  | r :: rs, w => do
    let i :: ps := w.pending | none
    let b ← get r.node
    if accept n b i w r then replay n get rs (advance b r ps w) else none

private theorem after_eq (d : Nat → IndexSet) (idAt : Nat → Nat) (xs : List Nat) :
    xs.foldl (fun acc i => setUnion acc (d (idAt i))) {} = afterSet d (xs.map idAt) := by
  simp [afterSet, List.foldl_map]

private theorem step (f : XFunction) (d : Nat → IndexSet) (hz : d 0 = {})
    (n fuel : Nat) (w : Work) (r : Row) (i : Nat) (ps : List Nat) (b : XBlock)
    (hp : w.pending = i :: ps) (hb : f.blocks[r.node]? = some b)
    (ha : accept n b i w r = true) (hv : valid (fun k => f.blocks[k]?) (liveBefore f) d r = true) :
    livenessWorklist f (fuel + 1) w.pending w.queued (materialize d n w) =
      let t := advance b r ps w
      livenessWorklist f fuel t.pending t.queued (materialize d n t) := by
  simp only [accept, Bool.and_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨rfl, ins⟩, old⟩ := ha
  simp only [valid, hb, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨post, pre⟩, changeBit⟩ := hv
  rw [hp, livenessWorklist, hb]
  simp only [materialize, get_array d hz, after_eq, ins, same_eq _ _ post, same_eq _ _ pre, old,
    changeBit, set_array]
  rfl

theorem replay_sound (f : XFunction) (d : Nat → IndexSet) (hz : d 0 = {})
    (n : Nat) (rows : List Row) (w out : Work) (fuel : Nat)
    (hv : rows.all (valid (fun i => f.blocks[i]?) (liveBefore f) d) = true)
    (hr : replay n (fun i => f.blocks[i]?) rows w = some out) (hf : rows.length < fuel) :
    livenessWorklist f fuel w.pending w.queued (materialize d n w) = .ok (materialize d n out) := by
  induction rows generalizing w fuel with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      cases pend : w.pending with
      | cons i is => simp [replay, pend] at hr
      | nil =>
        have eq : w = out := by simpa [replay, pend] using hr
        subst out
        rfl
  | cons r rs ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      obtain ⟨v, vs⟩ := hv
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hf
      cases pend : w.pending with
      | nil => simp [replay, pend] at hr
      | cons i ps =>
        cases hb : f.blocks[r.node]? with
        | none => simp [replay, pend, hb] at hr
        | some b =>
          by_cases a : accept n b i w r = true
          · rw [← pend, step _ _ hz _ _ _ _ _ _ _ pend hb a v]
            apply ih _ _ vs _ hf
            simpa [replay, pend, hb, a] using hr
          · simp [replay, pend, hb, a] at hr

def start (n : Nat) : Work :=
  let nodes := (List.range n).reverse
  ⟨nodes, setOfList nodes, {}, {}⟩

def fuel (f : XFunction) := (f.blocks.size + 1) * (f.blocks.size + 1) * (f.variables.size + 1)

private theorem empty_array (d : Nat → IndexSet) (hz : d 0 = {}) (n : Nat) :
    array d n {} = Array.replicate n ({} : IndexSet) := by
  apply Array.ext <;> simp [array, atId, hz]

/-- Local transfer checks and a replay of the queue and set identifiers imply the
result of the production liveness analysis. -/
theorem analyze_of_trace (f : XFunction) (d : Nat → IndexSet) (rows : List Row) (out : Work)
    (live : Liveness) (get : Nat → Option XBlock) (hg : (fun i => f.blocks[i]?) = get)
    (hz : d 0 = {}) (hv : rows.all (valid get (liveBefore f) d) = true)
    (hr : replay f.blocks.size get rows (start f.blocks.size) = some out)
    (hf : rows.length < fuel f) (he : materialize d f.blocks.size out = live) :
    analyzeLiveness f = .ok live := by
  subst get
  have h := replay_sound f d hz _ _ _ _ _ hv hr hf
  simpa only [start, materialize, empty_array d hz, analyzeLiveness, fuel] using h.trans (congrArg Except.ok he)

def consume (n : Nat) (get : Nat → Option XBlock) (w : Work) (r : Row) : Option Work := do
  let i :: ps := w.pending | none
  let b ← get r.node
  if accept n b i w r then some (advance b r ps w) else none

private theorem cons_replay (n : Nat) (get : Nat → Option XBlock) (r : Row) (rs : List Row)
    (w : Work) : replay n get (r :: rs) w = (consume n get w r >>= replay n get rs) := by
  cases hp : w.pending with
  | nil => simp [replay, consume, hp]
  | cons i ps =>
    cases hb : get r.node with
    | none => simp [replay, consume, hp, hb]
    | some b =>
      cases ha : accept n b i w r <;> simp [replay, consume, hp, hb, ha]

theorem join (n : Nat) (get : Nat → Option XBlock) (xs ys : List Row) (w v z : Work)
    (hp : xs.foldlM (consume n get) w = some v) (hr : replay n get ys v = some z) :
    replay n get (xs ++ ys) w = some z := by
  induction xs generalizing w with
  | nil => simpa using ((Option.some.inj hp) ▸ hr : replay n get ys w = some z)
  | cons r rs ih =>
    simp only [List.foldlM_cons] at hp
    simp only [List.cons_append, cons_replay]
    cases h : consume n get w r with
    | none => simp [h] at hp
    | some t =>
      simp only [h] at hp ⊢
      exact ih t hp

end NautyVerified.Build.LiveTrace
