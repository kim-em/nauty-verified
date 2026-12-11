import NautyVerified.Build.AssignColors
import NautyVerified.Build.LookupTable
import Std.Data.TreeMap.Lemmas

namespace NautyVerified.Build.AssignColors
open CompCert4Lean Allocator Backend.Locations Foundation.Numbers.Rocq.Coq

structure Facts where
  adjacency : List Nat
  preferences : List Nat
  classId : Nat
  unspillable : Bool
  type : Common.AST.typ

def facts (vs : Nat → Option Variable) (as ps : Nat → Option IndexSet) (cs : Nat → Option SpillCost)
    (i : Nat) : Facts :=
  let info := (vs i).getD { type := .Tint }
  let cost := (cs i).getD {}
  let classId := match info.fixed with
    | some (.R r) => machineClass r
    | _ => if cost.stackOnly then 2 else registerClass info.type
  ⟨((as i).getD {}).toList, ((ps i).getD {}).toList, classId, cost.unspillable, info.type⟩

def sourceFacts (f : XFunction) (s : ColoringState) := facts (fun i => f.variables[i]?)
  (fun i => s.graph.adjacency[i]?) (fun i => s.graph.preferences[i]?) (fun i => s.graph.costs[i]?)

def decideLocation (c : AllocationContext) (info : Facts)
    (read : Nat → Option (Option loc)) (starts : Array Nat) : Except String (loc × Array Nat) := do
  let conflicts := info.adjacency.filterMap fun j => (read j).join
  let available := fun l => conflicts.all (locDisjoint l)
  let classId := info.classId
  let preferred := if classId == 2 then [] else preferredRegisters c classId
  let start := starts[classId]?.getD 0
  let pool := preferred.drop start ++ preferred.take start ++
    (if classId == 2 then [] else remainingRegisters c classId)
  match pool.find? (fun r => available (.R r)) with
  | some r =>
    let starts := if preferred.any (regEqual r) then starts.set! classId ((start + 1) % preferred.length) else starts
    return (.R r, starts)
  | none =>
    if info.unspillable then throw "unspillable temporary has no available machine register"
    let reused := info.preferences.findSome? fun j =>
      match (read j).join with
      | some (.S .Local offset ty) =>
        let myTy := info.type
        let l := loc.S .Local offset myTy
        if slotWords myTy <= slotWords ty && (intOfZ offset).toNat % slotAlignment myTy == 0 && available l
          then some l else none
      | _ => none
    return (reused.getD (lowestSlot conflicts info.type), starts)

def decision (c : AllocationContext) (f : XFunction) (s : ColoringState)
    (read : Nat → Option (Option loc)) (starts : Array Nat) (i : Nat) :=
  decideLocation c (sourceFacts f s i) (fun j => read (rangeRoot s.parents j)) starts

theorem pick_eq (c : AllocationContext) (f : XFunction) (s : ColoringState) (i : Nat)
    (colors : Array (Option loc)) (starts : Array Nat) :
    step (pick c f s) (colors, starts) i = (do
      let (l, next) ← decision c f s (fun j => colors[j]?) starts i
      return (colors.set! i (some l), next)) := by
  unfold step pick decision decideLocation
  have cls : (sourceFacts f s i).classId = nodeClass f s.graph i := rfl
  have adj : (sourceFacts f s i).adjacency = (s.graph.adjacency[i]?.getD {}).toList := rfl
  have prefs : (sourceFacts f s i).preferences = (s.graph.preferences[i]?.getD {}).toList := rfl
  have cost : (sourceFacts f s i).unspillable = (s.graph.costs[i]?.getD {}).unspillable := rfl
  have ty : (sourceFacts f s i).type = (variableInfo f i).type := rfl
  simp only [cls, adj, prefs, cost, ty]
  split
  · rename_i r he
    by_cases hp : (if nodeClass f s.graph i == 2 then [] else preferredRegisters c (nodeClass f s.graph i)).any (regEqual r) = true
    · simp only [he, hp, ite_true, bind, Except.bind, pure, Except.pure]
    · simp only [he, hp, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure]
  · rename_i he
    cases h : (s.graph.costs[i]?.getD {}).unspillable <;>
      simp only [he, Bool.false_eq_true, ite_false, ite_true, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] <;> rfl

abbrev Changes := Std.TreeMap Nat loc
abbrev PartialColors := Changes × Array Nat

def readPatches (base : Nat → Option (Option loc)) (n : Nat) (patch : Changes) (i : Nat) :=
  if i < n then match patch[i]? with
    | some l => some (some l)
    | none => base i
  else none

private def decode (base : Array (Option loc)) (patch : Changes) :=
  Array.ofFn fun i : Fin base.size => (readPatches (fun j => base[j]?) base.size patch i).join

private theorem read_eq (base : Array (Option loc)) (patch : Changes) :
    (fun j => (decode base patch)[j]?) = readPatches (fun j => base[j]?) base.size patch := by
  funext i
  by_cases h : i < base.size
  · cases e : patch[i]? <;> simp [decode, readPatches, h, e]
  · simp [decode, readPatches, h]

private theorem write_eq (base : Array (Option loc)) (p : Changes) (i : Nat) (l : loc) :
    (decode base p).set! i (some l) = decode base (p.insert i l) := by
  apply Array.ext
  · simp [decode]
  · intro k _ hk
    have h : k < base.size := by simpa [decode] using hk
    by_cases e : i = k
    · subst i; simp [decode, readPatches]
    · simp [decode, readPatches, h, e, Std.TreeMap.getElem?_insert]

def replayPick (c : AllocationContext) (info : Nat → Facts) (root : Nat → Nat)
    (base : Nat → Option (Option loc)) (n : Nat) (p : PartialColors) (i : Nat) :
    Except String PartialColors := do
  let (l, next) ← decideLocation c (info i) (fun k => readPatches base n p.1 (root k)) p.2
  return (p.1.insert i l, next)

def applyPatch (c : AllocationContext) (f : XFunction) (s : ColoringState) :=
  replayPick c (sourceFacts f s) (rangeRoot s.parents)

def slots (base : Array (Option loc)) (p : PartialColors) : Slots := (decode base p.1, p.2)

private theorem pick_patch (c : AllocationContext) (f : XFunction) (s : ColoringState)
    (base : Array (Option loc)) (p : PartialColors) (i : Nat) :
    step (pick c f s) (slots base p) i =
      (applyPatch c f s (fun j => base[j]?) base.size p i).map (slots base) := by
  rw [show slots base p = (decode base p.1, p.2) from rfl, pick_eq, read_eq]
  unfold applyPatch replayPick decision
  generalize decideLocation c (sourceFacts f s i)
    (fun k => readPatches (fun j => base[j]?) base.size p.1 (rangeRoot s.parents k)) p.2 = d
  cases d with
  | error => rfl
  | ok a => rcases a with ⟨l, next⟩; simp only [bind, Except.bind, pure, Except.pure, Except.map, slots, write_eq]

private theorem fold_patch (c : AllocationContext) (f : XFunction) (s : ColoringState)
    (base : Array (Option loc)) (p : PartialColors) (xs : List Nat) :
    xs.foldlM (step (pick c f s)) (slots base p) =
      (xs.foldlM (applyPatch c f s (fun j => base[j]?) base.size) p).map (slots base) := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldlM_cons, pick_patch]
    generalize applyPatch c f s (fun j => base[j]?) base.size p i = d
    cases d with
    | error => rfl
    | ok v => exact ih v

def recover (base : Nat → Option (Option loc)) (n : Nat) (patch : Changes) :=
  (LookupTable.values (fun i => (readPatches base n patch i).join) n 0).toArray

private theorem recover_eq (base : Array (Option loc)) (p : Changes) :
    decode base p = recover (fun i => base[i]?) base.size p := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < base.size <;> simp [decode, recover, LookupTable.values_get, hi]

def startPatches : PartialColors := ({}, #[0, 0])

private theorem first_slots (f : XFunction) : slots (initial f).1 startPatches = initial f := by
  unfold slots startPatches initial
  congr 1
  apply Array.ext_getElem?
  intro i
  rw [congrFun (read_eq _ _) i]
  generalize f.variables.map Variable.fixed = a
  by_cases h : i < a.size
  · simp [readPatches, h]
  · rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)]
    simp [readPatches, h]

theorem of_patches (c : AllocationContext) (f : XFunction) (s : ColoringState)
    (base : Nat → Option (Option loc)) (n : Nat) (last : PartialColors) (middle : Slots)
    (hb : (fun i => (initial f).1[i]?) = base) (hn : (initial f).1.size = n)
    (hp : s.stack.foldlM (applyPatch c f s base n) startPatches = .ok last)
    (hd : (recover base n last.1, last.2) = middle) :
    s.stack.foldlM (step (pick c f s)) (initial f) = .ok middle := by
  have eq := fold_patch c f s (initial f).1 startPatches s.stack
  rw [first_slots, hb, hn, hp] at eq
  apply eq.trans
  change Except.ok (decode (initial f).1 last.1, last.2) = Except.ok middle
  rw [recover_eq, hb, hn, hd]

def locate (c : AllocationContext) (present : Bool) (type : Common.AST.typ)
    (l : Option loc) : Except String loc := do
  if let some l := l then return l
  if present then throw "missing color for an interference node"
  match (registerPool c (registerClass type)).head? with
  | some r => return .R r
  | none => throw "empty machine register class"

private theorem collect_eq (c : AllocationContext) (f : XFunction) (s : ColoringState) (mid : Slots)
    (i : Nat) (a : Array loc) : step (collect c f s mid) a i =
      (locate c (s.graph.present.contains i) (variableInfo f i).type
        (mid.1[rangeRoot s.parents i]?).join).map (a.push ·) := by
  unfold step collect locate
  dsimp only
  cases hc : (mid.1[rangeRoot s.parents i]?).join with
  | some l => rfl
  | none =>
    cases hp : s.graph.present.contains i with
    | true => rfl
    | false =>
      cases hr : (registerPool c (registerClass (variableInfo f i).type)).head? with
      | none => rfl
      | some r => rfl

private theorem fold_gather (get : Nat → Except String loc) (xs : List Nat) (a : Array loc) :
    xs.foldlM (fun a i => (get i).map (a.push ·)) a =
      (xs.mapM get).map (fun ls => a ++ ls.toArray) := by
  induction xs generalizing a with
  | nil => simp [Except.map, pure, Except.pure]
  | cons i is ih =>
    rw [List.foldlM_cons, List.mapM_cons]
    cases h : get i with
    | error => rfl
    | ok l =>
      change is.foldlM _ (a.push l) = _
      rw [ih]
      cases hh : is.mapM get with
      | error => rfl
      | ok b =>
        change Except.ok (a.push l ++ b.toArray) = Except.ok (a ++ (l :: b).toArray)
        simp

def retrieve (c : AllocationContext) (vs : Nat → Option Variable) (ps : IndexSet)
    (roots : Nat → Nat) (read : Nat → Option (Option loc)) (i : Nat) :=
  locate c (ps.contains i) ((vs i).getD { type := .Tint }).type (read (roots i)).join

theorem of_gather (c : AllocationContext) (f : XFunction) (s : ColoringState) (mid : Slots) (out : Array loc)
    (vs : Nat → Option Variable) (roots : Nat → Nat) (read : Nat → Option (Option loc))
    (hv : (fun i => f.variables[i]?) = vs) (hr : rangeRoot s.parents = roots)
    (hm : (fun i => mid.1[i]?) = read)
    (h : (indices f).mapM (retrieve c vs s.graph.present roots read) = .ok out.toList) :
    (indices f).foldlM (step (collect c f s mid)) #[] = .ok out := by
  subst vs
  subst roots
  subst read
  have e : step (collect c f s mid) =
      fun a i => (retrieve c (fun i => f.variables[i]?) s.graph.present (rangeRoot s.parents)
        (fun i => mid.1[i]?) i).map (a.push ·) := funext fun a => funext fun i => collect_eq _ _ _ _ _ _
  rw [e, fold_gather, h]
  simp [Except.map]

theorem base_read (f : XFunction) (vs : Nat → Option Variable)
    (h : (fun i => f.variables[i]?) = vs) :
    (fun i => (initial f).1[i]?) = (fun i => (vs i).map Variable.fixed) := by
  subst vs
  funext i
  simp [initial]

theorem facts_eq (f : XFunction) (s : ColoringState) (vs : Nat → Option Variable)
    (adj prefs : Nat → Option IndexSet) (costs : Nat → Option SpillCost)
    (h₁ : (fun i => f.variables[i]?) = vs) (h₂ : (fun i => s.graph.adjacency[i]?) = adj)
    (h₃ : (fun i => s.graph.preferences[i]?) = prefs) (h₄ : (fun i => s.graph.costs[i]?) = costs) :
    sourceFacts f s = facts vs adj prefs costs := by subst_vars; rfl

theorem pick_of_replay (c : AllocationContext) (f : XFunction) (s : ColoringState)
    (base : Nat → Option (Option loc)) (n : Nat) (last : PartialColors) (middle : Slots)
    (root : Nat → Nat) (info : Nat → Facts)
    (hb : (fun i => (initial f).1[i]?) = base) (hn : (initial f).1.size = n)
    (hroot : rangeRoot s.parents = root) (hinfo : sourceFacts f s = info)
    (hp : s.stack.foldlM (replayPick c info root base n) startPatches = .ok last)
    (hd : (recover base n last.1, last.2) = middle) :
    s.stack.foldlM (step (pick c f s)) (initial f) = .ok middle := by
  subst root
  subst info
  exact of_patches c f s base n last middle hb hn hp hd

end NautyVerified.Build.AssignColors
