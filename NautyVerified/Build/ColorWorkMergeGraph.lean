import NautyVerified.Build.ColorWorkFreeze

namespace NautyVerified.Build.ColorWorkState
open CompCert4Lean Allocator ColorWorkVector

def edge (l r : Nat) (g : Graph) : Graph :=
  let a := g.adj
  let p := (g.present.insert l).insert r
  if l == r then {g with present := p} else
    let a := if l < a.size && r < a.size then
        (a.modify l (·.insert r)).modify r (·.insert l)
      else (a.write l (((a.read l).getD {}).insert r)).write r (((a.read r).getD {}).insert l)
    {g with adj := a, present := p}

def prefer (l r : Nat) (g : Graph) : Graph :=
  let p := (g.present.insert l).insert r
  if l == r then {g with present := p} else
    {g with pref := (g.pref.modify l (·.insert r)).modify r (·.insert l), present := p}

theorem edge_eq (l r : Nat) (g : Graph) : graphEdge l r g.toGraph = (edge l r g).toGraph := by
  unfold graphEdge graphTouch edge
  cases heq : l == r <;> simp only [heq, Bool.false_eq_true, ite_false, ite_true, Graph.toGraph, size_array]
  split <;> simp only [modify_array, get_array, set_array]

theorem prefer_eq (l r : Nat) (g : Graph) : graphPreference l r g.toGraph = (prefer l r g).toGraph := by
  unfold graphPreference graphTouch prefer
  cases heq : l == r <;> simp only [heq, Bool.false_eq_true, ite_false, ite_true, Graph.toGraph, modify_array]

def redirect (l r : Nat) (g : Graph) (i : Nat) : Graph :=
  let h := {g with adj := g.adj.modify i (·.erase r)}
  if i != l then edge l i h else h

def redirectPref (l r : Nat) (g : Graph) (i : Nat) : Graph :=
  let h := {g with pref := g.pref.modify i (·.erase r)}
  if i != l then prefer l i h else h

def redirectRaw (l r i : Nat) (g : Interference) : Id (ForInStep Interference) :=
  let h := {g with adjacency := g.adjacency.modify i (·.erase r)}
  if i != l then pure (.yield (graphEdge l i h)) else pure (.yield h)

def redirectPrefRaw (l r i : Nat) (g : Interference) : Id (ForInStep Interference) :=
  let h := {g with preferences := g.preferences.modify i (·.erase r)}
  if i != l then pure (.yield (graphPreference l i h)) else pure (.yield h)

theorem redirect_loop (l r : Nat) (xs : List Nat) (g : Graph) :
    forIn xs g.toGraph (redirectRaw l r) = pure ((xs.foldl (redirect l r) g).toGraph) := by
  apply for_list
  intro h i
  unfold redirectRaw redirect
  let h' := {h with adj := h.adj.modify i (·.erase r)}
  have eq : { h.toGraph with adjacency := h.toGraph.adjacency.modify i (·.erase r) } = h'.toGraph := by
    simp only [Graph.toGraph, h', modify_array]
  rw [eq]
  cases i != l <;> simp only [Bool.false_eq_true, ite_false, ite_true, edge_eq]
  all_goals rfl

theorem redirect_pref_loop (l r : Nat) (xs : List Nat) (g : Graph) :
    forIn xs g.toGraph (redirectPrefRaw l r) = pure ((xs.foldl (redirectPref l r) g).toGraph) := by
  apply for_list
  intro h i
  unfold redirectPrefRaw redirectPref
  let h' := {h with pref := h.pref.modify i (·.erase r)}
  have eq : { h.toGraph with preferences := h.toGraph.preferences.modify i (·.erase r) } = h'.toGraph := by
    simp only [Graph.toGraph, h', modify_array]
  rw [eq]
  cases i != l <;> simp only [Bool.false_eq_true, ite_false, ite_true, prefer_eq]
  all_goals rfl

end NautyVerified.Build.ColorWorkState
