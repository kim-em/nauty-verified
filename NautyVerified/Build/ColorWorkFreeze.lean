import NautyVerified.Build.ColorWorkRemove

namespace NautyVerified.Build.ColorWorkState
open CompCert4Lean Allocator ColorWorkVector

theorem for_list {α β γ : Type} (pack : α → β) (action : γ → β → Id (ForInStep β))
    (next : α → γ → α) (xs : List γ) (st : α)
    (h : ∀ s i, action i (pack s) = pure (.yield (pack (next s i)))) :
    forIn xs (pack st) action = pure (pack (xs.foldl next st)) := by
  induction xs generalizing st with
  | nil => rfl
  | cons i xs ih => simp only [List.forIn_cons, h, pure_bind, List.foldl_cons]; exact ih _

def frozen (e : Layout) (p : State × IndexSet) (m : Nat) : State × IndexSet :=
  let (s,a) := p
  let b := match e.moveAt m with
    | some (l,r) => (a.insert (root s l)).insert (root s r)
    | none => a
  ({s with workMoves := s.workMoves.erase m, activeMoves := s.activeMoves.erase m}, b)

def freeze (e : Layout) (i : Nat) (s : State) : State :=
  let (t, is) := (pending s i).toList.foldl (frozen e) (s, {i})
  refresh e is t

theorem freeze_eq (e : Layout) (f : XFunction) (v : e.Valid f) (i : Nat) (s : State) :
    freezeMoves .empty f i (s.toState e) = (freeze e i s).toState e := by
  let pack := fun p : State × IndexSet => (p.1.toState e, p.2)
  let init : State × IndexSet := (s,{i})
  let xs := (pending s i).toList
  unfold freezeMoves
  dsimp only
  rw [pending_eq]
  rw [for_list pack _ (frozen e) xs init]
  · dsimp only [pure, bind, Id.run, pack]
    rw [refresh_eq e f v]
    rfl
  · intro st m
    obtain ⟨st,a⟩ := st
    dsimp only [pack, frozen]
    have get : (st.toState e).moves[m]? = e.moveAt m := congrFun v.2 m
    rw [get, root_eq]
    cases e.moveAt m with
    | none => rfl
    | some p => cases p; rfl

end NautyVerified.Build.ColorWorkState
