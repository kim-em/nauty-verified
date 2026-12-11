import NautyVerified.Build.ColorWorkReplay
import NautyVerified.Build.ColorWorkStep

namespace NautyVerified.Build.ColorWorkReject

open CompCert4Lean Allocator ColorWorkState

abbrev Moves := IndexSet × IndexSet

def assign (s : State) (p : Moves) : State := {s with workMoves := p.1, activeMoves := p.2}

def push (p : Moves) (i : Nat) : Moves := (p.1.erase i, p.2.insert i)

/-- Test a rejected move with the shared graph, degree and parent tables. -/
def rejects (e : Layout) (s : State) (m : Nat) : Bool :=
  let (l,r) := endpoints e s m
  !(l == r || fixed e r || ((s.graph.adj.read l).getD {}).contains r) && !can e s l r

theorem rejected (e : Layout) (s : State) (p : Moves) (m : Nat)
    (hq : s.queues.simplify.min? = none) (hm : p.1.min? = some m)
    (hr : rejects e s m = true) :
    fastStep e (assign s p) = some (assign s (push p m)) := by
  have choice : chooseFast e (assign s p) = .coalesce m := by
    unfold chooseFast
    simp only [assign, hq, hm]
  unfold fastStep nextWith
  rw [choice]
  change some (coalesceWith _ e m (assign s p)) = _
  unfold coalesceWith
  let t := assign s (p.1.erase m, p.2)
  change some (let (l,r) := endpoints e t m
               if l == r || fixed e r || ((s.graph.adj.read l).getD {}).contains r then _
               else if can e t l r then _ else _) = _
  have eq : endpoints e t m = endpoints e s m := rfl
  have eqc : can e t = can e s := rfl
  rw [eq, eqc]
  unfold rejects at hr
  cases hp : endpoints e s m with
  | mk l r =>
    simp only [hp, Bool.and_eq_true, Bool.not_eq_true'] at hr
    simp only [hr.1, Bool.false_eq_true, ite_false, hr.2]
    rfl

def moves (xs : List Nat) (p : Moves) : Option Moves := xs.foldlM (fun a m =>
  if a.1.min? == some m then some (push a m) else none) p

theorem replay (e : Layout) (s : State) (xs : List Nat) (p t : Moves)
    (hq : s.queues.simplify.min? = none) (hm : moves xs p = some t)
    (hr : xs.all (rejects e s) = true) :
    ColorWorkReplay.run (fastStep e) xs.length (assign s p) = some (assign s t) := by
  induction xs generalizing p with
  | nil =>
    change some p = some t at hm
    cases hm; rfl
  | cons m xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hr
    by_cases he : p.1.min? = some m
    · have tail : moves xs (push p m) = some t := by
        simpa [moves, he] using hm
      simp only [List.length_cons, ColorWorkReplay.run, rejected e s p m hq he hr.1, Option.bind_some]
      exact ih _ tail hr.2
    · simp [moves, he] at hm

end NautyVerified.Build.ColorWorkReject
