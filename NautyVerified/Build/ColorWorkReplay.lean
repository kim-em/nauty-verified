import NautyVerified.Build.ColorWorkState

namespace NautyVerified.Build.ColorWorkReplay

open CompCert4Lean Allocator ColorWorkState

/-- Run exactly the indicated number of transitions. A premature stop fails the checkpoint. -/
def run (step : State → Option State) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => (step s).bind (run step n)

theorem append (step : State → Option State) (a b : Nat) (s t u : State)
    (head : run step a s = some t) (tail : run step b t = some u) :
    run step (a+b) s = some u := by
  induction a generalizing s with
  | zero => change some s = some t at head; cases head; simpa using tail
  | succ a ih =>
    rw [Nat.succ_add, run]
    cases he : step s with
    | none => simp [run, he] at head
    | some v => exact ih v (by simpa [run, he] using head)

theorem complete (step : State → Option State) (e : Layout) (f : XFunction)
    (sound : ∀ n s, colorWorklists .empty f (n+1) (s.toState e) =
      match step s with
      | none => .ok (s.toState e)
      | some t => colorWorklists .empty f n (t.toState e))
    (s t : State) (n rest budget : Nat)
    (hb : budget = rest + 1 + n) (h : run step n s = some t) (stop : step t = none) :
    colorWorklists .empty f budget (s.toState e) = .ok (t.toState e) := by
  subst budget
  induction n generalizing s with
  | zero =>
    change some s = some t at h
    cases h
    rw [Nat.add_zero, sound, stop]
  | succ n ih =>
    rw [Nat.add_succ, sound]
    cases he : step s with
    | none => simp [run, he] at h
    | some v => exact ih v (by simpa [run, he] using h)

theorem transport (f : XFunction) (e : Layout) (a z : State) (i o : ColoringState)
    (fuel : ColoringState → Nat) (n : Nat)
    (hi : i = a.toState e) (hf : fuel (a.toState e) = n)
    (hz : z.toState e = o) (h : colorWorklists .empty f n (a.toState e) = .ok (z.toState e)) :
    colorWorklists .empty f (fuel i) i = .ok o := by
  rw [hi, hf, ← hz]
  exact h

end NautyVerified.Build.ColorWorkReplay
