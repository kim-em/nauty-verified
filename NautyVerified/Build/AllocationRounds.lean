import NautyVerified.Build.AllocationVC
import NautyVerified.Build.Compile

namespace NautyVerified.Build.AllocationRounds

open CompCert4Lean Allocator Backend
open scoped Std.WP

def clean (f : XFunction) : Except String (XFunction × Nat) := do
  let l ← analyzeLiveness f
  return eliminateDeadCode f l

def color (f : XFunction) : Except String Coloring := do
  let l ← analyzeLiveness f
  findColoring config .empty f l

def prepare (original : XFunction) (spilled : IndexSet) (round : Nat) :
    Except String (XFunction × Nat) :=
  if round == 0 then .ok (original, 0) else insertSpills original spilled round

private theorem color_parts (f : XFunction) (c : Coloring) (h : color f = .ok c) :
    ∃ l, analyzeLiveness f = .ok l ∧ findColoring config .empty f l = .ok c := by
  unfold color at h
  cases hl : analyzeLiveness f <;> simp_all [bind, Except.bind]

-- The production do-block pushes its continuation into both branches of the initial if.
private theorem prepare_bind {α : Type} (original : XFunction) (spilled : IndexSet) (round : Nat)
    (k : XFunction × Nat → Except String α) :
    (if round == 0 then pure (original, 0) >>= k else insertSpills original spilled round >>= k) =
      (prepare original spilled round >>= k) := by
  unfold prepare
  split <;> rfl

theorem retry (original f : XFunction) (dead fuel round reused : Nat)
    (spilled needed : IndexSet) (colors : Coloring)
    (hp : prepare original spilled round = .ok (f, reused))
    (hc : color f = .ok colors) (hs : neededSpills f colors = .ok needed)
    (hn : needed.isEmpty = false)
    (ho : needed.toList.any (fun i => i >= original.variables.size) = false) :
    allocationRounds config .empty original dead (fuel+1) round spilled =
      allocationRounds config .empty original dead fuel (round+1) (setUnion spilled needed) := by
  obtain ⟨live, hl, colored⟩ := color_parts _ _ hc
  rw [allocationRounds, prepare_bind, hp]
  have tail := AllocationVC.resultSpec
    (allocationRounds config .empty original dead fuel (round+1) (setUnion spilled needed))
  allocation_run [hl, colored, hs, tail]

theorem completeRound (original f : XFunction) (dead fuel round reused removed words : Nat)
    (spilled : IndexSet) (colors : Coloring) (target : LTL.function)
    (hp : prepare original spilled round = .ok (f, reused))
    (hc : color f = .ok colors) (hs : neededSpills f colors = .ok {})
    (he : emitLTL f colors = .ok (target, removed, words)) :
    allocationRounds config .empty original dead (fuel+1) round spilled =
      .ok (target, allocationStatistics f target colors (round+1) reused removed words dead) := by
  obtain ⟨live, hl, colored⟩ := color_parts _ _ hc
  rw [allocationRounds, prepare_bind, hp]
  have empty : ({} : IndexSet).isEmpty = true := rfl
  allocation_run [he, hs, colored, hl]

/-- Connect type inference, XTL, dead-code elimination, and any successful number of rounds. -/
theorem of_rounds (source : RTL.function) (types : RTLtyping.regenv)
    (x original : XFunction) (dead : Nat) (target : LTL.function) (stats : AllocationStats)
    (ht : RTLtyping.type_function config source = .OK types)
    (hx : buildXTL config source types = .ok x)
    (hd : clean x = .ok (original, dead))
    (hr : allocationRounds config .empty original dead 40 0 {} = .ok (target, stats)) :
    regalloc config .empty source = .OK target := by
  cases hl : analyzeLiveness x with
  | error e => simp [clean, hl, bind, Except.bind] at hd
  | ok l =>
    have ed : eliminateDeadCode x l = (original, dead) := by
      simpa [clean, hl, bind, Except.bind, pure, Except.pure] using hd
    simp only [regalloc, allocate, show X86_64.Archi.win64 config = false from rfl,
      show reservedWellFormed .empty = true from rfl, ht, hx, hl, ed, bind, pure,
      Except.bind, Except.pure, Bool.false_eq_true, ite_false, ite_true, hr]

-- Forget the statistics only after proving that allocation returned successfully.
theorem two_rounds (source : RTL.function) (types : RTLtyping.regenv)
    (x original spilled : XFunction) (dead reused removed words : Nat)
    (first last : Coloring) (needed : IndexSet) (target : LTL.function)
    (ht : RTLtyping.type_function config source = .OK types)
    (hx : buildXTL config source types = .ok x)
    (hd : clean x = .ok (original, dead))
    (hc : color original = .ok first)
    (hs : neededSpills original first = .ok needed)
    (hn : needed.isEmpty = false)
    (ho : needed.toList.any (fun i => i >= original.variables.size) = false)
    (hi : insertSpills original (setUnion {} needed) 1 = .ok (spilled, reused))
    (hcolor : color spilled = .ok last)
    (hempty : neededSpills spilled last = .ok {})
    (he : emitLTL spilled last = .ok (target, removed, words)) :
    regalloc config .empty source = .OK target := by
  have more := retry original original dead 39 0 0 {} needed first rfl hc hs hn ho
  have lastRound := completeRound original spilled dead 38 1 reused removed words
    (setUnion {} needed) last target hi hcolor hempty he
  exact of_rounds _ _ _ _ _ _ _ ht hx hd (more.trans lastRound)

end NautyVerified.Build.AllocationRounds
