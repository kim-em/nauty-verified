import NautyVerified.Build.ColorWorkVector
import NautyVerified.Build.ColorWorkSeed

namespace NautyVerified.Build.ColorWorkMoves

open CompCert4Lean Allocator ColorWorkVector ColorWorkSeed

structure Moves where
  moves : Array (Nat × Nat) := #[]
  nodeMoves : Vec IndexSet
  work : IndexSet := {}

def materialize (s : ColoringState) (m : Moves) : ColoringState :=
  recordIn s ⟨m.moves, m.nodeMoves.array, m.work⟩

def add (m : Moves) (p : Nat × Nat) : Moves :=
  let (l,r) := p
  let i := m.moves.size
  let a := ((m.nodeMoves.read l).getD {}).insert i
  let b := ((m.nodeMoves.read r).getD {}).insert i
  ⟨m.moves.push p, (m.nodeMoves.write l a).write r b, m.work.insert i⟩

theorem record_eq (s : ColoringState) (m : Moves) (p : Nat × Nat) :
    recordFull (materialize s m) p = materialize s (add m p) := by
  rcases p with ⟨l,r⟩
  simp only [recordFull, recordIn, record, materialize, add, get_array, set_array]

theorem fold_eq (s : ColoringState) (m : Moves) (ps : List (Nat × Nat)) :
    ps.foldl recordFull (materialize s m) = materialize s (ps.foldl add m) := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons, record_eq, ih]

def empty (n : Nat) : Moves := ⟨#[], ⟨n, fun _ => {}, {}⟩, {}⟩

private theorem empty_array (n : Nat) :
    (empty n).nodeMoves.array = Array.replicate n ({} : IndexSet) := by
  apply Array.ext <;> simp [empty, Vec.array, Vec.at]

theorem seed_eq (n : Nat) (g : Interference) (a : IndexSet) :
    seed n g a = materialize (seed n g a) (empty n) := by
  unfold materialize recordIn
  rw [empty_array]
  rfl

theorem of_pairs (f : XFunction) (g : Interference) (n : Nat) (hn : f.variables.size = n)
    (q : Input) (hq : input f g = q) (a : IndexSet) (ha : active q.vars g.present = a)
    (ps : List (Nat × Nat)) (hp : pairs .empty q g = ps) (m : Moves)
    (hm : ps.foldl add (empty n) = m) :
    ColorWorkInit.moves .empty f g (ColorWorkInit.start f g) = materialize (seed n g a) m := by
  have hv := congrArg Input.vars hq
  rw [ColorWorkSeed.start_eq f g q.vars hv, hn, ha, moves_eq, hq, hp]
  rw [seed_eq n g a, fold_eq, hm]
  rfl

end NautyVerified.Build.ColorWorkMoves
