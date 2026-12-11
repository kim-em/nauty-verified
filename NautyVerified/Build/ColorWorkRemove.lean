import NautyVerified.Build.ColorWorkState

namespace NautyVerified.Build.ColorWorkState
open CompCert4Lean Allocator ColorWorkVector

theorem fold_set {α β : Type} (pack : α → β) (g : β → Nat → β) (h : α → Nat → α)
    (items : IndexSet) (init : α) (eq : ∀ s i, g (pack s) i = pack (h s i)) :
    items.foldl g (pack init) = pack (items.foldl h init) := by
  simp only [Std.TreeSet.foldl_eq_foldl_toList]
  exact List.foldl_hom _ eq

def transfer (s : State) (m : Nat) :=
  { s with activeMoves := s.activeMoves.erase m, workMoves := s.workMoves.insert m }

def enableAt (s : State) (i : Nat) : State :=
  let moves := (s.nodeMoves.read i).getD {}
  if s.activeMoves.size < moves.size then
    s.activeMoves.foldl (fun st m => if moves.contains m then transfer st m else st) s
  else
    moves.foldl (fun st m => if st.activeMoves.contains m then transfer st m else st) s

def enable (is : IndexSet) (s : State) : State :=
  if s.activeMoves.isEmpty then s else is.foldl enableAt s

theorem enable_eq (e : Layout) (is : IndexSet) (s : State) :
    enableMoves is (s.toState e) = (enable is s).toState e := by
  unfold enableMoves enable
  change (if s.activeMoves.isEmpty then _ else _) = _
  cases h : s.activeMoves.isEmpty <;> simp only [h, Bool.false_eq_true, ite_false, ite_true]
  apply fold_set (State.toState e)
  intro st i
  unfold enableAt
  change (let moves := (st.nodeMoves.array[i]?).getD {}
          if st.activeMoves.size < moves.size then _ else _) = _
  rw [get_array]
  dsimp only
  split
  · rename_i hi
    simp only [show (st.toState e).nodeMoves[i]? = st.nodeMoves.read i from get_array _ _]
    apply fold_set
    intro st' m
    split <;> rfl
  · rename_i hi
    simp only [show (st.toState e).nodeMoves[i]? = st.nodeMoves.read i from get_array _ _]
    apply fold_set
    intro st' m
    change (if st'.activeMoves.contains m then _ else _) = _
    split <;> rfl

theorem cache_eq (a : IndexSet) (c : IndexSetCache a) : c = IndexSetCache.ofSet a c.val.size := by
  apply Subtype.ext
  apply Array.ext
  · simp [IndexSetCache.ofSet]
  · intro i hi _
    simpa [IndexSetCache.ofSet] using c.property i hi

theorem erase_cache (a : IndexSet) (n i : Nat) :
    IndexSetCache.erase a (IndexSetCache.ofSet a n) i = IndexSetCache.ofSet (a.erase i) n := by
  have size : (IndexSetCache.erase a (IndexSetCache.ofSet a n) i).val.size = n := by
    simp [IndexSetCache.erase, IndexSetCache.ofSet]
  exact (cache_eq _ _).trans (congrArg (IndexSetCache.ofSet (a.erase i)) size)

def deactivate (s : State) (i : Nat) : State := { s with active := s.active.erase i, stack := i :: s.stack }

def dec (v : Vec Nat) (i : Nat) : Vec Nat := v.write i ((v.read i).getD 0 - 1)

def remove (e : Layout) (i : Nat) (s : State) : State :=
  let ns := adj e s i
  let st := deactivate s i
  let st := { st with degrees := ns.foldl dec st.degrees }
  refresh e (ns.insert i) (enable (ns.insert i) st)

theorem remove_eq (e : Layout) (f : XFunction) (valid : e.Valid f) (i : Nat) (s : State) :
    removeNode .empty f i (s.toState e) = (remove e i s).toState e := by
  unfold removeNode remove
  rw [adjacent_eq e f valid]
  let ns := adj e s i
  let st := deactivate s i
  have drop : { s.toState e with
      active := (s.toState e).active.erase i
      activeCache := IndexSetCache.erase (s.toState e).active (s.toState e).activeCache i
      stack := i :: (s.toState e).stack } = st.toState e := by
    simp only [st, deactivate, State.toState, erase_cache]
  rw [drop]
  have subtract := fold_set Vec.array
    (fun (a : Array Nat) j => a.set! j ((a[j]?).getD 0 - 1)) dec ns st.degrees
    (fun _ _ => by simp only [dec, get_array, set_array])
  change refreshNodes .empty f (ns.insert i) (enableMoves (ns.insert i)
    { st.toState e with degrees := ns.foldl _ st.degrees.array }) = _
  rw [subtract]
  change refreshNodes .empty f (ns.insert i) (enableMoves (ns.insert i)
    (({ st with degrees := ns.foldl dec st.degrees } : State).toState e)) = _
  rw [enable_eq, refresh_eq e f valid]

end NautyVerified.Build.ColorWorkState
