import DiscreteMachine
import DiscreteRoot

namespace DiscreteMachine

open Hex.GraphIso Hex.GraphIso.Nauty
open NautyVerified.Optimization.DiscreteReference

def referenceFields (result : RunResult n) : List (Nat × Nat × Int) :=
  [(12, 4, result.numorbits), (16, 4, result.numgenerators), (20, 4, 0),
   (24, 8, result.numnodes), (32, 8, result.numbadleaves), (40, 4, result.maxlevel),
   (48, 8, result.tctotal), (56, 8, result.canupdates)]

/-- Orbit and root-statistic loads at the end of the linked prefix agree
with the pure dense reference at a nonempty discrete starting partition. -/
theorem linked_prefix_refines_reference (s : MachineData) (n : Nat)
    (hn : n < 2^31) (im : EntryImage s n)
    (g : Array (VSet n)) (lab : Array Nat) (ends : List Nat)
    (nonempty : 0 < n) (full : ends.length = n) :
    let orbits := (runState n g lab ends).2.orbits
    let fields := referenceFields (runTraced n g lab ends).result
    At 2 s fun t => t.pc = exe.addrOf 25 ∧
      (∀ i < n, Mem.loadInt t.data.dmem (indexed s.regs.rcx i) 4 = some (orbits[i]! : Int)) ∧
      (∀ f ∈ fields, Mem.loadInt t.data.dmem
        (s.regs.r9.toBitVec + BitVec.ofNat 64 f.1) f.2.1 = some f.2.2) := by
  obtain ⟨_, orbits, _, _, result, _⟩ := run_discrete g lab ends nonempty full
  dsimp only
  rw [orbits, result]
  apply eventually_weaken _ _ _ _ _ (linked_discrete_prefix s n hn im)
  intro t ht
  refine ⟨ht.1, ?_, ht.2.2.2.2.1⟩
  intro i hi
  have hidx : (Array.ofFn (fun i : Fin n => i.val))[i]! = i := by
    rw [getElem!_pos _ _ (by simpa using hi)]
    simp
  rw [hidx]
  exact ht.2.2.2.1 i hi

end DiscreteMachine
