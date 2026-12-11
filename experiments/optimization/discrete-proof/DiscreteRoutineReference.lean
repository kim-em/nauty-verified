import DiscreteRoutine
import DiscreteMachineReference
import HexGraphIso.LabelArray
import HexGraphIso.Nauty.Cert.CanonForm
import HexGraphIso.Nauty.Spec.SpecIso

namespace DiscreteMachine

open Hex.GraphIso Hex.GraphIso.Nauty
open NautyVerified.Optimization.DiscreteReference
open NautyVerified.Optimization.DiscreteWord

/-- The linked routine returns with the reference's canonical labelling,
orbits, statistics, and graph in caller memory. The graph words use nauty's
MSB-first representation, including zero padding. The reference's generator
sequence is empty for these inputs. -/
theorem linked_return_refines_reference {n k : Nat} (G : Colored n k)
    (s : MachineData) (out : UInt64) (ra : Int64)
    (lab : Nat → BitVec 32) (rows : Nat → Nat → BitVec 64)
    (nonempty : 0 < n) (fits : n < 2^31)
    (full : (initialPartition G).2.length = n)
    (im : RoutineImage s n out ra lab rows)
    (labelRep : ∀ i < n, (lab i).toNat = (initialPartition G).1[i]!)
    (graphRep : ∀ i < n, ∀ v < n,
      (rows i (v / 64)).getLsbD (63 - v % 64) =
        (rowsOf G)[(initialPartition G).1[i]!]!.mem v) :
    let ref := runColoredTraced G
    let orbits := (runState n (rowsOf G) (initialPartition G).1 (initialPartition G).2).2.orbits
    At 2 s fun t => t.pc = ra ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧
      ref.emitted = #[] ∧
      (∀ i < n, Mem.loadInt t.data.dmem (indexed s.regs.rsi i) 4 =
        some (ref.result.canonlab[i]! : Int)) ∧
      (∀ i < n, Mem.loadInt t.data.dmem (indexed s.regs.rcx i) 4 =
        some (orbits[i]! : Int)) ∧
      (∀ f ∈ referenceFields ref.result, Mem.loadInt t.data.dmem
        (s.regs.r9.toBitVec + BitVec.ofNat 64 f.1) f.2.1 = some f.2.2) ∧
      (∀ i < n, ∀ j < canonWidth n, ∃ w : BitVec 64,
        Mem.loadInt t.data.dmem (canonSlot out.toBitVec (i * canonWidth n + j)) 8 =
          some (w.toNat : Int) ∧
        ∀ b < 64, w.getLsbD (63 - b) = ref.result.canong[i]!.mem (64 * j + b)) := by
  have perm : (initialPartition G).1.toList.Perm (List.range n) := by
    simpa only [initialPartition_fst, List.toList_toArray] using flatten_classes_perm G
  obtain ⟨l, parsed⟩ := Label.ofArray?_exists perm
  have label := Label.ofArray?_get parsed
  have lablt i (hi : i < n) : (initialPartition G).1[i]! < n :=
    labOk_initialPartition G i (by simpa only [size_initialPartition] using hi)
  obtain ⟨_, horbits, _, hemitted, hresult, _⟩ :=
    run_discrete (rowsOf G) (initialPartition G).1 (initialPartition G).2 nonempty full
  dsimp only
  unfold runColoredTraced
  rw [horbits, hemitted, hresult]
  apply eventually_weaken _ _ _ _ _ (linked_discrete_return s n fits out ra lab rows im)
  rintro t ⟨pc, sp, _, _, _, _, _, _, _, orbit, fields, graph, frame⟩
  refine ⟨pc, sp, rfl, ?_, ?_, fields, ?_⟩
  · intro i hi
    have ⟨hp, hs⟩ := im.labelsSafe i hi
    have ⟨load, hc⟩ := im.search.label i hi
    change Mem.loadInt s.dmem (indexed s.regs.rsi i) 4 = _ at load
    change OutsideCanon out n (indexed s.regs.rsi i) 4 at hc
    rw [frame _ _ hp hs hc, load, labelRep i hi]
  · intro i hi
    rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_ofFn]
    exact orbit i hi
  · intro i hi j hj
    refine ⟨_, graph i hi j hj, ?_⟩
    intro b hb
    have start : 64 * j < n := by unfold canonWidth at hj; omega
    rw [canonical_word_bit _ _ _ _ (by omega) start _ hb]
    rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_ofFn]
    by_cases col : 64 * j + b < n
    · simp only [col, ↓reduceIte]
      rw [labelRep _ col, graphRep i hi _ (lablt _ col)]
      rw [leafRow, ← rowOf_relabel (size_initialPartition G) label hi,
        mem_rowOf_lt _ hi col, Colored.adj_relabel, ← label _ hi, ← label _ col,
        getElem!_rowsOf G (l.get ⟨i, hi⟩).isLt,
        mem_rowOf_lt G (l.get ⟨i, hi⟩).isLt (l.get ⟨64*j+b, col⟩).isLt]
    · simp only [col, ↓reduceIte, VSet.mem_of_ge (Nat.le_of_not_gt col)]

end DiscreteMachine
