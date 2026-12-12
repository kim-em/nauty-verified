import Kraken.X64.OmniSemantics
import Kraken.SeparationMem

/-!
# Storing bytes into fresh memory

The initial data memory is built by storing each segment into memory that does not yet hold its
addresses, and `mmap` does the same with zeros. In separation-logic terms the new bytes are a
separate part.
-/

namespace Track4

open Std Std.ExtHashMap

/-- Storing `bs` at `a`, where memory holds none of their addresses, adds a separate part. -/
theorem storeBytes_fresh {m : Mem 64} {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (hm : R m) (hfresh : ∀ k, k ∈ bs.At a → k ∉ m) :
    Mem.storeBytes m a bs =⋆ Eq (bs.At a) ⋆ R := by
  have hdisj : (bs.At a).inter m = ∅ := by
    apply ExtHashMap.eq_empty_iff_forall_not_mem.mpr
    intro k hk
    simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    exact hfresh k hk.1 hk.2
  refine ⟨bs.At a, m, ?_, hdisj, rfl, hm⟩
  rw [Mem.storeBytes, union_comm_of_disjoint _ _ hdisj]

end Track4
