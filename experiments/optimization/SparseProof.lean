import SparseCandidate

/-! The repository's own sparse candidate (`c_source.sparse_candidate_source`, currently
`hitlist`, i.e. `c/opt/nausparse.c`) is the repository's sparse program, so its acceptance is
the repository theorem after two kernel checks of program identity. -/

namespace NautyVerified.Optimization.SparseCandidate

theorem accepted : Correct := by
  have fresh : sparse.fresh = Source.sparse.fresh := by decide +kernel
  have program : sparse.program = Source.sparse.program := by rfl
  unfold Correct
  rw [fresh, program]
  exact Statement.sparsenauty_compiles_and_is_correct

end NautyVerified.Optimization.SparseCandidate
