import Candidate

/-! The repository's own candidate (`c_source.candidate_source`, currently `trivout3a`,
i.e. `c/opt/naugraph.c`) is the repository's dense program, so its acceptance is the repository theorem
after the same two kernel checks of program identity as for stock. -/

namespace NautyVerified.Optimization.Candidate

theorem accepted : Correct := by
  have fresh : dense.fresh = Source.dense.fresh := by decide +kernel
  have program : dense.program = Source.dense.program := by rfl
  unfold Correct
  rw [fresh, program]
  exact Statement.densenauty_compiles_and_is_correct

end NautyVerified.Optimization.Candidate
