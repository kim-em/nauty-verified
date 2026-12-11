import Candidate

namespace NautyVerified.Optimization.Candidate

theorem accepted : Correct := by
  have fresh : dense.fresh = Source.dense.fresh := by decide +kernel
  have program : dense.program = Source.dense.program := by rfl
  unfold Correct
  rw [fresh, program]
  exact Statement.densenauty_compiles_and_is_correct

end NautyVerified.Optimization.Candidate
