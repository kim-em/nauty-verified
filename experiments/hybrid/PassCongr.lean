import CompCert4Lean.Backend.CSE
import CompCert4Lean.Backend.Deadcode
import CompCert4Lean.Prototype.Services

/-! CSE and Deadcode depend on the program's definitions only through
`is_known_runtime_function`. -/

namespace NautyVerified.Hybrid.PassCongr

open CompCert4Lean Backend RTL Common.AST

theorem cse_fundef {cfg dm₁ dm₂ rm} (h : is_known_runtime_function dm₁ = is_known_runtime_function dm₂) :
    CSE.transf_fundef cfg dm₁ rm = CSE.transf_fundef cfg dm₂ rm := by
  have tr : ∀ f approx, CSE.transfer cfg f dm₁ approx = CSE.transfer cfg f dm₂ approx := by
    intro f approx; unfold CSE.transfer; rw [h]
  have ti : CSE.transf_instr dm₁ = CSE.transf_instr dm₂ := by
    funext n i; unfold CSE.transf_instr; rw [h]
  funext fd
  unfold CSE.transf_fundef CSE.transf_function CSE.analyze CSE.transf_code
  simp only [tr, ti]
  rfl

theorem deadcode_fundef {cfg dm₁ dm₂ rm} (h : is_known_runtime_function dm₁ = is_known_runtime_function dm₂) :
    Deadcode.transf_fundef cfg dm₁ rm = Deadcode.transf_fundef cfg dm₂ rm := by
  have tr : ∀ f approx, Deadcode.transfer cfg f dm₁ approx = Deadcode.transfer cfg f dm₂ approx := by
    intro f approx; unfold Deadcode.transfer; rw [h]
  have ti : Deadcode.transf_instr cfg dm₁ = Deadcode.transf_instr cfg dm₂ := by
    funext approx an pc i; unfold Deadcode.transf_instr; rw [h]
  funext fd
  unfold Deadcode.transf_fundef Deadcode.transf_function Deadcode.analyze
  simp only [tr, ti]
  rfl

end NautyVerified.Hybrid.PassCongr
