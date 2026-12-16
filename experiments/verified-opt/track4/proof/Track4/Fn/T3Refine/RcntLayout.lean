import Track4.Fn.T3Refine.RselLayout
import Track4.Fn.T3Refine.RcntProg

/-!
# `t3_rcnt` in the dense image (iteration 13, DN-EQ/WS)

`L76`: the layout of `t3rcntProg` that the dense image induces (chunk076 at `0x40ad40`);
`lift76`: a run of it is a run of the image; `cA k`: its directive addresses. The jumps between
`t3_refine` and `t3_rcnt` (all `jmp rel32`):
* in: `.Lrc_p` (`cA 0`) from the pair setup (t3Prog 329), `.Lrc_w` (`cA 53`) from `.Ln_welem`
  (t3Prog 352);
* out: `.Ln_counted` (t3Prog 406, `kNCounted`) from the two exits of each of the five count loops
  (`rcXE v`, `rcXM v` of `RcntLoop.lean`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk054 chunk054_layout chunk076 chunk076_layout chunk076_eventually')

set_option maxRecDepth 100000

theorem chunk076_eq : chunk076 = t3rcntProg := by decide

/-- `t3rcntProg` placed as chunk076. -/
noncomputable def L76 : WellFormedLayout t3rcntProg := chunk076_eq ▸ chunk076_layout

/-- Directive `k` of `t3_rcnt`. -/
noncomputable abbrev cA [WellFormedLayout t3rcntProg] (k : Nat) : Int64 :=
  t3rcntProg.toExecutable.addrOf k

theorem exe76 : (letI := L76; t3rcntProg.toExecutable) = (letI := chunk076_layout; chunk076.toExecutable) :=
  exe_cast3 (p := t3rcntProg) (q := chunk076) chunk076_eq chunk076_layout

theorem lift76 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L76; Eventually (step1 t3rcntProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk076_eventually' (by rw [exe76] at h; exact h)

theorem a76 (k : Nat) : (@cA L76 k) = (letI := chunk076_layout; chunk076.toExecutable.addrOf k) := by
  show (letI := L76; t3rcntProg.toExecutable).addrOf k = _; rw [exe76]

set_option maxHeartbeats 0

theorem jmp_rcp : @tA L54 329 + 4019 = @cA L76 0 := by
  rw [a54, a76]; letI := chunk054_layout; letI := chunk076_layout; decide +kernel

theorem jmp_rcw : @tA L54 352 + 4107 = @cA L76 53 := by
  rw [a54, a76]; letI := chunk054_layout; letI := chunk076_layout; decide +kernel

/-- The ten exits to `.Ln_counted`. -/
theorem jmp_rcx : @cA L76 33 + -3854 = @tA L54 405 ∧ @cA L76 53 + -3914 = @tA L54 405 ∧
    @cA L76 93 + -4060 = @tA L54 405 ∧ @cA L76 113 + -4130 = @tA L54 405 ∧
    @cA L76 155 + -4282 = @tA L54 405 ∧ @cA L76 179 + -4369 = @tA L54 405 ∧
    @cA L76 229 + -4555 = @tA L54 405 ∧ @cA L76 257 + -4659 = @tA L54 405 ∧
    @cA L76 363 + -5037 = @tA L54 405 ∧ @cA L76 419 + -5235 = @tA L54 405 := by
  simp only [a54, a76]; letI := chunk054_layout; letI := chunk076_layout; decide +kernel

end Track3.Refine
