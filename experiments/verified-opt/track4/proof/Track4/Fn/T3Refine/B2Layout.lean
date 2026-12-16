import Track4.Fn.T3Refine.RselLayout
import Track4.Fn.T3Refine.Rb2Prog

/-!
# `t3_rb2` in the dense image (iteration 13, DN-B2)

`L78`: the layout of `t3rb2Prog` that the dense image induces (chunk078 at `0x40b340`);
`lift78`: a run of it is a run of the image; `bA k`: its directive addresses. The jumps between
`t3_refine` and `t3_rb2` (all `jmp rel32`):
* in: `t3_rb2` (`bA 0`) from `.Ln_fill`'s `jmp` (t3Prog 426);
* out: `.Ln_zero` (t3Prog 428, `kNZero`) from `bA 4` (`bmax ≠ bmin + 1`), and `.Ln_placed`
  (t3Prog 501) from `bA 92`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk054 chunk054_layout chunk078 chunk078_layout chunk078_eventually')

set_option maxRecDepth 100000

theorem chunk078_eq : chunk078 = t3rb2Prog := by decide

/-- `t3rb2Prog` placed as chunk078. -/
noncomputable def L78 : WellFormedLayout t3rb2Prog := chunk078_eq ▸ chunk078_layout

/-- Directive `k` of `t3_rb2`. -/
noncomputable abbrev bA [WellFormedLayout t3rb2Prog] (k : Nat) : Int64 :=
  t3rb2Prog.toExecutable.addrOf k

theorem exe78 : (letI := L78; t3rb2Prog.toExecutable) = (letI := chunk078_layout; chunk078.toExecutable) :=
  exe_cast3 (p := t3rb2Prog) (q := chunk078) chunk078_eq chunk078_layout

theorem lift78 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L78; Eventually (step1 t3rb2Prog.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk078_eventually' (by rw [exe78] at h; exact h)

theorem a78 (k : Nat) : (@bA L78 k) = (letI := chunk078_layout; chunk078.toExecutable.addrOf k) := by
  show (letI := L78; t3rb2Prog.toExecutable).addrOf k = _; rw [exe78]

set_option maxHeartbeats 0

theorem jmp_rb2 : @tA L54 426 + 5211 = @bA L78 0 := by
  rw [a54, a78]; letI := chunk054_layout; letI := chunk078_layout; decide +kernel

theorem jmp_b2zero : @bA L78 5 + -5225 = @tA L54 427 := by
  rw [a54, a78]; letI := chunk054_layout; letI := chunk078_layout; decide +kernel

theorem jmp_b2placed : @bA L78 93 + -5280 = @tA L54 500 := by
  rw [a54, a78]; letI := chunk054_layout; letI := chunk078_layout; decide +kernel

end Track3.Refine
