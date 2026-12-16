import Track4.Fn.T3Refine.B2Layout
import Track4.Fn.T3Refine.B4Base

/-!
# `t3_rb4` in the dense image (iteration 15, DQ-B4)

`L86`: the layout of `t3rb4Prog` that the dense image induces (chunk086 at `0x40b9c0`);
`lift86`: a run of it is a run of the image. The jumps (all `jmp rel32`):
* in: `t3_rb4` (`b4A 0`) from `t3_rb2`'s fallback `jmp` (`bA 3`);
* out: `.Ln_zero` (t3Prog `kNZero`) from `.Lb4_old`'s `jmp` (`b4A 121`), and `.Ln_placed`
  (t3Prog 500) from `b4A 118`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk054 chunk054_layout chunk078 chunk078_layout chunk086 chunk086_layout
  chunk086_eventually')

set_option maxRecDepth 100000

theorem chunk086_eq : chunk086 = t3rb4Prog := by decide

/-- `t3rb4Prog` placed as chunk086. -/
noncomputable def L86 : WellFormedLayout t3rb4Prog := chunk086_eq ▸ chunk086_layout

theorem exe86 : (letI := L86; t3rb4Prog.toExecutable) = (letI := chunk086_layout; chunk086.toExecutable) :=
  exe_cast3 (p := t3rb4Prog) (q := chunk086) chunk086_eq chunk086_layout

theorem lift86 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L86; Eventually (step1 t3rb4Prog.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk086_eventually' (by rw [exe86] at h; exact h)

theorem a86 (k : Nat) : (@b4A L86 k) = (letI := chunk086_layout; chunk086.toExecutable.addrOf k) := by
  show (letI := L86; t3rb4Prog.toExecutable).addrOf k = _; rw [exe86]

set_option maxHeartbeats 0

theorem jmp_b2rb4 : @bA L78 4 + 1650 = @b4A L86 0 := by
  rw [a78, a86]; letI := chunk078_layout; letI := chunk086_layout; decide +kernel

theorem jmp_b4zero : @b4A L86 122 + -7289 = @tA L54 kNZero := by
  rw [a86, a54]; letI := chunk086_layout; letI := chunk054_layout; decide +kernel

theorem jmp_b4placed : @b4A L86 119 + -7030 = @tA L54 500 := by
  rw [a86, a54]; letI := chunk086_layout; letI := chunk054_layout; decide +kernel

end Track3.Refine
