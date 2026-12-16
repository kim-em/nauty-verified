import Track4.Fn.T3Refine.RselLayout
import Track4.Fn.T3Refine.M2Prog

/-!
# `t3_m2` in the dense image (iteration 16, M2)

`L90`: the layout of `t3m2Prog` that the dense image induces (chunk090 at `0x40bc00`);
`lift90`: a run of it is a run of the image; `mA k`: its directive addresses.
Labels: `t3_m2` (`mA 0`, from `t3_rsel`'s `.Lrs_same` / `.Lrs_w`), `.Lm_re` (`mA 2`), `.Lm_cell`
(`mA 5`), `.Lm_eq` (`mA 23`), `.Lm_same` (`mA 35`), `.Lm_scanned` (`mA 49`), `.Lm_single`
(`mA 53`), `.Lm_diff` (`mA 56`), `.Lm_done` (`mA 66`), `.Lm_r` (`mA 69`, no label directive).
The jumps between `t3_m2` and the other chunks (all `jmp rel32`):
* in: `t3_m2` from `t3_rsel` `sA 8 + 4125`, `sA 12 + 4100`; `.Lm_r` from `.Ln_subdone`
  (`aLmr = tA 560 + 7250`);
* out: `.Lrs_mm1` (`sA 44`) from `mA 66`, `.Ln_done` (`tA kNDone`) from `mA 69`, `.Ln_cell`
  (`tA kNCell`) from `mA 76`, `.Lpw_re` (`mA 78 + 483`, in `t3_pw`), `.Lwe_re` (`mA 80 + 92`,
  in `t3_we`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk054 chunk054_layout chunk072 chunk072_layout chunk090
  chunk090_layout chunk090_eventually')

set_option maxRecDepth 100000

theorem chunk090_eq : chunk090 = t3m2Prog := by decide

/-- `t3m2Prog` placed as chunk090. -/
noncomputable def L90 : WellFormedLayout t3m2Prog := chunk090_eq ▸ chunk090_layout

/-- Directive `k` of `t3_m2`. -/
noncomputable abbrev mA [WellFormedLayout t3m2Prog] (k : Nat) : Int64 :=
  t3m2Prog.toExecutable.addrOf k

theorem exe90 : (letI := L90; t3m2Prog.toExecutable) = (letI := chunk090_layout; chunk090.toExecutable) :=
  exe_cast3 (p := t3m2Prog) (q := chunk090) chunk090_eq chunk090_layout

theorem lift90 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L90; Eventually (step1 t3m2Prog.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk090_eventually' (by rw [exe90] at h; exact h)

theorem a90 (k : Nat) : (@mA L90 k) = (letI := chunk090_layout; chunk090.toExecutable.addrOf k) := by
  show (letI := L90; t3m2Prog.toExecutable).addrOf k = _; rw [exe90]

set_option maxHeartbeats 0

/-- `.Ln_subdone`'s `jmp` lands on `.Lm_r` (`aLmr`). -/
theorem jmp_lmr : @tA L54 560 + 7250 = @mA L90 69 := by
  rw [a54, a90]; letI := chunk054_layout; letI := chunk090_layout; decide +kernel

/-- `t3_rsel`'s `.Lrs_same` and `.Lrs_w` exits land on `t3_m2`. -/
theorem jmp_rsm2 : @sA L72 8 + 4125 = @mA L90 0 ∧ @sA L72 12 + 4100 = @mA L90 0 := by
  rw [a72, a72, a90]; letI := chunk072_layout; letI := chunk090_layout
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- `.Lm_diff`'s exit lands on `t3_rsel`'s `.Lrs_mm1`. -/
theorem jmp_m2mm1 : @mA L90 66 + -4230 = @sA L72 44 := by
  rw [a72, a90]; letI := chunk072_layout; letI := chunk090_layout; decide +kernel

/-- `.Lm_done`'s exit lands on `.Ln_done`. -/
theorem jmp_m2done : @mA L90 69 + -7233 = @tA L54 kNDone := by
  rw [a54, a90]; letI := chunk054_layout; letI := chunk090_layout; decide +kernel

/-- `.Lm_r`'s fallthrough `jmp` lands on `.Ln_cell`. -/
theorem jmp_m2cell : @mA L90 76 + -8166 = @tA L54 kNCell := by
  rw [a54, a90]; letI := chunk054_layout; letI := chunk090_layout; decide +kernel

end Track3.Refine
