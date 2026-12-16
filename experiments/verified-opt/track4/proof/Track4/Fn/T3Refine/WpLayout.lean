import Track4.Fn.T3Refine.M2Layout
import Track4.Fn.T3Refine.RcntLoop
import Track4.Fn.T3Refine.WeHead
import Track4.Fn.T3Refine.PwHead

/-!
# `t3_we` and `t3_pw` in the dense image (iteration 16, WE2/PW2)

`L92`/`L94`: the layouts of `weProg`/`pwProg` that the dense image induces (chunk092 at
`0x40bd40`, chunk094); `lift92`/`lift94`; `wA k`/`pA k` (`WeHead`/`PwHead`) are their directive
addresses. The jumps between these routines and the other chunks (all `jmp rel32`):
* `t3_we` in: `t3_we` (`wA 0`) from `.Lnt_window` (`tA 306 + 8212`), `.Lwe_re` (`wA 21`) from
  `.Lm_r` (`mA 80 + 92`); out: `.Lrs_w` (`sA 8`) from `wA 15`, `.Lnt_go` (`tA 308`) from `wA 17`,
  `.Ln_counted` from `wA 114`, `.Ln_done` from `wA 117`.
* `t3_pw` in: `t3_pw` (`pA 0`) from `.Lrs_p` (`sA 3 + 4918`), `.Lpw_re` (`pA 2`) from `.Lm_r`
  (`mA 78 + 483`); out: `t3_rcnt`'s `.Lrc_pmm1` (`cA (rcM1 0)`) from `pA 73`, `.Ln_done` from
  `pA 76`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk054 chunk054_layout chunk072 chunk072_layout chunk076
  chunk076_layout chunk090 chunk090_layout chunk092 chunk092_layout chunk092_eventually'
  chunk094 chunk094_layout chunk094_eventually')

set_option maxRecDepth 100000

theorem chunk092_eq : chunk092 = weProg := by decide

theorem chunk094_eq : chunk094 = pwProg := by decide

/-- `weProg` placed as chunk092. -/
noncomputable def L92 : WellFormedLayout weProg := chunk092_eq ▸ chunk092_layout

/-- `pwProg` placed as chunk094. -/
noncomputable def L94 : WellFormedLayout pwProg := chunk094_eq ▸ chunk094_layout

theorem exe92 : (letI := L92; weProg.toExecutable) = (letI := chunk092_layout; chunk092.toExecutable) :=
  exe_cast3 (p := weProg) (q := chunk092) chunk092_eq chunk092_layout

theorem exe94 : (letI := L94; pwProg.toExecutable) = (letI := chunk094_layout; chunk094.toExecutable) :=
  exe_cast3 (p := pwProg) (q := chunk094) chunk094_eq chunk094_layout

theorem lift92 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L92; Eventually (step1 weProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk092_eventually' (by rw [exe92] at h; exact h)

theorem lift94 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L94; Eventually (step1 pwProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk094_eventually' (by rw [exe94] at h; exact h)

theorem a92 (k : Nat) : (@wA L92 k) = (letI := chunk092_layout; chunk092.toExecutable.addrOf k) := by
  show (letI := L92; weProg.toExecutable).addrOf k = _; rw [exe92]

theorem a94 (k : Nat) : (@pA L94 k) = (letI := chunk094_layout; chunk094.toExecutable.addrOf k) := by
  show (letI := L94; pwProg.toExecutable).addrOf k = _; rw [exe94]

set_option maxHeartbeats 0

/-- `.Lnt_window`'s `jmp` lands on `t3_we`. -/
theorem jmp_we : @tA L54 306 + 8212 = @wA L92 0 := by
  rw [a54, a92]; letI := chunk054_layout; letI := chunk092_layout; decide +kernel

/-- `t3_we`'s `wn = 1` exit lands on `t3_rsel`'s `.Lrs_w`. -/
theorem jmp_we_rsw : @wA L92 15 + -4487 = @sA L72 8 := by
  rw [a72, a92]; letI := chunk072_layout; letI := chunk092_layout; decide +kernel

/-- `t3_we`'s fallback exit lands on `.Lnt_go` (t3Prog 308). -/
theorem jmp_we_go : @wA L92 17 + -8253 = @tA L54 308 := by
  rw [a54, a92]; letI := chunk054_layout; letI := chunk092_layout; decide +kernel

/-- `t3_we`'s split exit lands on `.Ln_counted`. -/
theorem jmp_we_cnt : @wA L92 114 + -8251 = @tA L54 kNCounted := by
  rw [a54, a92]; letI := chunk054_layout; letI := chunk092_layout; decide +kernel

/-- `t3_we`'s end lands on `.Ln_done`. -/
theorem jmp_we_done : @wA L92 117 + -7718 = @tA L54 kNDone := by
  rw [a54, a92]; letI := chunk054_layout; letI := chunk092_layout; decide +kernel

/-- `.Lrs_p`'s exit lands on `t3_pw`. -/
theorem jmp_pw : @sA L72 3 + 4918 = @pA L94 0 := by
  rw [a72, a94]; letI := chunk072_layout; letI := chunk094_layout; decide +kernel

/-- `t3_pw`'s split exit lands on `t3_rcnt`'s `.Lrc_pmm1`. -/
theorem jmp_pw_mm1 : @pA L94 73 + -4669 = @cA L76 (rcM1 0) := by
  rw [a76, a94]; letI := chunk076_layout; letI := chunk094_layout; decide +kernel

/-- `t3_pw`'s end lands on `.Ln_done`. -/
theorem jmp_pw_done : @pA L94 76 + -8023 = @tA L54 kNDone := by
  rw [a54, a94]; letI := chunk054_layout; letI := chunk094_layout; decide +kernel

/-- `.Lm_r`'s mode-1 and mode-3 exits land on `.Lpw_re` and `.Lwe_re`. -/
theorem jmp_m2re : @mA L90 78 + 483 = @pA L94 2 ∧ @mA L90 80 + 92 = @wA L92 21 := by
  rw [a90, a90, a92, a94]; letI := chunk090_layout; letI := chunk092_layout; letI := chunk094_layout
  exact ⟨by decide +kernel, by decide +kernel⟩

end Track3.Refine
