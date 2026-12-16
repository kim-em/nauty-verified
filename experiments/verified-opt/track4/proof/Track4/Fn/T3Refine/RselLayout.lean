import Track4.Fn.T3Refine.Lift54
import Track4.Fn.T3Refine.RselProg

/-!
# `t3_rsel` in the dense image (iteration 12, DM-S1/M1)

`L72`: the layout of `t3rselProg` that the dense image induces (chunk072 at `0x40abc0`);
`lift72`: a run of it is a run of the image; `sA k`: its directive addresses. The jumps between
`t3_refine` and `t3_rsel` (all `jmp rel32`):
* in: `.Lrs_p` (`sA 0`) from the pair setup (t3Prog 296), `.Lrs_w` (`sA 8`) from the window
  setup (308), `.Lrs_loop` (`sA 12`) from `.Ln_s2` (349);
* out: `.Lnt_go` (t3Prog 309) from `sA 3`, `sA 8`, `sA 12` (the jumps at 2, 7, 11), and
  `.Ln_counted` (404, `kNCounted`) from `sA 37`, `sA 53` (the jumps at 36, 52).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk054 chunk054_layout chunk072 chunk072_layout chunk072_eventually')

set_option maxRecDepth 100000

theorem chunk072_eq : chunk072 = t3rselProg := by decide

/-- `t3rselProg` placed as chunk072. -/
noncomputable def L72 : WellFormedLayout t3rselProg := chunk072_eq ▸ chunk072_layout

/-- Directive `k` of `t3_rsel`. -/
noncomputable abbrev sA [WellFormedLayout t3rselProg] (k : Nat) : Int64 :=
  t3rselProg.toExecutable.addrOf k

theorem exe72 : (letI := L72; t3rselProg.toExecutable) = (letI := chunk072_layout; chunk072.toExecutable) :=
  exe_cast3 (p := t3rselProg) (q := chunk072) chunk072_eq chunk072_layout

theorem lift72 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L72; Eventually (step1 t3rselProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk072_eventually' (by rw [exe72] at h; exact h)

theorem a72 (k : Nat) : (@sA L72 k) = (letI := chunk072_layout; chunk072.toExecutable.addrOf k) := by
  show (letI := L72; t3rselProg.toExecutable).addrOf k = _; rw [exe72]

set_option maxHeartbeats 0

theorem jmp_rsp : @tA L54 296 + 3777 = @sA L72 0 := by
  rw [a54, a72]; letI := chunk054_layout; letI := chunk072_layout; decide +kernel

theorem jmp_rsw : @tA L54 308 + 3761 = @sA L72 8 := by
  rw [a54, a72]; letI := chunk054_layout; letI := chunk072_layout; decide +kernel

theorem jmp_rsl : @tA L54 350 + 3630 = @sA L72 12 := by
  rw [a54, a72]; letI := chunk054_layout; letI := chunk072_layout; decide +kernel

theorem jmp_go0 : @sA L72 3 + -3736 = @tA L54 308 := by
  rw [a54, a72]; letI := chunk054_layout; letI := chunk072_layout; decide +kernel

theorem jmp_go1 : @sA L72 8 + -3761 = @tA L54 308 := by
  rw [a54, a72]; letI := chunk054_layout; letI := chunk072_layout; decide +kernel

theorem jmp_go2 : @sA L72 12 + -3786 = @tA L54 308 := by
  rw [a54, a72]; letI := chunk054_layout; letI := chunk072_layout; decide +kernel

theorem jmp_cnt1 : @sA L72 37 + -3512 = @tA L54 405 := by
  rw [a54, a72]; letI := chunk054_layout; letI := chunk072_layout; decide +kernel

theorem jmp_cnt2 : @sA L72 53 + -3563 = @tA L54 405 := by
  rw [a54, a72]; letI := chunk054_layout; letI := chunk072_layout; decide +kernel

end Track3.Refine
