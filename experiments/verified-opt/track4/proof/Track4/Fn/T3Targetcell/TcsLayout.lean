import Track4.Fn.T3Targetcell.TcsDense

/-!
# D15-TS: `t3_tcs` in the dense image (`LT`, `TsLink`)

`LT`: the layout of `t3tcsProg` that the dense image induces (chunk088 at `0x40bb80`); `lift88`:
a run of it is a run of the image; the jumps between `t3_targetcell` and `t3_tcs` (`jmp rel32`):
in, `.Ltc_S` (t3tcProg 62, `kS`; the `jmp` at 63) to `t3_tcs`'s head (`sA 0`); out, `.Ls_done`'s
(t3tcsProg 37) to `.Ltc_S_done` (`kSdone`). `tsLink`: `TsLink LT`; `segSD`: `SegSD`.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk056 chunk056_layout chunk088 chunk088_layout chunk088_eventually')

set_option maxRecDepth 100000

theorem chunk088_eq : chunk088 = t3tcsProg := by decide

/-- `t3tcsProg` placed as chunk088. -/
noncomputable def LT : WellFormedLayout t3tcsProg := chunk088_eq ▸ chunk088_layout

theorem exe88 : (letI := LT; t3tcsProg.toExecutable) = (letI := chunk088_layout; chunk088.toExecutable) :=
  exe_cast (p := t3tcsProg) (q := chunk088) chunk088_eq chunk088_layout

theorem lift88 {post : MachineState → Prop} {init : MachineState}
    (h : letI := LT; Eventually (step1 t3tcsProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk088_eventually' (by rw [exe88] at h; exact h)

theorem a88 (k : Nat) : (@sA LT k) = (letI := chunk088_layout; chunk088.toExecutable.addrOf k) := by
  show (letI := LT; t3tcsProg.toExecutable).addrOf k = _; rw [exe88]

set_option maxHeartbeats 1000000 in
/-- `.Ltc_S` (`kS`): `jmp t3_tcs`. -/
theorem ts_jin [WellFormedLayout t3tcProg] (d : MachineData) :
    Eventually (step1 t3tcProg.toExecutable) (fun st => st.data = d ∧ st.pc = tA 64 + 6508)
      ⟨d, tA kS⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

set_option maxHeartbeats 0

theorem jmp_tsin : @tA L56 64 + 6508 = @sA LT 0 := by
  rw [a56, a88]; letI := chunk056_layout; letI := chunk088_layout; decide +kernel

theorem jmp_tsout : @sA LT 38 + -6572 = @tA L56 kSdone := by
  rw [a56, a88]; letI := chunk056_layout; letI := chunk088_layout; decide +kernel

/-- **The links** between `t3_targetcell` and `t3_tcs` at `LT`. -/
theorem tsLink : TsLink LT where
  lift h := lift88 h
  jin d := by
    have h := lift56 (@ts_jin L56 d)
    rw [jmp_tsin] at h
    exact h
  jout := jmp_tsout

/-- **`SegSD`** (S through `t3_tcs`). -/
theorem segSD : SegSD := segSD_of tsLink

end Track3.Targetcell
