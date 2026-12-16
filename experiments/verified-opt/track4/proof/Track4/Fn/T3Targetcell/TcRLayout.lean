import Track4.Fn.T3Targetcell.TcRSegs
import Track4.Fn.T3Targetcell.ContractGuard

/-!
# `t3_targetcell` and `t3_tcR` in the dense image (iteration 11)

`L56`, `L70`: the layouts of `t3tcProg` and `t3tcRProg` that the dense image induces (chunk056
at `0x40a140`, chunk070 at `0x40a980`); `lift56`, `lift70`: a run of either is a run of the
whole image; and the jumps between them: `tR` is `t3_tcR`'s entry, the five exits are
`.Ltc_R_store` (`kRstore`) or `.Ltc_W2init` (`kW1x`).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk056 chunk056_layout chunk056_eventually' chunk070
  chunk070_layout chunk070_eventually')

set_option maxRecDepth 100000

theorem chunk070_eq : chunk070 = t3tcRProg := by decide

/-- `t3tcProg` placed as chunk056. -/
noncomputable def L56 : WellFormedLayout t3tcProg := chunk056_eq ▸ chunk056_layout
/-- `t3tcRProg` placed as chunk070. -/
noncomputable def L70 : WellFormedLayout t3tcRProg := chunk070_eq ▸ chunk070_layout

theorem exe_cast {p q : Program} (h : q = p) (L : WellFormedLayout q) :
    (letI : WellFormedLayout p := h ▸ L; p.toExecutable) = (letI := L; q.toExecutable) := by
  subst h; rfl

theorem exe56 : (letI := L56; t3tcProg.toExecutable) = (letI := chunk056_layout; chunk056.toExecutable) :=
  exe_cast (p := t3tcProg) (q := chunk056) chunk056_eq chunk056_layout

theorem exe70 : (letI := L70; t3tcRProg.toExecutable) = (letI := chunk070_layout; chunk070.toExecutable) :=
  exe_cast (p := t3tcRProg) (q := chunk070) chunk070_eq chunk070_layout

theorem lift56 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L56; Eventually (step1 t3tcProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk056_eventually' (by rw [exe56] at h; exact h)

theorem lift70 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L70; Eventually (step1 t3tcRProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk070_eventually' (by rw [exe70] at h; exact h)

theorem a56 (k : Nat) : (@tA L56 k) = (letI := chunk056_layout; chunk056.toExecutable.addrOf k) := by
  show (letI := L56; t3tcProg.toExecutable).addrOf k = _; rw [exe56]

theorem a70 (k : Nat) : (@rA L70 k) = (letI := chunk070_layout; chunk070.toExecutable.addrOf k) := by
  show (letI := L70; t3tcRProg.toExecutable).addrOf k = _; rw [exe70]

theorem jmp_tR : @tR L56 = @rA L70 rH := by
  show @tA L56 106 + 1763 = _; rw [a56, a70]; letI := chunk056_layout; letI := chunk070_layout
  decide +kernel

theorem jmp_xP : @rXP L70 = @tA L56 kRstore := by
  show @rA L70 34 + -1562 = _; rw [a56, a70]; letI := chunk056_layout; letI := chunk070_layout
  decide +kernel

theorem jmp_xP1 : @rXP1 L70 = @tA L56 kRstore := by
  show @rA L70 51 + -1613 = _; rw [a56, a70]; letI := chunk056_layout; letI := chunk070_layout
  decide +kernel

theorem jmp_xWv : @rXWv L70 = @tA L56 kRstore := by
  show @rA L70 130 + -1866 = _; rw [a56, a70]; letI := chunk056_layout; letI := chunk070_layout
  decide +kernel

theorem jmp_xW4 : @rXW4 L70 = @tA L56 kRstore := by
  show @rA L70 163 + -1976 = _; rw [a56, a70]; letI := chunk056_layout; letI := chunk070_layout
  decide +kernel

theorem jmp_xW2 : @rXW2 L70 = @tA L56 kW1x := by
  show @rA L70 132 + -2040 = _; rw [a56, a70]; letI := chunk056_layout; letI := chunk070_layout
  decide +kernel

end Track3.Targetcell
