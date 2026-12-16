import Track4.Fn.T3Targetcell.TcRSegs
import Track4.Fn.T3Targetcell.ContractGuard
import Track4.Fn.T3Targetcell.TcRTp1Prog

/-!
# `t3_targetcell` and `t3_tcR` in the dense image (iteration 11)

`L56`, `L70`: the layouts of `t3tcProg` and `t3tcRProg` that the dense image induces (chunk056
at `0x40a140`, chunk070 at `0x40a980`); `lift56`, `lift70`: a run of either is a run of the
whole image; and the jumps between them: `tR` is `t3_tcR`'s entry, the exits are
`.Ltc_R_store` (`kRstore`) or `.Ltc_W2init` (`kW1x`). Since iteration 16 (D16-TP, ELF `fdc25843…`)
also `L96`, `lift96` for `t3tp1Prog` (chunk096 at `0x40c040`, `t3_tp1`): `.Ltr_P1s` jumps to it
(`jmp_xT`) and it leaves to `.Ltc_R_store` (`jmp_xT1`).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk056 chunk056_layout chunk056_eventually' chunk070
  chunk070_layout chunk070_eventually' chunk096 chunk096_layout chunk096_eventually')

set_option maxRecDepth 100000

theorem chunk070_eq : chunk070 = t3tcRProg := by decide

theorem chunk096_eq : chunk096 = t3tp1Prog := by decide

/-- `t3tcProg` placed as chunk056. -/
noncomputable def L56 : WellFormedLayout t3tcProg := chunk056_eq ▸ chunk056_layout
/-- `t3tcRProg` placed as chunk070. -/
noncomputable def L70 : WellFormedLayout t3tcRProg := chunk070_eq ▸ chunk070_layout
/-- `t3tp1Prog` placed as chunk096. -/
noncomputable def L96 : WellFormedLayout t3tp1Prog := chunk096_eq ▸ chunk096_layout

theorem exe_cast {p q : Program} (h : q = p) (L : WellFormedLayout q) :
    (letI : WellFormedLayout p := h ▸ L; p.toExecutable) = (letI := L; q.toExecutable) := by
  subst h; rfl

theorem exe56 : (letI := L56; t3tcProg.toExecutable) = (letI := chunk056_layout; chunk056.toExecutable) :=
  exe_cast (p := t3tcProg) (q := chunk056) chunk056_eq chunk056_layout

theorem exe70 : (letI := L70; t3tcRProg.toExecutable) = (letI := chunk070_layout; chunk070.toExecutable) :=
  exe_cast (p := t3tcRProg) (q := chunk070) chunk070_eq chunk070_layout

theorem exe96 : (letI := L96; t3tp1Prog.toExecutable) = (letI := chunk096_layout; chunk096.toExecutable) :=
  exe_cast (p := t3tp1Prog) (q := chunk096) chunk096_eq chunk096_layout

theorem lift56 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L56; Eventually (step1 t3tcProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk056_eventually' (by rw [exe56] at h; exact h)

theorem lift70 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L70; Eventually (step1 t3tcRProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk070_eventually' (by rw [exe70] at h; exact h)

theorem lift96 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L96; Eventually (step1 t3tp1Prog.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk096_eventually' (by rw [exe96] at h; exact h)

theorem a56 (k : Nat) : (@tA L56 k) = (letI := chunk056_layout; chunk056.toExecutable.addrOf k) := by
  show (letI := L56; t3tcProg.toExecutable).addrOf k = _; rw [exe56]

theorem a70 (k : Nat) : (@rA L70 k) = (letI := chunk070_layout; chunk070.toExecutable.addrOf k) := by
  show (letI := L70; t3tcRProg.toExecutable).addrOf k = _; rw [exe70]

theorem a96 (k : Nat) : (@tpA L96 k) = (letI := chunk096_layout; chunk096.toExecutable.addrOf k) := by
  show (letI := L96; t3tp1Prog.toExecutable).addrOf k = _; rw [exe96]

theorem jmp_tR : @tR L56 = @rA L70 rH := by
  show @tA L56 106 + 1763 = _; rw [a56, a70]; letI := chunk056_layout; letI := chunk070_layout
  decide +kernel

theorem jmp_xP : @rXP L70 = @tA L56 kRstore := by
  show @rA L70 34 + -1562 = _; rw [a56, a70]; letI := chunk056_layout; letI := chunk070_layout
  decide +kernel

/-- `.Ltr_P1s`'s `jmp t3_tp1`. -/
theorem jmp_xT : @rXT L70 = @tpA L96 0 := by
  show @rA L70 36 + 5684 = _; rw [a70, a96]; letI := chunk070_layout; letI := chunk096_layout
  decide +kernel

/-- `t3_tp1`'s `jmp .Ltc_R_store`. -/
theorem jmp_xT1 : @tpXT L96 = @tA L56 kRstore := by
  show @tpA L96 15 + -7294 = _; rw [a56, a96]; letI := chunk056_layout; letI := chunk096_layout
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
