import Track4.Fn.T3Refine.IniDense

/-!
# D15-IU: `t3_ini` in the dense image (`LI`, `IniLink`)

`LI`: the layout of `t3iniProg` that the dense image induces (chunk084 at `0x40b940`); `lift84`:
a run of it is a run of the image; the jumps between `t3_refine` and `t3_ini` (all `jmp rel32`):
* in: `.Linit` (t3Prog 39, `kInit`; the `jmp` at 40) to `t3_ini`'s head (`iA 0`);
* out: `.Li_ns0`'s `jmp` (t3iniProg 21) to `.Linit_ns` (`kInitScan`), `.Li_done`'s (30) to
  `.Linit_done` (`kInitDone`).
`iniLink`: `IniLink LI`; `seg_startD`: `SegStartD`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk054 chunk054_layout chunk054_addrOf' chunk084 chunk084_layout
  chunk084_eventually')

set_option maxRecDepth 100000

theorem chunk084_eq : chunk084 = t3iniProg := by decide

/-- `t3iniProg` placed as chunk084. -/
noncomputable def LI : WellFormedLayout t3iniProg := chunk084_eq ▸ chunk084_layout

theorem exe84 : (letI := LI; t3iniProg.toExecutable) = (letI := chunk084_layout; chunk084.toExecutable) :=
  exe_cast3 (p := t3iniProg) (q := chunk084) chunk084_eq chunk084_layout

theorem lift84 {post : MachineState → Prop} {init : MachineState}
    (h : letI := LI; Eventually (step1 t3iniProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk084_eventually' (by rw [exe84] at h; exact h)

theorem a84 (k : Nat) : (@iA LI k) = (letI := chunk084_layout; chunk084.toExecutable.addrOf k) := by
  show (letI := LI; t3iniProg.toExecutable).addrOf k = _; rw [exe84]

set_option maxHeartbeats 1000000 in
/-- `.Linit` (`kInit`): `jmp t3_ini`. -/
theorem ini_jin [WellFormedLayout t3Prog] (d : MachineData) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.data = d ∧ st.pc = tA 41 + 8130)
      ⟨d, tA kInit⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

set_option maxHeartbeats 0

theorem jmp_ini : @tA L54 41 + 8130 = @iA LI 0 := by
  rw [a54, a84]; letI := chunk054_layout; letI := chunk084_layout; decide +kernel

theorem jmp_ins : @iA LI 22 + -8169 = @tA L54 kInitScan := by
  rw [a54, a84]; letI := chunk054_layout; letI := chunk084_layout; decide +kernel

theorem jmp_idone : @iA LI 31 + -8151 = @tA L54 kInitDone := by
  rw [a54, a84]; letI := chunk054_layout; letI := chunk084_layout; decide +kernel

/-- **The links** between `t3_refine` and `t3_ini` at `LI`. -/
theorem iniLink : IniLink LI where
  lift h := lift84 h
  jin d := by
    have h := lift54 (@ini_jin L54 d)
    rw [jmp_ini, a54d kInit (by decide)] at h
    exact h
  jns := jmp_ins.trans (a54d _ (by decide))
  jdone := jmp_idone.trans (a54d _ (by decide))
  aScan := a54d _ (by decide)
  aInit := a54d _ (by decide)

/-- **`SegStartD`** (`kPush` to `.Lmain`, the list build through `t3_ini`). -/
theorem seg_startD : SegStartD :=
  seg_startD_of iniLink (a54d _ (by decide)) (a54d _ (by decide)) (a54d _ (by decide))

end Track3.Refine
