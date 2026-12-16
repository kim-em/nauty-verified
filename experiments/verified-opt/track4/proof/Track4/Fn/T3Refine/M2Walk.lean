import Track4.Fn.T3Refine.NcLoop

/-!
# The mode-2 cell walk `t3_m2` (iteration 16, M2): statements

`SegM2` (at `.Lm_re`, `mA 2`) and `SegM2C` (at `.Lm_cell`, `mA 5`, longcode in `rcx`, `S_LC`
stale): from a mode-2 pass state, `ntCellsE` with fuel `k`, to `.Ln_done` with the post of
`SegNCellKE`. Proof plan (by induction on `k`, proving `SegM2C k`, `SegM2` from `SegM2C` by the
two loads of `.Lm_re`): see `~/track3-scratch/l12/p16a/HANDOFF.txt`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense (denseProg)

attribute [local instance] L54 L72 L78 L86 L90

/-- The cell loop's post at `.Ln_done` (as in `SegNCellKE`). -/
def NcDone (t : MachineData) (P : TP) (s' : St) (st : MachineState) : Prop :=
  st.pc = tA kNDone ∧
    ∃ fr', At t P s' fr' st.data ∧ Loc s' fr' ∧ st.data.regs.r12.toBitVec = P.pl ∧
      st.data.regs.r14.toBitVec = P.pcnt ∧ Scr P s'

/-- **`.Lm_re` to `.Ln_done`** (mode 2, fuel `k`). -/
def SegM2 (k : Nat) : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapN P sp s.ws fr d → fr .mode = 2 → SpOk P sp → NcInv P s →
    prev < P.n → cell1 < 2147483648 → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
    d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    ntCellsE P.par sp k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, mA 2⟩

/-- **`.Lm_cell` to `.Ln_done`** (mode 2, fuel `k`): the frame's `S_LC` is stale, the longcode is
in `rcx`, `r15 = level`. -/
def SegM2C (k : Nat) : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → fr .hint = s.hint → fr .maxpos = s.maxpos → MapN P sp s.ws fr d →
    fr .mode = 2 → SpOk P sp → NcInv P s →
    d.regs.rcx.toBitVec = BitVec.ofNat 64 s.longcode →
    d.regs.r15.toBitVec = BitVec.ofNat 64 P.level →
    prev < P.n → cell1 < 2147483648 → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
    d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    ntCellsE P.par sp k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, mA 5⟩

end Track3.Refine.Nc
