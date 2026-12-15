import Track4.Fn.T3Refine.NcSegs
import Track4.Fn.T3Refine.TrivDefs
import Track4.Fn.T3Refine.ModelCE

/-! Iteration 6 (CT3) segment statements, frozen by the lead: the `E` versions of the
Segs.lean statements whose code changed (drafted by agent CK). Unchanged segments keep their
Segs.lean / NcSegs.lean statements. -/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-! ## Model terms (Segs.lean, CT3) -/

/-- The state the main loop starts with (`runE`'s `let`s). -/
def initSE (P : TP) (s : St) : St :=
  { s with count := buildE P.par s.ptn P.n 0 0 (upd s.count 0 P.n), hint := 0, maxpos := 0,
           longcode := s.numcells.toNat }

theorem runE_eq (P : TP) (s : St) :
    runE P.par s = match loopE P.par (4 * P.n + 8) (initSE P s) with
      | none => none
      | some s => let lc := mash s.longcode s.numcells.toNat
                  some ({ s with longcode := lc }, cleanup lc) := rfl

/-- The main loop's state before the pass, with the loaded `split2`. -/
def delSE (s : St) (split1 split2 : Nat) : St :=
  { s with active := delElt s.active split1, longcode := mash s.longcode (split1 + split2) }

/-- `split2E` reads only `ptn` and `count`: the `DELELEMENT` before it does not matter. -/
theorem split2E_active (P : TP) (s : St) (split1 : Nat) (a : Nat → BitVec 64) :
    split2E P.par { s with active := a } split1 = split2E P.par s split1 := rfl

theorem passE_triv (P : TP) (s : St) (split1 : Nat) :
    passE P.par split1 split1 s = trivCellsE P.par (s.lab split1).toNat (P.n + 1) 0 0 s := by
  simp [passE]

theorem passE_nt (P : TP) (s : St) {split1 split2 : Nat} (h : split1 ≠ split2) :
    passE P.par split1 split2 s =
      ntCellsE P.par (ntSp P s split1 split2) (P.n + 1) 0 0 (ntS P s split1 split2) := by
  simp [passE, h, ntSp, ntS, ntWs]

section Segs
variable [WellFormedLayout t3Prog]

/-- **`.Linit` (head) to `.Linit_done`** (CT3: `buildE`, the ends stored at `.Linit_cell`). -/
def SegInitE : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (k cell1 prev : Nat),
    Fx P → At t P s fr d → MapT P d → (∀ i < P.n, I32 (s.ptn i)) →
    s.ptn (P.n - 1) ≤ P.level → cell1 ≤ P.n → prev < P.n → P.n - cell1 ≤ k →
    d.regs.rax.toBitVec = BitVec.ofNat 64 cell1 → d.regs.rdx.toBitVec = BitVec.ofNat 64 prev →
    d.regs.r8.toBitVec = P.pnc →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kInitDone ∧
        ∃ fr', At t P { s with count := buildE P.par s.ptn k cell1 prev s.count } fr' st.data ∧
          MapT P st.data ∧ st.data.regs.r8.toBitVec = P.pnc)
      ⟨d, tA kInit⟩

/-- **`kPush` to `.Lmain`** with `initSE P s`. -/
def SegStartE : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData),
    Fx P → Agree t d → t.regs.rsp.toBitVec = P.r → t.df = false →
    t.regs.rdi.toBitVec = P.g → t.regs.rsi.toBitVec = P.pl → t.regs.rdx.toBitVec = P.pp →
    t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level → t.regs.r8.toBitVec = P.pnc →
    t.regs.r9.toBitVec = P.pcnt → (d.dmem =⋆ Body P s fr) →
    (∀ i < P.n, I32 (s.ptn i)) → s.ptn (P.n - 1) ≤ P.level →
    0 ≤ s.numcells → s.numcells < 2147483648 →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kMain ∧ AtT t P (initSE P s) st.data)
      ⟨d, tA kPush⟩

/-- **`.Lpicked` to the pass** (CT3): `DELELEMENT(active, split1)`, `split2 = ptn[split1] >
level ? count[split1+1] : split1` (the model's `split2E`, a hypothesis: it also gives
`split2 < n`), `MASH(longcode, split1 + split2)`; to region T if `split1 = split2`, else `.Lnt`. -/
def SegSplit2E : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (split1 split2 : Nat),
    Fx P → At t P s fr d → Loc s fr → MapT P d → Glob P s → Scr P s → split1 < P.n →
    split2E P.par s split1 = some split2 →
    d.regs.rdx.toBitVec = BitVec.ofNat 64 split1 →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => ∃ fr', At t P (delSE s split1 split2) fr' st.data ∧
        Loc (delSE s split1 split2) fr' ∧
        MapT P st.data ∧ st.data.regs.rdx.toBitVec = BitVec.ofNat 64 split1 ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 split2 ∧
        ((st.pc = tA kT ∧ split1 = split2) ∨ (st.pc = tA kNt ∧ split1 ≠ split2)))
      ⟨d, tA kPicked⟩

/-- **Region T** (`kT` to `.Lmain`), CT3: `trivCellsE`. -/
def SegTrivE : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (split1 : Nat)
    (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapT P d → Glob P s → Scr P s → split1 < P.n →
    d.regs.rdx.toBitVec = BitVec.ofNat 64 split1 →
    trivCellsE P.par (s.lab split1).toNat (P.n + 1) 0 0 s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kMain ∧ AtT t P s' st.data ∧ Scr P s')
      ⟨d, tA kT⟩

/-- **`.Lt_cell`** (head; suggestion), CT3. -/
def SegTCellE : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (v k cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapT P d → HInv P cell1 s → v < P.n → prev < P.n →
    d.regs.rdi.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v)) →
    d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 → d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    trivCellsE P.par v k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kMain ∧ AtT t P s' st.data ∧ Scr P s')
      ⟨d, tA kTCell⟩

/-- **`.Lnt` to `.Lmain`**, CT3: `ntCellsE`. -/
def SegNtE : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (split1 split2 : Nat)
    (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapT P d → Glob P s → Scr P s →
    split1 < split2 → split2 < P.n →
    d.regs.rdx.toBitVec = BitVec.ofNat 64 split1 → d.regs.rsi.toBitVec = BitVec.ofNat 64 split2 →
    ntCellsE P.par (ntSp P s split1 split2) (P.n + 1) 0 0 (ntS P s split1 split2) = some s' →
    s'.numcells < 2 * P.n →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kMain ∧ AtT t P s' st.data ∧ Scr P s')
      ⟨d, tA kNt⟩

/-- **`.Ln_cell`** (head; suggestion) to `.Ln_done`, CT3: `ntCellsE`. -/
def SegNCellE : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (k cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapN P sp s.ws fr d → SpOk P sp → HInv P cell1 s →
    prev < P.n → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
    d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    ntCellsE P.par sp k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kNDone ∧
        ∃ fr', At t P s' fr' st.data ∧ Loc s' fr' ∧ st.data.regs.r12.toBitVec = P.pl ∧
          st.data.regs.r14.toBitVec = P.pcnt ∧ Scr P s')
      ⟨d, tA kNCell⟩

/-- **`.Ln_cell` (head)**, CT3 (NcSegs.lean): the singleton test is `ptn[cell1] <= level`; a
nonsingleton cell's end is the loaded `count[cell1+1]` (`r9`, sign-extended), not a scan.
`cell1 + 1 < n` in the last case follows from `ptn[n-1] <= level`. -/
def SegNcHeadE : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 prev : Nat),
    Fx P → At t P s fr d → MapN P sp s.ws fr d →
    (∀ i < P.n, I32 (s.ptn i)) → s.ptn (P.n - 1) ≤ P.level → (∀ i < P.n, I32 (s.count i)) →
    cell1 < 2147483648 → prev < P.n →
    d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 → d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    Eventually (step1 t3Prog.toExecutable)
      (fun st =>
        (¬ cell1 < P.n ∧ st.pc = tA kNDone ∧ At t P s fr st.data ∧ MapN P sp s.ws fr st.data) ∨
        (cell1 < P.n ∧ s.ptn cell1 ≤ P.level ∧ st.pc = tA kNCell ∧
          At t P (if cell1 = 0 then s else { s with count := upd s.count prev (s.count cell1) })
            fr st.data ∧
          MapN P sp s.ws fr st.data ∧
          st.data.regs.r8.toBitVec = BitVec.ofInt 64 (s.count cell1) ∧
          st.data.regs.r11.toBitVec = BitVec.ofNat 64 prev) ∨
        (cell1 < P.n ∧ (P.level : Int) < s.ptn cell1 ∧ cell1 + 1 < P.n ∧
          st.pc = tA kNSplit ∧ At t P s fr st.data ∧ MapN P sp s.ws fr st.data ∧
          st.data.regs.r8.toBitVec = BitVec.ofNat 64 cell1 ∧
          st.data.regs.r9.toBitVec = BitVec.ofInt 64 (s.count (cell1 + 1)) ∧
          st.data.regs.r10.toBitVec = BitVec.ofInt 64 (s.count cell1) ∧
          st.data.regs.r11.toBitVec = BitVec.ofNat 64 prev))
      ⟨d, tA kNCell⟩

end Segs

end Track3.Refine
