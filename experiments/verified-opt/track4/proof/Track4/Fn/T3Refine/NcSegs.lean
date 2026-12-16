import Track4.Fn.T3Refine.Segs

/-!
# The nontrivial cell loop: the interface between the count part (K4) and the rest (K5)

`SegNCell` (`.Ln_cell`, directive `kNCell` 300, to `.Ln_done`, `kNDone` 506) is composed from
* `SegNcHead`: the head `.Ln_cell` (`cmpq S_N, r8; jge .Ln_done`), the `ptn` scan for `cell2`,
  the singleton unlink (back at the head) or on to `.Ln_split`;
* `SegNcCount`: `.Ln_split` (`S_CELL1 = cell1`, `S_NEXT = next`, `rdi = bucket`), the member
  loop (`members`), up to `kNMash` (`bmin = bmax`, after the `bucket[bmin]` store) or `kNGroups` (`bmin ≠ bmax`, after
  `.Ln_zero` and `.Ln_tally`). Iteration 7: the count loops (`.Ln_pelem`/`.Ln_welem`) keep
  bmin/bmax by cmov and fill the bucket afterwards; the result is still `members`'s.

Directive indices of `t3Prog` (a label directive has size 0, so a label's address is that of the
instruction after it).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

abbrev kNScan : Nat := 316      -- the `ptn[cell1]` test (CT3: `.Ln_scan` gone; else `r9 = count[cell1+1]`)
abbrev kNScanned : Nat := 560   -- `.Ln_scanned`
abbrev kNSingle : Nat := 564    -- `.Ln_single`
abbrev kNSplit : Nat := 319     -- `.Ln_split`
abbrev kNPelem : Nat := 328     -- `.Ln_pelem` (pair-mode count loop head: r8 i, r10 bmin, r11 bmax; bottom-tested)
abbrev kNWelem : Nat := 349     -- `.Ln_welem` (window-mode count loop head, bottom-tested)
abbrev kNWord : Nat := 376      -- `.Ln_word` (A4L: four words per pass, head: rcx k, bottom-tested)
abbrev kNCounted : Nat := 404   -- `.Ln_counted` (`r8 = S_CELL1`; `cmpq %r11, %r10; jne .Ln_fill`)
abbrev kNMash : Nat := 412      -- `leaq (%r10,%r8), %rcx` (bmin = bmax, after `bucket[bmin] = cell2 + 1 - cell1`: MASH, -> `.Ln_subdone`)
abbrev kNFill : Nat := 423      -- `.Ln_fill` (bmin ≠ bmax: `rax = bmin`)
abbrev kNZero : Nat := 426      -- `.Ln_zero` (head: rax j; `bucket[bmin..bmax] = 0`, bottom-tested)
abbrev kNTally : Nat := 432     -- `.Ln_tally` (head: rax i; `++bucket[count[i]]`, bottom-tested)
abbrev kNGroups : Nat := 438    -- `.Ln_groups` (`movq $-1, S_MAXCELL`; no label directive since iteration 7)

/-- The counting mode `S_MODE` of the splitter `sp` (iteration 12): `1` pair mode with `v1`, `v2`
in different words, `0` window mode with `wn ≠ 1`, `2` the single-word mode (`t3_rsel`). -/
def ncMode (sp : Spl) : Nat :=
  if sp.pair then (if sp.v1 / 64 = sp.v2 / 64 then 2 else 1) else (if sp.wn = 1 then 2 else 0)

theorem ModeRegs.mode_eq {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int} {d : MachineData}
    (h : ModeRegs P sp ws fr d) :
    fr .mode = (ncMode sp : Int) ∨ (fr .mode = 3 ∧ ncMode sp = 0) := by
  unfold ModeRegs at h; unfold ncMode
  split <;> split <;> simp_all <;> omega

theorem ncMode_cases (sp : Spl) : ncMode sp = 0 ∨ ncMode sp = 1 ∨ ncMode sp = 2 := by
  unfold ncMode; split <;> split <;> simp

section Segs
variable [WellFormedLayout t3Prog]

/-- **`.Ln_cell` (head) to `.Ln_done`, back to the head after a singleton, or to `.Ln_split`.**
`r8 = cell1`, `r11 = prev`. With `next = count[cell1]` and `cell2 = cellEnd ...`:
* `cell1 ≥ n`: at `kNDone`, nothing changed;
* `cell1 = cell2` (singleton): `count[prev] = next` unless `cell1 = 0`, at `kNCell` with
  `r8 = next` (sign-extended), `r11 = prev`;
* `cell1 ≠ cell2`: at `kNSplit` with `r8 = cell1`, `r9 = cell2`, `r10 = next`, `r11 = prev`.
The frame and the Map N registers are unchanged throughout. -/
def SegNcHead : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 prev : Nat),
    Fx P → At t P s fr d → MapN P sp s.ws fr d →
    (∀ i < P.n, I32 (s.ptn i)) → s.ptn (P.n - 1) ≤ P.level → (∀ i < P.n, I32 (s.count i)) →
    cell1 < 2147483648 → prev < P.n →
    d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 → d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    Eventually (step1 t3Prog.toExecutable)
      (fun st =>
        (¬ cell1 < P.n ∧ st.pc = tA kNDone ∧ At t P s fr st.data ∧ MapN P sp s.ws fr st.data) ∨
        (cell1 < P.n ∧ cell1 = cellEnd s.ptn P.level (P.n - cell1) cell1 ∧ st.pc = tA kNCell ∧
          At t P (if cell1 = 0 then s else { s with count := upd s.count prev (s.count cell1) })
            fr st.data ∧
          MapN P sp s.ws fr st.data ∧
          st.data.regs.r8.toBitVec = BitVec.ofInt 64 (s.count cell1) ∧
          st.data.regs.r11.toBitVec = BitVec.ofNat 64 prev) ∨
        (cell1 < P.n ∧ cell1 ≠ cellEnd s.ptn P.level (P.n - cell1) cell1 ∧
          st.pc = tA kNSplit ∧ At t P s fr st.data ∧ MapN P sp s.ws fr st.data ∧
          st.data.regs.r8.toBitVec = BitVec.ofNat 64 cell1 ∧
          st.data.regs.r9.toBitVec =
            BitVec.ofNat 64 (cellEnd s.ptn P.level (P.n - cell1) cell1) ∧
          st.data.regs.r10.toBitVec = BitVec.ofInt 64 (s.count cell1) ∧
          st.data.regs.r11.toBitVec = BitVec.ofNat 64 prev))
      ⟨d, tA kNCell⟩

/-- The frame after `.Ln_split`'s two stores. -/
def ncFr (fr : SF → Int) (cell1 : Nat) (next : Int) : SF → Int :=
  setF (setF fr .cell1 (cell1 : Int)) .next next

/-- **`.Ln_split` to after the `bmin == bmax` branch** (`kNMash` if `bmin = bmax`, `kNGroups`
otherwise). `r8 = cell1 < r9 = cell2 < n`, `r10 = next`. The member loop's result `r =
(count, bucket, bmin, bmax)` is the model's (`members ... = some r`, which also excludes a
count `> n + 1`). After: the state with `count`, `bucket`; the frame `ncFr fr cell1 next`;
`r8 = cell1`, `r9 = cell2`, `r10 = bmin`, `r11 = bmax`, `rdi = bucket`; the `int` ranges of
the new `count`/`bucket` and `bmin ≤ bmax ≤ n + 1`. -/
def SegNcCount : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (next : Int) (r : (Nat → Int) × (Nat → Int) × Nat × Nat),
    Fx P → At t P s fr d → MapN P sp s.ws fr d → SpOk P sp →
    (∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n) →
    (∀ i < P.n, I32 (s.count i)) → (∀ i < P.n + 2, I32 (s.bucket i)) → I32 next →
    cell1 < cell2 → cell2 < P.n →
    d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 → d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
    d.regs.r10.toBitVec = BitVec.ofInt 64 next →
    members P.par s.ws sp s.lab cell1 (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 = some r →
    Eventually (step1 t3Prog.toExecutable)
      (fun st =>
        At t P { s with count := r.1, bucket := r.2.1 } (ncFr fr cell1 next) st.data ∧
        MapN P sp s.ws (ncFr fr cell1 next) st.data ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 cell1 ∧
        st.data.regs.r9.toBitVec = BitVec.ofNat 64 cell2 ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64 r.2.2.1 ∧
        st.data.regs.r11.toBitVec = BitVec.ofNat 64 r.2.2.2 ∧
        st.data.regs.rdi.toBitVec = P.pB ∧
        (∀ i < P.n, I32 (r.1 i)) ∧ (∀ i < P.n + 2, I32 (r.2.1 i)) ∧
        r.2.2.1 ≤ r.2.2.2 ∧ r.2.2.2 ≤ P.n + 1 ∧
        ((st.pc = tA kNMash ∧ r.2.2.1 = r.2.2.2) ∨ (st.pc = tA kNGroups ∧ r.2.2.1 ≠ r.2.2.2)))
      ⟨d, tA kNSplit⟩

end Segs

end Track3.Refine
