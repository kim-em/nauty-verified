import Track4.Fn.T3Refine.NcLoopSplit
import Track4.Fn.T3Refine.NcCount
import Track4.Fn.T3Refine.NcCountHead
import Track4.Fn.T3Refine.NcCountD
import Track4.Fn.T3Refine.B2Run
import Track4.Fn.T3Refine.B2Layout
import Track4.Fn.T3Refine.B4Run
import Track4.Fn.T3Refine.B4Layout
import Track4.Fn.T3Refine.M2Disp

/-!
# The nontrivial cell loop `.Ln_cell` to `.Ln_done` (K8)

`nc_cellE`: one nonsingleton cell, `.Ln_split` (324) to `.Ln_cell` (307) (`seg_ncCount`, then
`nc_cell_mashE` or `nc_cell_split`), post `CellPostE` with `ncNext`. `seg_nCellKE`: the loop, by
induction on `ntCellsE`' fuel with `seg_ncHeadE` at the head; the cell end `cell2` and its bounds
`cell1 < cell2 < n` come from `endAt` in "the model returned `some`".

`SegNCellE` (SegsE.lean), like `SegNCell` before it, is not provable as stated: it has no
bound on `cell1`, and `r8 = BitVec.ofNat 64 cell1` wraps (for `cell1 = 2^64` the model stops,
`ntCellsE _ (2^64) _ s = some s`, while the code runs the pass from cell 0). `SegNCellKE` is the
corrected statement: `cell1 < 2^31` and the invariant `NcInv` (with `longcode < 2^15`, which the
scan's invariant needs) instead of `HInv`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList setF_ne)

open Track4.Dense (denseProg)

/-! Since iteration 12 the count loop of a one-word splitter (`ncMode sp = 2`) runs in `t3_rsel`,
so the cell loop is stated over the dense image: `t3Prog` placed as chunk054 (`L54`), `t3_rsel`
as chunk072 (`L72`). -/
attribute [local instance] L54 L72 L78 L86 L90

set_option linter.deprecated false

/-- The state and `prev` after a nonsingleton cell (`ntCellsE`'s step): not split (`b = false`):
`count[cell1] = next; count[cell1+1] = cell2; prev = cell1`; split: `count[cell1] = next` and
`relinkE`. -/
def ncNext (P : TP) (s1 : St) (b : Bool) (cell1 cell2 : Nat) (nx : Int) : St × Nat :=
  if b then
    let r := relinkE P.par s1.ptn cell1 cell2 nx (cell2 + 1 - cell1) cell1 cell1
      (upd s1.count cell1 nx)
    ({ s1 with count := r.1 }, r.2)
  else ({ s1 with count := upd (upd s1.count cell1 nx) (cell1 + 1) cell2 }, cell1)

theorem ev_at {Q : MachineState → Prop} {st : MachineState} {pc : Int64} (hpc : st.pc = pc)
    (h : Eventually (step1 denseProg.toExecutable) Q ⟨st.data, pc⟩) :
    Eventually (step1 denseProg.toExecutable) Q st := by
  cases st; subst hpc; exact h

/-- At `t3_rb2`'s `.Lb2_go` (iteration 13, DN-B2): `bmax = bmin + 1`, and `NcFillPre`. -/
def NcB2Pre (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (st : MachineState) : Prop :=
  st.pc = bA 6 ∧ r.2.2.2 = r.2.2.1 + 1 ∧ NcFillPre t P sp s fr cell1 cell2 next r st.data

/-- At `t3_rb4`'s tally setup (6, iteration 15): `bmax ≠ bmin + 1`, `bmax - bmin ≤ 3`, `n ≤ 65535`. -/
def NcB4Pre (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (st : MachineState) : Prop :=
  st.pc = b4A 6 ∧ r.2.2.2 - r.2.2.1 ≤ 3 ∧ P.n ≤ 65535 ∧ NcFillPre t P sp s fr cell1 cell2 next r st.data

/-- **`.Ln_split` to after the `bmin == bmax` branch** (the former `SegNcCount`, over the dense
image): `seg_ncCountL` (`.Ln_split` to `NcLEnd`, the count loops in `t3_rcnt` / `t3_rsel`), then
`nc_countTail`; if `bmin ≠ bmax`, `.Ln_fill`'s `jmp t3_rb2` and `t3_rb2`'s dispatch (`b2_disp`):
`bmax = bmin + 1` stays in `t3_rb2` (`NcB2Pre`), else back to `.Ln_zero` (`nc_zeroTally`). -/
theorem seg_ncCountDL (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (r : (Nat → Int) × (Nat → Int) × Nat × Nat)
    (hF : Fx P) (hbI : ∀ i < P.n + 2, I32 (s.bucket i))
    (h12 : cell1 < cell2) (h2 : cell2 < P.n) (st : MachineState)
    (h : NcLEnd t P sp s (ncFr fr cell1 next) cell1 cell2 r st) :
    Eventually (step1 denseProg.toExecutable) (fun st => NcCountPost t P sp s fr cell1 cell2 next r st ∨
      NcB2Pre t P sp s fr cell1 cell2 next r st ∨ NcB4Pre t P sp s fr cell1 cell2 next r st) st := by
  refine eventually_trans _ _ _ _ (lift54 (nc_countTail t P sp s fr cell1 cell2 next r hF hbI h12 h2 st h)) ?_
  rintro ⟨d3, pc3⟩ (hp | ⟨hpc3, hpre⟩)
  · exact .done _ (Or.inl hp)
  simp only at hpc3 hpre
  subst hpc3
  have hpre' := hpre
  obtain ⟨ha3, hN3, h83, h93, h103, h113, hdi3, hcnt, hbI', hbe, hH⟩ := hpre'
  have hb2 := hH.hi
  have hb1 := hH.le
  have hnl := hF.nlt
  refine eventually_trans _ _ _ _ (lift54 (nc_fillJ d3)) ?_
  rintro ⟨d4, pc4⟩ ⟨hpc4, hd4⟩
  simp only at hpc4 hd4
  subst d4
  refine ev_at (pc := bA 0) (by rw [hpc4]; exact jmp_rb2) ?_
  refine eventually_trans _ _ _ _ (lift78 (b2_disp d3 r.2.2.1 r.2.2.2 (by omega) (by omega) h103 h113)) ?_
  rintro ⟨d5, pc5⟩ (⟨hne, hpc5, hk5, hm5, hro5, hdf5⟩ | ⟨heq, hpc5, hk5, hm5, hro5, hdf5⟩)
  · -- iteration 15: `bmax ≠ bmin + 1` goes on to `t3_rb4`
    simp only at hne hpc5 hk5 hm5 hro5 hdf5
    refine ev_at (pc := b4A 0) (by rw [hpc5]; exact jmp_b2rb4) ?_
    have hsp5 : d5.regs.rsp = d3.regs.rsp :=
      UInt64.toBitVec_inj.mp (by have := hk5 .rsp (by simp); simpa [Reg64s.get64] using this)
    have ha5 := ha3.ncCongr hsp5 hdf5 hro5 hm5
    refine eventually_trans _ _ _ _ (lift86 (b4_disp P _ _ d5 r.2.2.1 r.2.2.2 ha5.mem ha5.rsp ha5.fix.n hnl
      hb1 (by omega) (hk5.v .r10 (by simp) h103) (hk5.v .r11 (by simp) h113))) ?_
    rintro ⟨d6, pc6⟩ (⟨hbig, hpc6, hax6, hk6, h86, hm6⟩ | ⟨hb3, hn6, hpc6, hk6, hm6, hro6, hdf6⟩)
    · simp only at hbig hpc6 hax6 hk6 h86 hm6
      refine ev_at (pc := tA kNZero) (by rw [hpc6]; exact jmp_b4zero) ?_
      have h85 : d5.regs.r8 = d3.regs.r8 :=
        UInt64.toBitVec_inj.mp (by have := hk5 .r8 (by simp); simpa [Reg64s.get64] using this)
      exact eventually_weaken _ _ _ _ (fun _ h => Or.inl h)
        (lift54 (nc_zeroTally t P sp s fr cell1 cell2 next r hF h12 h2 d3 d6 hpre hax6
          ((NcKeepB.ofRegK hk5 hro5 hdf5).trans hk6) (h86.trans h85) (hm6.trans hm5)))
    · simp only at hb3 hn6 hpc6 hk6 hm6 hro6 hdf6
      have k6 : RegK [.rax] d3 d6 := hk5.trans hk6
      have hsp6 : d6.regs.rsp = d3.regs.rsp :=
        UInt64.toBitVec_inj.mp (by have := k6 .rsp (by simp); simpa [Reg64s.get64] using this)
      refine .done _ (Or.inr (Or.inr ⟨hpc6, hb3, hn6, ha3.ncCongr hsp6 (hdf6.trans hdf5) (hro6.trans hro5)
        (hm6.trans hm5), RegK.mapN k6 (by simp) hN3, k6.v .r8 (by simp) h83, k6.v .r9 (by simp) h93,
        k6.v .r10 (by simp) h103, k6.v .r11 (by simp) h113, k6.v .rdi (by simp) hdi3, hcnt, hbI', hbe, hH⟩))
  · simp only at heq hpc5 hk5 hm5 hro5 hdf5
    refine .done _ (Or.inr (Or.inl ⟨hpc5, heq, ha3.ncCongr (UInt64.toBitVec_inj.mp (by have := hk5 .rsp (by simp); simpa [Reg64s.get64] using this)) hdf5 hro5 hm5,
      RegK.mapN hk5 (by simp) hN3, hk5.v .r8 (by simp) h83, hk5.v .r9 (by simp) h93,
      hk5.v .r10 (by simp) h103, hk5.v .r11 (by simp) h113, hk5.v .rdi (by simp) hdi3, hcnt, hbI', hbe, hH⟩))

/-- **`.Ln_split` to after the `bmin == bmax` branch**: `seg_ncCountL`, then `seg_ncCountDL`. -/
theorem seg_ncCountD (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (next : Int) (r : (Nat → Int) × (Nat → Int) × Nat × Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d) (hm3 : fr .mode ≠ 3) (hS : SpOk P sp)
    (hlab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n)
    (hcI : ∀ i < P.n, I32 (s.count i)) (hbI : ∀ i < P.n + 2, I32 (s.bucket i)) (hnx : I32 next)
    (h12 : cell1 < cell2) (h2 : cell2 < P.n)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 next)
    (hr : members P.par s.ws sp s.lab cell1 (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 = some r) :
    Eventually (step1 denseProg.toExecutable) (fun st => NcCountPost t P sp s fr cell1 cell2 next r st ∨
      NcB2Pre t P sp s fr cell1 cell2 next r st ∨ NcB4Pre t P sp s fr cell1 cell2 next r st)
      ⟨d, tA kNSplit⟩ :=
  eventually_trans _ _ _ _ (seg_ncCountL t P sp s fr d cell1 cell2 next r hF ha hN hm3 hS hlab hcI hnx
    h12 h2 h8 h9 h10 hr) fun st h => seg_ncCountDL t P sp s fr cell1 cell2 next r hF hbI h12 h2 st h

/-- **One nonsingleton cell after the count loop**: from `seg_ncCountDL`'s three-way post to
`CellPostE` at `.Lm_r` (`bmin = bmax`: `nc_cell_mashE`; else `t3_rb2` / `t3_rb4` / `nc_cell_split`). -/
theorem nc_cellT (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (nx : Int) (s1 : St) (b : Bool) (C B : Nat → Int) (bmin bmax : Nat)
    (hF : Fx P) (hl : Loc s fr)
    (hI : NcInv P s) (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (hmem : members P.par s.ws sp s.lab cell1 (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 =
      some (C, B, bmin, bmax))
    (hcell : ntCell P.par sp cell1 cell2 s = some (s1, b)) (hnc : s1.numcells < 2147483648)
    (st : MachineState)
    (hst : NcCountPost t P sp s fr cell1 cell2 nx (C, B, bmin, bmax) st ∨
      NcB2Pre t P sp s fr cell1 cell2 nx (C, B, bmin, bmax) st ∨
      NcB4Pre t P sp s fr cell1 cell2 nx (C, B, bmin, bmax) st) :
    Eventually (step1 denseProg.toExecutable)
      (CellPostE t P sp (fr .mode) (ncNext P s1 b cell1 cell2 nx).1 (ncNext P s1 b cell1 cell2 nx).2 nx)
      st := by
  unfold ntCell at hcell
  rw [hmem] at hcell
  simp only at hcell
  revert hst
  obtain ⟨d1, pc1⟩ := st
  rintro (⟨ha1, hN1, h81, h91, h101, h111, hdi1, hC, hB, hbb, hbn, hpc⟩ |
    ⟨hpc1, hbe1, ha1, hN1, h81, h91, h101, h111, hdi1, hC, hB, hne, hH⟩ |
    ⟨hpc1, hb3, hn1, ha1, hN1, h81, h91, h101, h111, hdi1, hC, hB, hne, hH⟩)
  rotate_left
  · -- DN-B2: `bmax = bmin + 1`, in `t3_rb2`
    simp only at hpc1 hbe1 ha1 hN1 h81 h91 h101 h111 hdi1 hC hB hne hH
    subst hpc1
    rw [if_neg hne] at hcell
    have e : s1 = sS P s C B bmin bmax cell1 cell2 ∧ b = true := by
      simp only [Option.some.injEq, Prod.mk.injEq] at hcell
      exact ⟨by rw [← hcell.1]; rfl, hcell.2.symm⟩
    obtain ⟨rfl, rfl⟩ := e
    subst hbe1
    have hM := members_ok P.par s.ws sp s.lab s.count s.bucket cell1 cell2 hc12 _ hmem
    have hBe : B = ncTB C s.bucket cell1 bmin (bmin + 1) (cell2 + 1 - cell1) := by
      funext j; rw [hH.bk j]; rfl
    refine eventually_trans _ _ _ _ (lift78 (b2_run t P s fr d1 cell1 cell2 nx C B bmin hF ha1 hl hI hc12 hc2
      hnx hM hH.hi hBe hnc h81 h91 h101 h111 hdi1 hN1.r12 hN1.r14)) ?_
    rintro st ⟨hpc, fr3, hm5, k5, hro5, hdf5, hsi5, hfix3, hK3, hcl3, hlc3, hhint3, hmp3⟩
    refine ev_at (pc := tA 499) (by rw [hpc]; exact jmp_b2placed) ?_
    exact lift54 (b2_tail t P sp s fr d1 cell1 cell2 nx C B bmin (bmin + 1) _ _ fr3 st.data hF ha1 hN1 hI hc12
      hc2 hnx hM hC hB (by omega) hH.hi h91 hm5 k5 hro5 hdf5 hsi5 hfix3 hK3 hcl3 hlc3 hhint3 hmp3)
  · -- DQ-B4: `bmax - bmin ≤ 3`, `n ≤ 65535`, in `t3_rb4`
    simp only at hpc1 hb3 hn1 ha1 hN1 h81 h91 h101 h111 hdi1 hC hB hne hH
    subst hpc1
    rw [if_neg hne] at hcell
    have e : s1 = sS P s C B bmin bmax cell1 cell2 ∧ b = true := by
      simp only [Option.some.injEq, Prod.mk.injEq] at hcell
      exact ⟨by rw [← hcell.1]; rfl, hcell.2.symm⟩
    obtain ⟨rfl, rfl⟩ := e
    have hM := members_ok P.par s.ws sp s.lab s.count s.bucket cell1 cell2 hc12 _ hmem
    have hBe : B = ncTB C s.bucket cell1 bmin bmax (cell2 + 1 - cell1) := by
      funext j; rw [hH.bk j]; rfl
    refine eventually_trans _ _ _ _ (lift86 (b4_run t P s fr d1 cell1 cell2 nx C B bmin bmax hF ha1 hl hI hc12
      hc2 hnx hM hH.le hb3 hn1 hH.hi hBe hnc h81 h91 h101 h111 hdi1 hN1.r12 hN1.r14)) ?_
    rintro st ⟨hpc, fr3, hm5, k5, hro5, hdf5, hsi5, hfix3, hK3, hcl3, hlc3, hhint3, hmp3⟩
    refine ev_at (pc := tA 499) (by rw [hpc]; exact jmp_b4placed) ?_
    exact lift54 (b2_tail t P sp s fr d1 cell1 cell2 nx C B bmin bmax _ _ fr3 st.data hF ha1 hN1 hI hc12
      hc2 hnx hM hC hB hH.le hH.hi h91 hm5 k5 hro5 hdf5 hsi5 hfix3 hK3 hcl3 hlc3 hhint3 hmp3)
  rcases hpc with ⟨hpc, he⟩ | ⟨hpc, hne⟩
  · obtain rfl : pc1 = tA kNMash := hpc
    simp only at he
    rw [if_pos he] at hcell
    simp only [Option.some.injEq, Prod.mk.injEq] at hcell
    obtain ⟨rfl, rfl⟩ := hcell
    exact nc_cell_mashE t P sp s fr d1 cell1 cell2 nx C B bmin hF ha1 hl hN1 hI hc12 hc2 hnx hC hB
      (by simp only at hbb hbn he; omega) h81 h91 h101 |> lift54
  · obtain rfl : pc1 = tA kNGroups := hpc
    simp only at hne
    rw [if_neg hne] at hcell
    have e : s1 = sS P s C B bmin bmax cell1 cell2 ∧ b = true := by
      simp only [Option.some.injEq, Prod.mk.injEq] at hcell
      exact ⟨by rw [← hcell.1]; rfl, hcell.2.symm⟩
    obtain ⟨rfl, rfl⟩ := e
    have hM := members_ok P.par s.ws sp s.lab s.count s.bucket cell1 cell2 hc12 _ hmem
    exact nc_cell_split t P sp s fr d1 cell1 cell2 nx C B bmin bmax hF ha1 hl hN1 hI hc12 hc2 hnx hM
      hC hB hbb hbn hnc h81 h91 h101 h111 hdi1 |> lift54

/-- **The retained split path from `.Ln_counted`** (iteration 16; the walks of `t3_m2`, `t3_we`,
`t3_pw` enter it at `NcLEnd`): `seg_ncCountDL`, then `nc_cellT`, to `CellPostE` at `.Lm_r`. -/
theorem nc_cellL (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (nx : Int) (s1 : St) (b : Bool) (C B : Nat → Int) (bmin bmax : Nat)
    (hF : Fx P) (hl : Loc s fr)
    (hI : NcInv P s) (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (hmem : members P.par s.ws sp s.lab cell1 (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 =
      some (C, B, bmin, bmax))
    (hcell : ntCell P.par sp cell1 cell2 s = some (s1, b)) (hnc : s1.numcells < 2147483648)
    (st : MachineState) (hL : NcLEnd t P sp s (ncFr fr cell1 nx) cell1 cell2 (C, B, bmin, bmax) st) :
    Eventually (step1 denseProg.toExecutable)
      (CellPostE t P sp (fr .mode) (ncNext P s1 b cell1 cell2 nx).1 (ncNext P s1 b cell1 cell2 nx).2 nx)
      st :=
  eventually_trans _ _ _ _ (seg_ncCountDL t P sp s fr cell1 cell2 nx _ hF hI.scr.bucket hc12 hc2 st hL)
    fun st2 h2 => nc_cellT t P sp s fr cell1 cell2 nx s1 b C B bmin bmax hF hl hI hc12 hc2 hnx hmem hcell
      hnc st2 h2

/-- **One nonsingleton cell** (CT3), `.Ln_split` to `.Lm_r` (iteration 16). -/
theorem nc_cellE (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (nx : Int) (s1 : St) (b : Bool)
    (hF : Fx P) (ha : At t P s fr d) (hl : Loc s fr) (hN : MapN P sp s.ws fr d) (hm3 : fr .mode ≠ 3)
    (hsp : SpOk P sp) (hI : NcInv P s) (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx)
    (hcell : ntCell P.par sp cell1 cell2 s = some (s1, b)) (hnc : s1.numcells < 2147483648) :
    Eventually (step1 denseProg.toExecutable)
      (CellPostE t P sp (fr .mode) (ncNext P s1 b cell1 cell2 nx).1 (ncNext P s1 b cell1 cell2 nx).2 nx)
      ⟨d, tA kNSplit⟩ := by
  have hc := hcell
  unfold ntCell at hc
  split at hc
  · exact absurd hc (by simp)
  rename_i C B bmin bmax hmem
  exact eventually_trans _ _ _ _ (seg_ncCountD t P sp s fr d cell1 cell2 nx (C, B, bmin, bmax) hF ha
    hN hm3 hsp hI.lab hI.scr.count hI.scr.bucket hnx hc12 hc2 h8 h9 h10 hmem)
    fun st h => nc_cellT t P sp s fr cell1 cell2 nx s1 b C B bmin bmax hF hl hI hc12 hc2 hnx hmem hcell
      hnc st h

theorem ofInt_toNat64 {x : Int} (h : 0 ≤ x) : BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
  have e := BitVec.ofInt_natCast 64 x.toNat
  rw [Int.toNat_of_nonneg h] at e
  exact e

/-- **Back to `.Ln_cell`** (iteration 16, mode 0): from `CellPostE` at `.Lm_r`, the dispatcher
`m2_disp` with `S_MODE = 0` jumps to `.Ln_cell`; registers, memory, `rom`, `df` unchanged. -/
theorem nc_back (t : MachineData) (P : TP) (sp : Spl) (s1 : St) (prev : Nat) (nx : Int) (m : Int)
    (hm : m = 0) (Q : MachineState → Prop) (st2 : MachineState)
    (h2 : CellPostE t P sp m s1 prev nx st2)
    (hk : ∀ (fr2 : SF → Int) (d3 : MachineData), At t P s1 fr2 d3 → Loc s1 fr2 →
      MapN P sp s1.ws fr2 d3 → fr2 .mode = 0 → NcInv P s1 → prev < P.n →
      d3.regs.r8.toBitVec = BitVec.ofInt 64 nx → d3.regs.r11.toBitVec = BitVec.ofNat 64 prev →
      Eventually (step1 denseProg.toExecutable) Q ⟨d3, tA kNCell⟩) :
    Eventually (step1 denseProg.toExecutable) Q st2 := by
  obtain ⟨hpc2, fr2, ha2, hl2, hN2, hmo2, h82, h112, hI2, hp2⟩ := h2
  have hmo : fr2 .mode = 0 := hmo2.trans hm
  refine ev_at (pc := mA 69) (by rw [hpc2]; exact jmp_lmr) ?_
  refine eventually_trans _ _ _ _ (lift90 (m2_disp t P _ fr2 st2.data ha2 (Or.inl hmo))) ?_
  rintro st3 ⟨hr3, hm3, hro3, hdf3, hd⟩
  have hpc3 : st3.pc = tA kNCell := by
    rcases hd with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · rw [hmo] at h; exact absurd h (by decide)
    · rw [hmo] at h; exact absurd h (by decide)
    · rw [hmo] at h; exact absurd h (by decide)
    · rw [h]; exact jmp_m2cell
  have k3 : RegK [] st2.data st3.data := fun r _ => by simp only [Reg64s.get64, hr3]
  exact ev_at hpc3 (hk fr2 st3.data (ha2.ncCongr (by rw [hr3]) hdf3 hro3 hm3) hl2
    (RegK.mapN k3 (by simp) hN2) hmo hI2 hp2 (by rw [hr3]; exact h82) (by rw [hr3]; exact h112))

/-- **`.Ln_cell` to `.Ln_done`** (CT3, `ntCellsE`): the corrected `SegNCellE` (`cell1 < 2^31`,
`NcInv` instead of `HInv`; see the module doc). -/
def SegNCellKE : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (k cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapN P sp s.ws fr d → fr .mode = 0 → SpOk P sp → NcInv P s →
    prev < P.n → cell1 < 2147483648 → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
    d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    ntCellsE P.par sp k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 denseProg.toExecutable)
      (fun st => st.pc = tA kNDone ∧
        ∃ fr', At t P s' fr' st.data ∧ Loc s' fr' ∧ st.data.regs.r12.toBitVec = P.pl ∧
          st.data.regs.r14.toBitVec = P.pcnt ∧ Scr P s')
      ⟨d, tA kNCell⟩

theorem seg_nCellKE : SegNCellKE := by
  intro t P sp s fr d k
  induction k generalizing s fr d with
  | zero =>
    intro cell1 prev s' hF ha hl hN hm0 hsp hI hp hc1 h8 h11 h hfin
    refine eventually_trans _ _ _ _ (lift54 (seg_ncHeadE t P sp s fr d cell1 prev hF ha hN hI.ptn hI.last
      hI.scr.count hc1 hp h8 h11)) ?_
    rintro st (⟨hge, hpc, ha1, hN1⟩ | ⟨hlt, -⟩ | ⟨hlt, -⟩)
    · simp only [ntCellsE, TP.par_n, hge, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact .done _ ⟨hpc, fr, ha1, hl, hN1.r12, hN1.r14, hI.scr⟩
    · simp [ntCellsE, hlt] at h
    · simp [ntCellsE, hlt] at h
  | succ k ih =>
    intro cell1 prev s' hF ha hl hN hm0 hsp hI hp hc1 h8 h11 h hfin
    refine eventually_trans _ _ _ _ (lift54 (seg_ncHeadE t P sp s fr d cell1 prev hF ha hN hI.ptn hI.last
      hI.scr.count hc1 hp h8 h11)) ?_
    rintro st (⟨hge, hpc, ha1, hN1⟩ | ⟨hlt, hle, hpc, ha1, hN1, h81, h111⟩ |
      ⟨hlt, hgt, hc1n, hpc, ha1, hN1, h81, h91, h101, h111⟩)
    · simp only [ntCellsE, TP.par_n, hge, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact .done _ ⟨hpc, fr, ha1, hl, hN1.r12, hN1.r14, hI.scr⟩
    · simp only [ntCellsE, TP.par_n, TP.par_level, hlt, ↓reduceIte] at h
      split at h
      · exact absurd h (by simp)
      rename_i hgt
      simp only [hle, ↓reduceIte] at h
      have hnx := hI.scr.count cell1 hlt
      refine ev_at hpc (ih _ fr st.data _ prev s' hF ha1 ?_ (by split <;> exact hN1) hm0 hsp ?_ hp (by have := hnx.2; omega)
        (by rw [h81, ofInt_toNat64 (by omega)]) h111 h hfin)
      · split
        · exact hl
        · exact ⟨hl.lc, hl.hint, hl.maxpos⟩
      · split
        · exact hI
        · refine ⟨hI.lab, hI.ptn, hI.last, hI.nc, ⟨fun i hi => ?_, hI.scr.bucket, hI.scr.workperm,
            hI.scr.lc⟩, hI.lc⟩
          simp only [upd]; split
          · exact hnx
          · exact hI.scr.count i hi
    · simp only [ntCellsE, TP.par_n, TP.par_level, hlt, ↓reduceIte] at h
      split at h
      · exact absurd h (by simp)
      rename_i hgtn
      simp only [show ¬ s.ptn cell1 ≤ (P.level : Int) by omega, ↓reduceIte] at h
      split at h
      · exact absurd h (by simp)
      rename_i cell2 hend
      simp only [endAt] at hend
      have hb : (cell1 : Int) < s.count (cell1 + 1) ∧ s.count (cell1 + 1) < (P.par.n : Int) :=
        Classical.byContradiction fun hb => by rw [if_neg hb] at hend; exact absurd hend (by simp)
      rw [if_pos hb, Option.some.injEq] at hend
      simp only [TP.par_n] at hb
      subst hend
      have h91' : st.data.regs.r9.toBitVec = BitVec.ofNat 64 (s.count (cell1 + 1)).toNat := by
        rw [h91, ofInt_toNat64 (by omega)]
      have hc12 : cell1 < (s.count (cell1 + 1)).toNat := by omega
      have hc2 : (s.count (cell1 + 1)).toNat < P.n := by omega
      generalize (s.count (cell1 + 1)).toNat = cell2 at h h91' hc12 hc2
      have hnx := hI.scr.count cell1 hlt
      split at h
      · exact absurd h (by simp)
      · rename_i s1 hcell
        have hnc := ntCellsE_nc P.par sp k _ _ _ _ h
        refine ev_at hpc (eventually_trans _ _ _ _ (nc_cellE t P sp s fr st.data cell1 cell2 _ s1 false
          hF ha1 hl hN1 (by rw [hm0]; decide) hsp hI hc12 hc2 hnx h81 h91' h101 hcell
          (by have := hF.nlt; simp only at hnc; omega)) ?_)
        intro st2 h2
        refine nc_back t P sp _ _ _ (fr .mode) hm0 _ st2 h2 ?_
        intro fr2 d3 ha2 hl2 hN2 hmo2 hI2 hp2 h82 h112
        exact ih _ fr2 d3 _ _ s' hF ha2 hl2 hN2 hmo2 hsp hI2 hp2
          (by have := hnx.2; omega) (by rw [h82, ofInt_toNat64 (by omega)]) h112 h hfin
      · rename_i s1 hcell
        have hnc := ntCellsE_nc P.par sp k _ _ _ _ h
        refine ev_at hpc (eventually_trans _ _ _ _ (nc_cellE t P sp s fr st.data cell1 cell2 _ s1 true
          hF ha1 hl hN1 (by rw [hm0]; decide) hsp hI hc12 hc2 hnx h81 h91' h101 hcell
          (by have := hF.nlt; simp only at hnc; omega)) ?_)
        intro st2 h2
        refine nc_back t P sp _ _ _ (fr .mode) hm0 _ st2 h2 ?_
        intro fr2 d3 ha2 hl2 hN2 hmo2 hI2 hp2 h82 h112
        exact ih _ fr2 d3 _ _ s' hF ha2 hl2 hN2 hmo2 hsp hI2 hp2
          (by have := hnx.2; omega) (by rw [h82, ofInt_toNat64 (by omega)]) h112 h hfin

end Track3.Refine.Nc
