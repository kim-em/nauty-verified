import Track4.Fn.T3Refine.NcLoopSplit
import Track4.Fn.T3Refine.NcCount
import Track4.Fn.T3Refine.NcCountHead

/-!
# The nontrivial cell loop `.Ln_cell` to `.Ln_done` (K8)

`nc_cell`: one nonsingleton cell, `.Ln_split` (321) to `.Ln_cell` (300) (`seg_ncCount`, then
`nc_cell_mash` or `nc_cell_split`). `seg_nCellK`: the loop, by induction on `ntCells`' fuel with
`seg_ncHead` at the head.

`SegNCell` (K1's suggested head statement in `Segs.lean`) is not provable as stated: it has no
bound on `cell1`, and `r8 = BitVec.ofNat 64 cell1` wraps (for `cell1 = 2^64` the model stops,
`ntCells _ (2^64) _ s = some s`, while the code runs the pass from cell 0). `SegNCellK` is the
corrected statement: `cell1 < 2^31` and the invariant `NcInv` (with `longcode < 2^15`, which the
scan's invariant needs) instead of `HInv`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList setF_ne)

variable [WellFormedLayout t3Prog]

set_option linter.deprecated false

/-- **One nonsingleton cell**, `.Ln_split` (321) to `.Ln_cell` (300). -/
theorem nc_cell (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (nx : Int) (s1 : St) (b : Bool)
    (hF : Fx P) (ha : At t P s fr d) (hl : Loc s fr) (hN : MapN P sp fr d) (hsp : SpOk P sp)
    (hI : NcInv P s) (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx)
    (hcell : ntCell P.par sp cell1 cell2 s = some (s1, b)) (hnc : s1.numcells < 2147483648) :
    Eventually (step1 t3Prog.toExecutable) (CellPost t P sp s1 cell1 cell2 nx) ⟨d, tA kNSplit⟩ := by
  unfold ntCell at hcell
  split at hcell
  · exact absurd hcell (by simp)
  rename_i C B bmin bmax hmem
  refine eventually_trans _ _ _ _ (seg_ncCount t P sp s fr d cell1 cell2 nx (C, B, bmin, bmax) hF ha
    hN hsp hI.lab hI.scr.count hI.scr.bucket hnx hc12 hc2 h8 h9 h10 hmem) ?_
  rintro ⟨d1, pc1⟩ ⟨ha1, hN1, h81, h91, h101, h111, hdi1, hC, hB, hbb, hbn, hpc⟩
  rcases hpc with ⟨hpc, he⟩ | ⟨hpc, hne⟩
  · obtain rfl : pc1 = tA kNMash := hpc
    simp only at he
    rw [if_pos he] at hcell
    simp only [Option.some.injEq, Prod.mk.injEq] at hcell
    obtain ⟨rfl, -⟩ := hcell
    exact nc_cell_mash t P sp s fr d1 cell1 cell2 nx C B bmin hF ha1 hl hN1 hI hc12 hc2 hnx hC hB
      (by simp only at hbb hbn he; omega) h81 h91 h101
  · obtain rfl : pc1 = tA kNGroups := hpc
    simp only at hne
    rw [if_neg hne] at hcell
    have e : s1 = sS P s C B bmin bmax cell1 cell2 := by
      simp only [Option.some.injEq, Prod.mk.injEq] at hcell
      rw [← hcell.1]; rfl
    subst e
    have hM := members_ok P.par s.ws sp s.lab s.count s.bucket cell1 cell2 hc12 _ hmem
    exact nc_cell_split t P sp s fr d1 cell1 cell2 nx C B bmin bmax hF ha1 hl hN1 hI hc12 hc2 hnx hM
      hC hB hbb hbn hnc h81 h91 h101 h111 hdi1

theorem ofInt_toNat64 {x : Int} (h : 0 ≤ x) : BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
  have e := BitVec.ofInt_natCast 64 x.toNat
  rw [Int.toNat_of_nonneg h] at e
  exact e

theorem ev_at {Q : MachineState → Prop} {st : MachineState} {pc : Int64} (hpc : st.pc = pc)
    (h : Eventually (step1 t3Prog.toExecutable) Q ⟨st.data, pc⟩) :
    Eventually (step1 t3Prog.toExecutable) Q st := by
  cases st; subst hpc; exact h

/-- **`.Ln_cell` to `.Ln_done`**: the corrected `SegNCell` (`cell1 < 2^31`, `NcInv`). -/
def SegNCellK : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (k cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapN P sp fr d → SpOk P sp → NcInv P s →
    prev < P.n → cell1 < 2147483648 → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
    d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    ntCells P.par sp k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kNDone ∧
        ∃ fr', At t P s' fr' st.data ∧ Loc s' fr' ∧ st.data.regs.r12.toBitVec = P.pl ∧
          st.data.regs.r14.toBitVec = P.pcnt ∧ Scr P s')
      ⟨d, tA kNCell⟩

theorem seg_nCellK : SegNCellK := by
  intro t P sp s fr d k
  induction k generalizing s fr d with
  | zero =>
    intro cell1 prev s' hF ha hl hN hsp hI hp hc1 h8 h11 h hfin
    refine eventually_trans _ _ _ _ (seg_ncHead t P sp s fr d cell1 prev hF ha hN hI.ptn hI.last
      hI.scr.count hc1 hp h8 h11) ?_
    rintro st (⟨hge, hpc, ha1, hN1⟩ | ⟨hlt, -⟩ | ⟨hlt, -⟩)
    · simp only [ntCells, TP.par_n, hge, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact .done _ ⟨hpc, fr, ha1, hl, hN1.r12, hN1.r14, hI.scr⟩
    · simp [ntCells, hlt] at h
    · simp [ntCells, hlt] at h
  | succ k ih =>
    intro cell1 prev s' hF ha hl hN hsp hI hp hc1 h8 h11 h hfin
    refine eventually_trans _ _ _ _ (seg_ncHead t P sp s fr d cell1 prev hF ha hN hI.ptn hI.last
      hI.scr.count hc1 hp h8 h11) ?_
    rintro st (⟨hge, hpc, ha1, hN1⟩ | ⟨hlt, hce, hpc, ha1, hN1, h81, h111⟩ |
      ⟨hlt, hne, hpc, ha1, hN1, h81, h91, h101, h111⟩)
    · simp only [ntCells, TP.par_n, hge, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact .done _ ⟨hpc, fr, ha1, hl, hN1.r12, hN1.r14, hI.scr⟩
    · simp only [ntCells, TP.par_n, TP.par_level, hlt, ↓reduceIte] at h
      split at h
      · exact absurd h (by simp)
      rename_i hgt
      simp only [eq_true hce, ↓reduceIte] at h
      have hnx := hI.scr.count cell1 hlt
      refine ev_at hpc (ih _ fr st.data _ prev s' hF ha1 ?_ hN1 hsp ?_ hp (by have := hnx.2; omega)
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
    · simp only [ntCells, TP.par_n, TP.par_level, hlt, ↓reduceIte] at h
      split at h
      · exact absurd h (by simp)
      rename_i hgt
      simp only [eq_false hne, ↓reduceIte] at h
      split at h
      · exact absurd h (by simp)
      rename_i s1 b hcell
      have hnx := hI.scr.count cell1 hlt
      obtain ⟨hce1, hce2, -, -⟩ := cellEnd_spec s.ptn (P.level : Int) P.n hI.last (P.n - cell1) cell1
        hlt (Nat.le_refl _)
      have hnc := ntCells_nc P.par sp k _ _ _ _ h
      refine ev_at hpc (eventually_trans _ _ _ _ (nc_cell t P sp s fr st.data cell1 _ _ s1 b hF ha1
        hl hN1 hsp hI (by omega) hce2 hnx h81 h91 h101 hcell (by have := hF.nlt; simp only at hnc; omega)) ?_)
      rintro st2 ⟨hpc2, fr2, ha2, hl2, hN2, h82, h112, hI2, hp2⟩
      exact ev_at hpc2 (ih _ fr2 st2.data _ _ s' hF ha2 hl2 hN2 hsp hI2 hp2
        (by have := hnx.2; omega) (by rw [h82, ofInt_toNat64 (by omega)]) h112 h hfin)

end Track3.Refine.Nc
