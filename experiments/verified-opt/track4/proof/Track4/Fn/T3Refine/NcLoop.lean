import Track4.Fn.T3Refine.NcLoopSplit
import Track4.Fn.T3Refine.NcCount
import Track4.Fn.T3Refine.NcCountHead
import Track4.Fn.T3Refine.RselLoop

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
attribute [local instance] L54 L72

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

set_option maxRecDepth 100000 in
/-- **`.Ln_split` to after the `bmin == bmax` branch** (the former `SegNcCount`, over the dense
image): `t7_split`; modes 0 and 1: `t7_loop`; mode 2: `.Ln_s2` to `t3_rsel`'s `rs_loop` and back
to `.Ln_counted` (`t7_end`); then `nc_tail`. -/
theorem seg_ncCountD (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (next : Int) (r : (Nat → Int) × (Nat → Int) × Nat × Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d) (hS : SpOk P sp)
    (hlab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n)
    (hcI : ∀ i < P.n, I32 (s.count i)) (hbI : ∀ i < P.n + 2, I32 (s.bucket i)) (hnx : I32 next)
    (h12 : cell1 < cell2) (h2 : cell2 < P.n)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 next)
    (hr : members P.par s.ws sp s.lab cell1 (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 = some r) :
    Eventually (step1 denseProg.toExecutable) (NcCountPost t P sp s fr cell1 cell2 next r)
      ⟨d, tA kNSplit⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  refine eventually_trans _ _ _ _ (lift54 (t7_split t P sp s fr d cell1 next ha hN (by omega) hnx h8 h10)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, ha1, hdi, e10, e11, e8, e9, e12, e13, e14, e15, ebx, ebp⟩
  simp only at hpc ha1 hdi e10 e11 e8 e9 e12 e13 e14 e15 ebx ebp
  have hN1 : MapN P sp s.ws (ncFr fr cell1 next) d1 :=
    (hN.ncCongr e12 e14 ebx e13 e15 ebp).ncFr (by simp [ncFr, setF])
  have hCI0 : NcCI P s.ws sp s.lab s.bucket cell1 cell2 r cell1 s.count 2147483647 (-1) :=
    ⟨hcI, Or.inl ⟨rfl, rfl, rfl, hr⟩⟩
  have hend : ∀ st, NcLEnd t P sp s (ncFr fr cell1 next) cell1 cell2 r st →
      Eventually (step1 denseProg.toExecutable) (NcCountPost t P sp s fr cell1 cell2 next r) st :=
    fun st h => lift54 (nc_countTail t P sp s fr cell1 cell2 next r hF hbI h12 h2 st h)
  rcases hpc with ⟨hm2, hpc⟩ | ⟨hm2, hpc⟩
  · obtain rfl : pc1 = tA (ncHead sp) := hpc
    have hdi' : sp.pair = true → d1.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * P.M) := fun hp => hdi (by
      unfold ncMode at hm2 ⊢; rw [if_pos hp] at hm2 ⊢; split <;> simp_all)
    exact eventually_trans _ _ _ _ (lift54 (t7_loop t P sp s (ncFr fr cell1 next) cell1 cell2 r hF hS hlab h2
      h12 hm2 (cell2 + 1 - cell1) cell1 s.count 2147483647 (-1) d1 rfl (by omega) hCI0 ha1 hN1
      (by rw [e8]; exact h8) (by rw [e9]; exact h9) hdi' e10 e11)) hend
  · have hpc' : pc1 = sA 12 := by rw [hpc]; exact jmp_rsl
    subst hpc'
    refine eventually_trans _ _ _ _ (lift72 (rs_loop t P sp s (ncFr fr cell1 next) cell1 cell2 r hF hS hlab
      h2 h12 hm2 s.count _ _ d1 hCI0 ⟨rfl, rfl⟩ ha1 hN1 (by rw [e8]; exact h8) (by rw [e9]; exact h9))) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, cnt, bminI, bmaxI, hCI', ha2, hN2, h92, h102, h112⟩
    have hpc2' : pc2 = tA kNCounted := by
      rcases hpc2 with h | h <;> (simp only at h; rw [h]) <;> first | exact jmp_cnt1 | exact jmp_cnt2
    subst hpc2'
    exact eventually_trans _ _ _ _ (lift54 (t7_end t P sp s (ncFr fr cell1 next) cell1 cell2 r cnt bminI bmaxI
      d2 h12 hCI' ha2 hN2 h92 h102 h112)) hend

/-- **One nonsingleton cell** (CT3), `.Ln_split` (324) to `.Ln_cell` (307). -/
theorem nc_cellE (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (nx : Int) (s1 : St) (b : Bool)
    (hF : Fx P) (ha : At t P s fr d) (hl : Loc s fr) (hN : MapN P sp s.ws fr d) (hsp : SpOk P sp)
    (hI : NcInv P s) (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx)
    (hcell : ntCell P.par sp cell1 cell2 s = some (s1, b)) (hnc : s1.numcells < 2147483648) :
    Eventually (step1 denseProg.toExecutable)
      (CellPostE t P sp (ncNext P s1 b cell1 cell2 nx).1 (ncNext P s1 b cell1 cell2 nx).2 nx)
      ⟨d, tA kNSplit⟩ := by
  unfold ntCell at hcell
  split at hcell
  · exact absurd hcell (by simp)
  rename_i C B bmin bmax hmem
  refine eventually_trans _ _ _ _ (seg_ncCountD t P sp s fr d cell1 cell2 nx (C, B, bmin, bmax) hF ha
    hN hsp hI.lab hI.scr.count hI.scr.bucket hnx hc12 hc2 h8 h9 h10 hmem) ?_
  rintro ⟨d1, pc1⟩ ⟨ha1, hN1, h81, h91, h101, h111, hdi1, hC, hB, hbb, hbn, hpc⟩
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

theorem ofInt_toNat64 {x : Int} (h : 0 ≤ x) : BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
  have e := BitVec.ofInt_natCast 64 x.toNat
  rw [Int.toNat_of_nonneg h] at e
  exact e

theorem ev_at {Q : MachineState → Prop} {st : MachineState} {pc : Int64} (hpc : st.pc = pc)
    (h : Eventually (step1 denseProg.toExecutable) Q ⟨st.data, pc⟩) :
    Eventually (step1 denseProg.toExecutable) Q st := by
  cases st; subst hpc; exact h

/-- **`.Ln_cell` to `.Ln_done`** (CT3, `ntCellsE`): the corrected `SegNCellE` (`cell1 < 2^31`,
`NcInv` instead of `HInv`; see the module doc). -/
def SegNCellKE : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (k cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapN P sp s.ws fr d → SpOk P sp → NcInv P s →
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
    intro cell1 prev s' hF ha hl hN hsp hI hp hc1 h8 h11 h hfin
    refine eventually_trans _ _ _ _ (lift54 (seg_ncHeadE t P sp s fr d cell1 prev hF ha hN hI.ptn hI.last
      hI.scr.count hc1 hp h8 h11)) ?_
    rintro st (⟨hge, hpc, ha1, hN1⟩ | ⟨hlt, -⟩ | ⟨hlt, -⟩)
    · simp only [ntCellsE, TP.par_n, hge, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact .done _ ⟨hpc, fr, ha1, hl, hN1.r12, hN1.r14, hI.scr⟩
    · simp [ntCellsE, hlt] at h
    · simp [ntCellsE, hlt] at h
  | succ k ih =>
    intro cell1 prev s' hF ha hl hN hsp hI hp hc1 h8 h11 h hfin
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
      refine ev_at hpc (ih _ fr st.data _ prev s' hF ha1 ?_ (by split <;> exact hN1) hsp ?_ hp (by have := hnx.2; omega)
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
          hF ha1 hl hN1 hsp hI hc12 hc2 hnx h81 h91' h101 hcell
          (by have := hF.nlt; simp only at hnc; omega)) ?_)
        rintro st2 ⟨hpc2, fr2, ha2, hl2, hN2, h82, h112, hI2, hp2⟩
        exact ev_at hpc2 (ih _ fr2 st2.data _ _ s' hF ha2 hl2 hN2 hsp hI2 hp2
          (by have := hnx.2; omega) (by rw [h82, ofInt_toNat64 (by omega)]) h112 h hfin)
      · rename_i s1 hcell
        have hnc := ntCellsE_nc P.par sp k _ _ _ _ h
        refine ev_at hpc (eventually_trans _ _ _ _ (nc_cellE t P sp s fr st.data cell1 cell2 _ s1 true
          hF ha1 hl hN1 hsp hI hc12 hc2 hnx h81 h91' h101 hcell
          (by have := hF.nlt; simp only at hnc; omega)) ?_)
        rintro st2 ⟨hpc2, fr2, ha2, hl2, hN2, h82, h112, hI2, hp2⟩
        exact ev_at hpc2 (ih _ fr2 st2.data _ _ s' hF ha2 hl2 hN2 hsp hI2 hp2
          (by have := hnx.2; omega) (by rw [h82, ofInt_toNat64 (by omega)]) h112 h hfin)

end Track3.Refine.Nc
