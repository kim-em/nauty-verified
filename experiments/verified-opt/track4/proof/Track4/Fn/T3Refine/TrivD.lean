import Track4.Fn.T3Refine.TrivDA
import Track4.Fn.T3Refine.TrivRoutD

/-!
# The trivial pass in the dense program (iteration 12): `SegTrivD`

The pass leaves `t3_refine` for `t3_rout` (the out-step run), so it is composed in the dense
program: the in-chunk pieces (`TrivDA.lean`, chunk054 at `tvL54`) and `t3_rout`'s run
(`rout_store_committed`, `TrivRoutD.lean`).
* `tvd_part`: the partition loop from `.Lt_part`, by induction on `split`'s fuel, to
  `.Lt_parted` with `split`'s result or (no vertex of the cell in the row) `.Lt_cell`;
* `tvd_splitcell`: a nonsingleton cell, to `.Lt_cell` with `trivSplitE`'s state;
* `tvd_cells`: the `.Lt_cell` loop (`trivCellsE`);
* `seg_trivD : SegTrivD`: `SegTrivE`'s statement in the dense program.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense (denseProg)

set_option maxRecDepth 100000

/-- `tvd_part`'s exits. -/
def PartXD (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (res : (Nat → Int) × Int × Int) (q : MachineState) : Prop :=
  (q.pc = dA3 155 ∧
      TvC t P v { s0 with lab := res.1 } fr cell1 cell2 next q.data ∧
      q.data.regs.rsi.toBitVec = BitVec.ofInt 64 res.2.1 ∧
      q.data.regs.rdx.toBitVec = BitVec.ofInt 64 res.2.2 ∧
      res.2.1 = res.2.2 + 1 ∧ (cell1 : Int) ≤ res.2.1 ∧ res.2.2 ≤ cell2 ∧ TvLabOk P res.1) ∨
  (q.pc = dA3 kTCell ∧ res.2.1 = cell1 ∧ res.2.2 = (cell1 : Int) - 1 ∧
      TvB t P v { s0 with lab := res.1 } fr q.data ∧
      q.data.regs.r8.toBitVec = BitVec.ofInt 64 next ∧
      q.data.regs.r11.toBitVec = BitVec.ofNat 64 cell1 ∧ TvLabOk P res.1)

set_option maxHeartbeats 2000000 in
/-- **The partition loop** (`.Lt_part`, dense), by strong induction on `split`'s fuel. -/
theorem tvd_part (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (res : (Nat → Int) × Int × Int) (hF : Fx P) (hv : v < P.n)
    (hcell : cell2 < P.n) :
    ∀ (k : Nat) (lab : Nat → Int) (c1 : Nat) (c2 : Int) (d : MachineData),
      TvC t P v { s0 with lab := lab } fr cell1 cell2 next d →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 c1 → d.regs.rdx.toBitVec = BitVec.ofInt 64 c2 →
      cell1 ≤ c1 → (c1 : Int) ≤ c2 → c2 ≤ cell2 → TvLabOk P lab →
      split P.par v k lab c1 c2 = some res →
      Eventually (step1 denseProg.toExecutable) (PartXD t P v s0 fr cell1 cell2 next res)
        ⟨d, dA3 141⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro lab c1 c2 d hc hrsi hrdx h1 h2 h3 hl hsp
  have h := tv_lift54 (@tp_step tvL54 t P v s0 fr cell1 cell2 next hF hv hcell lab c1 c2 d hc hrsi
    hrdx h2 h3 hl)
  rw [tv_a54d 141 (by decide)] at h
  refine eventually_trans _ _ _ _ h ?_
  rintro ⟨dq, pq⟩ (⟨hadj, hle, hpc, hcq, e1, e2⟩ | ⟨hadj, hlt, hpc, hcq, e1, e2⟩ |
    ⟨hadj, hpc, hcq, e1, e2, e3⟩)
  · obtain rfl : pq = dA3 141 := hpc.trans (tv_a54d 141 (by decide))
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      cases k with
      | zero => rw [split_zero _ _ _ _ _ h2] at hsp; exact absurd hsp (by simp)
      | succ k' => exact ⟨k', rfl⟩
    rw [split_in _ _ _ _ _ _ h2 hadj, show (c1 : Int) + 1 = ((c1 + 1 : Nat) : Int) by omega] at hsp
    exact ih k' (by omega) lab (c1 + 1) c2 _ hcq e1 e2 (by omega) (by omega) h3 hl hsp
  · obtain rfl : pq = dA3 155 := hpc.trans (tv_a54d 155 (by decide))
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      cases k with
      | zero => rw [split_zero _ _ _ _ _ h2] at hsp; exact absurd hsp (by simp)
      | succ k' => exact ⟨k', rfl⟩
    rw [split_in_last _ _ _ _ _ _ h2 hlt hadj, Option.some.injEq] at hsp
    subst hsp
    refine .done _ (Or.inl ⟨rfl, hcq, ?_, e2, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, hl⟩)
    rw [e1, show (c1 : Int) + 1 = ((c1 + 1 : Nat) : Int) by omega, BitVec.ofInt_natCast]
  · have hpc' : pq = tRout := by show pq = dA3 155 + 4473; rw [← tv_a54d 155 (by decide)]; exact hpc
    subst hpc'
    obtain ⟨c2n, rfl⟩ : ∃ n : Nat, c2 = n := ⟨c2.toNat, by omega⟩
    refine eventually_trans _ _ _ _ (rout_store_committed t P v s0 fr cell1 cell2 next k k res lab c1
      c2n _ hF hv hcq e1 (by rw [e2, BitVec.ofInt_natCast]) e3 hadj hl h1 (by omega) (by omega) hcell
      (Nat.le_refl _) hsp) ?_
    rintro q (⟨hpc, lab1, c1n, c2m, j, hj, hsp', hc1, f1, f2, g1, g2, g3, hl1⟩ | hx | hx)
    · obtain ⟨dq', pq'⟩ := q
      obtain rfl : pq' = dA3 141 := hpc
      exact ih j hj lab1 c1n c2m _ hc1 f1 f2 g1 g2 g3 hl1 hsp'
    · exact .done _ (Or.inl hx)
    · exact .done _ (Or.inr hx)

/-- `.Lt_cell` with `trivSplitE`'s state (dense). -/
def TPartedPostD (t : MachineData) (P : TP) (v : Nat) (r : St × Nat) (next : Int)
    (q : MachineState) : Prop :=
  q.pc = dA3 kTCell ∧ TvInv P r.1 ∧ r.2 < P.n ∧ ∃ fr' : SF → Int, TvB t P v r.1 fr' q.data ∧
    q.data.regs.r8.toBitVec = BitVec.ofInt 64 next ∧ q.data.regs.r11.toBitVec = BitVec.ofNat 64 r.2

set_option maxHeartbeats 2000000 in
/-- **A nonsingleton cell** `[cell1, cell2]` (dense), from `.Lt_part` with `c1 = cell1`,
`c2 = cell2` to `.Lt_cell` with `trivSplitE`'s state and `prev`. -/
theorem tvd_splitcell (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData)
    (hF : Fx P) (hv : v < P.n) (hc12 : cell1 ≤ cell2) (hc2 : cell2 < P.n) (hnext : I32 next)
    (hinv : TvInv P s) (lab : Nat → Int) (c1 c2 : Int)
    (hsp : split P.par v (cell2 + 1 - cell1) s.lab cell1 cell2 = some (lab, c1, c2))
    (hfin : (trivSplitE P.par cell1 cell2 next c1 c2 { s with lab := lab }).1.numcells < 2147483648)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 cell1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 (cell2 : Int)) :
    Eventually (step1 denseProg.toExecutable)
      (TPartedPostD t P v (trivSplitE P.par cell1 cell2 next c1 c2 { s with lab := lab }) next)
      ⟨d, dA3 141⟩ := by
  have hc1n : cell1 < P.n := by omega
  refine eventually_trans _ _ _ _ (tvd_part t P v s fr cell1 cell2 next (lab, c1, c2) hF hv hc2 _
    s.lab cell1 cell2 d hc hrsi hrdx (Nat.le_refl _) (by omega) (Int.le_refl _) hinv.lab hsp) ?_
  rintro ⟨dq, pq⟩ (⟨hpc, hcq, e1, e2, heq, hlo, hhi, hl⟩ | ⟨hpc, he1, he2, hb, h8, h11, hl⟩)
  · obtain rfl : pq = dA3 155 := hpc
    have h := tv_lift54 (@t_parted tvL54 t P v s fr cell1 cell2 next dq hF hc12 hc2 hnext hinv lab
      c1 c2 hfin hcq e1 e2 heq hlo hhi hl)
    rw [tv_a54d 155 (by decide)] at h
    refine eventually_weaken _ _ _ _ ?_ h
    rintro q ⟨hq, hrest⟩
    exact ⟨hq.trans (tv_a54d kTCell (by decide)), hrest⟩
  · obtain rfl : pq = dA3 kTCell := hpc
    dsimp only at he1 he2
    subst he1 he2
    have hr : trivSplitE P.par cell1 cell2 next cell1 ((cell1 : Int) - 1) { s with lab := lab } =
        ({ s with lab := lab }, cell1) := by
      rw [trivSplitE, if_neg (by omega)]
    rw [hr]
    exact .done _ ⟨rfl, tinv_lab hinv hl, hc1n, fr, hb, h8, h11⟩

/-- The pass's exit in the dense program. -/
def TvPostD (t : MachineData) (P : TP) (s' : St) (st : MachineState) : Prop :=
  st.pc = dA3 kMain ∧ AtT t P s' st.data ∧ Scr P s'

set_option maxHeartbeats 2000000 in
/-- **The `.Lt_cell` loop** (dense), by induction on `trivCellsE`'s fuel. -/
theorem tvd_cells (t : MachineData) (P : TP) (v : Nat) (s' : St) (hF : Fx P) (hv : v < P.n)
    (hfin : s'.numcells < 2 * P.n) :
    ∀ (k cell1 prev : Nat) (s : St) (fr : SF → Int) (d : MachineData),
      TCInv t P v s' k cell1 prev s fr d →
      Eventually (step1 denseProg.toExecutable) (TvPostD t P s') ⟨d, dA3 kTCell⟩ := by
  have hn := hF.nlt
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro cell1 prev s fr d hI
  have h := tv_lift54 (@tc_step tvL54 t P v s' hF k cell1 prev s fr d hI)
  rw [tv_a54d kTCell (by decide)] at h
  refine eventually_trans _ _ _ _ h ?_
  rintro ⟨dq, pq⟩ (⟨hpc, hat, hsc⟩ | ⟨hpc, hk, c1', p', s1, fr1, hI1⟩ |
    ⟨hpc, hk, cell2, lab, c1, c2, fr1, hinv, hc12, hc2, hnext, hlt, hsp, htc, hc, hrsi, hrdx⟩)
  · exact .done _ ⟨hpc.trans (tv_a54d kMain (by decide)), hat, hsc⟩
  · obtain rfl : pq = dA3 kTCell := hpc.trans (tv_a54d kTCell (by decide))
    exact ih (k - 1) (by omega) c1' p' s1 fr1 _ hI1
  · obtain rfl : pq = dA3 141 := hpc.trans (tv_a54d 141 (by decide))
    have hfin' := by letI := tvL54; exact Int.lt_of_le_of_lt (tv_trivCellsE_nc _ _ _ _ _ _ _ htc) hfin
    refine eventually_trans _ _ _ _ (tvd_splitcell t P v s fr1 cell1 cell2 (s.count cell1) _ hF hv
      hc12 hc2 hnext hinv lab c1 c2 hsp (by omega) hc hrsi hrdx) ?_
    rintro ⟨d5, p5⟩ ⟨hp5, hinv5, hprev5, fr5, hb5, e8, e11⟩
    obtain rfl : p5 = dA3 kTCell := hp5
    exact ih (k - 1) (by omega) _ _ _ fr5 _ ⟨hinv5, hprev5, by have := hnext.2; omega, hb5,
      by rw [e8, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)], e11, htc⟩

/-- **Region T** (`kT` to `.Lmain`) in the dense program, CT3: `SegTrivE`'s hypotheses and
postcondition, run in `denseProg` (the pass now jumps to `t3_rout` and back). -/
def SegTrivD : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (split1 : Nat)
    (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapT P d → Glob P s → Scr P s → split1 < P.n →
    d.regs.rdx.toBitVec = BitVec.ofNat 64 split1 →
    trivCellsE P.par (s.lab split1).toNat (P.n + 1) 0 0 s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 denseProg.toExecutable)
      (fun st => st.pc = dA3 kMain ∧ AtT t P s' st.data ∧ Scr P s')
      ⟨d, dA3 kT⟩

/-- **`seg_trivD`**: region T, CT3 (`trivCellsE`), in the dense program. -/
theorem seg_trivD : SegTrivD := by
  intro t P s fr d split1 s' hF ha hl hT hg hsc hs hrdx htc hfin
  have hv := hg.lab split1 hs
  have h := tv_lift54 (@tt_setup tvL54 t P s fr d
    (fun q => q.pc = @tA tvL54 kTCell ∧ ∃ d' : MachineData, q.data = d' ∧
      TvB t P (s.lab split1).toNat s fr d' ∧
      d'.regs.r8.toBitVec = BitVec.ofNat 64 0 ∧ d'.regs.r11.toBitVec = BitVec.ofNat 64 0)
    split1 hF ha hl hT hs hv hrdx (THide.mk fun d' hb hr8 hr11 => .done _ ⟨rfl, d', rfl, hb, hr8, hr11⟩))
  rw [tv_a54d kT (by decide)] at h
  refine eventually_trans _ _ _ _ h ?_
  rintro ⟨dq, pq⟩ ⟨hpc, d', rfl, hb, hr8, hr11⟩
  obtain rfl : pq = dA3 kTCell := hpc.trans (tv_a54d kTCell (by decide))
  exact tvd_cells t P _ s' hF (by omega) hfin (P.n + 1) 0 0 s fr _
    ⟨⟨hg.lab, hg.ptn32, hg.ptnLast, hg.nc.1, hsc⟩, hF.n0, by decide, hb, hr8, hr11, htc⟩

end Track3.Refine
