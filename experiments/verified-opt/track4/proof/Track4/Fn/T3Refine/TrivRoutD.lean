import Track4.Fn.T3Refine.TrivRout
import Track4.Fn.T3Refine.ContractNext

/-!
# `t3_rout` in the dense image: `rout_store_committed`

`t3_rout` is chunk074 (`t3routProg`, `[0x40ac80, 0x40ad24)`), `t3_refine` chunk054
(`t3Prog`). `L74`/`lift74` (and a private `L54`/`lift54`, as `Fn/T3Targetcell/TcRLayout.lean`)
place them in the dense image; the jumps between them are `decide +kernel` facts.

**`rout_store_committed`** is the run of `t3_rout` in the dense program, from `.Lt_out`'s
`jmp t3_rout` to each exit. Its statement shows what the deferred store of `lab[c1]` needs:
(1) at entry the memory's array is the model's (`TvC … { s0 with lab := lab }`), and at every
exit (`RoutXD`: `.Lt_part`, `.Lt_parted`, `.Lt_cell`) the memory's array is again the model's
(`TvC`/`TvB … { s0 with lab := lab1 }` resp. `res.1`), `lab[c1]` included: the pending store
has been performed; (2) inside the run the memory and the model differ at most at `c1`
(`RS.held`), and every load of the array is at `c2` or `c2 - 1`, strictly above `c1`
(`rout_step_pending`, hypothesis `c1 < j`, used for all three copies of the body by `ro_1` and
`ro_2`); the read values are the model's (`trivial_deferred_store_committed`, part 1), and each
exit's store `lab[c1] = rcx` commits the array (`ro_end`, `ro_in`; part 2).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk054 chunk054_layout chunk054_eventually' chunk054_addrOf'
  chunk074 chunk074_layout chunk074_eventually' chunk074_addrOf')

set_option maxRecDepth 100000

theorem chunk074_eq : chunk074 = t3routProg := by decide

/-- `t3routProg` placed as chunk074. -/
noncomputable def L74 : WellFormedLayout t3routProg := chunk074_eq ▸ chunk074_layout
/-- `t3Prog` placed as chunk054. -/
noncomputable def tvL54 : WellFormedLayout t3Prog := chunk054_eq ▸ chunk054_layout

theorem tv_exe_cast {p q : Program} (h : q = p) (L : WellFormedLayout q) :
    (letI : WellFormedLayout p := h ▸ L; p.toExecutable) = (letI := L; q.toExecutable) := by
  subst h; rfl

theorem exe74 : (letI := L74; t3routProg.toExecutable) =
    (letI := chunk074_layout; chunk074.toExecutable) :=
  tv_exe_cast (p := t3routProg) (q := chunk074) chunk074_eq chunk074_layout

theorem tv_exe54 : (letI := tvL54; t3Prog.toExecutable) =
    (letI := chunk054_layout; chunk054.toExecutable) :=
  tv_exe_cast (p := t3Prog) (q := chunk054) chunk054_eq chunk054_layout

theorem lift74 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L74; Eventually (step1 t3routProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk074_eventually' (by rw [exe74] at h; exact h)

theorem tv_lift54 {post : MachineState → Prop} {init : MachineState}
    (h : letI := tvL54; Eventually (step1 t3Prog.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk054_eventually' (by rw [tv_exe54] at h; exact h)

theorem a74 (k : Nat) :
    (@oA L74 k) = (letI := chunk074_layout; chunk074.toExecutable.addrOf k) := by
  show (letI := L74; t3routProg.toExecutable).addrOf k = _; rw [exe74]

theorem tv_a54 (k : Nat) :
    (@tA tvL54 k) = (letI := chunk054_layout; chunk054.toExecutable.addrOf k) := by
  show (letI := tvL54; t3Prog.toExecutable).addrOf k = _; rw [tv_exe54]

/-- `@tA tvL54 k` is `dA3 k`. -/
theorem tv_a54d (k : Nat) (hk : k ≤ 594) : (@tA tvL54 k) = dA3 k := by
  rw [tv_a54, chunk054_addrOf' k hk]

/-! ## The jumps between `t3_refine` and `t3_rout` -/

/-- `t3_rout`'s entry: the target of `.Lt_out`'s `jmp t3_rout` (directive 154). -/
noncomputable abbrev tRout : Int64 := dA3 154 + 4473

theorem jmp_rout : tRout = @oA L74 0 := by
  show dA3 154 + 4473 = _
  rw [← tv_a54d 154 (by decide), tv_a54, a74]
  letI := chunk054_layout; letI := chunk074_layout
  decide +kernel

theorem jmp_ro_part : @oA L74 54 + -4670 = dA3 140 := by
  rw [← tv_a54d 140 (by decide), tv_a54, a74]
  letI := chunk054_layout; letI := chunk074_layout
  decide +kernel

theorem jmp_ro_parted1 : @oA L74 46 + -4612 = dA3 154 := by
  rw [← tv_a54d 154 (by decide), tv_a54, a74]
  letI := chunk054_layout; letI := chunk074_layout
  decide +kernel

theorem jmp_ro_parted2 : @oA L74 56 + -4637 = dA3 154 := by
  rw [← tv_a54d 154 (by decide), tv_a54, a74]
  letI := chunk054_layout; letI := chunk074_layout
  decide +kernel

theorem jmp_ro_cell : @oA L74 43 + -4677 = dA3 kTCell := by
  rw [← tv_a54d kTCell (by decide), tv_a54, a74]
  letI := chunk054_layout; letI := chunk074_layout
  decide +kernel

/-! ## The run in the dense program -/

/-- **The exits of `t3_rout` in the dense program.** At each one the memory's array is the
model's (`TvC`/`TvB` at the model's array), so the deferred store of `lab[c1]` is committed:
* `.Lt_part` (`dA3 140`): a row vertex was found at `c1`, `++c1 ≤ c2`; the model's state is
  `(lab1, c1n, c2n)` with `split`'s fuel `j < K` left;
* `.Lt_parted` (`dA3 154`): `split` finished with `res` (`c1 = c2 + 1`);
* `.Lt_cell` (`dA3 kTCell`): no vertex of the cell `[cell1, cell2]` is in the row (`res`'s
  `c1 = cell1`), with `prev = cell1` (`r11`) and `cell1 = next` (`r8`). -/
def RoutXD (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (K : Nat) (res : (Nat → Int) × Int × Int) (q : MachineState) : Prop :=
  (q.pc = dA3 140 ∧ ∃ (lab1 : Nat → Int) (c1n : Nat) (c2n : Int) (j : Nat), j < K ∧
      split P.par v j lab1 c1n c2n = some res ∧
      TvC t P v { s0 with lab := lab1 } fr cell1 cell2 next q.data ∧
      q.data.regs.rsi.toBitVec = BitVec.ofNat 64 c1n ∧ q.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2n ∧
      cell1 ≤ c1n ∧ (c1n : Int) ≤ c2n ∧ c2n ≤ cell2 ∧ TvLabOk P lab1) ∨
  (q.pc = dA3 154 ∧
      TvC t P v { s0 with lab := res.1 } fr cell1 cell2 next q.data ∧
      q.data.regs.rsi.toBitVec = BitVec.ofInt 64 res.2.1 ∧
      q.data.regs.rdx.toBitVec = BitVec.ofInt 64 res.2.2 ∧
      res.2.1 = res.2.2 + 1 ∧ (cell1 : Int) ≤ res.2.1 ∧ res.2.2 ≤ cell2 ∧ TvLabOk P res.1) ∨
  (q.pc = dA3 kTCell ∧ res.2.1 = cell1 ∧ res.2.2 = (cell1 : Int) - 1 ∧
      TvB t P v { s0 with lab := res.1 } fr q.data ∧
      q.data.regs.r8.toBitVec = BitVec.ofInt 64 next ∧
      q.data.regs.r11.toBitVec = BitVec.ofNat 64 cell1 ∧ TvLabOk P res.1)

/-- **`rout_store_committed`: `t3_rout`'s run commits the deferred `lab[c1]` store.**
From `.Lt_out`'s `jmp t3_rout` (`tRout`) with the model's array `lab` in memory, `rcx = lab[c1]`
not in the row, `c1 ≤ c2` inside the cell, and `split`'s run from `(lab, c1, c2)` ending in
`res`: every exit (`RoutXD`) has the model's array in memory, `lab[c1]` included (1). Inside
the run (2), `lab[c1]` is held in `rcx` and every array load is at `c2` or `c2 - 1 > c1`
(`rout_step_pending`). -/
theorem rout_store_committed (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (K k : Nat) (res : (Nat → Int) × Int × Int)
    (lab : Nat → Int) (c1 c2 : Nat) (d : MachineData) (hF : Fx P) (hv : v < P.n)
    (hmem : TvC t P v { s0 with lab := lab } fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 (lab c1).toNat)
    (hout : adj P.par v (lab c1).toNat = false) (hlab : TvLabOk P lab)
    (h1 : cell1 ≤ c1) (h2 : c1 ≤ c2) (h3 : c2 ≤ cell2) (hcell : cell2 < P.n)
    (hk : k ≤ K) (hsp : split P.par v k lab c1 c2 = some res) :
    Eventually (step1 denseProg.toExecutable) (RoutXD t P v s0 fr cell1 cell2 next K res)
      ⟨d, tRout⟩ := by
  rw [jmp_rout]
  refine eventually_weaken _ _ _ _ ?_ (lift74 (@ro_run L74 t P v s0 fr cell1 cell2 next K k res
    lab c1 c2 d hF hv ⟨hmem, held_refl lab c1, hrsi, hrdx, hrcx, hlab, h1, h2, h3, hcell, hout⟩
    hk hsp))
  rintro q (⟨hpc, hx⟩ | ⟨hpc, hx⟩ | ⟨hpc, hx⟩)
  · exact Or.inl ⟨hpc.trans jmp_ro_part, hx⟩
  · refine Or.inr (Or.inl ⟨?_, hx⟩)
    rcases hpc with h | h
    · exact h.trans jmp_ro_parted1
    · exact h.trans jmp_ro_parted2
  · exact Or.inr (Or.inr ⟨hpc.trans jmp_ro_cell, hx⟩)

end Track3.Refine
