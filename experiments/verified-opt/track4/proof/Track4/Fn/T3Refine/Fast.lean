import Track4.Fn.T3Refine.ContractLoop
import Track4.Fn.T3Refine.Exit

/-!
# `t3_refine`'s fast path (Tier C)

`fast_spec`: `FastContract` at the first `push` (`0x4098f8`): from `RefineContract`'s
precondition with `GuardMem`, the memory is the body's (`en_mem`), `SegStart` runs the prologue
and the list build, the main loop (`t3_loop`) follows the model's `loop` (which succeeds, by
P2's `run_refine`, from the invariant `inv_init`), `SegFinish` stores the code and returns, and
the final memory is `RefineContract`'s post (`ex_mem`). The segments are hypotheses
(`∀ [WellFormedLayout t3Prog], Seg…`), closed in `Contract.lean`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt arrInt words Heap ProcSpec lift)
open Track4.Dense (denseImage denseImage_exe denseProg)
open Track4.NautyState (NaugraphF)
open Track4.RefineC (StackArgs RefineMem RefinePre initSt)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet RefineSt Ctx)

set_option maxRecDepth 100000

/-! ## `build` keeps `count`'s values `int`s -/

theorem upd_I32 {c : Nat → Int} {n : Nat} (hc : ∀ i < n, I32 (c i)) (j : Nat) {v : Int}
    (hv : I32 v) : ∀ i < n, I32 (upd c j v i) := by
  intro i hi
  unfold upd
  split
  · exact hv
  · exact hc i hi

theorem build_I32 (Q : Par) (hn : Q.n < 2 ^ 30) (ptn : Nat → Int) :
    ∀ (k cell1 prev : Nat) (c : Nat → Int), (∀ i < Q.n, I32 (c i)) →
      ∀ i < Q.n, I32 (build Q ptn k cell1 prev c i)
  | 0, _, _, c, hc => hc
  | k + 1, cell1, prev, c, hc => by
    simp only [build]
    split
    · rename_i h1
      split
      · exact build_I32 Q hn ptn k _ _ _
          (upd_I32 (upd_I32 hc _ ⟨by omega, by omega⟩) _ ⟨by omega, by omega⟩)
      · exact build_I32 Q hn ptn k _ _ c hc
    · exact hc

theorem t3_kpush : dA3 kPush = Int64.ofInt 0x4098f8 :=
  (Track4.Dense.chunk054_addrOf' 9 (by decide)).symm.trans t3_fast

/-! ## The fast path -/

section
variable (hStart : ∀ [WellFormedLayout t3Prog], SegStart)
  (hSplit : ∀ [WellFormedLayout t3Prog], SegSplit2)
  (hTriv : ∀ [WellFormedLayout t3Prog], SegTriv) (hNt : ∀ [WellFormedLayout t3Prog], SegNt)
  (hFin : ∀ [WellFormedLayout t3Prog], SegFinish)
include hStart hSplit hTriv hNt hFin

/-- **The fast path** (`192 ≤ d`: six pushes, the frame, nextelement's return address). -/
theorem fast_spec (d : Nat) (hd : 192 ≤ d) {n : Nat} (ctx : Ctx n) (g : BitVec 64)
    (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
    (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    FastContract d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R
      ra (Int64.ofInt 0x4098f8) := by
  intro os t ⟨hpre, hgm⟩
  obtain ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, -, -, hP⟩ := hpre
  have hn : n < 2 ^ 30 := by have := hP.nlt; omega
  obtain ⟨hlt, hrows, nb, vM, vN, cnt, bk, wp, ws, aw, fr, hd1, hd2, hok, hdf', hvM, hvN, haw,
      hbody⟩ :=
    en_mem d hd ctx g gw M level pl pp pnc pcnt pact pcode (initSt lab ptn active numcells) dnSz dn
      R ra t.regs.rsp.toBitVec t.dmem hP.n0 hn hP.M0 (by have := hP.Mlt; omega) hm hgm
  let P := eP d n M level t.regs.rsp.toBitVec ra g gw pl pp pnc pcnt pact pcode nb vM vN R
  let s := eS (initSt lab ptn active numcells) cnt bk wp ws aw
  have hbody' : t.dmem =⋆ Body P s fr := hbody
  have hx : Fx P := ⟨hP.n0, hP.nlt, hP.nM, hP.M0, hP.Mlt, hP.levlt,
    by show vM.setWidth 32 = BitVec.ofNat 32 M; rw [hvM, BitVec.ofInt_natCast],
    by show vN.setWidth 32 = BitVec.ofNat 32 n; rw [hvN, BitVec.ofInt_natCast], hal⟩
  have hrows' : ∀ v < P.n, SetRep (fun w => P.gw (P.M * v + w)) P.M ctx.g[v]! := hrows
  have hs : Holds M s (initSt lab ptn active numcells) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, haw, rfl⟩
  -- the model
  obtain ⟨s'', hrun, hhold⟩ := run_refine ctx gw lab ptn active numcells s hP hrows hs
  have hrun' : run P.par s = _ := hrun
  rw [run_eq P s] at hrun'
  have hI : Inv P.n P.par P.level (4 * P.n + 8) (initS P s) :=
    inv_init gw lab ptn active numcells s hP hs
  have hscr : Scr P (initS P s) := by
    have hIn : I32 (P.n : Int) := ⟨by omega, by show (n : Int) < _; omega⟩
    refine ⟨build_I32 P.par hn s.ptn _ _ _ _ (upd_I32 (fun i _ => I32_sx _) _ hIn),
      fun i _ => I32_sx _, fun i _ => I32_sx _, ?_⟩
    show (numcells : Int).toNat < 2147483648
    have := hP.ncle
    omega
  cases hL : loop P.par (4 * P.n + 8) (initS P s) with
  | none => rw [hL] at hrun'; cases hrun'
  | some s' =>
  rw [hL] at hrun'
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun'
  obtain ⟨rfl, hcode⟩ := hrun'
  have hs' : Holds M s' (Hex.GraphIso.Nauty.refine ctx level lab ptn active numcells) :=
    ⟨hhold.lab, hhold.ptn, hhold.active, hhold.numcells⟩
  -- the machine
  have hptn : ∀ i < P.n, I32 (s.ptn i) := fun i hi =>
    ⟨by have : (0 : Int) ≤ (ptn[i]! : Int) := Int.natCast_nonneg _; show _ ≤ (ptn[i]! : Int); omega,
     by have := hP.ptnSmall i hi; show (ptn[i]! : Int) < _; omega⟩
  have hlast : s.ptn (P.n - 1) ≤ P.level := by
    have := hP.ptnLast; show (ptn[n - 1]! : Int) ≤ (level : Int); omega
  have hnc1 : s.numcells < 2147483648 := by
    have := hP.ncle; show (numcells : Int) < _; omega
  have hmain := xfer3 (fun A st => st.pc = A kMain ∧ AtT t P (initS P s) st.data) kPush
    (by decide) t fun {_} => hStart t P s fr t hx (Agree.refl t) rfl hdf hrdi hrsi hrdx hrcx hr8
      hr9 hbody' hptn hlast (Int.natCast_nonneg _) hnc1
  rw [t3_kpush] at hmain
  refine lift (img := denseImage) (Q := fun st => st.pc = ra ∧ _) ?_
    fun _ ⟨hpc, hpost⟩ => .done _ ⟨rfl, hpc, rfl, hpost⟩
  rw [denseImage_exe]
  refine eventually_trans _ _ _ _ hmain ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hat1⟩
  obtain rfl : pc1 = dA3 kMain := hpc1
  refine eventually_trans _ _ _ _
    (t3_loop hSplit hTriv hNt (t := t) (P := P) (ctx := ctx) hx hrows' (4 * P.n + 8) (initS P s) d1 hI hat1 hscr hL) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, fr2, ha2, hl2, hs2, hnc0', hnc1'⟩
  obtain rfl : pc2 = dA3 kFinish := hpc2
  refine eventually_trans _ _ _ _
    (xfer3 (fun _ => Done t P s' (cleanup (mash s'.longcode s'.numcells.toNat) : Nat)) kFinish
      (by decide) d2 fun {_} => hFin t P s' fr2 d2 ha2 hl2 hnc0' hnc1' hs2.lc) ?_
  rintro ⟨d3, pc3⟩ hD
  refine .done _ ⟨hD.pc, hD.rsp, hD.df, hD.saved, ?_⟩
  obtain ⟨fr3, hm3⟩ := hD.mem
  rw [hcode] at hm3
  exact ex_mem d hd hlt ctx g gw M level pl pp pnc pcnt pact pcode _ dnSz dn R ra
    t.regs.rsp.toBitVec nb vM vN hd1 hd2 hok hdf' hvM hvN hrows hn s' fr3 _ d3.dmem hs' hm3

end

end Track3.Refine
