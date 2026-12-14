import Track4.Sp.Fn.T3Targetcell.CellLoop
import Track4.Sp.Fn.T3Targetcell.PureFacts

/-!
# B after the prologue (composition, agent SC)

`SegBody'`: `SegBody` with the model's inputs (`Inputs G labv ptnv level P.par`, PureScan) as a
hypothesis. The frozen `SegBody` has only `Fx P`, which does not give `lab` onto `[0, n)`; without
it the scan leaves `NNTCELL` entries unwritten and the hit pass may index outside `HITS`, so
`CInv` (and `SegBody`) do not follow. `segBody'_of` composes SegS, SegScanned, SegZ, `SegC'`
(with `I = Inv n lab c`, `PureMain.Inv`), SegBest and SegRet.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Hex.GraphIso.Nauty.Sparse (Graph)
open NautyVerified.Proofs.Sparse.Bestcell

theorem sc_setWidth_ofInt64 (x : Int) : (BitVec.ofInt 64 x).setWidth 32 = BitVec.ofInt 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

section
variable {n : Nat} {G : Hex.SparseGraph n} {lab ptn : Array Nat} {level : Nat} {P : Par}

/-- `cellStep` keeps `Inv` (`count_sim`). -/
theorem sc_cellStep_inv (h : Inputs G lab ptn level P) {c : Cells} (hg : Good n lab c)
    (hK : 2 * c.starts.size ≤ n) {s : St} (hI : Inv n lab c s) {q : Nat}
    (hq : q < c.starts.size) (bm : Nat × Int) : Inv n lab c (cellStep P q bm s).2 := by
  have hu : (s.w4 q).toNat < n := by
    rw [hI.w4 q hq, Int.toNat_natCast]; exact h.lab_lt _ (hg.startLt q hq)
  by_cases hd : P.d (s.w4 q).toNat > bm.2
  · rw [sc_cellStep_pos P q bm s hd]
    obtain ⟨-, c2, -⟩ := count_sim h hg hK (fun k hk => (hI.w1 k hk).2) hI.w2 hI.w3
      (zero_init _) hu
    split <;> exact ⟨hI.w1, hI.w2, c2, hI.w4⟩
  · rw [sc_cellStep_neg P q bm s hd]; exact hI

end

/-- `Inv` gives `CInv`. -/
theorem sc_cinv_of_inv {P : TP} {G : Hex.SparseGraph P.n} {lab ptn : Array Nat} {level : Nat}
    (h : Inputs G lab ptn level P.par) {c : Cells} (hg : Good P.n lab c)
    (hK : 2 * c.starts.size ≤ P.n) (h0 : c.starts.size ≠ 0) {s : St} (hI : Inv P.n lab c s) :
    CInv P c.starts.size s where
  nnt1 := by omega
  nnt2 := hK
  first := fun k hk => by
    rw [hI.w4 k hk]; have := h.lab_lt _ (hg.startLt k hk); omega
  start := fun k hk => by rw [(hI.w1 k hk).1]; have := hg.startLt k hk; omega
  size := fun k hk => by rw [(hI.w1 k hk).2]; have := hg.sizeLe k hk; omega
  cell := fun v hv => by
    rw [hI.w2 v hv]
    rcases hg.idx v hv with e | e
    · left; rw [e]
    · right; omega
  hits := hI.w3

section
variable [WellFormedLayout t3sProg]

/-- `SegScanned` with `2 * nnt ≤ P.n` (ST2's `SegScanned'`, same statement; restated here so that
this file does not import `SegScan.lean`). -/
def SegScannedSC : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (i nnt : Nat),
    Fx P → At t P s fr d → MapS P i nnt d → 2 * nnt ≤ P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧
        ((nnt = 0 ∧ st.pc = tA kRet ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 P.n) ∨
         (nnt ≠ 0 ∧ st.pc = tA kZ ∧ MapZ P 0 nnt st.data)))
      ⟨d, tA kScanned⟩

/-- **B after the prologue**, with the model's inputs. -/
def SegBody' : Prop :=
  ∀ {n : Nat} (G : Hex.SparseGraph n) (labv ptnv : Array Nat) (level : Nat)
    (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (res : Int) (s' : St),
    Inputs G labv ptnv level P.par →
    Fx P → At t P s fr d → MapS P 0 0 d → ¬ hintOk P.par → P.level ≤ P.tcLevel →
    run P.par s = some (res, s') →
    Eventually (step1 t3sProg.toExecutable) (Done t P res s') ⟨d, tA kS⟩

theorem segBody'_of (hS : SegS) (hScd : SegScannedSC) (hZ : SegZ) (hC : SegC') (hBest : SegBest)
    (hRet : SegRet) : SegBody' := by
  intro n G labv ptnv level t P s fr d res s' hIn hfx hat hmap hnh hle hrun
  have hn : P.n = n := hIn.n_eq
  subst hn
  unfold run at hrun
  rw [if_neg hnh, if_neg (by simp only [TP.par_level, TP.par_tcLevel]; omega)] at hrun
  let c0 : Cells := ⟨#[], #[], Array.replicate P.n P.n, 0⟩
  obtain ⟨s1, e1, r1, g1, f1, -⟩ := scan_sim hIn P.n c0 s (good_start hIn.lab_lt)
    ⟨fun k hk => absurd hk (by simp [c0]), fun p hp => absurd hp (by simp [c0])⟩ (by simp [c0])
  have e1' : scan P.par P.n 0 0 s = some ((cells P.n labv ptnv level).starts.size, s1) := e1
  have r1' : ScanRel P.n labv (cells P.n labv ptnv level) s1 := r1
  have g1' : Good P.n labv (cells P.n labv ptnv level) := g1
  have f1' : P.n ≤ (cells P.n labv ptnv level).first := f1
  clear e1 r1 g1 f1
  generalize cells P.n labv ptnv level = c at e1' r1' g1' f1'
  rw [show P.par.n = P.n from rfl, e1'] at hrun
  dsimp only at hrun
  refine eventually_trans _ _ _ _
    (hS t P s s1 fr d P.n 0 0 c.starts.size hfx hat hmap hfx.n0 (Nat.le_refl _) e1') ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hat1, i1, hmap1⟩
  obtain rfl : pc1 = tA kScanned := hpc
  have hK : 2 * c.starts.size ≤ P.n := by have := g1'.half; have := g1'.fle; omega
  refine eventually_trans _ _ _ _ (hScd t P s1 fr d1 i1 _ hfx hat1 hmap1 hK) ?_
  rintro ⟨d2, pc2⟩ ⟨hat2, (⟨h0, hpc2, hrax⟩ | ⟨h0, hpc2, hmapz⟩)⟩
  · obtain rfl : pc2 = tA kRet := hpc2
    rw [if_pos h0] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact hRet t P s1 fr d2 _ hat2
      (by rw [hrax, Track3.Refine.setWidth32_ofNat, BitVec.ofInt_natCast])
  obtain rfl : pc2 = tA kZ := hpc2
  rw [if_neg h0] at hrun
  refine eventually_trans _ _ _ _ (hZ t P s1 fr d2 0 _ hfx hat2 hmapz (by omega) hK) ?_
  rintro ⟨d3, pc3⟩ ⟨hpc3, hat3, hmapc⟩
  obtain rfl : pc3 = tA kC := hpc3
  have z3 := zero_spec c.starts.size 0 s1.w3
  have hI : Inv P.n labv c { s1 with w3 := zero c.starts.size 0 s1.w3 } :=
    ⟨fun k hk => ⟨(r1'.1 k hk).1, (r1'.1 k hk).2.1⟩,
     fun v hv => by
       obtain ⟨p, hp, rfl⟩ := hIn.lab_onto v hv
       exact r1'.2 p (by omega),
     fun x hx => by simp only; rw [z3, if_pos (by omega)],
     fun k hk => (r1'.1 k hk).2.2⟩
  refine eventually_trans _ _ _ _ (hC t P _ fr d3 c.starts.size 0 (-1) 0 (Inv P.n labv c) hfx
    hat3 hmapc hI (fun s' h => sc_cinv_of_inv hIn g1' hK h0 h)
    (fun i' bm s' h hi' => ⟨hitPhase_facts hIn g1' hK h (by
        rw [h.w4 i' hi', Int.toNat_natCast]; exact hIn.lab_lt _ (g1'.startLt i' hi')),
      sc_cellStep_inv hIn g1' hK h hi' bm⟩)
    (by omega) (by omega) (by omega) (by omega)) ?_
  rintro ⟨d4, pc4⟩ ⟨hpc4, hat4, i4, hmap4⟩
  obtain rfl : pc4 = tA kBest := hpc4
  obtain ⟨l1, -, l3, -⟩ := loop_sim hIn g1' hK c.starts.size 0 (0, -1) _ (by omega)
    (by simp [bestAt]) hI
  simp only [Nat.sub_zero] at hat4 hmap4
  generalize cellLoop P.par c.starts.size c.starts.size 0 (0, -1)
    { s1 with w3 := zero c.starts.size 0 s1.w3 } = L at l1 l3 hat4 hmap4 hrun
  obtain ⟨⟨j, mx⟩, s3⟩ := L
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun l1 l3 hat4 hmap4
  obtain ⟨rfl, rfl⟩ := hrun
  have hjK : j < c.starts.size := by
    rcases bestAt_bound (countAt (Graph.ofGraph G) labv c) c.starts.size with
      ⟨h0', -⟩ | ⟨-, h1, -⟩
    · exact absurd h0' h0
    · rw [← l1] at h1; exact h1
  have hw1 := (l3.w1 j hjK).1
  have hsl := g1'.startLt j hjK
  refine eventually_trans _ _ _ _ (hBest t P s3 fr d4 c.starts.size i4 mx j hfx hat4 hmap4 hjK hK
    (by rw [hw1]; omega) (by rw [hw1]; omega)) ?_
  rintro ⟨d5, pc5⟩ ⟨hpc5, hat5, hrax5⟩
  obtain rfl : pc5 = tA kRet := hpc5
  exact hRet t P s3 fr d5 _ hat5 (by rw [hrax5]; exact sc_setWidth_ofInt64 _)

end

end Track3.SpTargetcell
