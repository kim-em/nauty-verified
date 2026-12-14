import Track4.Sp.Fn.T3Triv.BSplG
import Track4.Sp.Fn.T3Triv.BCells

/-!
# TPMC half B: `SegSplit` (136 -> 206) and `SegCells`

`bq_cell`: one touched cell after its partition, for any `u`, `first` (the head `bq_136`, then
no hits / the all-hit loop `bq_rrloop` / the loop `bq_rloop` and the bookkeeping `bq_install`),
to `cellT level 1 first u` at `.Ltp_n`. `seg_split` instantiates it at `tlu … q`;
`seg_cells := seg_cells_of seg_split`.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg
open NautyVerified.Proofs.Sparse.Refine.Trivial (cellT)

set_option maxRecDepth 100000

theorem TPC.lc {t : MachineData} {P : RP} {st : RefineSt P.n} {L : Array Nat} {w : RefineSt P.n}
    {V : BV} {s : MachineData} (h : TPC t P st L w V s) (x : Nat) :
    TPC t P st L { w with longcode := x } V s :=
  ⟨h.at_, tl_rep_lc h.rep x, h.regs, h.s40, h.r9, h.rsi, h.r13, h.r14, h.rbp, h.mk2, h.w4⟩

theorem bq_fix_id {n : Nat} (level first v2 v3 : Nat) (w : RefineSt n)
    (h : (v2 != v3 && v2 != first) = false) : fixRes level first v2 v3 w = w := by
  unfold fixRes; simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem bq_cellT {n : Nat} (level first : Nat) (u : RefineSt n) :
    cellT level 1 first u = fixRes level first (tlpz u first).2.1
      ((tlpz u first).2.1 + (tlpz u first).2.2.size)
      { tlrg u (tlpz u first).2.1 (tlpz u first).2.2 (tlpz u first).1 (tlpz u first).2.2.size with
        longcode := Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash u.longcode first)
          (tlpz u first).2.2.size } := by
  rw [tl_cell_eq]

theorem bq_rbx (p : BitVec 64) (q : Nat) :
    p + BitVec.ofNat 64 (4 * q) + 4#64 = p + BitVec.ofNat 64 (4 * (q + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
/-- **136 -> 206** for one touched cell `first` of `u`. -/
theorem bq_cell [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (L : Array Nat) (u : RefineSt P.n) (first : Nat) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hCF : TLF P u first)
    (hcsf : ∀ i, first ≤ i → i ≤ u.cellend[first]! → u.cellstart[u.lab[i]!]! = first)
    (hqn : (cellT P.level 1 first u).queue.size ≤ P.n)
    (hC : TPC t P st L { u with lab := (tlpz u first).1 } V s)
    (hw3 : TLW3 V.w3 (tlpz u first).2.2)
    (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (tlpz u first).2.1)
    (hdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 first)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (tlpz u first).2.2.size)
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash u.longcode first)) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.pc = tA 206 ∧ m.data.regs.rbx = s.regs.rbx ∧ ∃ V',
        TPC t P st L (cellT P.level 1 first u) V' m.data ∧
        m.data.regs.r10.toBitVec = BitVec.ofNat 64 (cellT P.level 1 first u).longcode)
      ⟨s, tA 136⟩ := by
  have hn1 := hF.nm.nlt
  have hkeep : ∀ x ∈ (tlpz u first).2.2.toList, ∃ i, first ≤ i ∧
      i < first + (u.cellend[first]! + 1 - first) ∧ x = u.lab[i]! :=
    (bp_pa_keep u.vmarks 1 first u.lab (u.cellend[first]! + 1 - first)).2.1
  obtain ⟨h1, h2, h3, h4, h5⟩ := tl_pz_bounds hCF
  have hen := hCF.en
  have hfe := hCF.fe
  rw [bq_cellT] at hqn ⊢
  obtain ⟨p, hp⟩ : ∃ p, tlpz u first = p := ⟨_, rfl⟩
  rw [hp] at hqn hC hw3 hcx h8 h1 h2 h3 h4 h5 hkeep ⊢
  have hP : TLRP P u p.2.1 p.2.2 p.1 := ⟨h1, h2, h4, hCF.css, by omega⟩
  refine eventually_trans _ _ _ _ (bq_136 t P st L u p.2.1 p.2.2 p.1 first
    (Hex.GraphIso.Nauty.mash u.longcode first) V s hF hC hw3 hcx hdi h8 h10 (mash_lt _ _)
    (by omega) hCF.fn) ?_
  rintro ⟨s1, pc1⟩ ⟨e1, e2, e3, (⟨hpc, h0, hC1⟩ | ⟨hpc, hpos, hvf, hR⟩ | ⟨hpc, hpos, hvf, hR⟩)⟩
  · rw [bq_fix_id _ _ _ _ _ (by simp [h0])]
    refine .done _ ⟨hpc, e1, V, ?_, e3⟩
    rw [h0]
    exact hC1.lc _
  · simp only at hpc; subst hpc
    have hv2 : ∀ i < p.2.2.size, u.cellstart[p.2.2[i]!]! = p.2.1 := by
      intro i hi
      have hm : p.2.2[i]! ∈ p.2.2.toList := by
        rw [getElem!_pos _ i hi]; exact Array.getElem_mem_toList hi
      obtain ⟨j, hj1, hj2, hx⟩ := hkeep _ hm
      rw [hx, hvf]
      exact hcsf j hj1 (by omega)
    refine eventually_trans _ _ _ _ (bq_rrloop t P st L u p.2.1 p.2.2 p.1 hF hP hv2
      (p.2.2.size - 1) 0 V s1 (by omega) hR) ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, V2, -, f1, -, f3, hC2, -, -⟩
    rw [bq_fix_id _ _ _ _ _ (by simp [hvf])]
    exact .done _ ⟨hpc2, f1.trans e1, V2, hC2.lc _, by rw [f3]; exact e3⟩
  · simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (bq_rloop t P st L u p.2.1 p.2.2 p.1 hF hP
      (p.2.2.size - 1) 0 V s1 (by omega) hR) ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, V2, -, f1, f2, f3, hC2, hcx2, hax2⟩
    simp only at hpc2; subst hpc2
    obtain ⟨r1, r2, r3⟩ := tl_ra_inv p.2.1 p.2.2 p.1 u.cellstart h1 h2 h4 hCF.css p.2.2.size
      (Nat.le_refl _) (by omega)
    have hc' : (p.2.1 != p.2.1 + p.2.2.size && p.2.1 != first) = true := by
      simp only [bne_iff_ne, ne_eq, Bool.and_eq_true]; omega
    rw [tl_fixRes_qsize _ _ _ _ _ hc'] at hqn
    have hS : TPQ t P st L
        { tlrg u p.2.1 p.2.2 p.1 p.2.2.size with
          longcode := Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash u.longcode first)
            p.2.2.size } first p.2.1 p.2.2.size V2 s2 :=
      ⟨hC2.lc _, by rw [f2, e2]; exact hdi, hcx2, hax2⟩
    refine eventually_trans _ _ _ _ (bq_install t P st L _ first p.2.1 p.2.2.size V2 s2 hF hS
      (by rw [f3]; exact e3) (mash_lt _ _) r2 r3 hCF.ptns (by omega) (by omega) hpos
      (by omega)) ?_
    rintro ⟨s3, pc3⟩ ⟨hpc3, V3, hC3, g1, g2⟩
    exact .done _ ⟨hpc3, g1.trans (f1.trans e1), V3, hC3, g2⟩

set_option maxHeartbeats 4000000 in
theorem seg_split : SegSplit := by
  intro _ t P st split V W q s hPF hD
  have hF := hPF.fixed
  have hq := hD.hq
  have hCF := tl_facts P st split W hPF.sti.valid hPF.lt hq
  have hcsf := bp_cell_cs P st split W hPF.sti.valid hPF.lt hq
  have hqn : (cellT P.level 1 (tlL P st split)[q]! (tlu P st split W q)).queue.size ≤ P.n := by
    rw [← tlu_succ P st split W hq]; exact tl_qle P st split W hPF.sti.valid hPF.lt (q + 1)
  refine eventually_trans _ _ _ _ (bq_cell t P st _ (tlu P st split W q) (tlL P st split)[q]! V s
    hF hCF hcsf hqn hD.c hD.w3 hD.rcx hD.pk.rdi hD.r8 hD.pk.r10) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc, hbx, V1, hC1, h10⟩
  rw [← tlu_succ P st split W hq] at hC1 h10
  exact .done _ ⟨hpc, V1, hC1, by rw [hbx, hD.pk.rbx]; exact bq_rbx _ _, h10, by omega, by omega⟩

/-- **`SegCells`**: the whole cell loop. -/
theorem seg_cells : SegCells := seg_cells_of seg_split

end Track4.Sp.Fn.T3Triv
