import Track4.Sp.Fn.Nauty.FrontD
import Track4.Sp.Fn.Nauty.FrontE
import Track4.Sp.Fn.Nauty.FrontF

/-!
# `nauty()` from its entry to the root node's call

`front_call`: from the memory and registers of `nautyContract`'s precondition, `nauty()` reaches
`firstpathnode0`'s entry with the root node's precondition (`nodeSpec`'s, at the locations
`frontS …`, the frame `BackR …` and the return address `A 599`), the frame facts `BackFr` the
epilogue needs, `rsp = sp - 144` and `rbp = lab`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse Track4.Sp.Search
open Track4.Sp.IO (OutState)
open NautyVerified.Spec (SetRep)
open Track4.Sp.Dispatch (dispatchDepth)
open Track4.SparseDispatch (SgLoc SgAt SgInitAt CanonSgAt SparseDispatchBundle SgBounds NausparseAt)

set_option maxRecDepth 100000

/-- `nauty()`'s reservation below the root node's return address. -/
theorem fg_res (sp : BitVec 64) (D : Nat) (hD : 168 ≤ D) (hD' : D < 2 ^ 32) :
    (Kraken.Stack.Reserve 24 (sp - 144) ⋆ Owned (D - 144 - 24) (sp - BitVec.ofNat 64 D)) =
      Kraken.Stack.Reserve (D - 144) (sp - 144) := by
  unfold Kraken.Stack.Reserve
  have e1 := Owned.split (D - 144 - 24) 24 (sp - BitVec.ofNat 64 D) (by omega)
  rw [show D - 144 - 24 + 24 = D - 144 by omega] at e1
  have a1 : sp - 144 - BitVec.ofNat 64 (D - 144) = sp - BitVec.ofNat 64 D := by
    have : BitVec.ofNat 64 D = 144#64 + BitVec.ofNat 64 (D - 144) := by
      rw [show (144#64 : BitVec 64) = BitVec.ofNat 64 144 from rfl, ← BitVec.ofNat_add]
      congr 1; omega
    rw [this]; generalize BitVec.ofNat 64 (D - 144) = y; bv_omega
  have a2 : sp - BitVec.ofNat 64 D + BitVec.ofNat 64 (D - 144 - 24) = sp - 144 - BitVec.ofNat 64 24 := by
    have : BitVec.ofNat 64 D = BitVec.ofNat 64 (D - 144 - 24) + 168#64 := by
      rw [show (168#64 : BitVec 64) = BitVec.ofNat 64 168 from rfl, ← BitVec.ofNat_add]
      congr 1; omega
    rw [this, show (BitVec.ofNat 64 24 : BitVec 64) = 24#64 from rfl]
    generalize BitVec.ofNat 64 (D - 144 - 24) = y; bv_omega
  rw [a1, e1, a2, sep_comm]

theorem fg_entry : nodeEntry true = Track4.Sp.NautyState.sparseFirstpathnode0 := rfl

theorem fg_r {P Q : Mem 64 → Prop} (h : ∃ m, (P ⋆ Q) m) : ∃ m, Q m := by
  obtain ⟨_, _, m2, _, _, _, h2⟩ := h; exact ⟨m2, h2⟩

theorem fg_l {P Q : Mem 64 → Prop} (h : ∃ m, (P ⋆ Q) m) : ∃ m, P m := by
  obtain ⟨_, m1, _, _, _, h1, _⟩ := h; exact ⟨m1, h1⟩

theorem fg_cells {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) :
    rootCells G = (Hex.GraphIso.Nauty.initialPartition G.toDense).2.length := by
  unfold rootCells rootPart; rw [Hex.GraphIso.Nauty.Sparse.initialPartition_eq]

set_option maxHeartbeats 4000000 in
/-- **`nauty()` from its entry to the root node's call.** -/
theorem front_call {UA : Prop} (hDB : SparseDispatchBundle UA) {n k : Nat}
    (G : Hex.GraphIso.Sparse.Colored n k) (os : OS) (t : MachineData)
    (ra : Int64) (sg : BitVec 64) (L : SgLoc) (pl pp po sb pc ws : BitVec 64)
    (capD M : Nat) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Kraken.Stack.Reserve (nautyStack n) t.regs.rsp.toBitVec ⋆
      (NautyArgs t.regs.rsp.toBitVec sb ws pc M n ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
          (NautyIn capD ws ⋆ (Zeros (8 * capD) ws ⋆
          (SgAt sg L G.graph ⋆
          (CellsAt 4 pl (arrInt (rootPart G).1) n ⋆
          (CellsAt 4 pp (arrInt (harnessPtn n (rootPart G).2)) n ⋆
          ((fun m => ∃ v, CellsAt 4 po v n m) ⋆
          (SgInitAt pc ⋆
          (Owned 88 sb ⋆ (OutState os.out O ⋆ (Heap ⋆ R))))))))))))))))
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false)
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec = pl)
    (hrdx : t.regs.rdx.toBitVec = pp) (hrcx : t.regs.rcx.toBitVec = 0)
    (hr8 : t.regs.r8.toBitVec = po) (hr9 : t.regs.r9.toBitVec = optA) (hnt : NT t)
    (hn0 : 0 < n) (hnM : n ≤ 64 * M) (hM : M ≤ 1024) (hc : 2 * wsPairs * M ≤ capD)
    (hpp : pp.toNat + 4 * n ≤ 2 ^ 47)
    (hpo : po.toNat + 4 * n ≤ 2 ^ 47) (hpc0 : pc ≠ 0) (hpc : pc.toNat + 80 ≤ 2 ^ 47)
    (hws : ws.toNat + 8 * capD ≤ 2 ^ 47) (hpl : 4 ≤ pl.toNat ∧ pl.toNat + 4 * n ≤ 2 ^ 47) :
    Eventually (Proc.step sparseImage) (fun σ => σ.exit = none ∧ σ.m.pc = nodeEntry true ∧
      σ.os = os ∧ ∃ (p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (cl : SgLoc) (fv : FrF → Int)
        (fr : OptF → Int),
      (SysV.Call (nodeStack n 1 dispatchDepth)
        (NautyStatics (frontS sg L pl pp po sb pc cl ws capD M n p1 p2 p3 p4 p5 p6 p7 p8) (ctxOf G)
          (rootSt G) true false [] ⋆ (OutState σ.os.out O ⋆ (Heap ⋆
          BackR t.regs.rsp.toBitVec fv outf fr (CellsAt 8 (BitVec.ofNat 64 p0) (fun _ => 0) (2 * M))
            R)))
        (A 599) σ.m.data ∧
      σ.m.data.regs.rdi.toBitVec =
        (frontS sg L pl pp po sb pc cl ws capD M n p1 p2 p3 p4 p5 p6 p7 p8).lab ∧
      σ.m.data.regs.rsi.toBitVec =
        (frontS sg L pl pp po sb pc cl ws capD M n p1 p2 p3 p4 p5 p6 p7 p8).ptn ∧
      σ.m.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 1 ∧
      σ.m.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (rootCells G) ∧
      σ.m.data.regs.r8.toBitVec = tcParent [] 1 ∧
      Tabs σ.m.data ∧
      1 - 1 ≤ ([] : List TcNode).length ∧
      ChainOk (frontS sg L pl pp po sb pc cl ws capD M n p1 p2 p3 p4 p5 p6 p7 p8).M [] ∧
      1 ≤ 1 ∧ 1 ≤ n ∧ rootCells G ≤ n ∧
      sparseNodeOk G true 1 (rootCells G) (rootSt G)) ∧
      BackFr t ra sb ws pc M n fv ∧
      σ.m.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 144 ∧
      σ.m.data.regs.rbp.toBitVec = pl)
      ⟨⟨t, sparseNauty⟩, os, none⟩ := by
  obtain ⟨_, hsgb, _⟩ := fg_l (fg_r (fg_r (fg_r (fg_r (fg_r (fg_r (fg_r (fg_r ⟨_, hm⟩))))))))
  have hsg : sg.toNat + 80 ≤ 2 ^ 47 := hsgb.sgLt
  have h1 := ff_front hDB G os t ra sg L pl pp po sb pc ws capD M outf (OutState os.out O) R hm hal
    hdf hrdi hrsi hrdx hrcx hr8 hr9 hnt hn0 hnM hM hpp hpo hpc0 hpc
  obtain ⟨sp, hsp0⟩ : ∃ sp, t.regs.rsp.toBitVec = sp := ⟨_, rfl⟩
  rw [hsp0] at h1 hal ⊢
  have hlen := (nb_part_facts G.toDense hn0).2.2.2
  have hM0 : 0 < M := by omega
  have hR : Track4.SparseDispatch.refineSgD < 2 ^ 20 := by decide
  have hD : 168 ≤ nautyStack n := by
    simp only [nautyStack, nodeStack, nodeK, dispatchDepth]; omega
  have hD' : nautyStack n < 2 ^ 32 := by
    simp only [nautyStack, nodeStack, nodeK, dispatchDepth]; omega
  refine eventually_trans _ _ _ _ h1 fun σ ⟨hx, hpc1, ho, fv, fr, p0, p1, p2, p3, p4, p5, p6, p7, p8,
    outv, aw, T, v, hok, haw, hbf, ⟨o, hl08⟩, hl24, hl30, hsp, hdf1, hrbp, hrbx, hr12, hr13,
    hnt1, hm1⟩ => ?_
  obtain ⟨⟨d, pc1⟩, os1, ex1⟩ := σ
  simp only at hx hpc1 ho hsp hdf1 hrbp hrbx hr12 hr13 hnt1 hm1
  subst hx hpc1 os1
  have h2 := eventually_nt (pt_run (os := os) (fe_seg d _ _ _ _ sp sb ws M _ o hm1 hsp hl08 hl24
    hl30 hr13 hr12 hM0 hM)) hnt1
  refine eventually_weaken _ _ _ _ (fun σ ⟨⟨hx, ho, hpcE, k1, k2, k3, k4, k5, k6, k7, k8, k9,
    hm2⟩, hnt2⟩ => ?_) h2
  obtain ⟨cl, hm3⟩ := (sep_ex (P := fun cl => CanonSgAt pc cl
      (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G.graph)) 0)).1 (nb_sep_ac
    (Q := (fun m => ∃ cl, CanonSgAt pc cl
      (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G.graph)) 0 m) ⋆
      (RetCell (A 599) (sp - 144) ⋆
      ((Kraken.Stack.Reserve 24 (sp - 144) ⋆ Owned (nautyStack n - 144 - 24)
        (sp - BitVec.ofNat 64 (nautyStack n))) ⋆
      (nautyR.At (fcB (setF (setF (setF (setF (b403 M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv)
          .g sg.toInt) .canong pc.toInt) .noncheaplevel 1) .eqlevCanon (-1)) ws
          (ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M)))) ⋆
      ((statsR sb).At (setF (fbT (setF T .grpsize1 v) n) .errstatus 0) ⋆
      ((CellsAt 4 pl (arrInt (Hex.GraphIso.Nauty.initialPartition G.toDense).1) n ⋆
        CellsAt 4 pp (arrInt (aePtn n (Hex.GraphIso.Nauty.initialPartition G.toDense).2)) n ⋆
        CellsAt 4 po (fun i => (i : Int)) n ⋆
        CellsAt 8 (BitVec.ofNat 64 p2) (words aw) M ⋆
        CellsAt 8 (BitVec.ofNat 64 p1) (fun _ => 0) M ⋆
        CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
        CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
        CellsAt 4 (BitVec.ofNat 64 p5) (fun _ => 0) n ⋆
        CellsAt 2 (BitVec.ofNat 64 p6) (fun _ => 0) (n + 2) ⋆
        CellsAt 2 (BitVec.ofNat 64 p7) (fun _ => 0) (n + 2) ⋆
        CellsAt 4 (BitVec.ofNat 64 p8) (fun _ => 0) (n + 2) ⋆
        Zeros (8 * capD) ws ⋆
        SgAt sg L G.graph) ⋆
      (NausparseAt capD (ptr ws) ⋆ (NautilAt ⋆ (OutState os.out O ⋆ (Heap ⋆
        BackR sp (ffFv fv M n) outf fr (CellsAt 8 (BitVec.ofNat 64 p0) (fun _ => 0) (2 * M))
          R))))))))))
    (by unfold ffQ ffR BackR; ac_rfl) hm2)
  have hm4 := nb_sep_ac (Q := RetCell (A 599) (sp - 144) ⋆
      ((Kraken.Stack.Reserve 24 (sp - 144) ⋆ Owned (nautyStack n - 144 - 24)
        (sp - BitVec.ofNat 64 (nautyStack n))) ⋆
      (nautyR.At (fcB (setF (setF (setF (setF (b403 M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv)
          .g sg.toInt) .canong pc.toInt) .noncheaplevel 1) .eqlevCanon (-1)) ws
          (ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M)))) ⋆
      ((statsR sb).At (setF (fbT (setF T .grpsize1 v) n) .errstatus 0) ⋆
      (fdCA G sg L pl pp po pc cl ws capD M p1 p2 p3 p4 p5 p6 p7 p8 aw ⋆
      (NausparseAt capD (ptr ws) ⋆ (NautilAt ⋆ (OutState os.out O ⋆ (Heap ⋆
        BackR sp (ffFv fv M n) outf fr (CellsAt 8 (BitVec.ofNat 64 p0) (fun _ => 0) (2 * M))
          R)))))))))
    (by unfold fdCA; ac_rfl) hm3
  rw [fg_res sp _ hD hD', show nautyStack n - 144 = nodeStack n 1 dispatchDepth by
    simp only [nautyStack]; omega] at hm4
  refine ⟨hx, by rw [hpcE]; rfl, ho, p0, p1, p2, p3, p4, p5, p6, p7, p8, cl, ffFv fv M n, fr,
      ⟨⟨by show σ.m.data.regs.rsp.toBitVec.toNat % 16 = 8; rw [k1]; exact nb_al144 hal,
        by rw [k2, hdf1], ?_⟩, by rw [k5, hrbp]; exact hrsi, by rw [k6]; exact hrbx,
        by rw [k7]; rfl, by rw [k8, fg_cells], by rw [k9]; rfl, hnt2.1, Nat.le_refl _,
        fun nd h => absurd h List.not_mem_nil, Nat.le_refl _, hn0, by rw [fg_cells]; exact hlen,
        Track4.Sp.Fn.NautyFront.fp_nodeOk_root G hn0⟩,
      hbf, k1, by rw [k3.2.1, hrbp]; exact hrsi⟩
  rw [k1, ho]
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun m h =>
    fd_statics G sg L pl pp po sb pc cl ws capD M p0 p1 p2 p3 p4 p5 p6 p7 p8 outv T v aw _ m h haw
      hok hn0 hnM hM hc hsg hpo hpc hws hpl) h) hm4

end Track4.Sp.Fn.NautyBody
