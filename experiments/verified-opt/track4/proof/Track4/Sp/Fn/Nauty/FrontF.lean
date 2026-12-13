import Track4.Sp.Fn.Nauty.Top4
import Track4.Sp.Fn.Nauty.Top5
import Track4.Sp.Fn.Nauty.FrontA
import Track4.Sp.Fn.Nauty.FrontB3
import Track4.Sp.Fn.Nauty.PtnPure
import Track4.Sp.Fn.Nauty.BackDefs

/-!
# `nauty()` from its entry to index 569 in the process

`ff_front` chains `top_a` (0 to 321), `top_d` (321 to 937), `pae` (937 to 473), `fa473`
(473 to 548, through `init_sg`) and `pfb` (548 to 569) from the memory of `nautyContract`'s
precondition. The harness's partition `rootPart G` is HexGraphIso's dense
`initialPartition G.toDense` (`Sparse.initialPartition_eq`), whose facts the partition segments
use.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse Track4.Sp.Search
open NautyVerified.Spec (SetRep)
open Track4.Sp.Dispatch (dispatchDepth)
open Track4.SparseDispatch (SgLoc SgAt SgInitAt CanonSgAt SparseDispatchBundle NausparseAt)

set_option maxRecDepth 100000

theorem ff_entry : sparseNauty = A 0 := by
  rw [sparseNauty, ← chunk025_addrOf' 0 (by decide)]

/-- The frame at index 569. -/
abbrev ffFv (fv : FrF → Int) (M n : Nat) : FrF → Int :=
  setF (setF (fvM (dynF fv M n) M n) .l4c 0) .l08
    (lo4 ((setF (fvM (dynF fv M n) M n) .l4c 0) .l08) M)

/-- The memory at index 569 besides the statics, the frame, the return-address slot, the
`statsblk`, `fixedpts`, `active` and `orbits`. -/
abbrev ffR {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
    (pl pp pc ws : BitVec 64) (capD M p0 p3 p4 p5 p6 p7 p8 : Nat) (sp : BitVec 64) (D : Nat)
    (outf : Int) (fr : OptF → Int) (OS R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 4 pp (arrInt (aePtn n (Hex.GraphIso.Nauty.initialPartition G.toDense).2)) n ⋆
  (CellsAt 4 pl (arrInt (Hex.GraphIso.Nauty.initialPartition G.toDense).1) n ⋆
  (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
  (CellsAt 4 (BitVec.ofNat 64 p5) (fun _ => 0) n ⋆
  (CellsAt 2 (BitVec.ofNat 64 p6) (fun _ => 0) (n + 2) ⋆
  (CellsAt 2 (BitVec.ofNat 64 p7) (fun _ => 0) (n + 2) ⋆
  (CellsAt 4 (BitVec.ofNat 64 p8) (fun _ => 0) (n + 2) ⋆
  ((fun m => ∃ cl, CanonSgAt pc cl
    (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G.graph)) 0 m) ⋆ (Zeros (8 * capD) ws ⋆
  (SgAt sg L G.graph ⋆
  (NausparseAt capD (ptr ws) ⋆ (NautilAt ⋆ (OS ⋆ (Heap ⋆
  (optR.At (optVals outf fr) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
  (Kraken.Stack.Reserve 24 (sp - 144) ⋆ (Owned (D - 144 - 24) (sp - BitVec.ofNat 64 D) ⋆
  (CellsAt 8 (BitVec.ofNat 64 p0) (fun _ => 0) (2 * M) ⋆ R))))))))))))))))))))

/-- The memory at index 569 besides the statics, the frame, the return-address slot, the
`statsblk` and `fixedpts`. -/
abbrev ffQ {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
    (pl pp po pc ws : BitVec 64) (capD M p0 p2 p3 p4 p5 p6 p7 p8 : Nat) (sp : BitVec 64) (D : Nat)
    (outf : Int) (fr : OptF → Int) (aw : Nat → BitVec 64) (OS R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 8 (BitVec.ofNat 64 p2) (words aw) M ⋆ (CellsAt 4 po (fun i => (i : Int)) n ⋆
    ffR G sg L pl pp pc ws capD M p0 p3 p4 p5 p6 p7 p8 sp D outf fr OS R)

set_option maxHeartbeats 4000000 in
/-- **`nauty()` from its entry to index 569.** -/
theorem ff_front {UA : Prop} (hDB : SparseDispatchBundle UA) {n k : Nat}
    (G : Hex.GraphIso.Sparse.Colored n k) (os : OS) (t : MachineData)
    (ra : Int64) (sg : BitVec 64) (L : SgLoc) (pl pp po sb pc ws : BitVec 64)
    (capD M : Nat) (outf : Int) (OS R : Mem 64 → Prop)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Kraken.Stack.Reserve (nautyStack n) t.regs.rsp.toBitVec ⋆
      (NautyArgs t.regs.rsp.toBitVec sb ws pc M n ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
          (NautyIn capD ws ⋆ (Zeros (8 * capD) ws ⋆
          (SgAt sg L G.graph ⋆
          (CellsAt 4 pl (arrInt (rootPart G).1) n ⋆
          (CellsAt 4 pp (arrInt (harnessPtn n (rootPart G).2)) n ⋆
          ((fun m => ∃ v, CellsAt 4 po v n m) ⋆
          (SgInitAt pc ⋆
          (Owned 88 sb ⋆ (OS ⋆ (Heap ⋆ R))))))))))))))))
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false)
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec = pl)
    (hrdx : t.regs.rdx.toBitVec = pp) (hrcx : t.regs.rcx.toBitVec = 0)
    (hr8 : t.regs.r8.toBitVec = po) (hr9 : t.regs.r9.toBitVec = optA) (hnt : NT t)
    (hn0 : 0 < n) (hnM : n ≤ 64 * M) (hM : M ≤ 1024)
    (hpp : pp.toNat + 4 * n ≤ 2 ^ 47)
    (hpo : po.toNat + 4 * n ≤ 2 ^ 47) (hpc0 : pc ≠ 0) (hpc : pc.toNat + 80 ≤ 2 ^ 47) :
    Eventually (Proc.step sparseImage) (Pt (A 569) (fun os' d => os' = os ∧
      ∃ (fv : FrF → Int) (fr : OptF → Int) (p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (outv : Int)
        (aw : Nat → BitVec 64) (T : StatsF → Int) (v : Int),
      DynOk M n p0 p1 p2 p3 p4 p5 p6 p7 p8 ∧
      SetRep aw M (Hex.GraphIso.Nauty.initActive n
        (Hex.GraphIso.Nauty.initialPartition G.toDense).2) ∧
      BackFr t ra sb ws pc M n (ffFv fv M n) ∧ (∃ o : Int, (ffFv fv M n) .l08 = lo4 o M) ∧
      BitVec.ofInt 32 ((ffFv fv M n) .l24) = BitVec.ofInt 32 ((2 * wsPairs * M : Nat) : Int) ∧
      BitVec.ofInt 64 ((ffFv fv M n) .l30) = ws ∧
      d.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 136 ∧ d.df = false ∧
      d.regs.rbp = t.regs.rsi ∧ d.regs.rbx.toBitVec = pp ∧
      d.regs.r12.toBitVec.setWidth 32 =
        BitVec.ofNat 32 (Hex.GraphIso.Nauty.initialPartition G.toDense).2.length ∧
      d.regs.r13.toBitVec = sb ∧ NT d ∧
      (d.dmem =⋆ nautyR.At (setF (setF (b403 M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv) .g sg.toInt)
          .canong pc.toInt) ⋆ ((frR (t.regs.rsp.toBitVec - 136)).At (ffFv fv M n) ⋆
        (Owned 8 (t.regs.rsp.toBitVec - 144) ⋆ ((statsR sb).At (fbT (setF T .grpsize1 v) n) ⋆
        (CellsAt 8 (BitVec.ofNat 64 p1) (fun _ => 0) M ⋆
          ffQ G sg L pl pp po pc ws capD M p0 p2 p3 p4 p5 p6 p7 p8 t.regs.rsp.toBitVec
            (nautyStack n) outf fr aw OS R)))))))
      ⟨⟨t, sparseNauty⟩, os, none⟩ := by
  rw [ff_entry]
  obtain ⟨sp, hsp⟩ : ∃ sp, t.regs.rsp.toBitVec = sp := ⟨_, rfl⟩
  rw [hsp] at hm hal ⊢
  have hrp : rootPart G = Hex.GraphIso.Nauty.initialPartition G.toDense :=
    Hex.GraphIso.Nauty.Sparse.initialPartition_eq G
  rw [hrp] at hm
  have hP := nb_part_facts G.toDense hn0
  obtain ⟨hsort, hlt, hlast, hlen⟩ := hP
  have hM0 : 0 < M := by omega
  have hR : Track4.SparseDispatch.refineSgD < 2 ^ 20 := by decide
  have hD : 248 ≤ nautyStack n := by
    simp only [nautyStack, nodeStack, nodeK, dispatchDepth]; omega
  have hD' : nautyStack n < 2 ^ 32 := by
    simp only [nautyStack, nodeStack, nodeK, dispatchDepth]; omega
  have h168 : nautyStack n - 144 - 24 = nautyStack n - 168 := by omega
  unfold NautyIn at hm
  -- the existentials
  have hm1 := nb_sep_ac (Q := (fun m => ∃ v, CellsAt 4 po v n m) ⋆
      (RetCell ra sp ⋆ (Kraken.Stack.Reserve (nautyStack n) sp ⋆
      (NautyArgs sp sb ws pc M n ⋆ (OptsAt outf ⋆ (DispAt ⋆ (nautyR.At (fun _ => 0) ⋆
      (Heap ⋆ (Owned 8 stdoutA ⋆
      (CellsAt 4 pp (arrInt (harnessPtn n (Hex.GraphIso.Nauty.initialPartition G.toDense).2)) n ⋆
      (CellsAt 4 pl (arrInt (Hex.GraphIso.Nauty.initialPartition G.toDense).1) n ⋆
      (NautilAt ⋆ (NausparseAt capD (ptr ws) ⋆ (Zeros (8 * capD) ws ⋆
      (SgAt sg L G.graph ⋆ (SgInitAt pc ⋆ (Owned 88 sb ⋆ (OS ⋆ R))))))))))))))))))
    (by ac_rfl) hm
  obtain ⟨v, hm2⟩ := sep_ex.1 hm1
  have hm4 := nb_sep_ac (Q := RetCell ra sp ⋆ (Kraken.Stack.Reserve (nautyStack n) sp ⋆
      (NautyArgs sp sb ws pc M n ⋆ (OptsAt outf ⋆ (DispAt ⋆ (nautyR.At (fun _ => 0) ⋆
      (Heap ⋆ (Owned 8 stdoutA ⋆
      (CellsAt 4 pp (arrInt (harnessPtn n (Hex.GraphIso.Nauty.initialPartition G.toDense).2)) n ⋆
      (CellsAt 4 pl (arrInt (Hex.GraphIso.Nauty.initialPartition G.toDense).1) n ⋆
      (CellsAt 4 po v n ⋆ (NautilAt ⋆ (NausparseAt capD (ptr ws) ⋆ (Zeros (8 * capD) ws ⋆
      (SgAt sg L G.graph ⋆ (SgInitAt pc ⋆
      (Owned 88 sb ⋆ (OS ⋆ R)))))))))))))))))) (by ac_rfl) hm2
  rw [← hsp] at hm4
  -- 0 to 321
  have h1 := pt_nt (top_a os t ra (nautyStack n) sb ws pc M n outf _ hm4 (by rw [hsp]; exact hal)
    hdf hr9 (by omega) hD' hM hn0 hnM) hnt
  refine pt_trans h1 fun os1 d1 ⟨⟨ho1, fv0, fv, fr, p0, p1, p2, p3, p4, p5, p6, p7, p8, hA, hok,
    hrax, hm5⟩, hnt1⟩ => ?_
  subst os1
  -- 321 to 937
  have h2 := pt_nt (top_d os t d1 ra (nautyStack n) sb ws pc po pp M n outf _ _ fv0 fv fr
    p0 p1 p2 p3 p4 p5 p6 p7 p8 hA hok hrax hm5 (by rw [hsp]; exact hal) hr9 hr8 (by omega) hrdx
    hrcx hpp hpc0 hM0 hM hn0 hnM hsort hlt hlast) hnt1
  refine pt_trans h2 fun os2 d2 ⟨⟨ho2, outv, g1, g2, g3, g4, g5, g6, g7, g8, hm6⟩, hnt2⟩ => ?_
  subst os2
  rw [hsp] at g1 hm6
  have hok' := hok
  obtain ⟨_, _, hp1, hp1', _, hp2', _, _, _, _, _, _, _, _, _, _, _, _⟩ := hok
  -- 937 to 473
  have h3 := pt_nt (pae os d2 sp (nautyStack n) outf fr (dynF fv M n) M n p0 p1 p2 p3 p4 p5 p6 p7
    p8 _ _ pp _ hm6 g1 g3 g8 hnt2 hM hn0 hnM hpp hp2' hsort hlt hlast) hnt2
  refine pt_trans h3 fun os3 d3 ⟨⟨ho3, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, aw, haw, hm7⟩,
    hnt3⟩ => ?_
  subst os3
  have hm8 := nb_sep_ac (Q := nautyR.At (b403 M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv) ⋆
      ((frR (sp - 136)).At (fvM (dynF fv M n) M n) ⋆ (CellsAt 4 po v n ⋆
      (Owned 8 (sp - 144) ⋆ ((Kraken.Stack.Reserve 24 (sp - 144) ⋆
        Owned (nautyStack n - 168) (sp - BitVec.ofNat 64 (nautyStack n))) ⋆
      (optR.At (optVals outf fr) ⋆ (SgAt sg L G.graph ⋆ (SgInitAt pc ⋆ (Heap ⋆
      (Owned 88 sb ⋆ (CellsAt 8 (BitVec.ofNat 64 p1) (fun _ => 0) M ⋆
      (CellsAt 8 (BitVec.ofNat 64 p2) (words aw) M ⋆
      (CellsAt 4 pp (arrInt (aePtn n (Hex.GraphIso.Nauty.initialPartition G.toDense).2)) n ⋆
      (CellsAt 4 pl (arrInt (Hex.GraphIso.Nauty.initialPartition G.toDense).1) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p5) (fun _ => 0) n ⋆
      (CellsAt 2 (BitVec.ofNat 64 p6) (fun _ => 0) (n + 2) ⋆
      (CellsAt 2 (BitVec.ofNat 64 p7) (fun _ => 0) (n + 2) ⋆
      (CellsAt 4 (BitVec.ofNat 64 p8) (fun _ => 0) (n + 2) ⋆ (Zeros (8 * capD) ws ⋆
      (NausparseAt capD (ptr ws) ⋆ (NautilAt ⋆ (OS ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
      (CellsAt 8 (BitVec.ofNat 64 p0) (fun _ => 0) (2 * M) ⋆ R)))))))))))))))))))))))))))
    (by unfold mem937 rest403; rw [h168]; ac_rfl) hm7
  have hsp3 : d3.regs.rsp.toBitVec = sp - 136 := by rw [q1]; exact g1
  have hl18 : (fvM (dynF fv M n) M n) .l18 = sg.toInt := by
    simp only [fvM, dynF, setF, reduceCtorEq, ↓reduceIte]; rw [hA.sl.l18, hrdi]
  have hr15 : d3.regs.r15.toBitVec = pc := by rw [q8, g7, hA.aPc, nb_ofInt_ptr]
  -- 473 to 548
  have h4 := fa473 hDB os d3 _ _ _ sp sg po pc L G.graph M (nautyStack n) v outf fr hm8 hsp3
    hal (by rw [q2, g2])
    (by simp [setF, e2bB, e2aB, dynB, chkB, dispB])
    (by simp [setF, e2bB, e2aB, dynB, chkB, dispB]) (by simp [setF, e2bB, e2aB, dynB, chkB, dispB])
    (by simp [setF, e2bB, e2aB, dynB, chkB, dispB]) hl18 q9 q10 (by rw [q7, g6]) hr15
    hn0 hnM hM hD hD' hpo hpc hnt3
  refine pt_trans h4 fun os4 d4 ⟨ho4, r1, r2, r3, r5, hnt4, hm9⟩ => ?_
  subst os4
  have hm10 := nb_sep_ac (Q := Owned 88 sb ⋆ (nautyR.At (setF (setF (b403 M n p0 p1 p2 p3 p4 p5 p6
      p7 p8 sb po outv) .g sg.toInt) .canong pc.toInt) ⋆
      ((frR (sp - 136)).At (setF (fvM (dynF fv M n) M n) .l4c 0) ⋆ (Owned 8 (sp - 144) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p1) (fun _ => 0) M ⋆
        ffQ G sg L pl pp po pc ws capD M p0 p2 p3 p4 p5 p6 p7 p8 sp (nautyStack n) outf fr aw
          OS R)))))
    (by unfold ffQ ffR; rw [h168]; ac_rfl) hm9
  obtain ⟨T, hm11⟩ := (sep_ex (P := fun T => (statsR sb).At T)).1 (sep_mono (fun _ h => fb_stats_owned h) (fun _ h => h) hm10)
  have hm12 : d4.dmem =⋆ nautyR.At (setF (setF (b403 M n p0 p1 p2 p3 p4 p5 p6
      p7 p8 sb po outv) .g sg.toInt) .canong pc.toInt) ⋆
      ((frR (sp - 136)).At (setF (fvM (dynF fv M n) M n) .l4c 0) ⋆ (Owned 8 (sp - 144) ⋆
      ((statsR sb).At T ⋆ (CellsAt 8 (BitVec.ofNat 64 p1) (fun _ => 0) M ⋆
        ffQ G sg L pl pp po pc ws capD M p0 p2 p3 p4 p5 p6 p7 p8 sp (nautyStack n) outf fr aw
          OS R)))) := nb_sep_ac (by ac_rfl) hm11
  have hal' := nb_al144 hal
  -- 548 to 569
  have h5 := pt_nt (pfb os d4 _ _ T _ _ sp sb M n p1 hm12 (by rw [r1]; exact hsp3) hal'
    (by rw [r2, q2, g2]) (by simp [setF, e2bB, e2aB]) (by simp [setF, e2bB, e2aB, dynB, chkB])
    (by simp [setF, e2bB, e2aB, dynB]) (by rw [r5]; exact fa_w32 n) hnt4 hp1' hM0 hM (by omega)) hnt4
  refine pt_weaken h5 fun os5 d5 ⟨⟨ho5, s1, s2, s3, s4, s5, s6, s7, s8, v5, hm13⟩, hnt5⟩ =>
    ⟨ho5, fv, fr, p0, p1, p2, p3, p4, p5, p6, p7, p8, outv, aw, T, v5, hok', haw, ?_,
      ⟨_, setF_self _ _ _⟩, ?_, ?_, s1, s2, ?_, ?_, ?_, s8, hnt5, hm13⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [ffFv, fvM, dynF, setF, reduceCtorEq, ↓reduceIte]
    · rw [hA.sl.ret, hA.ret]
    · rw [hA.sl.aSb, hA.aSb]
    · rw [hA.sl.aWs, hA.aWs]
    · rw [hA.sl.aWsz]; exact hA.aWsz
    · rw [hA.sl.aM]; exact hA.aM
    · rw [hA.sl.aN]; exact hA.aN
    · rw [hA.sl.aPc, hA.aPc]
    · exact hA.sl.rbx
    · exact hA.sl.rbp
    · exact hA.sl.r12
    · exact hA.sl.r13
    · exact hA.sl.r14
    · exact hA.sl.r15
  · simp only [ffFv, fvM, dynF, setF, reduceCtorEq, ↓reduceIte]
    rw [hA.sl.l24, ← setWidth_ofInt32, hA.aWsz]
  · simp only [ffFv, fvM, dynF, setF, reduceCtorEq, ↓reduceIte]
    rw [hA.sl.l30, hA.aWs, nb_ofInt_ptr]
  · rw [s4, r3.2.1, q4, g4]
  · rw [s3, r3.1, q3, g3]
  · rw [s5, r3.2.2.1, q5, g5]

end Track4.Sp.Fn.NautyBody
