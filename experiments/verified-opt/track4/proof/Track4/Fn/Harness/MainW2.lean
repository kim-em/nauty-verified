import Track4.Fn.Harness.MainW1
import Track4.Fn.Harness.MainN

/-!
# `main` (chunk 0): from the built graph (`addrOf 122`) to `main`'s return

* `R122`: the memory carried from the colour loop to `densenauty` (besides the colour array,
  the graph, the input and the slots `0x20`..`0x48`).
* `from122`: `lab_ptn`, then `dn_call` (`GraphAt` from `edgeWords_rows`, `DnTail` from the
  zeroed arrays), then `fin184`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start Track4.Fn.Harness.Entry
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit
open NautyVerified.Statement
open Track4.Search
open NautyVerified.Spec (SetRep)

/-- `main`'s memory from the colour loop to `densenauty`, besides the colour array, the graph,
the input and the slots `0x20`..`0x48`. -/
def R122 (n M : Nat) (sp : BitVec 64) (t0 : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (p2 p3 p4 p6 : Nat) (out : List (Nat × List UInt8)) : Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
  (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆ (CellsAt 8 (BitVec.ofNat 64 p6) (fun _ => 0) (M * n) ⋆
  (Heap ⋆ (cell 4 sp (n : Int) ⋆ (Owned 4 (sp + 4) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆
  (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
  (cell 4 (sp + 44) ((n - 1 : Nat) : Int) ⋆ (Owned 88 (sp + 80) ⋆ (Owned 16 (sp + 168) ⋆
  (Low n sp ⋆ (OutState out [] ⋆ (Stat ⋆ Top sp t0 ra R))))))))))))))))

section F122
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
/-- From `L4011d0` (`addrOf 122`, after the graph is built) to `main`'s return: `lab_ptn`,
`dn_call`, `fin184`. -/
theorem from122 {n k : Nat} (G : Hex.GraphIso.Colored n k) (hNauty : NautyHyp) (hn0 : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) (es : List (Fin n × Fin n))
    (hadj : ∀ u v : Fin n, G.graph.adj u v = true ↔ ((u, v) ∈ es ∨ (v, u) ∈ es))
    (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (hspb : sp.toNat + 232 ≤ 2 ^ 47)
    (t0 : MachineData) (ht0 : t0.regs.rsp.toBitVec = sp + 232) (ra : Int64) (R : Mem 64 → Prop)
    (M : Nat) (hMd : (n - 1) / 64 + 1 = M) (p1 p2 p3 p4 p5 p6 : Nat)
    (hb : Blk6 n p1 p2 p3 p4 p5 p6) (os0 os : OS) (s : MachineData) (I : List UInt8)
    (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2) (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 p5)
    (h12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (maxc G))
    (h13 : s.regs.r13.toBitVec = BitVec.ofNat 64 p3) (h14 : s.regs.r14.toBitVec = BitVec.ofNat 64 p1)
    (h15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (n - 1)) (htt : TT s)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (words (edgeWords M es es.length)) (n * M) ⋆
      (Owned 8 (sp + 32) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 8 (sp + 64) ⋆
      (Owned 8 (sp + 72) ⋆ (CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G v : Int)) n ⋆
      R122 n M sp t0 ra R p2 p3 p4 p6 os.out))))))))) :
    Eventually (Proc.step denseImage)
      (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧ MainPost G ra os0 t0 σ.os σ.m.data)
      ⟨⟨s, chunk000.toExecutable.addrOf 122⟩, os, none⟩ := by
  have hn : n ≤ 65536 := hmax
  have hk' : k ≤ 65536 := hk
  obtain ⟨hp10, hp1, hp20, hp2, hp30, hp3, hp40, hp4, hp50, hp5, hp60, hp6⟩ := hb
  have hnM : n ≤ 64 * M := by omega
  have hM : M ≤ 1024 := by omega
  rw [Nat.mul_comm n ((n - 1) / 64 + 1), hMd] at hp5 hp6
  rw [Nat.mul_comm n M] at hm
  unfold R122 Stat Top at hm
  generalize hOP : optR.At optInit = OP at hm
  generalize hNR : nautyR.At (fun _ => 0) = NR at hm
  generalize hSV : Saved (sp + 232) t0 = SV at hm
  have hm0 : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G v : Int)) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
      (cell 4 (s.regs.rsp.toBitVec + 44) ((n - 1 : Nat) : Int) ⋆
      (Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (words (edgeWords M es es.length)) (M * n) ⋆
      (Owned 8 (sp + 32) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 8 (sp + 64) ⋆
      (Owned 8 (sp + 72) ⋆ (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
      (CellsAt 8 (BitVec.ofNat 64 p6) (fun _ => 0) (M * n) ⋆
      (Heap ⋆ (cell 4 sp (n : Int) ⋆ (Owned 4 (sp + 4) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆
      (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
      (Owned 88 (sp + 80) ⋆ (Owned 16 (sp + 168) ⋆
      (Low n sp ⋆ (OutState os.out [] ⋆ (OP ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (NR ⋆
      (NautilAt ⋆ (NaugraphAt 0 0 ⋆ (RetCell ra (sp + 232) ⋆ (SV ⋆ R)))))))))))))))))))))))))))))))) := by
    rw [hsp]; exact sep_eqv (by ac_rfl) hm
  clear hm
  have hseg := chunk000_eventually' (lab_ptn G p1 p2 p3 _ s hn0 hn hk' hdf h12 h14 hbx h13 h15 hm0)
  rw [← denseImage_exe] at hseg
  refine lift_tt hseg htt ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hbp1, h141, hbx1, h131, hm1⟩ htt1
  simp only at hpc1 hsp1 hdf1 hbp1 h141 hbx1 h131 hm1 htt1 ⊢
  subst hpc1
  have hsp1' : s1.regs.rsp.toBitVec = sp := by rw [hsp1, hsp]
  rw [hsp] at hm1
  have hm2 : s1.dmem =⋆ cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
      (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (Low n sp ⋆ (optR.At optInit ⋆ (DispAt ⋆
      (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NaugraphAt 0 0 ⋆
      (GraphAt (BitVec.ofNat 64 p5) M (edgeWords M es es.length) (Hex.GraphIso.Nauty.rowsOf G) ⋆
      (DnTail G (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4) (BitVec.ofNat 64 p6)
        (sp + 80) M os.out [] (Heap ⋆ FW n sp t0 ra
        (CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G v : Int)) n ⋆ (InState os.stdin I ⋆ R)))))))))))))))) := by
    unfold DnTail GraphAt FW
    rw [hOP, hNR, hSV]
    simp only [sep_exL', sep_exR', sep_pureL', sep_pureR']
    refine ⟨fun _ => 0#64, fun _ => 0, edgeWords_rows G M es hnM hadj, ?_⟩
    rw [← words_zero]
    exact sep_eqv (by ac_rfl) hm1
  clear hm1
  refine dn_call G hNauty sp hal hspb M p2 p3 p4 p5 p6 _ [] _ os s1 hn0 hn hnM hM hp2 hp3 hp4 hp5
    hp60 hp6 hsp1' hdf1 htt1 (by rw [hbp1, hbp]) hbx1 h131 hm2 ?_
  intro os' s' hsp' hdf' hbx' htt' hm'
  subst hMd
  exact fin184 G hn0 hmax sp hal t0 ht0 ra p2 p4 p5 p6 hp2 hp4 hp6 _ _ os0 os' s' hsp' hdf'
    (by rw [hbx', hbx1]) htt' hm'

end F122
end Track4.Fn.Harness.Main
