import Track4.Fn.Harness.MainW2

/-!
# `main` (chunk 0): `dense_main_spec : MainContract`

* `S76`: the state at `memset`'s return (`addrOf 76`).
* `from76`: `graph76`, then `from122`, to `main`'s postcondition.
* `to76`: from the colour loop's entry (`C0`) through `col_loop` and `pc61` to `S76`.
* `ins_eq`: `Encodes`' input as `main` reads it.
* `dense_main_spec`: `head_seg`, `zalloc_seg`, `to76` (carrying `RomInv` of `bit[]` with
  `carry_ri`), `from76`. Its only premise is `hNauty : NautyHyp`; the stack bounds come from
  `MainContract`'s precondition, and `es`, `hadj` and the edge bound from `Encodes`.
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

/-- At `memset`'s return (`addrOf 76`), with `ne = |es|` read and the colours stored. -/
def S76 {n k : Nat} (G : Hex.GraphIso.Colored n k) (es : List (Fin n × Fin n)) (sp : BitVec 64)
    (t0 : MachineData) (ra : Int64) (R : Mem 64 → Prop) (M : Nat)
    (out0 : List (Nat × List UInt8)) (os : OS) (s : MachineData) : Prop :=
  ∃ (p1 p2 p3 p4 p5 p6 : Nat) (I : List UInt8), Blk6 n p1 p2 p3 p4 p5 p6 ∧
    s.regs.rsp.toBitVec = sp ∧ s.df = false ∧
    s.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧ s.regs.rbp.toBitVec = BitVec.ofNat 64 p5 ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 (maxc G) ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 p3 ∧
    s.regs.r14.toBitVec = BitVec.ofNat 64 p1 ∧ s.regs.r15.toBitVec = BitVec.ofNat 64 (n - 1) ∧
    os.out = out0 ∧ LinesLeft (edgeIns es) I ∧
    (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆ (cell 4 (sp + 48) (es.length : Int) ⋆
      (Owned 4 (sp + 48 + 4) ⋆ (cell 8 (sp + 56) (es.length : Int) ⋆
      (cell 8 (sp + 32) ((8 * (n * M) : Nat) : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) (n * M) ⋆
      (cell 8 (sp + 64) (M : Int) ⋆ (Owned 8 (sp + 72) ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G v : Int)) n ⋆
      R122 n M sp t0 ra R p2 p3 p4 p6 out0))))))))))

section S
attribute [local instance] chunk000_layout

set_option maxHeartbeats 8000000 in
/-- From `addrOf 76` (`S76`, with `RomInv` of `bit[]`) to `main`'s return: `graph76`, `from122`. -/
theorem from76 {n k : Nat} (G : Hex.GraphIso.Colored n k) (hNauty : NautyHyp) (hn0 : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) (es : List (Fin n × Fin n))
    (hadj : ∀ u v : Fin n, G.graph.adj u v = true ↔ ((u, v) ∈ es ∨ (v, u) ∈ es))
    (hne : es.length < 2 ^ 31)
    (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (hspb : sp.toNat + 232 ≤ 2 ^ 47)
    (t0 : MachineData) (ht0 : t0.regs.rsp.toBitVec = sp + 232) (ra : Int64) (R : Mem 64 → Prop)
    (M : Nat) (hMd : (n - 1) / 64 + 1 = M) (out0 : List (Nat × List UInt8)) (os0 os : OS)
    (s : MachineData) (hS : S76 G es sp t0 ra R M out0 os s) (htt : TT s)
    (hri : RomInv denseImage.romMem mainBitA 512 s) :
    Eventually (Proc.step denseImage)
      (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧ MainPost G ra os0 t0 σ.os σ.m.data)
      ⟨⟨s, chunk000.toExecutable.addrOf 76⟩, os, none⟩ := by
  have hn : n ≤ 65536 := hmax
  obtain ⟨p1, p2, p3, p4, p5, p6, I, hb, hsp, hdf, hbx, hbp, h12, h13, h14, h15, hout, hll, hm⟩ := hS
  have hmx : maxc G < 2 ^ 31 := by have := maxc_lt G hn0; have : k ≤ 65536 := hk; omega
  refine graph76 es sp hal M (n * M) p2 p5 (maxc G) _ s.regs.r13 s.regs.r14 s.regs.r15 out0 os s I
    hn (by omega) (by omega) (Nat.mul_comm n M) hne hmx hsp hdf hbx hbp h12 rfl rfl rfl hout hll hm
    htt hri ?_
  intro os' s' I' hsp' hdf' hbx' hbp' h12' h13' h14' h15' hout' hll' hm' htt' _
  rw [← hout'] at hm'
  exact from122 G hNauty hn0 hmax hk es hadj sp hal hspb t0 ht0 ra R M hMd p1 p2 p3 p4 p5 p6 hb
    os0 os' s' I' hsp' hdf' hbx' hbp' h12' (by rw [h13', h13]) (by rw [h14', h14])
    (by rw [h15', h15]) htt' hm'

set_option maxHeartbeats 16000000 in
/-- From the colour loop's entry (`C0`, `addrOf 53`) to `memset`'s return (`S76`, `addrOf 76`):
`col_loop`, then `pc61`. -/
theorem to76 {n k : Nat} (G : Hex.GraphIso.Colored n k) (hn0 : 0 < n) (hmax : n ≤ maxN)
    (hk : k ≤ maxN) (es : List (Fin n × Fin n)) (hne : es.length < 2 ^ 31) (sp : BitVec 64)
    (hal : sp.toNat % 16 = 0) (t0 : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (out0 : List (Nat × List UInt8)) (os : OS) (s : MachineData)
    (hC : C0 n (csI G ++ (es.length : Int) :: edgeIns es) sp t0 ra R out0 os s) (htt : TT s)
    {P : Proc → Prop}
    (hK : ∀ os' s', S76 G es sp t0 ra R ((n - 1) / 64 + 1) out0 os' s' → TT s' →
      Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 76⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 53⟩, os, none⟩ := by
  have hn : n ≤ 65536 := hmax
  have hk' : k ≤ 65536 := hk
  have hnM := nM_le hn
  obtain ⟨p1, p2, p3, p4, p5, p6, I, hb, hsp, hdf, hbx, hbp, h12, h13, h14, h15, hout, hll, hm⟩ := hC
  have hb' := hb
  obtain ⟨hp10, hp1, hp20, hp2, hp30, hp3, hp40, hp4, hp50, hp5, hp60, hp6⟩ := hb'
  unfold Arr6 Fr1 at hm
  generalize hMd : (n - 1) / 64 + 1 = M at hm hK hnM hp5 hp6
  have hz6 : CellsAt 8 (BitVec.ofNat 64 p6) (fun _ => 0) (n * M) =
      CellsAt 8 (BitVec.ofNat 64 p6) (fun _ => 0) (M * n) := by rw [Nat.mul_comm]
  rw [hz6] at hm
  have h1 : s.dmem =⋆ cell 8 sp (n : Int) ⋆ (Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (fun _ => 0) n ⋆
      (cell 8 (sp + 48) (p2 : Int) ⋆ (cell 8 (sp + 56) (p5 : Int) ⋆
      (cell 8 (sp + 32) ((8 * (n * M) : Nat) : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) (n * M) ⋆
      (cell 8 (sp + 64) (M : Int) ⋆ (Owned 8 (sp + 72) ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
      (CellsAt 8 (BitVec.ofNat 64 p6) (fun _ => 0) (M * n) ⋆
      (Heap ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆
      (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 8 (sp + 24) ((4 * n : Nat) : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆
      (cell 4 (sp + 44) ((n - 1 : Nat) : Int) ⋆ (Owned 88 (sp + 80) ⋆ (Owned 16 (sp + 168) ⋆
      (Low n sp ⋆ (OutState out0 [] ⋆ (Stat ⋆ Top sp t0 ra R)))))))))))))))))))))))) :=
    sep_eqv (by ac_rfl) hm
  clear hm
  have h2 := cell8_lo h1
  clear h1
  have hcol : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (colPre G 0) n ⋆
      (cell 8 (sp + 48) (p2 : Int) ⋆ (cell 8 (sp + 56) (p5 : Int) ⋆
      (cell 8 (sp + 32) ((8 * (n * M) : Nat) : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) (n * M) ⋆
      (cell 8 (sp + 64) (M : Int) ⋆ (Owned 8 (sp + 72) ⋆
      R122 n M sp t0 ra R p2 p3 p4 p6 out0)))))))) := by
    rw [colPre_zero]; unfold R122; exact sep_eqv (by ac_rfl) h2
  clear h2
  have hmx : maxc G < 2 ^ 31 := by have := maxc_lt G hn0; omega
  refine col_loop G _ sp p1 _ s.regs.r13 s.regs.r14 s.regs.r15 out0 hk' hn hp1 hal ?_ n 0 os s I
    (by omega) hn0 hout hsp hdf (by rw [hbx, BitVec.ofNat_add]) (by rw [hbp]; simp)
    (by rw [h12]; simp) rfl rfl rfl (by simpa using hll) hcol htt
  intro os1 s1 I1 hsp1 hdf1 hbx1 hbp1 h131 h141 h151 hout1 hll1 hm1 htt1
  have hm1' : s1.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os1.stdin I1 ⋆
      (cell 8 (sp + 48) (p2 : Int) ⋆ (cell 8 (sp + 56) (p5 : Int) ⋆
      (cell 8 (sp + 32) ((8 * (n * M) : Nat) : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) (n * M) ⋆
      (cell 8 (sp + 64) (M : Int) ⋆ (Owned 8 (sp + 72) ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G v : Int)) n ⋆
      R122 n M sp t0 ra R p2 p3 p4 p6 out0)))))))) :=
    sep_eqv (by ac_rfl) hm1
  clear hm1
  refine pc61 sp hal es.length (edgeIns es) p2 p5 (n * M) (maxc G) _ os1 s1 I1 hne (by omega)
    hp5 (Nat.mul_pos hn0 (by omega)) hp50 hmx hsp1 hdf1 hbp1 hll1
    hm1' htt1 ?_
  intro os2 s2 I2 hsp2 hdf2 hbx2 hbp2 h122 h132 h142 h152 hout2 hll2 hm2 htt2
  subst hMd
  exact hK os2 s2 ⟨p1, p2, p3, p4, p5, p6, I2, hb, hsp2, hdf2, hbx2, hbp2, h122,
    by rw [h132, h131, h13], by rw [h142, h141, h14], by rw [h152, h151, h15],
    hout2.trans hout1, hll2, hm2⟩ htt2

theorem ins_eq {n k : Nat} (G : Hex.GraphIso.Colored n k) (es : List (Fin n × Fin n)) :
    [(n : Int)] ++ (List.finRange n).map (fun v => ((G.coloring.cells.get v).val : Int)) ++
      [(es.length : Int)] ++ es.flatMap (fun e => [(e.1.val : Int), (e.2.val : Int)]) =
    (n : Int) :: (csI G ++ (es.length : Int) :: edgeIns es) := by
  simp only [csI, colours, edgeIns, List.map_map, Function.comp_def,
    List.append_assoc, List.cons_append, List.nil_append]

set_option maxHeartbeats 8000000 in
/-- **`main`'s contract**, from `nauty()`'s contract (`NautyHyp`) alone: the prologue and the
allocations (`head_seg`, `zalloc_seg`), the colour loop and `ne` (`to76`), carrying `RomInv` of
`bit[]` (`carry_ri`), the graph, `densenauty` and the output (`from76`). -/
theorem dense_main_spec (hNauty : NautyHyp) : MainContract := by
  intro n k G ins R ra henc hn0 hmax hkmax os t ⟨hpre, hri, hb1, hb2⟩
  obtain ⟨es, hins, hnd, hasym, hloop, hadj⟩ := henc
  have hn : n ≤ 65536 := hmax
  have hne := edges_lt es hnd hasym hloop hn0 hn
  rw [hins, ins_eq] at hpre
  have hal8 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hpre.1.1
  have hL : 232 ≤ mainStack n := by simp only [mainStack]; omega
  generalize hT : t.regs.rsp.toBitVec = T at hal8 hb1 hb2
  have hsp : (T - 232).toNat = T.toNat - 232 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
  have hal : (T - 232).toNat % 16 = 0 := by rw [hsp]; omega
  have hspb : (T - 232).toNat + 232 ≤ 2 ^ 47 := by rw [hsp]; omega
  have ht0 : t.regs.rsp.toBitVec = T - 232 + 232 := by rw [hT]; bv_omega
  refine carry_ri dense_mainBit_inRom (Q := fun σ => ∃ os' s', σ = ⟨⟨s', chunk000.toExecutable.addrOf 76⟩, os', none⟩ ∧
      S76 G es (T - 232) t ra R ((n - 1) / 64 + 1) os.out os' s' ∧ TT s') ?_ hri ?_
  · refine head_seg G _ R ra os t hn0 hn hpre ?_
    intro os1 s1 hz htt1
    rw [hT] at hz
    refine zalloc_seg _ (T - 232) t ra R os.out os1 s1 hn0 hn hal hz htt1 ?_
    intro os2 s2 hc htt2
    exact to76 G hn0 hmax hkmax es hne (T - 232) hal t ra R os.out os2 s2 hc htt2
      (fun os3 s3 hs htt3 => .done _ ⟨os3, s3, rfl, hs, htt3⟩)
  · rintro σ ⟨os', s', rfl, hs, htt'⟩ hri'
    exact from76 G hNauty hn0 hmax hkmax es hadj hne (T - 232) hal hspb t ht0 ra R _ rfl os.out os
      os' s' hs htt' hri'

end S
end Track4.Fn.Harness.Main

namespace Track4.Fn.Harness.Top
open Track4.Dense NautyVerified.Statement

/-- End-to-end statement for the dense binary, resting only on the `nauty()` contract
`NautyHyp` (which is itself to be discharged by `dense_nauty_spec`). -/
theorem dense_correct_of_nauty (hNauty : Track4.Fn.Harness.Main.NautyHyp) :
    DenseCorrect denseImage denseStackNeed :=
  dense_correct_of_main (Track4.Fn.Harness.Main.dense_main_spec hNauty)

end Track4.Fn.Harness.Top
