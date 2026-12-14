import Track4.Sp.Fn.Harness.MainQ

/-!
# The sparse `main` (chunk 0): from the colour loop to `sparsenauty`'s return

* `o264_split`: `main`'s frame from `0x40`, as the slots `45..101` writes (`P45`), `canong`'s
  `nde`/`nv` slots (`0x90`, `0xa0`), the `statsblk` (`0xe0`) and the 16 spare bytes (`0x138`).
* `K45`: what the colour loop's exit carries to `L4011b8` besides `P45` (the arrays, the frame
  slots `0x0..0x20`, the stack below, the output, the statics, the caller's frame).
* `sgAt_mk`, `sgInit_mk`: the input graph `SgAt` and `canong`'s `SgInitAt` from `M101`.
* `from101`: from `L4011b8` (`addrOf 101`; `to101`'s continuation `K101`) through `lab_ptn` and
  `sn_call` to `sparsenauty`'s return (`addrOf 159`), handing over to a continuation of
  `fin159`'s shape.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Sp.Fn.Harness.Entry
open Track4.SparseDispatch (SgLoc SgAt CanonSgAt SgInitAt NausparseAt SgBounds)
open Track4.Fn.Harness.MainDefs (keyOf maxc)

theorem o264_split (sp : BitVec 64) :
    Owned 264 (sp + 64) = Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 72) ⋆ (Owned 4 (sp + 80) ⋆
      (Owned 4 (sp + 84) ⋆ (Owned 16 (sp + 88) ⋆ (Owned 8 (sp + 104) ⋆ (Owned 16 (sp + 112) ⋆
      (Owned 16 (sp + 128) ⋆ (Owned 8 (sp + 144) ⋆ (Owned 8 (sp + 152) ⋆ (Owned 8 (sp + 160) ⋆
      (Owned 16 (sp + 168) ⋆ (Owned 8 (sp + 184) ⋆ (Owned 16 (sp + 192) ⋆ (Owned 16 (sp + 208) ⋆
      (Owned 88 (sp + 224) ⋆ Owned 16 (sp + 312)))))))))))))))) := by
  rw [show (264 : Nat) = 8 + (8 + (4 + (4 + (16 + (8 + (16 + (16 + (8 + (8 + (8 + (16 + (8 +
      (16 + (16 + (88 + 16))))))))))))))) from rfl]
  repeat rw [Owned.split _ _ _ (by omega)]
  have a1 : sp + 64 + BitVec.ofNat 64 8 = sp + 72 := by bv_omega
  have a2 : sp + 72 + BitVec.ofNat 64 8 = sp + 80 := by bv_omega
  have a3 : sp + 80 + BitVec.ofNat 64 4 = sp + 84 := by bv_omega
  have a4 : sp + 84 + BitVec.ofNat 64 4 = sp + 88 := by bv_omega
  have a5 : sp + 88 + BitVec.ofNat 64 16 = sp + 104 := by bv_omega
  have a6 : sp + 104 + BitVec.ofNat 64 8 = sp + 112 := by bv_omega
  have a7 : sp + 112 + BitVec.ofNat 64 16 = sp + 128 := by bv_omega
  have a8 : sp + 128 + BitVec.ofNat 64 16 = sp + 144 := by bv_omega
  have a9 : sp + 144 + BitVec.ofNat 64 8 = sp + 152 := by bv_omega
  have a10 : sp + 152 + BitVec.ofNat 64 8 = sp + 160 := by bv_omega
  have a11 : sp + 160 + BitVec.ofNat 64 8 = sp + 168 := by bv_omega
  have a12 : sp + 168 + BitVec.ofNat 64 16 = sp + 184 := by bv_omega
  have a13 : sp + 184 + BitVec.ofNat 64 8 = sp + 192 := by bv_omega
  have a14 : sp + 192 + BitVec.ofNat 64 16 = sp + 208 := by bv_omega
  have a15 : sp + 208 + BitVec.ofNat 64 16 = sp + 224 := by bv_omega
  have a16 : sp + 224 + BitVec.ofNat 64 88 = sp + 312 := by bv_omega
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]

theorem zeros_eqT (n : Nat) (a : BitVec 64) : Track4.Zeros n a = Zeros n a := rfl

theorem zeros_owned {n : Nat} {a : BitVec 64} {m : Mem 64} (h : Zeros n a m) : Owned n a m :=
  ⟨_, List.length_replicate .., h⟩

theorem cell8_zeros (a : BitVec 64) : cell 8 a 0 = Zeros 8 a := by
  unfold cell Zeros; rw [toBytes_zero]

theorem ptr_ofNat {p : Nat} (h : p < 2 ^ 64) : ptr (BitVec.ofNat 64 p) = (p : Int) := by
  simp only [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `canong` as `SG_INIT` leaves it, from the slots at `0x90..0xe0`. -/
theorem sgInit_mk {m : Mem 64} {R : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (R + 144) ⋆ (cell 8 (R + 152) 0 ⋆ (Owned 8 (R + 160) ⋆
      (Zeros 16 (R + 168) ⋆ (cell 8 (R + 184) 0 ⋆ (Zeros 16 (R + 192) ⋆
      (Zeros 16 (R + 208) ⋆ F))))))) :
    m =⋆ SgInitAt (R + 144) ⋆ F := by
  have e : Zeros 56 (R + 168) = Zeros 16 (R + 168) ⋆ (Zeros 8 (R + 184) ⋆
      (Zeros 16 (R + 192) ⋆ Zeros 16 (R + 208))) := by
    rw [show (56 : Nat) = 16 + (8 + (16 + 16)) from rfl, zeros_split _ _ _ (by omega),
      zeros_split _ _ _ (by omega), zeros_split _ _ _ (by omega)]
    have a1 : R + 168 + BitVec.ofNat 64 16 = R + 184 := by bv_omega
    have a2 : R + 184 + BitVec.ofNat 64 8 = R + 192 := by bv_omega
    have a3 : R + 192 + BitVec.ofNat 64 16 = R + 208 := by bv_omega
    rw [a1, a2, a3]
  have a4 : R + 144 + 8 = R + 152 := by bv_omega
  have a5 : R + 144 + 16 = R + 160 := by bv_omega
  have a6 : R + 144 + 24 = R + 168 := by bv_omega
  unfold SgInitAt
  rw [zeros_eqT, zeros_eqT, a4, a5, a6, e, ← cell8_zeros, ← cell8_zeros]
  exact sep_eqv (by ac_rfl) h

theorem o32_split (a : BitVec 64) : Owned 32 a = Owned 16 a ⋆ Owned 16 (a + 16) := by
  rw [show (32 : Nat) = 16 + 16 from rfl, Owned.split 16 16 a (by omega)]; rfl

/-- The input graph at `sg = R + 64`, from the slots and arrays `45..101` built. -/
theorem sgAt_mk {n : Nat} (G : Hex.SparseGraph n) (R : BitVec 64) (pv pd pe : Nat)
    {m : Mem 64} {F : Mem 64 → Prop}
    (hb : SgBounds (R + 64) ⟨BitVec.ofNat 64 pv, BitVec.ofNat 64 pd, BitVec.ofNat 64 pe⟩ n
      G.neighbors.size)
    (hpv : pv < 2 ^ 64) (hpd : pd < 2 ^ 64) (hpe : pe < 2 ^ 64)
    (h : m =⋆ cell 8 (R + 64) (G.neighbors.size : Int) ⋆ (cell 8 (R + 72) (pv : Int) ⋆
      (cell 4 (R + 80) (n : Int) ⋆ (Owned 4 (R + 84) ⋆ (cell 8 (R + 88) (pd : Int) ⋆
      (cell 8 (R + 96) (pe : Int) ⋆ (cell 8 (R + 104) 0 ⋆ (Zeros 16 (R + 112) ⋆
      (Zeros 16 (R + 128) ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G n) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G n) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 pe) (ePre G G.neighbors.size) G.neighbors.size ⋆ F)))))))))))) :
    m =⋆ SgAt (R + 64) ⟨BitVec.ofNat 64 pv, BitVec.ofNat 64 pd, BitVec.ofNat 64 pe⟩ G ⋆ F := by
  have ev : CellsAt 8 (BitVec.ofNat 64 pv) (vPre G n) n =
      CellsAt 8 (BitVec.ofNat 64 pv) (fun i => (G.offsets[i]! : Int)) n :=
    CellsAt.congr (fun i hi => by simp [vPre, hi])
  have ed : CellsAt 4 (BitVec.ofNat 64 pd) (dPre G n) n =
      CellsAt 4 (BitVec.ofNat 64 pd)
        (fun i => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)) n :=
    CellsAt.congr (fun i hi => by simp [dPre, hi])
  rw [ev, ed, ePre_full] at h
  have h1 : m =⋆ Zeros 16 (R + 112) ⋆ (Zeros 16 (R + 128) ⋆ (cell 8 (R + 64) (G.neighbors.size : Int) ⋆
      (cell 8 (R + 72) (pv : Int) ⋆
      (cell 4 (R + 80) (n : Int) ⋆ (Owned 4 (R + 84) ⋆ (cell 8 (R + 88) (pd : Int) ⋆
      (cell 8 (R + 96) (pe : Int) ⋆ (cell 8 (R + 104) 0 ⋆
      (CellsAt 8 (BitVec.ofNat 64 pv) (fun i => (G.offsets[i]! : Int)) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd)
        (fun i => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 pe)
        (fun j => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int))
        G.neighbors.size ⋆ F))))))))))) := sep_eqv (by ac_rfl) h
  have h2 := sep_mono (fun _ h => zeros_owned h) (fun _ h => sep_mono (fun _ h => zeros_owned h)
    (fun _ h => h) h) h1
  rw [← sep_assoc, show R + 128 = R + 112 + 16 by bv_omega, ← o32_split] at h2
  rw [← ptr_ofNat hpv, ← ptr_ofNat hpd, ← ptr_ofNat hpe] at h2
  have a1 : R + 64 + 8 = R + 72 := by bv_omega
  have a2 : R + 64 + 16 = R + 80 := by bv_omega
  have a3 : R + 64 + 20 = R + 84 := by bv_omega
  have a4 : R + 64 + 24 = R + 88 := by bv_omega
  have a5 : R + 64 + 32 = R + 96 := by bv_omega
  have a6 : R + 64 + 40 = R + 104 := by bv_omega
  have a7 : R + 64 + 48 = R + 112 := by bv_omega
  unfold SgAt
  simp only [a1, a2, a3, a4, a5, a6, a7]
  refine sep_mono (fun _ h => ⟨hb, h⟩) (fun _ h => h) ?_
  exact sep_eqv (by ac_rfl) h2

/-- What the colour loop's exit carries to `sparsenauty` besides the colour array, `lab`, `ptn`
and `0x1c = n - 1` (`K45`). -/
def K45r (n p4 : Nat) (sp : BitVec 64) (t0 : MachineData) (ra : Int64) (Rc : Mem 64 → Prop)
    (out0 : List (Nat × List UInt8)) : Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆ (Owned 8 sp ⋆ (Owned 4 (sp + 24) ⋆
  (cell 8 (sp + 32) (p4 : Int) ⋆ (Owned 8 (sp + 144) ⋆ (Owned 8 (sp + 160) ⋆
  (Owned 88 (sp + 224) ⋆ (Owned 16 (sp + 312) ⋆
  (Reserve (mainStackS n - 384 - 24) (sp - 8 - BitVec.ofNat 64 24) ⋆
  (OutState out0 [] ⋆ (Stat ⋆ Top sp t0 ra Rc))))))))))

/-- `to101`'s frame `K` from the colour loop's exit. -/
def K45 {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (p1 p2 p3 p4 : Nat) (sp : BitVec 64)
    (t0 : MachineData) (ra : Int64) (Rc : Mem 64 → Prop) (out0 : List (Nat × List UInt8)) :
    Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G.toDense v : Int)) n ⋆
  (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
  (cell 4 (sp + 28) ((n - 1 : Nat) : Int) ⋆ K45r n p4 sp t0 ra Rc out0)))

section Y
attribute [local instance] chunk000_layout

/-- The continuation at `sparsenauty`'s return (`addrOf 159`), in `fin159`'s shape. -/
def Fin159 {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sp : BitVec 64) (t0 : MachineData)
    (ra : Int64) (p2 p4 : Nat) (P : Proc → Prop) : Prop :=
  ∀ (L : SgLoc) (Rj : Mem 64 → Prop) (os : OS) (s : MachineData),
    s.regs.rsp.toBitVec = sp - 16 → s.df = false → s.regs.rbx.toBitVec = BitVec.ofNat 64 p2 →
    TT s →
    (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 16) ⋆ (Owned 8 (sp - 24) ⋆
      (Reserve (sparsenautyStack n) (sp - 24) ⋆ (cell 8 (sp + 32) (p4 : Int) ⋆
      (OptsAt (ptr dummyfileA) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
      SnOut G (sp + 64) L (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (sp + 224) (sp + 144) os.out []
        (Heap ⋆ (Junk ⋆ FWS n sp t0 ra Rj)))))))))) →
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 159⟩, os, none⟩

theorem rot4 {m : Mem 64} {O I Rs H M J A B C D K : Mem 64 → Prop}
    (h : m =⋆ O ⋆ (I ⋆ (Rs ⋆ (H ⋆ (M ⋆ (J ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ K)))))))))) :
    m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ (O ⋆ (I ⋆ (Rs ⋆ (H ⋆ (M ⋆ (J ⋆ K))))))))) := sep_eqv (by ac_rfl) h

set_option maxHeartbeats 20000000 in
/-- From `L4011b8` (`addrOf 101`) to `sparsenauty`'s return: `lab_ptn`, the graph and
`canong` as `sparsenauty` takes them, `sn_call`. -/
theorem from101 {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn0 : 0 < n) (hn : n ≤ 65536)
    (hk : k ≤ 65536) (p1 p2 p3 p4 : Nat) (hb : Blk4 n p1 p2 p3 p4) (hp2a : p2 % 16 = 0)
    (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (hsp47 : sp.toNat + 376 ≤ 2 ^ 47)
    (t0 : MachineData) (ra : Int64) (Rc : Mem 64 → Prop) (out0 : List (Nat × List UInt8))
    (vbx vbp v12 v13 v15 : UInt64) (hvbx : vbx.toBitVec = BitVec.ofNat 64 p2)
    (hvbp : vbp.toBitVec = BitVec.ofNat 64 (maxc G.toDense)) (hv12 : v12.toBitVec = BitVec.ofNat 64 p3)
    (hv13 : v13.toBitVec = BitVec.ofNat 64 (n - 1)) (hv15 : v15.toBitVec = BitVec.ofNat 64 p1)
    (hSN : ∀ {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
      (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64),
      SparsenautyC G sg L pl pp po sb pc outf O R ra)
    {P : Proc → Prop} (hfin : Fin159 G sp t0 ra p2 p4 P) :
    K101 G.graph [] sp (K45 G p1 p2 p3 p4 sp t0 ra Rc out0) vbx vbp v12 v13 v15 out0 P := by
  intro os s I pv pd pe hpv hpd hpe hsp hdf hbx hbp h12 h13 h15 _h14 hout _hll hm htt
  obtain ⟨hp10, hp1, hp20, hp2, hp30, hp3, hp40, hp4⟩ := hb
  unfold K45 at hm
  have hmL := rot4 hm
  clear hm
  rw [← hsp] at hmL
  have hseg := chunk000_eventually' (lab_ptn G p1 p2 p3 _ s hn0 hn hk hdf (by rw [hbp, hvbp])
    (by rw [h15, hv15]) (by rw [hbx, hvbx]) (by rw [h12, hv12]) (by rw [h13, hv13]) hmL)
  rw [← sparseImage_exe] at hseg
  refine lift_tt hseg htt ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, h151, hbx1, h121, h131, hm1⟩ htt1
  simp only at hpc1 hsp1 hdf1 h151 hbx1 h121 h131 hm1 htt1 ⊢
  subst hpc1
  rw [hsp] at hm1
  have hsp1' : s1.regs.rsp.toBitVec = sp := by rw [hsp1, hsp]
  rw [← hout] at hm1
  unfold M101 Rest45 K45r Stat Top at hm1
  have hA : s1.dmem =⋆ cell 8 (sp + 64) (G.graph.neighbors.size : Int) ⋆ (cell 8 (sp + 72) (pv : Int) ⋆
      (cell 4 (sp + 80) (n : Int) ⋆ (Owned 4 (sp + 84) ⋆ (cell 8 (sp + 88) (pd : Int) ⋆
      (cell 8 (sp + 96) (pe : Int) ⋆ (cell 8 (sp + 104) 0 ⋆ (Zeros 16 (sp + 112) ⋆
      (Zeros 16 (sp + 128) ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G.graph n) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G.graph n) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 pe) (ePre G.graph G.graph.neighbors.size) G.graph.neighbors.size ⋆
      (Owned 8 (sp + 144) ⋆ (cell 8 (sp + 152) 0 ⋆ (Owned 8 (sp + 160) ⋆
      (Zeros 16 (sp + 168) ⋆ (cell 8 (sp + 184) 0 ⋆ (Zeros 16 (sp + 192) ⋆
      (Zeros 16 (sp + 208) ⋆
      (cell 4 (sp + 28) ((n - 1 : Nat) : Int) ⋆ (cell 8 (sp + 40) (n : Int) ⋆
      (cell 8 (sp + 48) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 56) (n : Int) ⋆
      (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
      (Reserve 24 (sp - 8) ⋆ (Reserve (mainStackS n - 384 - 24) (sp - 8 - BitVec.ofNat 64 24) ⋆
      (cell 8 (sp + 32) (p4 : Int) ⋆ (optR.At optInit ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
      (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NausparseAt 0 0 ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (Track4.Sp.arrInt (rootPart G).1) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) (Track4.Sp.arrInt (harnessPtn n (rootPart G).2)) n ⋆
      (Owned 88 (sp + 224) ⋆ (OutState os.out [] ⋆ (Heap ⋆
      (Owned 8 (sp - 8) ⋆ (Owned 8 sp ⋆ (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆
      (Owned 8 (sp + 16) ⋆ (Owned 4 (sp + 24) ⋆ (Owned 16 (sp + 312) ⋆
      (Saved (sp + 376) t0 ⋆ (RetCell ra (sp + 376) ⋆ (Rc ⋆ (Junk ⋆ (InState os.stdin I ⋆
      CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G.toDense v : Int)) n)))))))))))))))))))))))))))))))))))))))))))))))) :=
    sep_eqv (by ac_rfl) hm1
  clear hm1
  have hnn : n * n ≤ 65536 * 65536 := Nat.mul_le_mul hn hn
  have hnde := MainDefs.nde_le G.graph
  have hbnds : SgBounds (sp + 64) ⟨BitVec.ofNat 64 pv, BitVec.ofNat 64 pd, BitVec.ofNat 64 pe⟩ n
      G.graph.neighbors.size := by
    refine ⟨hn0, by omega, by omega, by bv_omega, ?_, ?_, ?_⟩ <;>
      simp only [BitVec.toNat_ofNat] <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  generalize hX : (Reserve 24 (sp - 8) ⋆ (Reserve (mainStackS n - 384 - 24) (sp - 8 - BitVec.ofNat 64 24) ⋆
      (cell 8 (sp + 32) (p4 : Int) ⋆ (optR.At optInit ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
      (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NausparseAt 0 0 ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (Track4.Sp.arrInt (rootPart G).1) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) (Track4.Sp.arrInt (harnessPtn n (rootPart G).2)) n ⋆
      (Owned 88 (sp + 224) ⋆ (OutState os.out [] ⋆ (Heap ⋆
      (Owned 8 (sp - 8) ⋆ (Owned 8 sp ⋆ (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆
      (Owned 8 (sp + 16) ⋆ (Owned 4 (sp + 24) ⋆ (Owned 16 (sp + 312) ⋆
      (Saved (sp + 376) t0 ⋆ (RetCell ra (sp + 376) ⋆ (Rc ⋆ (Junk ⋆ (InState os.stdin I ⋆
      CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G.toDense v : Int)) n))))))))))))))))))))))))) = X at hA
  have hB := sgAt_mk G.graph sp pv pd pe hbnds (by omega) (by omega) (by omega) hA
  clear hA
  have hC : s1.dmem =⋆ SgAt (sp + 64) ⟨BitVec.ofNat 64 pv, BitVec.ofNat 64 pd, BitVec.ofNat 64 pe⟩ G.graph ⋆
      (SgInitAt (sp + 144) ⋆ (cell 4 (sp + 28) ((n - 1 : Nat) : Int) ⋆ (cell 8 (sp + 40) (n : Int) ⋆
      (cell 8 (sp + 48) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 56) (n : Int) ⋆
      (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆ X)))))) :=
    sep_mono (fun _ h => h) (fun _ h => sgInit_mk h) hB
  clear hB
  have hD : s1.dmem =⋆ SgAt (sp + 64) ⟨BitVec.ofNat 64 pv, BitVec.ofNat 64 pd, BitVec.ofNat 64 pe⟩ G.graph ⋆
      (SgInitAt (sp + 144) ⋆ (Owned 4 (sp + 28) ⋆ (Owned 8 (sp + 40) ⋆
      (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆
      ((fun m => ∃ v, CellsAt 4 (BitVec.ofNat 64 p4) v n m) ⋆ X)))))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
    sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
    sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
    sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
    sep_mono (fun _ h => owned_of_cell h) (fun _ h =>
    sep_mono (fun _ h => (⟨_, h⟩ : ∃ v, CellsAt 4 (BitVec.ofNat 64 p4) v n _)) (fun _ h => h)
      h) h) h) h) h) h) hC
  clear hC
  subst hX
  have hL := mainStackS_lt hn
  have hL0 : 408 ≤ mainStackS n := by simp only [mainStackS, sparsenautyStack]; omega
  have hlow : Low n sp = Reserve 24 (sp - 8) ⋆
      Reserve (mainStackS n - 384 - 24) (sp - 8 - BitVec.ofNat 64 24) :=
    reserve_cut _ 24 _ (by omega) (by omega)
  have hsn : s1.dmem =⋆ cell 8 (sp + 32) (p4 : Int) ⋆ (Low n sp ⋆ (optR.At optInit ⋆ (DispAt ⋆
      (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NausparseAt 0 0 ⋆
      (SgAt (sp + 64) ⟨BitVec.ofNat 64 pv, BitVec.ofNat 64 pd, BitVec.ofNat 64 pe⟩ G.graph ⋆
      SnTail G (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4) (sp + 144) (sp + 224)
        os.out [] (Heap ⋆ (Owned 8 (sp - 8) ⋆ FWS n sp t0 ra (Rc ⋆ (Junk ⋆ (InState os.stdin I ⋆
          CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G.toDense v : Int)) n))))))))))))) := by
    unfold SnTail FWS
    rw [hlow]
    exact sep_eqv (by ac_rfl) hD
  clear hD
  refine sn_call G hSN sp hal (by omega) _ p2 p3 p4 [] _ os s1 hn0 hn (by omega) hp2 hp3 hp4
    hsp1' hdf1 htt1 hbx1 h121 hsn ?_
  intro os' s' hsp' hdf' hbx' htt' hm'
  rw [snOut_frame] at hm'
  refine hfin ⟨BitVec.ofNat 64 pv, BitVec.ofNat 64 pd, BitVec.ofNat 64 pe⟩
    (Rc ⋆ (Junk ⋆ (InState os.stdin I ⋆
      CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G.toDense v : Int)) n))) os' s' hsp' hdf'
    (by rw [hbx', hbx1]) htt' ?_
  exact sep_eqv (by ac_rfl) hm'

/-- The colour loop's frame `W` (from `C0`). -/
def W45 (n p2 p3 p4 : Nat) (sp : BitVec 64) (t0 : MachineData) (ra : Int64) (Rc : Mem 64 → Prop)
    (out0 : List (Nat × List UInt8)) : Mem 64 → Prop :=
  Heap ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆ (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
  (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆ (Owned 8 sp ⋆ (cell 8 (sp + 16) (n : Int) ⋆
  (Owned 4 (sp + 24) ⋆ (cell 4 (sp + 28) ((n - 1 : Nat) : Int) ⋆ (cell 8 (sp + 32) (p4 : Int) ⋆
  (cell 8 (sp + 40) (n : Int) ⋆ (cell 8 (sp + 48) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 56) (n : Int) ⋆
  (Owned 264 (sp + 64) ⋆ (Low n sp ⋆ (OutState out0 [] ⋆ (Stat ⋆ Top sp t0 ra Rc)))))))))))))))

/-- What `main` must do after `sparsenauty` returns, for every graph (`fin159`'s shape). -/
def FinAll : Prop :=
  ∀ {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sp : BitVec 64) (t0 : MachineData) (ra : Int64)
    (p2 p4 : Nat) (os0 : OS), 0 < n → n ≤ NautyVerified.Statement.maxN → sp.toNat % 16 = 0 →
    t0.regs.rsp.toBitVec = sp + 376 → p2 + 4 * n ≤ 2 ^ 47 → p4 + 4 * n ≤ 2 ^ 47 →
    Fin159 G sp t0 ra p2 p4 (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧ MainPost G ra os0 t0 σ.os σ.m.data)

set_option maxHeartbeats 20000000 in
/-- From the colour loop's entry (`C0`, `addrOf 37`) to `sparsenauty`'s return. -/
theorem from37 {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn0 : 0 < n) (hn : n ≤ 65536)
    (hk : k ≤ 65536)
    (hSN : ∀ {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
      (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64),
      SparsenautyC G sg L pl pp po sb pc outf O R ra)
    (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (hsp47 : sp.toNat + 376 ≤ 2 ^ 47)
    (t0 : MachineData) (ra : Int64) (Rc : Mem 64 → Prop) (out0 : List (Nat × List UInt8))
    {P : Proc → Prop} (hfin : ∀ p2 p4 : Nat, p2 + 4 * n ≤ 2 ^ 47 → p4 + 4 * n ≤ 2 ^ 47 →
      Fin159 G sp t0 ra p2 p4 P)
    (os : OS) (s : MachineData)
    (hc : C0 n (MainDefs.colInts G ++ (MainDefs.degInts G.graph ++ MainDefs.nbrInts G.graph)) sp t0 ra
      Rc out0 os s) (htt : TT s) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 37⟩, os, none⟩ := by
  obtain ⟨p1, p2, p3, p4, I, hb, hp2a, hsp, hdf, h14, h15, hbp, hbx, h12, h13, hout, hll, hm⟩ := hc
  have hb' := hb
  obtain ⟨hp10, hp1, hp20, hp2, hp30, hp3, hp40, hp4⟩ := hb'
  have hcol : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (colPre G.toDense 0) n ⋆
      (cell 8 (sp + 8) ((p1 + 4 * n : Nat) : Int) ⋆ W45 n p2 p3 p4 sp t0 ra Rc out0))) := by
    rw [colPre_zero]; unfold W45; unfold Arr4 Fr1 at hm; exact sep_eqv (by ac_rfl) hm
  clear hm
  have hll' : LinesLeft ((csI G.toDense).drop 0 ++
      (MainDefs.degInts G.graph ++ (MainDefs.nbrInts G.graph ++ []))) I := by
    rw [List.drop_zero, List.append_nil, csI, ← MainDefs.colInts_eq]; exact hll
  refine col_loop G.toDense _ sp p1 _ s.regs.r12 s.regs.r13 s.regs.r15 s.regs.rbx out0 hk hn hp1 hal ?_
    n 0 os s I (by omega) hn0 hout hsp hdf rfl (by rw [hbp]; simp) (by rw [h14]; simp) rfl rfl rfl
    hll' hcol htt
  intro os1 s1 I1 hsp1 hdf1 hbx1 hbp1 h121 h131 h151 hout1 hll1 hm1 htt1
  have hm2 : s1.dmem =⋆ cell 8 (sp + 8) ((p1 + 4 * n : Nat) : Int) ⋆ (Owned 8 (sp - 8) ⋆
      (InState os1.stdin I1 ⋆ (CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G.toDense v : Int)) n ⋆
      W45 n p2 p3 p4 sp t0 ra Rc out0))) := sep_eqv (by ac_rfl) hm1
  clear hm1
  have hm3 := cell_owned hm2
  clear hm2
  have hL := mainStackS_lt hn
  have hL0 : 408 ≤ mainStackS n := by simp only [mainStackS, sparsenautyStack]; omega
  have hlow : Low n sp = Reserve 24 (sp - 8) ⋆
      Reserve (mainStackS n - 384 - 24) (sp - 8 - BitVec.ofNat 64 24) :=
    reserve_cut _ 24 _ (by omega) (by omega)
  unfold W45 at hm3
  rw [hlow, o264_split] at hm3
  have hm4 : s1.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os1.stdin I1 ⋆ (Reserve 24 (sp - 8) ⋆ (Heap ⋆
      (P45 n sp ⋆ K45 G p1 p2 p3 p4 sp t0 ra Rc out0)))) := by
    unfold P45 K45 K45r; exact sep_eqv (by ac_rfl) hm3
  clear hm3
  refine to101 G.graph [] sp (K45 G p1 p2 p3 p4 sp t0 ra Rc out0) s.regs.rbx s1.regs.rbp s.regs.r12
    s.regs.r13 s.regs.r15 out0 hn0 hn hal ?_ os1 s1 I1 hsp1 hdf1 hbx1 rfl h121 h131 h151 hout1 hll1
    hm4 htt1
  exact from101 G hn0 hn hk p1 p2 p3 p4 hb hp2a sp hal hsp47 t0 ra Rc out0 _ _ _ _ _ hbx hbp1 h12 h13
    h15 hSN (hfin p2 p4 hp2 hp4)

set_option maxHeartbeats 8000000 in
/-- **The sparse `main`'s contract**, from `sparsenauty`'s contract (`hSN`) and the output
section after `sparsenauty`'s return (`FinAll`, i.e. `fin159`). -/
theorem main_of_fin
    (hSN : ∀ {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
      (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64),
      SparsenautyC G sg L pl pp po sb pc outf O R ra)
    (hfin : FinAll) : MainContract := by
  intro n k G ins R ra henc hn0 hmax hkmax os t ⟨hpre, hb1, hb2⟩
  have hn : n ≤ 65536 := hmax
  have hk : k ≤ 65536 := hkmax
  rw [show ins = NautyVerified.Statement.sparseInput G from henc, MainDefs.sparseInput_eq] at hpre
  have hal8 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hpre.1.1
  have hL : 376 ≤ mainStackS n := by simp only [mainStackS]; omega
  generalize hT : t.regs.rsp.toBitVec = T at hal8 hb1 hb2
  have hsp : (T - 376).toNat = T.toNat - 376 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
  have hal : (T - 376).toNat % 16 = 0 := by rw [hsp]; omega
  have hspb : (T - 376).toNat + 376 ≤ 2 ^ 47 := by rw [hsp]; omega
  have ht0 : t.regs.rsp.toBitVec = T - 376 + 376 := by rw [hT]; bv_omega
  refine head_seg G _ R ra os t hn0 hn hpre ?_
  intro os1 s1 hz htt1
  rw [hT] at hz
  refine zalloc_seg _ (T - 376) t ra R os.out os1 s1 hn0 hn hal hz htt1 ?_
  intro os2 s2 hc htt2
  exact from37 G hn0 hn hk hSN (T - 376) hal hspb t ra R os.out
    (fun p2 p4 hp2 hp4 => hfin G (T - 376) t ra p2 p4 os hn0 hmax hal ht0 hp2 hp4) os2 s2 hc htt2

end Y

end Track4.Sp.Fn.Harness.Main
