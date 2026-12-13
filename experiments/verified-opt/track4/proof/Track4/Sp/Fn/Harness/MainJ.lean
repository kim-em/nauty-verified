import Track4.Sp.Fn.Harness.MainI
import Track4.Sp.Fn.Harness.MainD

/-!
# The sparse `main` (chunk 0): from the colour loop's exit to `L4011b8` (idx 45..101)

`to101`: `SG_INIT`, the `v`/`d` allocations, the degree loop, `nde`, the `e` allocation and the
edge loop, in the process: from `addrOf 45` (`P45`'s slots owned) to `addrOf 101` with the graph's
three arrays built (`M101`).

* `from84`: from the degree loop's exit (`addrOf 84`) to `addrOf 101` (both `nde = 0` and
  `0 < nde` paths).
* `to84`: from `addrOf 45` into the degree loop.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN

/-! ## Helpers -/

/-- The low half of an 8-byte cell holding `v` is a 4-byte cell holding `v`. -/
theorem c8_c4 {m : Mem 64} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ cell 8 a v ⋆ F) : m =⋆ cell 4 a v ⋆ (Owned 4 (a + 4) ⋆ F) := by
  have e : cell 8 a v = cell 4 a v ⋆ Eq (((Int.toBytes 8 v).drop 4).At (a + 4)) := by
    unfold cell
    conv => lhs; rw [← List.take_append_drop 4 (Int.toBytes 8 v)]
    rw [eqAt_append _ _ _ (by simp [Int.toBytes_length]),
      show (Int.toBytes 8 v).take 4 = Int.toBytes 4 v by simp only [Int.toBytes, List.take],
      Int.toBytes_length]
    rfl
  rw [e, sep_assoc] at h
  exact sep_mono (fun _ h => h) (fun _ h' => sep_mono
    (fun _ h => ⟨_, by simp [Int.toBytes_length], h⟩) (fun _ h => h) h') h

/-- A 4-byte cell and the next 4 bytes, owned: 8 bytes owned. -/
theorem c4_o8 {m : Mem 64} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ cell 4 a v ⋆ (Owned 4 (a + 4) ⋆ F)) : m =⋆ Owned 8 a ⋆ F := by
  rw [show (8 : Nat) = 4 + 4 from rfl, Owned.split 4 4 a (by omega), sep_assoc]
  exact sep_mono (fun _ h => ⟨_, Int.toBytes_length 4 v, h⟩) (fun _ h => h) h

theorem c4_o8' {m : Mem 64} {a b : BitVec 64} {v : Int} {F : Mem 64 → Prop} (hb : b = a + 4)
    (h : m =⋆ cell 4 a v ⋆ (Owned 4 b ⋆ F)) : m =⋆ Owned 8 a ⋆ F := by
  subst hb; exact c4_o8 h

/-- Sixteen zero bytes: two owned 8-byte slots. -/
theorem z16_o8 {m : Mem 64} {a : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Zeros 16 a ⋆ F) : m =⋆ Owned 8 a ⋆ (Owned 8 (a + 8) ⋆ F) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, zeros_split 8 8 a (by omega), sep_assoc] at h
  exact sep_mono (fun _ h => ⟨_, List.length_replicate .., h⟩)
    (fun _ h' => sep_mono (fun _ h => ⟨_, List.length_replicate .., h⟩) (fun _ h => h) h') h

theorem dPre_zero {n : Nat} (G : Hex.SparseGraph n) : dPre G 0 = fun _ => 0 := by
  funext v; simp [dPre]

theorem vPre_zero {n : Nat} (G : Hex.SparseGraph n) : vPre G 0 = fun _ => 0 := by
  funext v; simp [vPre]

theorem mv2 {m : Mem 64} {A B C D E X : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ X))))) :
    m =⋆ A ⋆ (D ⋆ (E ⋆ (B ⋆ (C ⋆ X)))) := sep_eqv (by ac_rfl) h

theorem junk_front {m : Mem 64} {A B : Mem 64 → Prop} (h : m =⋆ A ⋆ B) : m =⋆ Junk ⋆ B :=
  sep_mono (fun _ _ => trivial) (fun _ h => h) h

/-! ## The frame pieces -/

/-- The slots of `main`'s frame `45..101` writes, owned (at the colour loop's exit). -/
def P45 (n : Nat) (R : BitVec 64) : Mem 64 → Prop :=
  Owned 8 (R + 8) ⋆ (cell 8 (R + 16) (n : Int) ⋆ (cell 8 (R + 40) (n : Int) ⋆
  (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆ (cell 8 (R + 56) (n : Int) ⋆ (Owned 8 (R + 64) ⋆
  (Owned 8 (R + 72) ⋆ (Owned 4 (R + 80) ⋆ (Owned 4 (R + 84) ⋆ (Owned 16 (R + 88) ⋆
  (Owned 8 (R + 104) ⋆ (Owned 16 (R + 112) ⋆ (Owned 16 (R + 128) ⋆ (Owned 8 (R + 152) ⋆
  (Owned 16 (R + 168) ⋆ (Owned 8 (R + 184) ⋆ (Owned 16 (R + 192) ⋆
  Owned 16 (R + 208)))))))))))))))))

/-- What `SG_INIT` leaves that nothing in `45..101` touches again: `sg.nv`, `sg.w`, `sg`'s
lengths, `canong`'s zeroed fields, and `0x28 = n`, `sg`'s pad. -/
def Rest45 (n : Nat) (R : BitVec 64) : Mem 64 → Prop :=
  cell 8 (R + 40) (n : Int) ⋆ (Zeros 16 (R + 112) ⋆ (Zeros 16 (R + 128) ⋆ (Zeros 16 (R + 168) ⋆
  (Zeros 16 (R + 192) ⋆ (Zeros 16 (R + 208) ⋆ (cell 8 (R + 104) 0 ⋆ (cell 8 (R + 152) 0 ⋆
  (cell 8 (R + 184) 0 ⋆ (cell 4 (R + 80) (n : Int) ⋆ Owned 4 (R + 84))))))))))

/-- The frame slots and the graph's arrays at `L4011b8` (`addrOf 101`). -/
def M101 {n : Nat} (G : Hex.SparseGraph n) (R : BitVec 64) (pv pd pe : Nat) : Mem 64 → Prop :=
  cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆ (Owned 8 (R + 16) ⋆
  (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆ (cell 8 (R + 56) (n : Int) ⋆
  (cell 8 (R + 64) (G.neighbors.size : Int) ⋆ (cell 8 (R + 72) (pv : Int) ⋆
  (cell 8 (R + 88) (pd : Int) ⋆ (cell 8 (R + 96) (pe : Int) ⋆
  (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G n) n ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G n) n ⋆
  (CellsAt 4 (BitVec.ofNat 64 pe) (ePre G G.neighbors.size) G.neighbors.size ⋆
  Rest45 n R))))))))))

theorem post45 {m : Mem 64} {n : Nat} {R : BitVec 64} {Ret Rs H I O20 O8 c48 c56 O64 K : Mem 64 → Prop}
    (h : m =⋆ Ret ⋆ (cell 8 (R + 40) (n : Int) ⋆ (cell 4 (R + 16) (n : Int) ⋆
      (Zeros 16 (R + 88) ⋆ (Zeros 16 (R + 112) ⋆ (Zeros 16 (R + 128) ⋆ (Zeros 16 (R + 168) ⋆
      (Zeros 16 (R + 192) ⋆ (Zeros 16 (R + 208) ⋆ (cell 8 (R + 72) 0 ⋆ (cell 8 (R + 104) 0 ⋆
      (cell 8 (R + 152) 0 ⋆ (cell 8 (R + 184) 0 ⋆ (cell 4 (R + 80) (n : Int) ⋆
      (Rs ⋆ (H ⋆ (I ⋆ (O20 ⋆ (O8 ⋆ (c48 ⋆ (c56 ⋆ (O64 ⋆ (Owned 4 (R + 84) ⋆ K))))))))))))))))))))))) :
    m =⋆ Ret ⋆ (Rs ⋆ (H ⋆ (cell 4 (R + 16) (n : Int) ⋆ (cell 8 (R + 72) 0 ⋆ (Zeros 16 (R + 88) ⋆
      (I ⋆ (O20 ⋆ (O8 ⋆ (c48 ⋆ (c56 ⋆ (O64 ⋆ (Rest45 n R ⋆ K)))))))))))) := by
  unfold Rest45; exact sep_eqv (by ac_rfl) h

theorem p45_pre {m : Mem 64} {n : Nat} {R : BitVec 64} {O I Rs H K : Mem 64 → Prop}
    (h : m =⋆ O ⋆ (I ⋆ (Rs ⋆ (H ⋆ (P45 n R ⋆ K))))) :
    m =⋆ cell 8 (R + 40) (n : Int) ⋆ (cell 4 (R + 16) (n : Int) ⋆
      (Owned 16 (R + 88) ⋆ (Owned 16 (R + 112) ⋆ (Owned 16 (R + 128) ⋆ (Owned 16 (R + 168) ⋆
      (Owned 16 (R + 192) ⋆ (Owned 16 (R + 208) ⋆ (Owned 8 (R + 72) ⋆ (Owned 8 (R + 104) ⋆
      (Owned 8 (R + 152) ⋆ (Owned 8 (R + 184) ⋆ (Owned 4 (R + 80) ⋆ (O ⋆
      (Rs ⋆ (H ⋆ (I ⋆ (Owned 4 (R + 20) ⋆ (Owned 8 (R + 8) ⋆
      (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆ (cell 8 (R + 56) (n : Int) ⋆ (Owned 8 (R + 64) ⋆
      (Owned 4 (R + 84) ⋆ K)))))))))))))))))))))) := by
  unfold P45 at h
  have h1 : m =⋆ cell 8 (R + 16) (n : Int) ⋆ (O ⋆ (I ⋆ (Rs ⋆ (H ⋆ (Owned 8 (R + 8) ⋆
      (cell 8 (R + 40) (n : Int) ⋆
      (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆ (cell 8 (R + 56) (n : Int) ⋆ (Owned 8 (R + 64) ⋆
      (Owned 8 (R + 72) ⋆ (Owned 4 (R + 80) ⋆ (Owned 4 (R + 84) ⋆ (Owned 16 (R + 88) ⋆
      (Owned 8 (R + 104) ⋆ (Owned 16 (R + 112) ⋆ (Owned 16 (R + 128) ⋆ (Owned 8 (R + 152) ⋆
      (Owned 16 (R + 168) ⋆ (Owned 8 (R + 184) ⋆ (Owned 16 (R + 192) ⋆
      (Owned 16 (R + 208) ⋆ K))))))))))))))))))))) := sep_eqv (by ac_rfl) h
  have h2 := c8_c4 h1
  rw [show R + 16 + 4 = R + 20 by bv_omega] at h2
  exact sep_eqv (by ac_rfl) h2

section J
attribute [local instance] chunk000_layout

/-- The continuation at `L4011b8` (`addrOf 101`). -/
def K101 {n : Nat} (G : Hex.SparseGraph n) (rest : List Int) (R : BitVec 64) (K : Mem 64 → Prop)
    (vbx vbp v12 v13 v15 : UInt64) (out0 : List (Nat × List UInt8)) (P : Proc → Prop) : Prop :=
  ∀ (os' : OS) (s' : MachineData) (I' : List UInt8) (pv pd pe : Nat),
    pv + 8 * n ≤ 2 ^ 47 → pd + 4 * n ≤ 2 ^ 47 → pe + 4 * G.neighbors.size ≤ 2 ^ 47 →
    s'.regs.rsp.toBitVec = R → s'.df = false → s'.regs.rbx = vbx → s'.regs.rbp = vbp →
    s'.regs.r12 = v12 → s'.regs.r13 = v13 → s'.regs.r15 = v15 →
    s'.regs.r14.toBitVec = BitVec.ofNat 64 G.neighbors.size → os'.out = out0 →
    LinesLeft rest I' →
    (s'.dmem =⋆ Owned 8 (R - 8) ⋆ (InState os'.stdin I' ⋆ (Reserve 24 (R - 8) ⋆ (Heap ⋆
      (M101 G R pv pd pe ⋆ (Junk ⋆ K)))))) → TT s' →
    Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 101⟩, os', none⟩

set_option maxHeartbeats 16000000 in
/-- From the degree loop's exit (`addrOf 84`) to `L4011b8` (`addrOf 101`): `nde`, the `e`
allocation (`nauty_zalloc(4)` when `nde = 0`), the edge loop. -/
theorem from84 {n : Nat} (G : Hex.SparseGraph n) (rest : List Int) (R : BitVec 64)
    (K : Mem 64 → Prop) (vbx vbp v12 v13 v15 : UInt64) (out0 : List (Nat × List UInt8))
    {P : Proc → Prop} (hn0 : 0 < n) (hn : n ≤ 65536) (hal : R.toNat % 16 = 0) (pv pd : Nat)
    (hpv : pv + 8 * n ≤ 2 ^ 47) (hpd : pd + 4 * n ≤ 2 ^ 47)
    (hk : K101 G rest R K vbx vbp v12 v13 v15 out0 P)
    (os : OS) (s : MachineData) (I : List UInt8) (hsp : s.regs.rsp.toBitVec = R)
    (hdf : s.df = false) (hbx : s.regs.rbx = vbx) (hbp : s.regs.rbp = vbp) (h12 : s.regs.r12 = v12)
    (h13 : s.regs.r13 = v13) (h15 : s.regs.r15 = v15)
    (h14 : s.regs.r14.toBitVec = BitVec.ofNat 64 G.neighbors.size) (hout : os.out = out0)
    (hll : LinesLeft (MainDefs.nbrInts G ++ rest) I)
    (hm : s.dmem =⋆ Owned 8 (R - 8) ⋆ (InState os.stdin I ⋆ (DL G pd pv R n ⋆
      (Reserve 24 (R - 8) ⋆ (Heap ⋆ (cell 8 (R + 56) (n : Int) ⋆
      (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆ (Owned 8 (R + 96) ⋆ (Owned 8 (R + 64) ⋆
      (Rest45 n R ⋆ K)))))))))) (htt : TT s) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 84⟩, os, none⟩ := by
  have hnde := MainDefs.nde_le G
  have hnn : n * n ≤ 65536 * 65536 := Nat.mul_le_mul hn hn
  unfold DL at hm
  by_cases hz : G.neighbors.size = 0
  · -- `nde = 0`: `nauty_zalloc(4)`
    have hnb : MainDefs.nbrInts G = [] :=
      List.eq_nil_of_length_eq_zero (by rw [MainDefs.nbrInts_length, hz])
    rw [hnb, List.nil_append] at hll
    have hm0 : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 64) ⋆ (Owned 8 (R - 8) ⋆
        (Reserve 24 (R - 8) ⋆ (Heap ⋆ (Owned 8 (R + 96) ⋆ (InState os.stdin I ⋆
        (Owned 8 (R + 16) ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G n) n ⋆
        (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G n) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
        (cell 8 (R + 72) (pv : Int) ⋆ (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆
        (cell 8 (R + 56) (n : Int) ⋆ (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆
        (Rest45 n R ⋆ K)))))))))))))) := by
      rw [hsp]; exact sep_eqv (by ac_rfl) hm
    refine lift_tt (by
      rw [sparseImage_exe]
      exact chunk000_eventually' (i84z_seg s _ (by rw [h14, hz]) hm0)) htt ?_
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hbx1, hbp1, h121, h131, h141, h151, hm1⟩ htt1
    simp only at hpc1 hsp1 hdf1 hbx1 hbp1 h121 h131 h141 h151 hm1 htt1
    subst hpc1
    rw [hsp] at hm1
    have hm2 : s1.dmem =⋆ Owned 8 (s1.regs.rsp.toBitVec - 8) ⋆ (Reserve 24 (R - 8) ⋆ (Heap ⋆
        (cell 8 (R + 64) ((0 : Nat) : Int) ⋆ (Owned 8 (R + 96) ⋆ (InState os.stdin I ⋆
        (Owned 8 (R + 16) ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G n) n ⋆
        (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G n) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
        (cell 8 (R + 72) (pv : Int) ⋆ (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆
        (cell 8 (R + 56) (n : Int) ⋆ (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆
        (Rest45 n R ⋆ K)))))))))))))) := by
      rw [hsp1, hsp]; exact sep_eqv (by ac_rfl) hm1
    refine zcall 4 1 (cell 8 (R + 64) ((0 : Nat) : Int) ⋆ (Owned 8 (R + 96) ⋆
        (InState os.stdin I ⋆
        (Owned 8 (R + 16) ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G n) n ⋆
        (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G n) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
        (cell 8 (R + 72) (pv : Int) ⋆ (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆
        (cell 8 (R + 56) (n : Int) ⋆ (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆
        (Rest45 n R ⋆ K))))))))))))
      (fun d => d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
        d.regs.r13 = s.regs.r13 ∧ d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15)
      hal (by omega) htt1 c0_z249 (by
        rw [sparseImage_exe]
        exact eventually_weaken _ _ _ _
          (fun st ⟨hpc, hrsp, hdf', hrdi, h1, h2, h3, h4, h5, h6, hm'⟩ =>
            ⟨hpc, by rw [hrsp, hsp1, hsp], by rw [hdf', hdf1, hdf], hrdi,
              ⟨by rw [h1, hbx1], by rw [h2, hbp1], by rw [h3, h121], by rw [h4, h131],
                by rw [h5, h141], by rw [h6, h151]⟩,
              by rw [hsp1, hsp] at hm'; exact hm'⟩)
          (chunk000_eventually' (i246_seg s1 _ hm2))) ?_
    rintro d2 s2 pe ⟨q1, q2, q3, q4, q5, q6⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hsp2 hdf2 hrax2 hpe0 -
      hpe hm3 htt2
    have hm4 : s2.dmem =⋆ Owned 8 (s2.regs.rsp.toBitVec + 96) ⋆ (Owned 8 (R - 8) ⋆
        (Reserve 24 (R - 8) ⋆ (Heap ⋆ (CellsAt 4 (BitVec.ofNat 64 pe) (fun _ => 0) 1 ⋆
        (cell 8 (R + 64) ((0 : Nat) : Int) ⋆ (InState os.stdin I ⋆
        (Owned 8 (R + 16) ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G n) n ⋆
        (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G n) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
        (cell 8 (R + 72) (pv : Int) ⋆ (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆
        (cell 8 (R + 56) (n : Int) ⋆ (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆
        (Rest45 n R ⋆ K))))))))))))))) := by
      rw [hsp2]; exact sep_eqv (by ac_rfl) hm3
    refine lift_tt (by
      rw [sparseImage_exe]
      exact chunk000_eventually' (i249_seg s2 pe _ (by omega) hrax2 hm4)) htt2 ?_
    rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, hbx3, hbp3, h123, h133, h143, h153, hm5⟩ htt3
    simp only at hpc3 hsp3 hdf3 hbx3 hbp3 h123 h133 h143 h153 hm5 htt3
    subst hpc3
    rw [hsp2] at hm5
    refine hk os s3 I pv pd pe hpv hpd (by rw [hz]; omega) (by rw [hsp3, hsp2]) (by rw [hdf3, hdf2])
      (by rw [hbx3, sbx, q1, hbx]) (by rw [hbp3, sbp, q2, hbp]) (by rw [h123, s12, q3, h12])
      (by rw [h133, s13, q4, h13]) (by rw [h153, s15, q6, h15])
      (by rw [h143, s14, q5, h14]) hout hll ?_ htt3
    have e0 : CellsAt 4 (BitVec.ofNat 64 pe) (ePre G G.neighbors.size) G.neighbors.size = emp := by
      rw [hz]; rfl
    have e1 : cell 8 (R + 64) ((0 : Nat) : Int) = cell 8 (R + 64) (G.neighbors.size : Int) := by
      rw [hz]
    unfold M101
    rw [e0, ← e1]
    have hj := junk_front (pull4 hm5)
    simp only [emp_sep]
    exact sep_eqv (by ac_rfl) hj
  · -- `0 < nde`: `nauty_zalloc(4 nde)` and the edge loop
    have hm0 : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 64) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
        (Reserve 24 (R - 8) ⋆ (Heap ⋆ (Owned 8 (R + 96) ⋆ (InState os.stdin I ⋆
        (Owned 8 (R + 16) ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G n) n ⋆
        (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G n) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
        (cell 8 (R + 72) (pv : Int) ⋆ (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆
        (cell 8 (R + 56) (n : Int) ⋆ (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆
        (Rest45 n R ⋆ K)))))))))))))) := by
      rw [hsp]; exact sep_eqv (by ac_rfl) hm
    refine zcall 4 G.neighbors.size (Owned 8 (R + 96) ⋆ (InState os.stdin I ⋆
        (Owned 8 (R + 16) ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G n) n ⋆
        (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G n) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
        (cell 8 (R + 72) (pv : Int) ⋆ (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆
        (cell 8 (R + 56) (n : Int) ⋆ (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆
        (Rest45 n R ⋆ K)))))))))) ⋆ cell 8 (R + 64) (G.neighbors.size : Int))
      (fun d => d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
        d.regs.r13 = s.regs.r13 ∧ d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15)
      hal (by omega) htt c0_z89 (by
        rw [sparseImage_exe]
        exact eventually_weaken _ _ _ _
          (fun st ⟨hpc, hrsp, hdf', hrdi, h1, h2, h3, h4, h5, h6, hm'⟩ =>
            ⟨hpc, by rw [hrsp, hsp], by rw [hdf', hdf], hrdi, ⟨h1, h2, h3, h4, h5, h6⟩,
              by rw [hsp] at hm'; exact sep_eqv (by ac_rfl) hm'⟩)
          (chunk000_eventually' (i84p_seg s G.neighbors.size _ (by omega) (by omega) h14 hm0))) ?_
    rintro d2 s2 pe ⟨q1, q2, q3, q4, q5, q6⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hsp2 hdf2 hrax2 hpe0 -
      hpe hm3 htt2
    have hm4 : s2.dmem =⋆ Owned 8 (s2.regs.rsp.toBitVec + 96) ⋆ (Owned 8 (R - 8) ⋆
        (InState os.stdin I ⋆ (Owned 8 (R + 16) ⋆
        (CellsAt 4 (BitVec.ofNat 64 pe) (fun _ => 0) G.neighbors.size ⋆ (Reserve 24 (R - 8) ⋆ (Heap ⋆
        (cell 8 (R + 64) (G.neighbors.size : Int) ⋆
        (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G n) n ⋆
        (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G n) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
        (cell 8 (R + 72) (pv : Int) ⋆ (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆
        (cell 8 (R + 56) (n : Int) ⋆ (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆
        (Rest45 n R ⋆ K))))))))))))))) := by
      rw [hsp2]; exact sep_eqv (by ac_rfl) hm3
    refine lift_tt (by
      rw [sparseImage_exe]
      exact chunk000_eventually' (i89_seg s2 pe _ (by omega) hrax2 hm4)) htt2 ?_
    rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, hdx3, hbx3, hbp3, h123, h133, h143, h153, hm5⟩ htt3
    simp only at hpc3 hsp3 hdf3 hdx3 hbx3 hbp3 h123 h133 h143 h153 hm5 htt3
    subst hpc3
    rw [hsp2] at hm5
    have hm6 : s3.dmem =⋆ Owned 8 (R - 8) ⋆ (InState os.stdin I ⋆ (EL G pe R 0 ⋆
        (Reserve 24 (R - 8) ⋆ (Heap ⋆
        (cell 8 (R + 64) (G.neighbors.size : Int) ⋆
        (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G n) n ⋆
        (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G n) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
        (cell 8 (R + 72) (pv : Int) ⋆ (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆
        (cell 8 (R + 56) (n : Int) ⋆ (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆
        (Rest45 n R ⋆ K))))))))))))) := by
      unfold EL; rw [ePre_zero]; exact sep_eqv (by ac_rfl) hm5
    refine edge_loop G rest R pe _ vbx vbp v12 v13 s.regs.r14 v15 out0 hn (by omega) hpe hal h14
      (fun os' s' I' a1 a2 a3 a4 a5 a6 a7 a8 hout' hll' hm' htt' =>
        hk os' s' I' pv pd pe hpv hpd hpe a1 a2 a3 a4 a5 a6 a8 (by rw [a7]; exact h14) hout'
          hll' (by
            have hj := sep_junk hm'
            unfold EL at hj; unfold M101
            exact sep_eqv (by ac_rfl) hj) htt')
      _ 0 os s3 I rfl (by omega) hout (by rw [hsp3, hsp2]) (by rw [hdf3, hdf2])
      (by rw [hbx3, sbx, q1, hbx]) (by rw [hbp3, sbp, q2, hbp]) (by rw [h123, s12, q3, h12])
      (by rw [h133, s13, q4, h13]) (by rw [h143, s14, q5]) (by rw [h153, s15, q6, h15])
      hdx3 (by rw [List.drop_zero]; exact hll) hm6 htt3

set_option maxHeartbeats 16000000 in
/-- From the colour loop's exit (`addrOf 45`) to `L4011b8` (`addrOf 101`): `SG_INIT`,
`v = nauty_zalloc(8 n)`, `d = nauty_zalloc(4 n)`, the degree loop, then `from84`. -/
theorem to101 {n : Nat} (G : Hex.SparseGraph n) (rest : List Int) (R : BitVec 64)
    (K : Mem 64 → Prop) (vbx vbp v12 v13 v15 : UInt64) (out0 : List (Nat × List UInt8))
    {P : Proc → Prop} (hn0 : 0 < n) (hn : n ≤ 65536) (hal : R.toNat % 16 = 0)
    (hk : K101 G rest R K vbx vbp v12 v13 v15 out0 P)
    (os : OS) (s : MachineData) (I : List UInt8) (hsp : s.regs.rsp.toBitVec = R)
    (hdf : s.df = false) (hbx : s.regs.rbx = vbx) (hbp : s.regs.rbp = vbp) (h12 : s.regs.r12 = v12)
    (h13 : s.regs.r13 = v13) (h15 : s.regs.r15 = v15) (hout : os.out = out0)
    (hll : LinesLeft (MainDefs.degInts G ++ (MainDefs.nbrInts G ++ rest)) I)
    (hm : s.dmem =⋆ Owned 8 (R - 8) ⋆ (InState os.stdin I ⋆ (Reserve 24 (R - 8) ⋆ (Heap ⋆
      (P45 n R ⋆ K))))) (htt : TT s) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 45⟩, os, none⟩ := by
  have hA := p45_pre hm
  rw [← hsp] at hA
  -- `v = nauty_zalloc(8 n)`
  refine zcall 8 n (cell 4 (R + 16) (n : Int) ⋆ (cell 8 (R + 72) 0 ⋆ (Zeros 16 (R + 88) ⋆
      (InState os.stdin I ⋆ (Owned 4 (R + 20) ⋆ (Owned 8 (R + 8) ⋆
      (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆ (cell 8 (R + 56) (n : Int) ⋆ (Owned 8 (R + 64) ⋆
      (Rest45 n R ⋆ K))))))))))
    (fun d => d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
      d.regs.r13 = s.regs.r13 ∧ d.regs.r14.toBitVec = 0#64 ∧ d.regs.r15 = s.regs.r15)
    hal (by omega) htt c0_z62 (by
      rw [sparseImage_exe]
      exact eventually_weaken _ _ _ _
        (fun st ⟨hpc, hrsp, hdf', hrdi, h14', h1, h2, h3, h4, h6, hm'⟩ =>
          ⟨hpc, by rw [hrsp, hsp], by rw [hdf', hdf], hrdi, ⟨h1, h2, h3, h4, h14', h6⟩,
            by rw [hsp] at hm'; exact post45 hm'⟩)
        (chunk000_eventually' (g45_seg s n _ hn (by rw [hsp]; exact hal) hA))) ?_
  rintro d1 s1 pv ⟨q1, q2, q3, q4, q5, q6⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hsp1 hdf1 hrax1 hpv0 -
    hpv hm1 htt1
  have hB : s1.dmem =⋆ cell 8 (s1.regs.rsp.toBitVec + 48) ((4 * n : Nat) : Int) ⋆
      (cell 8 (s1.regs.rsp.toBitVec + 72) 0 ⋆ (Owned 8 (s1.regs.rsp.toBitVec - 8) ⋆
      (Reserve 24 (R - 8) ⋆ (Heap ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) (fun _ => 0) n ⋆
      (cell 4 (R + 16) (n : Int) ⋆ (Zeros 16 (R + 88) ⋆
      (InState os.stdin I ⋆ (Owned 4 (R + 20) ⋆ (Owned 8 (R + 8) ⋆
      (cell 8 (R + 56) (n : Int) ⋆ (Owned 8 (R + 64) ⋆ (Rest45 n R ⋆ K))))))))))))) := by
    rw [hsp1]; exact sep_eqv (by ac_rfl) hm1
  -- `d = nauty_zalloc(4 n)`
  refine zcall 4 n (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆ (cell 8 (R + 72) (pv : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 pv) (fun _ => 0) n ⋆
      (cell 4 (R + 16) (n : Int) ⋆ (Zeros 16 (R + 88) ⋆
      (InState os.stdin I ⋆ (Owned 4 (R + 20) ⋆ (Owned 8 (R + 8) ⋆
      (cell 8 (R + 56) (n : Int) ⋆ (Owned 8 (R + 64) ⋆ (Rest45 n R ⋆ K)))))))))))
    (fun d => d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
      d.regs.r13 = s.regs.r13 ∧ d.regs.r14.toBitVec = 0#64 ∧ d.regs.r15 = s.regs.r15)
    hal (by omega) htt1 c0_z65 (by
      rw [sparseImage_exe]
      exact eventually_weaken _ _ _ _
        (fun st ⟨hpc, hrsp, hdf', hrdi, h1, h2, h3, h4, h5, h6, hm'⟩ =>
          ⟨hpc, by rw [hrsp, hsp1], by rw [hdf', hdf1], hrdi,
            ⟨by rw [h1, sbx, q1], by rw [h2, sbp, q2], by rw [h3, s12, q3], by rw [h4, s13, q4],
              by rw [h5, s14, q5], by rw [h6, s15, q6]⟩,
            by rw [hsp1] at hm'; exact mv2 hm'⟩)
        (chunk000_eventually' (g62_seg s1 n pv _ hn (by omega) hrax1 hB))) ?_
  rintro d2 s2 pd ⟨r1, r2, r3, r4, r5, r6⟩ ⟨tbx, tbp, t12, t13, t14, t15⟩ hsp2 hdf2 hrax2 hpd0 -
    hpd hm2 htt2
  have hC0 : s2.dmem =⋆ Zeros 16 (R + 88) ⋆ (cell 8 (s2.regs.rsp.toBitVec + 56) (n : Int) ⋆
      (Owned 8 (s2.regs.rsp.toBitVec + 8) ⋆
      (Owned 8 (R - 8) ⋆ (Reserve 24 (R - 8) ⋆ (Heap ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) (fun _ => 0) n ⋆
      (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆ (cell 8 (R + 72) (pv : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 pv) (fun _ => 0) n ⋆
      (cell 4 (R + 16) (n : Int) ⋆ (InState os.stdin I ⋆ (Owned 4 (R + 20) ⋆
      (Owned 8 (R + 64) ⋆ (Rest45 n R ⋆ K)))))))))))))) := by
    rw [hsp2]; exact sep_eqv (by ac_rfl) hm2
  have hC1 := z16_o8 hC0
  rw [show R + 88 + 8 = R + 96 by bv_omega] at hC1
  have hC : s2.dmem =⋆ cell 8 (s2.regs.rsp.toBitVec + 56) (n : Int) ⋆
      (Owned 8 (s2.regs.rsp.toBitVec + 88) ⋆ (Owned 8 (s2.regs.rsp.toBitVec + 8) ⋆
      (Owned 8 (R + 96) ⋆ (Owned 8 (R - 8) ⋆ (Reserve 24 (R - 8) ⋆ (Heap ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) (fun _ => 0) n ⋆
      (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆ (cell 8 (R + 72) (pv : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 pv) (fun _ => 0) n ⋆
      (cell 4 (R + 16) (n : Int) ⋆ (InState os.stdin I ⋆ (Owned 4 (R + 20) ⋆
      (Owned 8 (R + 64) ⋆ (Rest45 n R ⋆ K))))))))))))))) := by
    rw [hsp2] at hC1 ⊢; exact sep_eqv (by ac_rfl) hC1
  refine lift_tt (by
    rw [sparseImage_exe]
    exact chunk000_eventually' (h65_seg s2 n pd _ hn (by omega) hrax2 hC)) htt2 ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, hdx3, hbx3, hbp3, h123, h133, h143, h153, hm3⟩ htt3
  simp only at hpc3 hsp3 hdf3 hdx3 hbx3 hbp3 h123 h133 h143 h153 hm3 htt3
  subst hpc3
  rw [hsp2] at hm3
  have hD0 : s3.dmem =⋆ cell 4 (R + 16) (n : Int) ⋆ (Owned 4 (R + 20) ⋆
      (Owned 8 (R - 8) ⋆ (InState os.stdin I ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) (fun _ => 0) n ⋆
      (CellsAt 8 (BitVec.ofNat 64 pv) (fun _ => 0) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
      (cell 8 (R + 72) (pv : Int) ⋆ (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆
      (Reserve 24 (R - 8) ⋆ (Heap ⋆ (cell 8 (R + 56) (n : Int) ⋆
      (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆ (Owned 8 (R + 96) ⋆ (Owned 8 (R + 64) ⋆
      (Rest45 n R ⋆ K))))))))))))))) := sep_eqv (by ac_rfl) hm3
  have hD1 := c4_o8' (by bv_omega) hD0
  have hD : s3.dmem =⋆ Owned 8 (R - 8) ⋆ (InState os.stdin I ⋆ (DL G pd pv R 0 ⋆
      (Reserve 24 (R - 8) ⋆ (Heap ⋆ (cell 8 (R + 56) (n : Int) ⋆
      (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆ (Owned 8 (R + 96) ⋆ (Owned 8 (R + 64) ⋆
      (Rest45 n R ⋆ K))))))))) := by
    unfold DL; rw [dPre_zero, vPre_zero]; exact sep_eqv (by ac_rfl) hD1
  exact deg_loop G (MainDefs.nbrInts G ++ rest) R pd pv _ vbx vbp v12 v13 v15 out0 hn hpd hpv hal
    (fun os' s' I' => from84 G rest R K vbx vbp v12 v13 v15 out0 hn0 hn hal pv pd hpv hpd hk os' s' I')
    _ 0 os s3 I rfl hn0 hout (by rw [hsp3, hsp2]) (by rw [hdf3, hdf2])
    (by rw [hbx3, tbx, r1, hbx]) (by rw [hbp3, tbp, r2, hbp])
    (by rw [h123, t12, r3, h12]) (by rw [h133, t13, r4, h13])
    (by rw [h153, t15, r6, h15]) (by rw [hdx3])
    (by rw [h143, t14, r5, Hex.SparseGraph.offset_zero])
    (by rw [List.drop_zero]; exact hll) hD htt3

end J
end Track4.Sp.Fn.Harness.Main
