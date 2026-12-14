import Track4.Sp.Fn.T3Triv.BPartE

/-!
# TPMC half B: one cell's partition (105-135)

`bpa_head` (105-112): `v1 = HITCELL[q]`, `r10 = MASH(code, v1)`, `v2 = j = v1`, `k = 0`.
`bpa_loop`: the partition loop by induction. `seg_partition : SegPartition`.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem bpa_head [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (W : Nat → Int) (q : Nat) (V : BV) (s : MachineData)
    (hPF : PF t P st split) (hH : TPH t P st split W q V s) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.pc = tA 113 ∧ TPL t P st split W q 0 V m.data) ⟨s, tA 105⟩ := by
  have hC := hH.c
  have hm := hC.at_.mem
  have hF := hPF.fixed
  have hn1 := hF.nm.nlt
  have hq := hH.hq
  have hCF := tl_facts P st split W hPF.sti.valid hPF.lt hq
  have hfn := hCF.fn
  have hw := hC.w4 q hq
  obtain ⟨F4, hF4⟩ := w4_load hm (show q < P.c4 by have := hF.c4; have := bL_size P st split hPF.sti.valid hPF.lt; omega)
  have el := tl_ldsx hw (by omega)
  have hlc := (tlu_props P st split W q).2
  have hrbx := hH.rbx
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF4 ?_
    kaddr; simp only [cellAddr, hrbx, show Int64.toInt 0 = 0 from rfl]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, el]
  sym =>
  kstep 1
  tactic =>
  rename_i vx fa
  have hvx : vx = BitVec.ofNat 64 ((tlu P st split W q).longcode ^^^ 0x6b1d) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rw [hH.r10]; exact tb_xor _ hlc
  clear_value vx
  subst hvx
  sym =>
  kstep 5
  tactic =>
  refine .done _ ⟨rfl, ⟨hC.mv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, tl_w3_nil V.w3,
    ⟨hrbx, ?_, ?_⟩, ?_, ?_, ?_, hq, Nat.sub_pos_of_lt (Nat.lt_succ_of_lt hCF.fe)⟩⟩
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    exact bb_mash _ _
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rfl
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rfl
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.xor_self]
    rfl

/-- **The partition loop**: from either loaded point to `.Ltp_pd` (136). -/
theorem bpa_loop [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (W : Nat → Int) (q : Nat) (hPF : PF t P st split) (d : Nat) :
    ∀ (k : Nat) (m : MachineState), k + d + 1 = tlln (tlu P st split W q) (tlL P st split)[q]! →
      TPX t P st split W q k m →
      Eventually (step1 tpProg.toExecutable) (fun m =>
        m.pc = tA 136 ∧ ∃ V', TPD t P st split W q V' m.data) m := by
  induction d with
  | zero =>
    rintro k ⟨s, pc⟩ hd (⟨hpc, hh, V, hS⟩ | ⟨hpc, hh, V, hS⟩)
    · simp only at hpc; subst hpc
      refine eventually_trans _ _ _ _ (bpa_u t P st split W q k V s hPF hS hh) ?_
      rintro ⟨s1, pc1⟩ (⟨hpc, V1, hE⟩ | ⟨-, V1, hP⟩)
      · exact .done _ ⟨hpc, V1, hE⟩
      · exact absurd hP.hk (by omega)
    · simp only at hpc; subst hpc
      refine eventually_trans _ _ _ _ (bpa_h t P st split W q k V s hPF hS hh) ?_
      rintro ⟨s1, pc1⟩ (⟨hpc, V1, hE⟩ | ⟨-, V1, hP⟩)
      · exact .done _ ⟨hpc, V1, hE⟩
      · exact absurd hP.hk (by omega)
  | succ d ih =>
    rintro k ⟨s, pc⟩ hd (⟨hpc, hh, V, hS⟩ | ⟨hpc, hh, V, hS⟩)
    · simp only at hpc; subst hpc
      refine eventually_trans _ _ _ _ (bpa_u t P st split W q k V s hPF hS hh) ?_
      rintro ⟨s1, pc1⟩ (⟨hpc, V1, hE⟩ | ⟨hpc, V1, hP⟩)
      · exact .done _ ⟨hpc, V1, hE⟩
      · simp only at hpc; subst hpc
        refine eventually_trans _ _ _ _
          (bpa_lt t P st split W q (k + 1) V1 s1 122 (Or.inr (Or.inl rfl)) hPF hP) ?_
        rintro ⟨s2, pc2⟩ ⟨hpc2, hP2, hz2⟩
        simp only at hpc2; subst hpc2
        exact eventually_trans _ _ _ _ (bpa_j125 t P st split W q (k + 1) V1 s2 hP2 hz2)
          (fun m hm => ih (k + 1) m (by omega) hm)
    · simp only at hpc; subst hpc
      refine eventually_trans _ _ _ _ (bpa_h t P st split W q k V s hPF hS hh) ?_
      rintro ⟨s1, pc1⟩ (⟨hpc, V1, hE⟩ | ⟨hpc, V1, hP⟩)
      · exact .done _ ⟨hpc, V1, hE⟩
      · simp only at hpc; subst hpc
        refine eventually_trans _ _ _ _
          (bpa_lt t P st split W q (k + 1) V1 s1 131 (Or.inr (Or.inr rfl)) hPF hP) ?_
        rintro ⟨s2, pc2⟩ ⟨hpc2, hP2, hz2⟩
        simp only at hpc2; subst hpc2
        exact eventually_trans _ _ _ _ (bpa_j134 t P st split W q (k + 1) V1 s2 hP2 hz2)
          (fun m hm => ih (k + 1) m (by omega) hm)

/-- **`SegPartition`**: one cell's partition, 105 -> 136. -/
theorem seg_partition : SegPartition := by
  intro _ t P st split V W q s hPF hH
  have hq := hH.hq
  have hCF := tl_facts P st split W hPF.sti.valid hPF.lt hq
  have hpos : 0 < tlln (tlu P st split W q) (tlL P st split)[q]! :=
    Nat.sub_pos_of_lt (Nat.lt_succ_of_lt hCF.fe)
  refine eventually_trans _ _ _ _ (bpa_head t P st split W q V s hPF hH) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hL⟩
  simp only at hpc1; subst hpc1
  refine eventually_trans _ _ _ _ (bpa_lt t P st split W q 0 V s1 113 (Or.inl rfl) hPF hL) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hP2, hz2⟩
  simp only at hpc2; subst hpc2
  exact eventually_trans _ _ _ _ (bpa_j116 t P st split W q 0 V s2 hP2 hz2)
    (fun m hm => bpa_loop t P st split W q hPF
      (tlln (tlu P st split W q) (tlL P st split)[q]! - 1) 0 m (by omega) hm)

end Track4.Sp.Fn.T3Triv
