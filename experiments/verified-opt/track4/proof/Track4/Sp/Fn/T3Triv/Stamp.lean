import Track4.Sp.Fn.T3Triv.Segs

/-!
# TPMC: `RESETMARKS1/2` (directives 22-25, 27-30)

`seg_stamp1` (`SegStamp1`): `vmark1_val = ++stamp1` (`ebx` the new stamp), `cmpw $31999, %ax`, to the
trap of `jg 0x40bc72` (26) in `J1`. `seg_stamp2` (`SegStamp2`): the same for `vmark2_val`
(`r13d`), to the trap of `jg 0x40bc33` (31) in `J2`. As gcc's 770-780 (`tr_a`, `tr_b`), with
absolute instead of `rip`-relative stamp addresses.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.Sp.Fn.RefineSg

/-- `jg` after `cmpw $31999` on a stamp in `[1, 32000]`: taken exactly at `32000`. -/
theorem tp_g (x : Int) (h0 : 1 ≤ x) (h1 : x ≤ 32000) (cf pf af : Bool) :
    CondCode.g.interp ⟨cf, pf, af, decide (x = 31999), decide (x < 31999), false⟩ =
      decide (x = 32000) := by
  simp only [CondCode.interp]
  by_cases h : x = 32000
  · rw [decide_eq_true h, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h]
    by_cases h' : x = 31999
    · rw [decide_eq_true h']; rfl
    · rw [decide_eq_false h', decide_eq_true (by omega)]; rfl

set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
theorem seg_stamp1 : SegStamp1 := by
  intro _ t P st split V s hP
  have hm := hP.at_.mem
  have hab := hP.at_.mach.rom.2
  have hs1 := st1_load hm
  have hst := hP.rep.marks.st1
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact at_eq hs1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  rw [tr_lea16 hst.1 hst.2 _ hP.eax] at hX
  have e : BitVec.setWidth 64 (BitVec.ofInt 64 0 + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 4276354)) = vmark1ValA := by decide
  rw [e] at hX
  have hm1 : dm1 =⋆ Body P { V with st1 := V.st1 + 1 } := by
    rw [← hX]; exact st1_store hm _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX]; exact hab.store hs1 (Int.toBytes_length _ _) _
  clear hX
  sym =>
  kstep 1
  tactic =>
  rename_i vt fl
  have hax : BitVec.ofNat 16 ((BitVec.ofNat 64 (s.regs.rax.toBitVec.toNat >>> 0)).toNat >>> 0) =
      BitVec.ofInt 16 V.st1 := by
    simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat, hP.eax]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hvt : vt = BitVec.ofInt 16 V.st1 - 31999#16 := by
    simp (config := { zetaDelta := true }) only [vt]; rw [hax]
  clear_value vt
  subst hvt
  simp (config := { zetaDelta := true }) only [fl, hax]
  have hfl := tr_cmp16 hst.1 hst.2
  rw [hfl.1, hfl.2.1, hfl.2.2]
  have hregs : LoopRegs P s := hP.regs
  refine .done _ ⟨rfl, ?_⟩
  by_cases hov : V.st1 = 32000
  · have hm1' : dm1 =⋆ Body P { V with st1 := 32001 } := by
      rw [show (32001 : Int) = V.st1 + 1 by omega]; exact hm1
    refine Or.inl ⟨hov, by rw [tp_g _ hst.1 hst.2]; exact decide_eq_true hov, ?_⟩
    exact ⟨⟨⟨hP.at_.mach.rsp, hP.at_.mach.df, hP.at_.mach.rom.1, hab1⟩,
      hP.at_.fr, hm1'⟩, hP.rep, ⟨hregs.lab, hregs.ptn, hregs.level⟩, hP.lt, hP.rbp, hP.code, hov,
      hP.code15⟩
  · refine Or.inr ⟨by omega, by rw [tp_g _ hst.1 hst.2]; exact decide_eq_false hov, ?_⟩
    exact ⟨⟨⟨⟨hP.at_.mach.rsp, hP.at_.mach.df, hP.at_.mach.rom.1, hab1⟩, hP.at_.fr, hm1⟩,
        tr_rep_st1 hP.rep _ (by omega) (by omega) (by omega), ⟨hregs.lab, hregs.ptn, hregs.level⟩,
        hP.lt, hP.rbp, hP.code, hP.code15⟩, by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth]
          show (BitVec.setWidth 32 (s.regs.rax.toBitVec + BitVec.ofInt 64 (Int64.toInt 1))).toNat % 2 ^ 16 = _
          rw [hP.eax]
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt,
            show Int64.toInt 1 = 1 from rfl]
          omega,
        fun i hi => Int.lt_of_le_of_lt (hP.rep.marks.mk1 i hi).2 (by show V.st1 < V.st1 + 1; omega)⟩

set_option maxHeartbeats 4000000 in
theorem seg_stamp2 : SegStamp2 := by
  intro _ t P st split V s hP
  have hC := hP.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hs2 := st2_load hm
  have hst := hC.rep.marks.st2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hs2 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    exact at_eq hs2 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  rw [ofInt_ofBytes_toBytes 16 2 rfl, tr_L1 hst.1 hst.2, tr_L2 hst.1 hst.2]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  rw [tr_L3 (by omega) (by omega)] at hX
  have e : BitVec.setWidth 64 (BitVec.ofInt 64 0 + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 4276352)) = vmark2ValA := by decide
  rw [e] at hX
  have hm1 : dm1 =⋆ Body P { V with st2 := V.st2 + 1 } := by
    rw [← hX]; exact st2_store hm _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX]; exact hab.store hs2 (Int.toBytes_length _ _) _
  clear hX
  sym =>
  kstep 1
  tactic =>
  rename_i vt fl
  have hax : BitVec.ofNat 16 ((BitVec.ofNat 64 ((BitVec.ofInt 64 V.st2).toNat >>> 0)).toNat >>> 0) =
      BitVec.ofInt 16 V.st2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hvt : vt = BitVec.ofInt 16 V.st2 - 31999#16 := by
    simp (config := { zetaDelta := true }) only [vt]; rw [hax]
  clear_value vt
  subst hvt
  simp (config := { zetaDelta := true }) only [fl]
  have hfl := tr_cmp16 hst.1 hst.2
  simp only [hax]
  rw [hfl.1, hfl.2.1, hfl.2.2]
  have hregs : LoopRegs P s := hC.regs
  refine .done _ ⟨rfl, ?_⟩
  by_cases hov : V.st2 = 32000
  · have hm1' : dm1 =⋆ Body P { V with st2 := 32001 } := by
      rw [show (32001 : Int) = V.st2 + 1 by omega]; exact hm1
    refine Or.inl ⟨hov, by rw [tp_g _ hst.1 hst.2]; exact decide_eq_true hov, ?_⟩
    exact ⟨⟨⟨hC.at_.mach.rsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      hC.at_.fr, hm1'⟩, hC.rep, ⟨hregs.lab, hregs.ptn, hregs.level⟩, hC.lt, hC.rbp, hC.code,
      hP.rbx, hP.fresh1, hov, hC.lc⟩
  · refine Or.inr ⟨by omega, by rw [tp_g _ hst.1 hst.2]; exact decide_eq_false hov, ?_⟩
    exact ⟨⟨⟨⟨hC.at_.mach.rsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩, hC.at_.fr, hm1⟩,
        rep_st2 hC.rep _ (by omega) (by omega) (by omega), ⟨hregs.lab, hregs.ptn, hregs.level⟩,
        hC.lt, hC.rbp, hC.code, hC.lc⟩, hP.rbx, by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
          omega, hP.fresh1,
        fun i hi => Int.lt_of_le_of_lt (hC.rep.marks.mk2 i hi).2 (by show V.st2 < V.st2 + 1; omega)⟩

end Track4.Sp.Fn.T3Triv
