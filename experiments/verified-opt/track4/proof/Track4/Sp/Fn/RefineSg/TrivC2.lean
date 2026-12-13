import Track4.Sp.Fn.RefineSg.TrivC

/-!
# `refine_sg`'s trivial pass, part C2: the cell mark and the loop test (directives 810-821)

`ts_m` (810-817): `vmark1[k] == st1` -> 818; else stamp it and append `k` to `HITCELL`.
`ts_q` (818-821): `rax += 4`; more edges -> 804 (`TS (k+1)`), else 822 (`TE`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)
open Track4.IO (rip_addr bv_ne_zero)

theorem tc_lea2u (a : UInt64) (y : BitVec 64) (x : Nat) (hy : y = BitVec.ofNat 64 x) (hx : x < 2 ^ 60) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 y.toNat).toInt * ((2 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a.toBitVec + BitVec.ofNat 64 (2 * x) :=
  tc_lea2 a.toBitVec y x hy hx

theorem tc_lea4u (a : UInt64) (y : BitVec 64) (x : Nat) (hy : y = BitVec.ofNat 64 x) (hx : x < 2 ^ 60) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 y.toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a.toBitVec + BitVec.ofNat 64 (4 * x) :=
  tc_lea4 a.toBitVec y x hy hx

/-- `movsx` of a 32-bit register holding a small `c`. -/
theorem tc_sx (r : UInt64) (c : Nat) (h : r.toBitVec.setWidth 32 = BitVec.ofNat 32 c) (hc : c < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 r.toNat) = BitVec.ofNat 64 c := by
  show BitVec.signExtend 64 (BitVec.ofNat 32 r.toBitVec.toNat) = _
  rw [BitVec.ofNat_toNat, h]
  exact Track4.signExtend_ofNat32' hc

/-- **The scan's end** (822): the whole row scanned. -/
structure TE (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  c : TCore t P st split V s
  sp : ScanP P.n (tsc P st split (P.g.degree st.lab[split]!))
  mk2 : MkRel P.mc2 P.n V.mk2 V.st2 (tsc P st split (P.g.degree st.lab[split]!)).2.2
  w4 : W4Rel V.w4 (tsc P st split (P.g.degree st.lab[split]!)).2.1
  rcx : s.regs.rcx.toBitVec.setWidth 32 =
    BitVec.ofNat 32 (tsc P st split (P.g.degree st.lab[split]!)).2.1.size

/-- Two 16-bit stamps in `[0, 32000]` are equal iff their difference is zero. -/
theorem tc_eq16 (a b : Int) (ha : 0 ≤ a ∧ a ≤ 32000) (hb : 0 ≤ b ∧ b ≤ 32000) :
    (BitVec.ofInt 16 a - BitVec.ofInt 16 b == BitVec.zero 16) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_sub] at this
    simp only [BitVec.toNat_ofInt] at this
    have hz : (BitVec.zero 16).toNat = 0 := rfl
    omega

theorem tc_st32 (r : UInt64) (c : Nat) (h : r.toBitVec.setWidth 32 = BitVec.ofNat 32 c) (hc : c < 2 ^ 31) :
    (BitVec.ofNat 32 r.toNat).toInt = (c : Int) := by
  show (BitVec.ofNat 32 r.toBitVec.toNat).toInt = _
  rw [BitVec.ofNat_toNat, h, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  split <;> omega

theorem rep_w4 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (x : Nat → Int) :
    Rep P { V with w4 := x } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 20000000 in
theorem ts_m (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level) (hq : split < P.n)
    (hT : TM t P st split V k s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 818 1555) ∧ ∃ V', TQ t P st split V' k m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 810⟩ := by
  have hC := hT.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hkn := hT.kn
  have hcs32 : st.cellstart[tnb P st split k]! < 2 ^ 30 := Nat.lt_trans hkn hn1
  obtain ⟨F1, h1⟩ := mk1_load hm (Nat.lt_of_lt_of_le hkn hF.mc1)
  sym =>
  kstep 2
  tactic =>
  simp only [address_size, tc_lea2u _ _ _ (tc_sx _ _ hT.rdx (Nat.lt_trans hcs32 (by decide)))
    (Nat.lt_trans hcs32 (by decide)), hC.rdi]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; simp only [cellAddr, RP.pm1, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show Int64.toInt 0 = 0 from rfl, BitVec.ofInt_toInt, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hb16 : BitVec.ofNat 16 s.regs.rbx.toNat = BitVec.ofInt 16 V.st1 := by
    show BitVec.ofNat 16 s.regs.rbx.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hC.rbx
  have hst1 := hC.rep.marks.st1
  have hmk := hC.rep.marks.mk1 _ (Nat.lt_of_lt_of_le hkn hF.mc1)
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ofInt_ofBytes_toBytes 16 2 rfl,
    hb16, tc_eq16 _ _ ⟨hmk.1, Int.le_trans hmk.2 hst1.2⟩ ⟨by omega, hst1.2⟩]
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hq
  have hj : P.G.offsets[st.lab[split]!]! + k < P.G.neighbors.size := by
    have := hT.hk; simp only [RP.g] at this; omega
  have hnb : tnb P st split k < P.n := tc_nb_lt P.G hj
  have hrel := mkRel_get hT.mk1 hF.mc1 hkn
  by_cases hmd : V.mk1 st.cellstart[tnb P st split k]! = V.st1
  · sym =>
    kstep 1
    tactic =>
    simp only [decide_eq_true hmd, ↓reduceIte]
    have e := tsc_skip P st split k (fun h => h.2 (hrel.1 hmd))
    refine .done _ ⟨rfl, V, tcore_of hC hC.rep rfl rfl rfl hm hab rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, tsc_sp hv hT.sp hnb, ?_, ?_, ?_, ?_, hT.rax, hT.hk⟩
    · rw [e]; exact hT.mk1
    · rw [e]; exact hT.mk2
    · rw [e]; exact hT.w4
    · rw [e]; exact hT.rcx
  · sym =>
    kstep 1
    tactic =>
    simp only [decide_eq_false hmd, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h1 ?_
      kaddr; simp only [cellAddr, RP.pm1, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show Int64.toInt 0 = 0 from rfl, BitVec.ofInt_toInt, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
        BitVec.add_zero]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 2 _ = dm1
    obtain ⟨hm1, hab1⟩ := bm1_st hm hab (i := st.cellstart[tnb P st split k]!)
      (Nat.lt_of_lt_of_le hkn hF.mc1) hX
      (by kaddr; simp only [cellAddr, RP.pm1, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show Int64.toInt 0 = 0 from rfl, BitVec.ofInt_toInt, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
        BitVec.add_zero])
    clear hX
    rw [tc_st16 hC.rbx hst1.1 hst1.2] at hm1
    have hc_mark : st.cellstart[tnb P st split k]! ≠ P.n ∧
        (tsc P st split k).1[st.cellstart[tnb P st split k]!]! ≠ 1 :=
      ⟨Nat.ne_of_lt hkn, fun h => hmd (hrel.2 h)⟩
    have e := tsc_mark P st split k hc_mark
    have hsp1 := tsc_sp hv hT.sp hnb
    have hsz : (tsc P st split k).2.1.size + 1 ≤ P.n := by
      have := hsp1.size_le; rw [e, Array.size_push] at this; exact this
    have hsz31 : (tsc P st split k).2.1.size < 2 ^ 31 := by omega
    have hszS : (scanAt (Graph.ofGraph P.G) st.cellstart P.G.offsets[st.lab[split]!]! k).2.1.size + 1
        ≤ P.n := hsz
    have e' : tsc P st split (k + 1) = _ := tsc_mark P st split k hc_mark
    obtain ⟨F4, h4⟩ := w4_load hm1 (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hsz) hF.c4)
    have hb4 := hF.b4
    have hc4 := hF.c4
    sym =>
    kstep 2
    tactic =>
    simp only [tc_sx _ _ hT.rcx hsz31]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h4 ?_
      kaddr; simp only [cellAddr, hC.r9, RP.p4, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm2
    obtain ⟨hm2, hab2⟩ := bw4_st hm1 hab1
      (i := (scanAt (Graph.ofGraph P.G) st.cellstart P.G.offsets[st.lab[split]!]! k).2.1.size)
      (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hsz) hF.c4) hX
      (by kaddr; simp only [cellAddr, hC.r9, RP.p4, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
          bv_omega)
    clear hX
    rw [tc_st32 _ _ hT.rdx (Nat.lt_trans hcs32 (by decide))] at hm2
    rename_i vr fr'
    have hvr : BitVec.setWidth 32 (BitVec.setWidth 64 vr) =
        BitVec.ofNat 32 ((tsc P st split k).2.1.size + 1) := by
      simp (config := { zetaDelta := true }) only [vr, Nat.shiftRight_zero, ofNat_toNat_bv,
        BitVec.ofNat_toNat, hT.rcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      omega
    clear_value vr
    sym =>
    kstep 0
    tactic =>
    refine .done _ ⟨rfl, _, tcore_of hC (rep_w4 (rep_mk1 hC.rep _) _) rfl rfl rfl hm2 hab2 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hsp1, ?_, ?_, ?_, ?_, hT.rax, hT.hk⟩
    · dsimp only [tsc]; rw [e]; exact mkRel_set hT.mk1 hT.sp.s1 hkn
    · dsimp only [tsc]; rw [e]; exact hT.mk2
    · dsimp only [tsc]; rw [e]; exact w4Rel_push hT.w4 _
    · dsimp only [tsc]; rw [e, Array.size_push]; exact hvr

set_option maxHeartbeats 8000000 in
theorem ts_q (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level) (hq : split < P.n)
    (hT : TQ t P st split V k s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 804 1555) ∧ TS t P st split V (k + 1) m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 822 1555) ∧
        k + 1 = P.g.degree st.lab[split]! ∧ TE t P st split V m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 818⟩ := by
  have hC := hT.c
  sym =>
  kstep 2
  tactic =>
  rename_i va fa vb fb
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hq
  have hsb := sg_bounds hC.at_.mem
  have heb := hsb.eLt
  have hnd := hsb.ndeLt
  have hk := hT.hk
  have hrow' : P.G.offsets[st.lab[split]!]! + P.g.degree st.lab[split]! ≤ P.G.neighbors.size := hrow
  have hva : va = P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! + (k + 1))) := by
    simp (config := { zetaDelta := true }) only [va, Nat.shiftRight_zero, ofNat_toNat_bv, hT.rax]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  clear_value va
  subst hva
  have hvb : vb = (P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! + (k + 1)))) -
      (P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! + P.g.degree st.lab[split]!))) := by
    simp (config := { zetaDelta := true }) only [vb, Nat.shiftRight_zero, ofNat_toNat_bv, hC.rsi]
  clear_value vb
  subst hvb
  simp (config := { zetaDelta := true }) only [fb]
  by_cases hkd : k + 1 = P.g.degree st.lab[split]!
  · have hz : ((P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! + (k + 1)))) -
        (P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! + P.g.degree st.lab[split]!))) ==
        BitVec.zero 64) = true := by
      rw [hkd, BitVec.sub_self]; rfl
    sym =>
    kstep 1
    tactic =>
    simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine .done _ (Or.inr ⟨rfl, hkd, tcore_of hC hC.rep rfl rfl rfl hC.at_.mem hC.at_.mach.rom.2 rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, ?_, ?_⟩)
    · rw [← hkd]; exact hT.sp
    · rw [← hkd]; exact hT.mk2
    · rw [← hkd]; exact hT.w4
    · rw [← hkd]; exact hT.rcx
  · have hz : ((P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! + (k + 1)))) -
        (P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! + P.g.degree st.lab[split]!))) ==
        BitVec.zero 64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_sub] at this
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      have hz0 : (BitVec.zero 64).toNat = 0 := rfl
      have := P.L.e.isLt
      omega
    sym =>
    kstep 1
    tactic =>
    simp only [hz, Bool.not_false, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, tcore_of hC hC.rep rfl rfl rfl hC.at_.mem hC.at_.mach.rom.2 rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hT.sp, hT.mk1, hT.mk2, hT.w4, hT.rcx, rfl,
      Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hk) hkd⟩)


end
end Track4.Sp.Fn.RefineSg
