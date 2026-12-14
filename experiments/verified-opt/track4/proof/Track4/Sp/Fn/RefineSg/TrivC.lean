import Track4.Sp.Fn.RefineSg.TrivB
import Track4.Sp.Fn.RefineSg.TrivCP

/-!
# `refine_sg`'s trivial pass, part C: one edge of the scan (directives 804-821)

`ts_a` (804-809): `j = e[off+k]`, `vmark2[j] = st2`, `edx = CELLSTART[j]`; `= n` -> 818 (`TQ`),
else 810 (`TM`). `ts_m` (810-817): marked -> 818; else `vmark1[k] = st1`, `HITCELL[c++] = k`.
`ts_q` (818-821): next edge -> 804 (`TS`), or the row's end -> 822 (`TE`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)
open Track4.IO (rip_addr bv_ne_zero)

theorem tc_nb_lt {n : Nat} (G : Hex.SparseGraph n) {j : Nat} (hj : j < G.neighbors.size) :
    (Graph.ofGraph G).neighbor j < n := by
  rw [Graph.neighbor_ofGraph G j hj]; exact (G.neighbors[j]).isLt

/-- The splitter's `k`-th neighbour. -/
abbrev tnb (P : RP) (st : RefineSt P.n) (split k : Nat) : Nat :=
  P.g.neighbor (P.G.offsets[st.lab[split]!]! + k)

/-- **At 810**: `vmark2[j]` stamped, `edx = CELLSTART[j] < n`. -/
structure TM (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) : Prop where
  c : TCore t P st split V s
  sp : ScanP P.n (tsc P st split k)
  mk1 : MkRel P.mc1 P.n V.mk1 V.st1 (tsc P st split k).1
  mk2 : MkRel P.mc2 P.n V.mk2 V.st2 ((tsc P st split k).2.2.set! (tnb P st split k) 1)
  w4 : W4Rel V.w4 (tsc P st split k).2.1
  rcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tsc P st split k).2.1.size
  rax : s.regs.rax.toBitVec = P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! + k))
  hk : k < P.g.degree st.lab[split]!
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.cellstart[tnb P st split k]!
  kn : st.cellstart[tnb P st split k]! < P.n

/-- **At 818**: edge `k` done (the model at `k + 1`), `rax` still at edge `k`. -/
structure TQ (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) : Prop where
  c : TCore t P st split V s
  sp : ScanP P.n (tsc P st split (k + 1))
  mk1 : MkRel P.mc1 P.n V.mk1 V.st1 (tsc P st split (k + 1)).1
  mk2 : MkRel P.mc2 P.n V.mk2 V.st2 (tsc P st split (k + 1)).2.2
  w4 : W4Rel V.w4 (tsc P st split (k + 1)).2.1
  rcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tsc P st split (k + 1)).2.1.size
  rax : s.regs.rax.toBitVec = P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! + k))
  hk : k < P.g.degree st.lab[split]!

theorem tsc_skip (P : RP) (st : RefineSt P.n) (split k : Nat)
    (hc : ¬ (st.cellstart[tnb P st split k]! ≠ P.n ∧
      (tsc P st split k).1[st.cellstart[tnb P st split k]!]! ≠ 1)) :
    tsc P st split (k + 1) = ((tsc P st split k).1, (tsc P st split k).2.1,
      (tsc P st split k).2.2.set! (tnb P st split k) 1) := by
  show scanAt P.g st.cellstart _ (k + 1) = _
  rw [scanAt_succ]
  exact markStep_skip _ _ _ _ hc

theorem tsc_mark (P : RP) (st : RefineSt P.n) (split k : Nat)
    (hc : st.cellstart[tnb P st split k]! ≠ P.n ∧
      (tsc P st split k).1[st.cellstart[tnb P st split k]!]! ≠ 1) :
    tsc P st split (k + 1) = ((tsc P st split k).1.set! st.cellstart[tnb P st split k]! 1,
      (tsc P st split k).2.1.push st.cellstart[tnb P st split k]!,
      (tsc P st split k).2.2.set! (tnb P st split k) 1) := by
  show scanAt P.g st.cellstart _ (k + 1) = _
  rw [scanAt_succ]
  exact markStep_mark _ _ _ _ hc

/-- The scan's invariant one edge on. -/
theorem tsc_sp {P : RP} {st : RefineSt P.n} {split k : Nat} (hv : st.Valid P.level)
    (h : ScanP P.n (tsc P st split k)) (hnb : tnb P st split k < P.n) :
    ScanP P.n (tsc P st split (k + 1)) := by
  show ScanP P.n (scanAt P.g st.cellstart _ (k + 1))
  rw [scanAt_succ]
  exact scanP_step h hnb (hv.index.vertex_le hv.size hv.closed hv.lab hnb)

theorem tc_lea2 (a y : BitVec 64) (x : Nat) (hy : y = BitVec.ofNat 64 x) (hx : x < 2 ^ 60) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 y.toNat).toInt * ((2 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a + BitVec.ofNat 64 (2 * x) := by
  subst hy
  have ha := a.isLt
  rw [BitVec.toInt_eq_toNat_cond (BitVec.ofNat 64 (BitVec.ofNat 64 x).toNat)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt,
    BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl]
  split <;> omega

theorem tc_lea4 (a y : BitVec 64) (x : Nat) (hy : y = BitVec.ofNat 64 x) (hx : x < 2 ^ 60) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 y.toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a + BitVec.ofNat 64 (4 * x) := by
  subst hy
  have ha := a.isLt
  rw [BitVec.toInt_eq_toNat_cond (BitVec.ofNat 64 (BitVec.ofNat 64 x).toNat)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt,
    BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl]
  split <;> omega

theorem rep_mk2 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (i : Nat) :
    Rep P { V with mk2 := upd V.mk2 i V.st2 } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, fun j hj => by
      show 0 ≤ upd V.mk2 i V.st2 j ∧ upd V.mk2 i V.st2 j ≤ V.st2
      simp only [upd]
      split
      · have := h.marks.st2; omega
      · exact h.marks.mk2 j hj, h.marks.hits⟩, h.ptnSmall⟩

theorem rep_mk1 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (i : Nat) :
    Rep P { V with mk1 := upd V.mk1 i V.st1 } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive,
    ⟨h.marks.st1, h.marks.st2, fun j hj => by
      show 0 ≤ upd V.mk1 i V.st1 j ∧ upd V.mk1 i V.st1 j ≤ V.st1
      simp only [upd]
      split
      · have := h.marks.st1; omega
      · exact h.marks.mk1 j hj, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

/-- `TCore` at a new state: same fixed registers, the new memory. -/
theorem tcore_of {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V V' : BV}
    {s s' : MachineData} (hC : TCore t P st split V s) (hrep : Rep P V' st) (hfr : V'.fr = V.fr)
    (hst1 : V'.st1 = V.st1) (hst2 : V'.st2 = V.st2) (hm : s'.dmem =⋆ Body P V')
    (hab : Absent sparseBit 512 s'.dmem) (hrsp : s'.regs.rsp = s.regs.rsp) (hdf : s'.df = s.df)
    (hrom : s'.rom = s.rom) (hrbx : s'.regs.rbx = s.regs.rbx) (hr13 : s'.regs.r13 = s.regs.r13)
    (hrsi : s'.regs.rsi = s.regs.rsi) (hr9 : s'.regs.r9 = s.regs.r9) (hr14 : s'.regs.r14 = s.regs.r14)
    (hrbp : s'.regs.rbp = s.regs.rbp) (hrdi : s'.regs.rdi = s.regs.rdi) (hr8 : s'.regs.r8 = s.regs.r8)
    (hr15 : s'.regs.r15 = s.regs.r15) (hr12 : s'.regs.r12 = s.regs.r12)
    (hr11 : s'.regs.r11 = s.regs.r11) : TCore t P st split V' s' :=
  ⟨⟨⟨by rw [hrsp]; exact hC.at_.mach.rsp, by rw [hdf]; exact hC.at_.mach.df,
      ⟨by rw [hrom]; exact hC.at_.mach.rom.1, hab⟩⟩, by rw [hfr]; exact hC.at_.fr, hm⟩, hrep,
    ⟨by rw [hr15]; exact hC.regs.lab, by rw [hr12]; exact hC.regs.ptn, by rw [hr11]; exact hC.regs.level⟩,
    hC.lc, by rw [hfr]; exact hC.s08, by rw [hfr]; exact hC.s30, by rw [hrbx, hst1]; exact hC.rbx,
    by rw [hr13, hst2]; exact hC.r13, by rw [hrsi]; exact hC.rsi, by rw [hr9]; exact hC.r9,
    by rw [hr14]; exact hC.r14, by rw [hrbp]; exact hC.rbp, by rw [hrdi]; exact hC.rdi,
    by rw [hr8]; exact hC.r8⟩

theorem tc_sw32 (c : Nat) (h : c < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 c)) = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem tc_sub_ne (a c : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (h : c ≠ a) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 c == BitVec.zero 32) = false := by
  rw [beq_eq_false_iff_ne]
  intro h0
  have := congrArg BitVec.toNat h0
  rw [BitVec.toNat_sub] at this
  simp only [BitVec.toNat_ofNat] at this
  have hz : (BitVec.zero 32).toNat = 0 := rfl
  omega

section St
variable {P : RP} {V : BV} {m m' : Mem 64}

theorem bm1_st (h : m =⋆ Body P V) (hab : Absent sparseBit 512 m) {i : Nat} (hi : i < P.mc1)
    {x : BitVec 64} {v : Int} (hm' : m.storeInt x 2 v = m') (hx : x = cellAddr 2 P.pm1 i) :
    (m' =⋆ Body P { V with mk1 := upd V.mk1 i v }) ∧ Absent sparseBit 512 m' := by
  subst hm' hx
  obtain ⟨F, hF⟩ := mk1_load h hi
  exact ⟨mk1_store h hi v, hab.store hF (Int.toBytes_length _ _) v⟩

theorem bm2_st (h : m =⋆ Body P V) (hab : Absent sparseBit 512 m) {i : Nat} (hi : i < P.mc2)
    {x : BitVec 64} {v : Int} (hm' : m.storeInt x 2 v = m') (hx : x = cellAddr 2 P.pm2 i) :
    (m' =⋆ Body P { V with mk2 := upd V.mk2 i v }) ∧ Absent sparseBit 512 m' := by
  subst hm' hx
  obtain ⟨F, hF⟩ := mk2_load h hi
  exact ⟨mk2_store h hi v, hab.store hF (Int.toBytes_length _ _) v⟩

theorem bw4_st (h : m =⋆ Body P V) (hab : Absent sparseBit 512 m) {i : Nat} (hi : i < P.c4)
    {x : BitVec 64} {v : Int} (hm' : m.storeInt x 4 v = m') (hx : x = cellAddr 4 P.p4 i) :
    (m' =⋆ Body P { V with w4 := upd V.w4 i v }) ∧ Absent sparseBit 512 m' := by
  subst hm' hx
  obtain ⟨F, hF⟩ := w4_load h hi
  exact ⟨w4_store h hi v, hab.store hF (Int.toBytes_length _ _) v⟩

end St

/-- A 16-bit stamp register stored as a word. -/
theorem tc_st16 {x : UInt64} {v : Int} (h : x.toBitVec.setWidth 16 = BitVec.ofInt 16 v) (h0 : 1 ≤ v)
    (h1 : v ≤ 32000) : (BitVec.ofNat 16 x.toNat).toInt = v := by
  show (BitVec.ofNat 16 x.toBitVec.toNat).toInt = v
  rw [BitVec.ofNat_toNat, h, BitVec.toInt_ofInt]
  unfold Int.bmod
  dsimp only
  split <;> omega

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem ts_a (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level) (hq : split < P.n)
    (hT : TS t P st split V k s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 818 1555) ∧
        TQ t P st split { V with mk2 := upd V.mk2 (tnb P st split k) V.st2 } k m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 810 1555) ∧
        TM t P st split { V with mk2 := upd V.mk2 (tnb P st split k) V.st2 } k m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 804⟩ := by
  have hC := hT.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hsb := sg_bounds hm
  have heb := hsb.eLt
  have hnd := hsb.ndeLt
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hq
  have hk := hT.hk
  have hj : P.G.offsets[st.lab[split]!]! + k < P.G.neighbors.size := by
    simp only [RP.g] at hk; omega
  have hnb : tnb P st split k < P.n := tc_nb_lt P.G hj
  have hnbA : tnb P st split k < 2 ^ 30 := Nat.lt_trans hnb hn1
  have hnbB : (Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[split]!]! + k) < 2 ^ 30 := hnbA
  have hnb_eq : tnb P st split k = (Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[split]!]! + k) := rfl
  have hcs_eq : st.cellstart[tnb P st split k]! =
      st.cellstart[(Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[split]!]! + k)]! := rfl
  have hmc2 := hF.mc2
  have hc1 := hF.c1
  have hbm2 := hF.bm2
  have hb1 := hF.b1
  obtain ⟨Fe, he⟩ := sge_ld hm hj
  obtain ⟨F2, h2⟩ := mk2_load hm (Nat.lt_of_lt_of_le hnb hF.mc2)
  have ee : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      ((Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[split]!]! + k) : Int)))) =
      BitVec.ofNat 64 (tnb P st split k) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (Nat.lt_trans hnb (by omega))
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq he ?_
    kaddr; simp only [cellAddr, hT.rax]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ee]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; simp only [cellAddr, hC.r14, RP.pm2, show BitVec.ofInt 64 ((2 : Nat) : Int) = 2#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  have hst2 := hC.rep.marks.st2
  obtain ⟨hm1, hab1⟩ := bm2_st hm hab (i := tnb P st split k) (Nat.lt_of_lt_of_le hnb hF.mc2) hX
    ((tc_lea2 s.regs.r14.toBitVec _ _ rfl (by omega)).trans (by rw [hC.r14]; rfl))
  clear hX
  rw [tc_st16 hC.r13 hst2.1 hst2.2] at hm1
  obtain ⟨Fw, hw⟩ := w1_load hm1 (Nat.lt_of_lt_of_le hnb hF.c1)
  have ew : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w1 (tnb P st split k)))) =
      BitVec.ofNat 32 st.cellstart[tnb P st split k]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.starts _ hnb, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw ?_
    kaddr; simp only [cellAddr, hC.rbp, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  rename_i vt fl
  have hcsle : st.cellstart[tnb P st split k]! ≤ P.n := hv.index.vertex_le hv.size hv.closed hv.lab hnb
  have hcs32 : st.cellstart[tnb P st split k]! < 2 ^ 32 := Nat.lt_of_le_of_lt hcsle (by omega)
  have hvt : vt = BitVec.ofNat 32 P.n - BitVec.ofNat 32 st.cellstart[tnb P st split k]! := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, ofNat_toNat_bv, ew,
      BitVec.ofNat_toNat, hC.r8]
    congr 1
    exact tc_sw32 _ hcs32
  clear_value vt
  subst hvt
  simp (config := { zetaDelta := true }) only [fl]
  have hrdx : (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      (V.w1 (tnb P st split k)))))).setWidth 32 = BitVec.ofNat 32 st.cellstart[tnb P st split k]! := by
    rw [ew]
    exact tc_sw32 _ hcs32
  have hmk2 := mkRel_set hT.mk2 hT.sp.s3 hnb
  by_cases hcs : st.cellstart[tnb P st split k]! = P.n
  · have hz : (BitVec.ofNat 32 P.n - BitVec.ofNat 32 st.cellstart[tnb P st split k]! == BitVec.zero 32) =
        true := by
      rw [hcs, BitVec.sub_self]; rfl
    sym =>
    kstep 1
    tactic =>
    simp only [hz, ↓reduceIte]
    have e := tsc_skip P st split k (fun h => h.1 hcs)
    refine .done _ (Or.inl ⟨rfl, tcore_of hC (rep_mk2 hC.rep _) rfl rfl rfl hm1 hab1 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, tsc_sp hv hT.sp hnb, ?_, ?_, ?_, ?_, hT.rax, hT.hk⟩)
    · rw [e]; exact hT.mk1
    · rw [e]; exact hmk2
    · rw [e]; exact hT.w4
    · rw [e]; exact hT.rcx
  · have hz : (BitVec.ofNat 32 P.n - BitVec.ofNat 32 st.cellstart[tnb P st split k]! == BitVec.zero 32) =
        false := by
      exact tc_sub_ne _ _ (by omega) hcs32 hcs
    sym =>
    kstep 1
    tactic =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, tcore_of hC (rep_mk2 hC.rep _) rfl rfl rfl hm1 hab1 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hT.sp, hT.mk1, hmk2, hT.w4, hT.rcx, hT.rax, hT.hk,
      hrdx, Nat.lt_of_le_of_ne hcsle hcs⟩)
