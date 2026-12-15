import Track4.Sp.Fn.T3Triv.Head2

/-!
# TPMC: the x2-unrolled scan loop (directives 62-81, 224-233)

Each half handles one edge `j = e[vi + k]`: `r10 = CELLSTART[j]`; `= n` (a singleton cell) skips;
else `vmark2[j] = st2` and, unless `vmark1[r10]` is the stamp, out of line `vmark1[r10] = st1`,
`HITCELL[rcx++] = r10`.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitSingleton)
open Track4.Sp.Fn.RefineSg

theorem mkRelNT_set {mc n : Nat} {mk : Nat → Int} {stv : Int} {a cs : Array Nat}
    (h : MkRelNT mc n mk stv a cs) (hs : a.size = n) {j : Nat} (hj : j < n) :
    MkRelNT mc n (upd mk j stv) stv (a.set! j 1) cs := fun i hi => by
  rw [set!_get (by omega)]
  simp only [upd]
  by_cases e : i = j
  · subst e; simp [hj]
  · simp only [e, ite_false]; exact h i hi

theorem mkRelNT_skip {mc n : Nat} {mk : Nat → Int} {stv : Int} {a cs : Array Nat}
    (h : MkRelNT mc n mk stv a cs) (hs : a.size = n) {j : Nat} (hj : j < n) (hc : cs[j]! = n) :
    MkRelNT mc n mk stv (a.set! j 1) cs := fun i hi => by
  rw [set!_get (by omega)]
  by_cases e : i = j
  · subst e; simp only [ite_true]
    exact ⟨fun _ => ⟨hj, by simp [hj]⟩, fun _ h' => absurd hc h'⟩
  · simp only [e, ite_false]; exact h i hi

/-- `SCore` at a new state: same fixed registers, the new memory. -/
theorem score_of {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V V' : BV}
    {s s' : MachineData} (hC : SCore t P st split V s) (hrep : Rep P V' st) (hfr : V'.fr = V.fr)
    (hst1 : V'.st1 = V.st1) (hst2 : V'.st2 = V.st2) (hm : s'.dmem =⋆ Body P V')
    (hab : Absent sparseBit 512 s'.dmem) (hrsp : s'.regs.rsp = s.regs.rsp) (hdf : s'.df = s.df)
    (hrom : s'.rom = s.rom) (hrbx : s'.regs.rbx = s.regs.rbx) (hr13 : s'.regs.r13 = s.regs.r13)
    (hrsi : s'.regs.rsi = s.regs.rsi) (hr9 : s'.regs.r9 = s.regs.r9) (hr14 : s'.regs.r14 = s.regs.r14)
    (hrbp : s'.regs.rbp = s.regs.rbp) (hrdi : s'.regs.rdi = s.regs.rdi) (hr8 : s'.regs.r8 = s.regs.r8)
    (hr15 : s'.regs.r15 = s.regs.r15) (hr12 : s'.regs.r12 = s.regs.r12)
    (hr11 : s'.regs.r11 = s.regs.r11) : SCore t P st split V' s' :=
  ⟨⟨⟨by rw [hrsp]; exact hC.at_.mach.rsp, by rw [hdf]; exact hC.at_.mach.df,
      ⟨by rw [hrom]; exact hC.at_.mach.rom.1, hab⟩⟩, by rw [hfr]; exact hC.at_.fr, hm⟩, hrep,
    ⟨by rw [hr15]; exact hC.regs.lab, by rw [hr12]; exact hC.regs.ptn, by rw [hr11]; exact hC.regs.level⟩,
    hC.lc, by rw [hfr]; exact hC.code, by rw [hfr]; exact hC.s40, by rw [hrbx, hst1]; exact hC.rbx,
    by rw [hr13, hst2]; exact hC.r13, by rw [hrsi]; exact hC.rsi, by rw [hr9]; exact hC.r9,
    by rw [hr14]; exact hC.r14, by rw [hrbp]; exact hC.rbp, by rw [hrdi]; exact hC.rdi,
    by rw [hr8]; exact hC.r8⟩

/-- **After the singleton test** (67 / 75): `rdx = j`, `r10 = CELLSTART[j] < n`, `vmark2` not yet
stamped, `rax = ra`. -/
structure TM3 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (ra : UInt64) (s : MachineData) : Prop where
  c : SCore t P st split V s
  sp : ScanP P.n (tsc P st split k)
  mk1 : MkRel P.mc1 P.n V.mk1 V.st1 (tsc P st split k).1
  mk2 : MkRelNT P.mc2 P.n V.mk2 V.st2 (tsc P st split k).2.2 st.cellstart
  w4 : W4Rel V.w4 (tsc P st split k).2.1
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (tsc P st split k).2.1.size
  hk : k < tdi P st split
  rax : s.regs.rax = ra
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (tnb P st split k)
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 st.cellstart[tnb P st split k]!
  kn : st.cellstart[tnb P st split k]! < P.n

/-- The signed extension of a small 32-bit value. -/
theorem tl_sx (x : Nat) (hx : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (x : Int)))) =
      BitVec.ofNat 64 x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  exact Track4.signExtend_ofNat32' hx

theorem tl_sw (c : Nat) (h : c < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 c) = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem tl_u (r : UInt64) : BitVec.ofNat 64 r.toNat = r.toBitVec := by
  show BitVec.ofNat 64 r.toBitVec.toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem tl_u2 (v : BitVec 64) : BitVec.ofNat 64 (UInt64.toNat ⟨v⟩) = v := ofNat_toNat_bv v

/-- A scaled index as `kaddr` leaves it. -/
theorem tl_mulc (x c : Nat) :
    BitVec.ofNat 64 x * BitVec.ofInt 64 (NatCast.natCast c : Int) = BitVec.ofNat 64 (c * x) := by
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_comm c x]
  exact (Nat.mul_mod x c _).symm

theorem tl_st32 (r : UInt64) (c : Nat) (h : r.toBitVec = BitVec.ofNat 64 c) (hc : c < 2 ^ 31) :
    (BitVec.ofNat 32 r.toNat).toInt = (c : Int) :=
  tc_st32 r c (by rw [h]; exact tl_sw c (by omega)) hc

section
variable [WellFormedLayout tpProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
/-- 62-66: the first half's edge load and singleton test. -/
theorem tl_a1 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level) (hq : split < P.n)
    (hT : TS3 t P st split V k s) (hk : k < tdi P st split)
    (hrax : s.regs.rax.toBitVec = P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + k))) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 70 ∧ TS3 t P st split V (k + 1) m.data ∧ m.data.regs.rax = s.regs.rax) ∨
      (m.pc = tA 67 ∧ TM3 t P st split V k s.regs.rax m.data))
      ⟨s, tA 62⟩ := by
  have hC := hT.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hsb := sg_bounds hm
  have heb := hsb.eLt
  have hnd := hsb.ndeLt
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hq
  have hj : P.G.offsets[st.lab[split]!]! + k < P.G.neighbors.size := by
    simp only [tdi, RP.g] at hk; omega
  have hnb : tnb P st split k < P.n := tc_nb_lt P.G hj
  have hnbA : tnb P st split k < 2 ^ 30 := Nat.lt_trans hnb hn1
  have hcsle : st.cellstart[tnb P st split k]! ≤ P.n :=
    hv.index.vertex_le hv.size hv.closed hv.lab hnb
  have hcs30 : st.cellstart[tnb P st split k]! < 2 ^ 31 := by omega
  obtain ⟨Fe, he⟩ := sge_ld hm hj
  obtain ⟨F1, h1⟩ := w1_load hm (Nat.lt_of_lt_of_le hnb hF.c1)
  have ee : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      ((Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[split]!]! + k) : Int)))) =
      BitVec.ofNat 64 (tnb P st split k) := tl_sx _ (Nat.lt_trans hnbA (by decide))
  have ew : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      (V.w1 (tnb P st split k))))) = BitVec.ofNat 64 st.cellstart[tnb P st split k]! := by
    rw [hC.rep.starts _ hnb]; exact tl_sx _ hcs30
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq he ?_
    kaddr; simp only [cellAddr, hrax]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ee]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, ee, hC.rbp, RP.p1, tl_mulc]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ew]
  sym =>
  kstep 1
  tactic =>
  rename_i vt fl
  have hvt : vt = BitVec.ofNat 32 P.n - BitVec.ofNat 32 st.cellstart[tnb P st split k]! := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, hC.r8]
    congr 1
    exact tl_sw _ (by omega)
  clear_value vt
  subst hvt
  simp (config := { zetaDelta := true }) only [fl]
  have hsp := tsc_sp hv hT.sp hnb
  by_cases hcs : st.cellstart[tnb P st split k]! = P.n
  · have hz : (BitVec.ofNat 32 P.n - BitVec.ofNat 32 st.cellstart[tnb P st split k]! ==
        BitVec.zero 32) = true := by
      rw [hcs, BitVec.sub_self]; rfl
    sym =>
    kstep 1
    tactic =>
    simp only [hz, ↓reduceIte]
    have e := tsc_skip P st split k (fun h => h.1 hcs)
    refine .done _ (Or.inl ⟨rfl, ⟨score_of hC hC.rep rfl rfl rfl hm hab rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hsp, ?_, ?_, ?_, ?_, hk⟩, rfl⟩)
    · rw [e]; exact hT.mk1
    · rw [e]; exact mkRelNT_skip hT.mk2 hT.sp.s3 hnb hcs
    · rw [e]; exact hT.w4
    · rw [e]; exact hT.rcx
  · have hz : (BitVec.ofNat 32 P.n - BitVec.ofNat 32 st.cellstart[tnb P st split k]! ==
        BitVec.zero 32) = false := tc_sub_ne _ _ (by omega) (Nat.lt_of_le_of_lt hcsle (by omega)) hcs
    sym =>
    kstep 1
    tactic =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, score_of hC hC.rep rfl rfl rfl hm hab rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hT.sp, hT.mk1, hT.mk2, hT.w4, hT.rcx, hk, rfl, rfl, rfl,
      Nat.lt_of_le_of_ne hcsle hcs⟩)

set_option maxHeartbeats 20000000 in
/-- 67-69 (and 224-228): `vmark2[j] = st2`; unless `vmark1[r10]` is the stamp, mark the cell
and push it; to 70. -/
theorem tl_m1 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (ra : UInt64) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level) (hq : split < P.n)
    (hT : TM3 t P st split V k ra s) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.pc = tA 70 ∧ ∃ V', TS3 t P st split V' (k + 1) m.data ∧ m.data.regs.rax = ra)
      ⟨s, tA 67⟩ := by
  have hC := hT.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hkn := hT.kn
  have hk := hT.hk
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hq
  have hj : P.G.offsets[st.lab[split]!]! + k < P.G.neighbors.size := by
    simp only [tdi, RP.g] at hk; omega
  have hnb : tnb P st split k < P.n := tc_nb_lt P.G hj
  have hcs30 : st.cellstart[tnb P st split k]! < 2 ^ 30 := Nat.lt_trans hkn hn1
  obtain ⟨F2, h2⟩ := mk2_load hm (Nat.lt_of_lt_of_le hnb hF.mc2)
  have hmc2 := hF.mc2
  have hbm2 := hF.bm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.r14, hT.rdx, RP.pm2, tl_mulc]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  have hst2 := hC.rep.marks.st2
  obtain ⟨hm1, hab1⟩ := bm2_st hm hab (i := tnb P st split k) (Nat.lt_of_lt_of_le hnb hF.mc2) hX
    (by kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.r14, hT.rdx, RP.pm2, tl_mulc])
  clear hX
  rw [tc_st16 hC.r13 hst2.1 hst2.2] at hm1
  have hmk2 := mkRelNT_set hT.mk2 hT.sp.s3 hnb (stv := V.st2)
  have hsp1 := tsc_sp hv hT.sp hnb
  obtain ⟨F1, h1⟩ := mk1_load hm1 (Nat.lt_of_lt_of_le hkn hF.mc1)
  have hmc1 := hF.mc1
  have hbm1 := hF.bm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.rdi, hT.r10, RP.pm1, tl_mulc]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hb16 : BitVec.ofNat 16 s.regs.rbx.toNat = BitVec.ofInt 16 V.st1 := by
    show BitVec.ofNat 16 s.regs.rbx.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hC.rbx
  have hst1 := hC.rep.marks.st1
  have hmk := hC.rep.marks.mk1 _ (Nat.lt_of_lt_of_le hkn hF.mc1)
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ofInt_ofBytes_toBytes 16 2 rfl,
    hb16, tc_eq16 _ _ ⟨hmk.1, Int.le_trans hmk.2 hst1.2⟩ ⟨by omega, hst1.2⟩]
  have hrel := mkRel_get hT.mk1 hF.mc1 hkn
  by_cases hmd : V.mk1 st.cellstart[tnb P st split k]! = V.st1
  · sym =>
    kstep 1
    tactic =>
    simp only [decide_eq_true hmd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have e := tsc_skip P st split k (fun h => h.2 (hrel.1 hmd))
    refine .done _ ⟨rfl, _, ⟨score_of hC (rep_mk2 hC.rep _) rfl rfl rfl hm1 hab1 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hsp1, ?_, ?_, ?_, ?_, hk⟩, hT.rax⟩
    · rw [e]; exact hT.mk1
    · rw [e]; exact hmk2
    · rw [e]; exact hT.w4
    · rw [e]; exact hT.rcx
  · sym =>
    kstep 1
    tactic =>
    simp only [decide_eq_false hmd, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h1 ?_
      kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.rdi, hT.r10, RP.pm1, tl_mulc]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 2 _ = dm2
    obtain ⟨hm2, hab2⟩ := bm1_st hm1 hab1 (i := st.cellstart[tnb P st split k]!)
      (Nat.lt_of_lt_of_le hkn hF.mc1) hX
      (by kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.rdi, hT.r10, RP.pm1, tl_mulc])
    clear hX
    rw [tc_st16 hC.rbx hst1.1 hst1.2] at hm2
    have hc_mark : st.cellstart[tnb P st split k]! ≠ P.n ∧
        (tsc P st split k).1[st.cellstart[tnb P st split k]!]! ≠ 1 :=
      ⟨Nat.ne_of_lt hkn, fun h => hmd (hrel.2 h)⟩
    have e := tsc_mark P st split k hc_mark
    have hsz : (tsc P st split k).2.1.size + 1 ≤ P.n := by
      have := hsp1.size_le; have e' := e; dsimp only [tsc] at e' this
      rw [e', Array.size_push] at this; exact this
    have hsz31 : (tsc P st split k).2.1.size < 2 ^ 31 := by omega
    have hszS : (scanAt (Graph.ofGraph P.G) st.cellstart P.G.offsets[st.lab[split]!]! k).2.1.size + 1
        ≤ P.n := hsz
    obtain ⟨F4, h4⟩ := w4_load hm2 (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hsz) hF.c4)
    have hb4 := hF.b4
    have hc4 := hF.c4
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h4 ?_
      kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.r9, hT.rcx, RP.p4, tl_mulc]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm3
    obtain ⟨hm3, hab3⟩ := bw4_st hm2 hab2
      (i := (scanAt (Graph.ofGraph P.G) st.cellstart P.G.offsets[st.lab[split]!]! k).2.1.size)
      (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hsz) hF.c4) hX
      (by kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.r9, hT.rcx, RP.p4, tl_mulc])
    clear hX
    rw [tl_st32 _ _ hT.r10 (Nat.lt_trans hcs30 (by decide))] at hm3
    sym =>
    kstep 2
    tactic =>
    rename_i vr fr'
    have hvr : vr = BitVec.ofNat 64 ((tsc P st split k).2.1.size + 1) := by
      simp (config := { zetaDelta := true }) only [vr, Nat.shiftRight_zero, ofNat_toNat_bv,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, tl_u, hT.rcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    clear_value vr
    subst hvr
    refine .done _ ⟨rfl, _, ⟨score_of hC (rep_w4 (rep_mk1 (rep_mk2 hC.rep _) _) _) rfl rfl rfl hm3 hab3
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hsp1, ?_, ?_, ?_, ?_, hk⟩, hT.rax⟩
    · dsimp only [tsc]; rw [e]; exact mkRel_set hT.mk1 hT.sp.s1 hkn
    · dsimp only [tsc]; rw [e]; exact hmk2
    · dsimp only [tsc]; rw [e]; exact w4Rel_push hT.w4 _
    · dsimp only [tsc]; rw [e, Array.size_push]

set_option maxHeartbeats 8000000 in
/-- 70-74: the second half's edge load and singleton test. -/
theorem tl_a2 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level) (hq : split < P.n)
    (hT : TS3 t P st split V k s) (hk : k < tdi P st split)
    (hrax : s.regs.rax.toBitVec + 4#64 = P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + k))) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 78 ∧ TS3 t P st split V (k + 1) m.data ∧ m.data.regs.rax = s.regs.rax) ∨
      (m.pc = tA 75 ∧ TM3 t P st split V k s.regs.rax m.data))
      ⟨s, tA 70⟩ := by
  have hC := hT.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hsb := sg_bounds hm
  have heb := hsb.eLt
  have hnd := hsb.ndeLt
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hq
  have hj : P.G.offsets[st.lab[split]!]! + k < P.G.neighbors.size := by
    simp only [tdi, RP.g] at hk; omega
  have hnb : tnb P st split k < P.n := tc_nb_lt P.G hj
  have hnbA : tnb P st split k < 2 ^ 30 := Nat.lt_trans hnb hn1
  have hcsle : st.cellstart[tnb P st split k]! ≤ P.n :=
    hv.index.vertex_le hv.size hv.closed hv.lab hnb
  have hcs30 : st.cellstart[tnb P st split k]! < 2 ^ 31 := by omega
  obtain ⟨Fe, he⟩ := sge_ld hm hj
  obtain ⟨F1, h1⟩ := w1_load hm (Nat.lt_of_lt_of_le hnb hF.c1)
  have ee : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      ((Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[split]!]! + k) : Int)))) =
      BitVec.ofNat 64 (tnb P st split k) := tl_sx _ (Nat.lt_trans hnbA (by decide))
  have ew : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      (V.w1 (tnb P st split k))))) = BitVec.ofNat 64 st.cellstart[tnb P st split k]! := by
    rw [hC.rep.starts _ hnb]; exact tl_sx _ hcs30
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq he ?_
    kaddr; simp only [cellAddr, ← hrax]
    try rfl
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ee]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, ee, hC.rbp, RP.p1, tl_mulc]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ew]
  sym =>
  kstep 1
  tactic =>
  rename_i vt fl
  have hvt : vt = BitVec.ofNat 32 P.n - BitVec.ofNat 32 st.cellstart[tnb P st split k]! := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, hC.r8]
    congr 1
    exact tl_sw _ (by omega)
  clear_value vt
  subst hvt
  simp (config := { zetaDelta := true }) only [fl]
  have hsp := tsc_sp hv hT.sp hnb
  by_cases hcs : st.cellstart[tnb P st split k]! = P.n
  · have hz : (BitVec.ofNat 32 P.n - BitVec.ofNat 32 st.cellstart[tnb P st split k]! ==
        BitVec.zero 32) = true := by
      rw [hcs, BitVec.sub_self]; rfl
    sym =>
    kstep 1
    tactic =>
    simp only [hz, ↓reduceIte]
    have e := tsc_skip P st split k (fun h => h.1 hcs)
    refine .done _ (Or.inl ⟨rfl, ⟨score_of hC hC.rep rfl rfl rfl hm hab rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hsp, ?_, ?_, ?_, ?_, hk⟩, rfl⟩)
    · rw [e]; exact hT.mk1
    · rw [e]; exact mkRelNT_skip hT.mk2 hT.sp.s3 hnb hcs
    · rw [e]; exact hT.w4
    · rw [e]; exact hT.rcx
  · have hz : (BitVec.ofNat 32 P.n - BitVec.ofNat 32 st.cellstart[tnb P st split k]! ==
        BitVec.zero 32) = false := tc_sub_ne _ _ (by omega) (Nat.lt_of_le_of_lt hcsle (by omega)) hcs
    sym =>
    kstep 1
    tactic =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, score_of hC hC.rep rfl rfl rfl hm hab rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hT.sp, hT.mk1, hT.mk2, hT.w4, hT.rcx, hk, rfl, rfl, rfl,
      Nat.lt_of_le_of_ne hcsle hcs⟩)

set_option maxHeartbeats 20000000 in
/-- 75-77 (and 229-233): `vmark2[j] = st2`; unless `vmark1[r10]` is the stamp, mark the cell
and push it; to 78. -/
theorem tl_m2 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (ra : UInt64) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level) (hq : split < P.n)
    (hT : TM3 t P st split V k ra s) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.pc = tA 78 ∧ ∃ V', TS3 t P st split V' (k + 1) m.data ∧ m.data.regs.rax = ra)
      ⟨s, tA 75⟩ := by
  have hC := hT.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hkn := hT.kn
  have hk := hT.hk
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hq
  have hj : P.G.offsets[st.lab[split]!]! + k < P.G.neighbors.size := by
    simp only [tdi, RP.g] at hk; omega
  have hnb : tnb P st split k < P.n := tc_nb_lt P.G hj
  have hcs30 : st.cellstart[tnb P st split k]! < 2 ^ 30 := Nat.lt_trans hkn hn1
  obtain ⟨F2, h2⟩ := mk2_load hm (Nat.lt_of_lt_of_le hnb hF.mc2)
  have hmc2 := hF.mc2
  have hbm2 := hF.bm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.r14, hT.rdx, RP.pm2, tl_mulc]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  have hst2 := hC.rep.marks.st2
  obtain ⟨hm1, hab1⟩ := bm2_st hm hab (i := tnb P st split k) (Nat.lt_of_lt_of_le hnb hF.mc2) hX
    (by kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.r14, hT.rdx, RP.pm2, tl_mulc])
  clear hX
  rw [tc_st16 hC.r13 hst2.1 hst2.2] at hm1
  have hmk2 := mkRelNT_set hT.mk2 hT.sp.s3 hnb (stv := V.st2)
  have hsp1 := tsc_sp hv hT.sp hnb
  obtain ⟨F1, h1⟩ := mk1_load hm1 (Nat.lt_of_lt_of_le hkn hF.mc1)
  have hmc1 := hF.mc1
  have hbm1 := hF.bm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.rdi, hT.r10, RP.pm1, tl_mulc]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hb16 : BitVec.ofNat 16 s.regs.rbx.toNat = BitVec.ofInt 16 V.st1 := by
    show BitVec.ofNat 16 s.regs.rbx.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hC.rbx
  have hst1 := hC.rep.marks.st1
  have hmk := hC.rep.marks.mk1 _ (Nat.lt_of_lt_of_le hkn hF.mc1)
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ofInt_ofBytes_toBytes 16 2 rfl,
    hb16, tc_eq16 _ _ ⟨hmk.1, Int.le_trans hmk.2 hst1.2⟩ ⟨by omega, hst1.2⟩]
  have hrel := mkRel_get hT.mk1 hF.mc1 hkn
  by_cases hmd : V.mk1 st.cellstart[tnb P st split k]! = V.st1
  · sym =>
    kstep 1
    tactic =>
    simp only [decide_eq_true hmd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have e := tsc_skip P st split k (fun h => h.2 (hrel.1 hmd))
    refine .done _ ⟨rfl, _, ⟨score_of hC (rep_mk2 hC.rep _) rfl rfl rfl hm1 hab1 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hsp1, ?_, ?_, ?_, ?_, hk⟩, hT.rax⟩
    · rw [e]; exact hT.mk1
    · rw [e]; exact hmk2
    · rw [e]; exact hT.w4
    · rw [e]; exact hT.rcx
  · sym =>
    kstep 1
    tactic =>
    simp only [decide_eq_false hmd, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h1 ?_
      kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.rdi, hT.r10, RP.pm1, tl_mulc]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 2 _ = dm2
    obtain ⟨hm2, hab2⟩ := bm1_st hm1 hab1 (i := st.cellstart[tnb P st split k]!)
      (Nat.lt_of_lt_of_le hkn hF.mc1) hX
      (by kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.rdi, hT.r10, RP.pm1, tl_mulc])
    clear hX
    rw [tc_st16 hC.rbx hst1.1 hst1.2] at hm2
    have hc_mark : st.cellstart[tnb P st split k]! ≠ P.n ∧
        (tsc P st split k).1[st.cellstart[tnb P st split k]!]! ≠ 1 :=
      ⟨Nat.ne_of_lt hkn, fun h => hmd (hrel.2 h)⟩
    have e := tsc_mark P st split k hc_mark
    have hsz : (tsc P st split k).2.1.size + 1 ≤ P.n := by
      have := hsp1.size_le; have e' := e; dsimp only [tsc] at e' this
      rw [e', Array.size_push] at this; exact this
    have hsz31 : (tsc P st split k).2.1.size < 2 ^ 31 := by omega
    have hszS : (scanAt (Graph.ofGraph P.G) st.cellstart P.G.offsets[st.lab[split]!]! k).2.1.size + 1
        ≤ P.n := hsz
    obtain ⟨F4, h4⟩ := w4_load hm2 (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hsz) hF.c4)
    have hb4 := hF.b4
    have hc4 := hF.c4
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h4 ?_
      kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.r9, hT.rcx, RP.p4, tl_mulc]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm3
    obtain ⟨hm3, hab3⟩ := bw4_st hm2 hab2
      (i := (scanAt (Graph.ofGraph P.G) st.cellstart P.G.offsets[st.lab[split]!]! k).2.1.size)
      (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hsz) hF.c4) hX
      (by kaddr; simp only [cellAddr, tl_u, tl_u2, ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.setWidth_eq, hC.r9, hT.rcx, RP.p4, tl_mulc])
    clear hX
    rw [tl_st32 _ _ hT.r10 (Nat.lt_trans hcs30 (by decide))] at hm3
    sym =>
    kstep 2
    tactic =>
    rename_i vr fr'
    have hvr : vr = BitVec.ofNat 64 ((tsc P st split k).2.1.size + 1) := by
      simp (config := { zetaDelta := true }) only [vr, Nat.shiftRight_zero, ofNat_toNat_bv,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, tl_u, hT.rcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    clear_value vr
    subst hvr
    refine .done _ ⟨rfl, _, ⟨score_of hC (rep_w4 (rep_mk1 (rep_mk2 hC.rep _) _) _) rfl rfl rfl hm3 hab3
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hsp1, ?_, ?_, ?_, ?_, hk⟩, hT.rax⟩
    · dsimp only [tsc]; rw [e]; exact mkRel_set hT.mk1 hT.sp.s1 hkn
    · dsimp only [tsc]; rw [e]; exact hmk2
    · dsimp only [tsc]; rw [e]; exact w4Rel_push hT.w4 _
    · dsimp only [tsc]; rw [e, Array.size_push]


set_option maxHeartbeats 8000000 in
/-- 78-81: `rax += 8`; back to 62 (`TSA (k + 1)`) or out to 82 when the row is done. -/
theorem tl_q (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) (hv : st.Valid P.level) (hq : split < P.n)
    (hT : TS3 t P st split V (k + 1) s)
    (hrax : s.regs.rax.toBitVec + 4#64 = P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + k)))
    (hodd : (tdi P st split - k) % 2 = 1) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 62 ∧ TSA t P st split V (k + 1) m.data) ∨
      (m.pc = tA 82 ∧ TS3 t P st split V (tdi P st split) m.data))
      ⟨s, tA 78⟩ := by
  have hC := hT.c
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hq
  have hsb := sg_bounds hC.at_.mem
  have heb := hsb.eLt
  have hnd := hsb.ndeLt
  have hk := hT.hk
  have hrow' : tvi P st split + tdi P st split ≤ P.G.neighbors.size := hrow
  have htvi : tvi P st split = P.G.offsets[st.lab[split]!]! := rfl
  have htdi : tdi P st split = (Graph.ofGraph P.G).degree st.lab[split]! := rfl
  sym =>
  kstep 2
  tactic =>
  rename_i va fa vb fb
  have htvi : tvi P st split = P.G.offsets[st.lab[split]!]! := rfl
  have htdi : tdi P st split = (Graph.ofGraph P.G).degree st.lab[split]! := rfl
  have hva : va = P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + (k + 1))) := by
    simp (config := { zetaDelta := true }) only [va, Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h1 := congrArg BitVec.toNat hrax
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 ⊢
    omega
  clear_value va
  subst hva
  have hvb : vb = (P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + (k + 1)))) -
      (P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + tdi P st split))) := by
    simp (config := { zetaDelta := true }) only [vb, Nat.shiftRight_zero, ofNat_toNat_bv, hC.rsi]
  clear_value vb
  subst hvb
  simp (config := { zetaDelta := true }) only [fb]
  by_cases hkd : k + 1 = tdi P st split
  · have hz : ((P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + (k + 1)))) -
        (P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + tdi P st split))) ==
        BitVec.zero 64) = true := by
      rw [hkd, BitVec.sub_self]; rfl
    sym =>
    kstep 1
    tactic =>
    simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine .done _ (Or.inr ⟨rfl, ?_⟩)
    rw [← hkd]
    exact ⟨score_of hC hC.rep rfl rfl rfl hC.at_.mem hC.at_.mach.rom.2 rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hT.sp, hT.mk1, hT.mk2, hT.w4, hT.rcx, hT.hk⟩
  · have hz : ((P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + (k + 1)))) -
        (P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + tdi P st split))) ==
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
    exact .done _ (Or.inl ⟨rfl, ⟨score_of hC hC.rep rfl rfl rfl hC.at_.mem hC.at_.mach.rom.2 rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hT.sp, hT.mk1, hT.mk2, hT.w4, hT.rcx, hT.hk⟩,
      rfl, by have h1 : tdi P st split = (Graph.ofGraph P.G).degree st.lab[split]! := rfl; omega,
      by have h1 : tdi P st split = (Graph.ofGraph P.G).degree st.lab[split]! := rfl; omega⟩)

theorem tl_r4 (a : BitVec 64) (x : Nat) :
    a + BitVec.ofNat 64 (4 * x) + 4#64 = a + BitVec.ofNat 64 (4 * (x + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The loop, by induction on the edges left. -/
theorem tl_loop (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (hPF : PF t P st split) :
    ∀ d k (V : BV) (s : MachineData) (i : Nat), tdi P st split - k = d →
    (i = 62 ∧ TSA t P st split V k s ∨ i = 70 ∧ TSB t P st split V k s) →
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.pc = tA 82 ∧ ∃ V', TS3 t P st split V' (tdi P st split) m.data)
      ⟨s, tA i⟩ := by
  have hF := hPF.fixed
  have hv := hPF.sti.valid
  have hq := hPF.lt
  intro d
  refine Nat.strongRecOn d ?_
  intro d IH k V s i hd hi
  rcases hi with ⟨rfl, hA⟩ | ⟨rfl, hB⟩
  · have hA70 : ∀ (V' : BV) (m : MachineData), TS3 t P st split V' (k + 1) m →
        m.regs.rax = s.regs.rax →
        Eventually (step1 tpProg.toExecutable) (fun m =>
          m.pc = tA 82 ∧ ∃ V', TS3 t P st split V' (tdi P st split) m.data) ⟨m, tA 70⟩ := by
      intro V' m hT hra
      have hlt := hA.lt
      have hev := hA.even
      refine IH (tdi P st split - (k + 1)) (by omega) (k + 1) V' m 70 rfl (Or.inr ⟨rfl, hT, ?_, ?_⟩)
      · rw [hra, hA.rax, tl_r4, Nat.add_assoc]
      · omega
    refine ev_bind (tl_a1 t P st split V k s hF hv hq hA.ts hA.lt hA.rax) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, hT, hra⟩ | ⟨hpc, hM⟩)
    · simp only at hpc
      subst hpc
      exact hA70 V md hT hra
    · simp only at hpc
      subst hpc
      refine ev_bind (tl_m1 t P st split V k _ md hF hv hq hM) ?_
      rintro ⟨md2, mpc2⟩ ⟨hpc2, V', hT, hra⟩
      simp only at hpc2
      subst hpc2
      exact hA70 V' md2 hT hra
  · have hodd := hB.odd
    have hlt : k < tdi P st split := by omega
    have hB78 : ∀ (V' : BV) (m : MachineData), TS3 t P st split V' (k + 1) m →
        m.regs.rax = s.regs.rax →
        Eventually (step1 tpProg.toExecutable) (fun m =>
          m.pc = tA 82 ∧ ∃ V', TS3 t P st split V' (tdi P st split) m.data) ⟨m, tA 78⟩ := by
      intro V' m hT hra
      refine ev_bind (tl_q t P st split V' k m hv hq hT (by rw [hra]; exact hB.rax) hodd) ?_
      rintro ⟨md, mpc⟩ (⟨hpc, hA⟩ | ⟨hpc, hT'⟩)
      · simp only at hpc
        subst hpc
        exact IH (tdi P st split - (k + 1)) (by omega) (k + 1) V' md 62 rfl (Or.inl ⟨rfl, hA⟩)
      · exact .done _ ⟨hpc, V', hT'⟩
    refine ev_bind (tl_a2 t P st split V k s hF hv hq hB.ts hlt hB.rax) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, hT, hra⟩ | ⟨hpc, hM⟩)
    · simp only at hpc
      subst hpc
      exact hB78 V md hT hra
    · simp only at hpc
      subst hpc
      refine ev_bind (tl_m2 t P st split V k _ md hF hv hq hM) ?_
      rintro ⟨md2, mpc2⟩ ⟨hpc2, V', hT, hra⟩
      simp only at hpc2
      subst hpc2
      exact hB78 V' md2 hT hra


end

/-- **The scan loop** (62-81, 224-233). -/
theorem seg_scan_loop : SegScanLoop := by
  intro _ t P st split V k s i hPF hi
  exact tl_loop t P st split hPF _ k V s i rfl hi

end Track4.Sp.Fn.T3Triv
