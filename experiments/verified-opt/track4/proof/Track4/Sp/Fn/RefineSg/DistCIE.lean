import Track4.Sp.Fn.RefineSg.DistCIC

/-!
# `InstSeg`, part E: `numcells`, `ptn[v2 - 1]` (1319-1331)

`ia_1319`: `++*numcells`, `ptn[v2 - 1] = level`, `r10 = &ACTIVE[nactive]`, `eax = nactive + 1`,
`r11d = v2 - first`; `v3 = last`? (1332 or 1371).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The state after `numcells` and `ptn[v2 - 1]`. -/
abbrev iaP {n : Nat} (level : Nat) (σ : RefineSt n) (v2 : Nat) (ce : Array Nat) : RefineSt n :=
  { σ with
    ptn := σ.ptn.set! (v2 - 1) level
    numcells := σ.numcells + 1
    cellend := ce }

theorem ia_sub32 {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ia_addr_m4 (p : BitVec 64) (v : Nat) (h1 : 1 ≤ v) (h2 : v < 2 ^ 40) :
    p + BitVec.ofNat 64 (4 * (v - 1)) =
      p + BitVec.ofNat 64 (4 * v) * BitVec.ofInt 64 1 + BitVec.ofInt 64 ((-4 : Int64).toInt) := by
  rw [show BitVec.ofInt 64 1 = 1#64 from rfl, BitVec.mul_one,
    show BitVec.ofInt 64 ((-4 : Int64).toInt) = 18446744073709551612#64 from rfl]
  bv_omega

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **1319-1331**. -/
theorem ia_1319 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hS : DiI19 t P σ first v2 v3 last V m)
    (h1 : first < v2) (h2 : v2 < v3) (h3 : v3 ≤ last) (hl : last ≤ P.n)
    (hq : σ.queue.size < P.n) (hpsz : σ.ptn.size = P.n) (ce : Array Nat) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1371 1555) ∧ last ≠ v3 ∧
          T1371 t P (iaP P.level σ v2 ce) first v2 v3 last V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1332 1555) ∧ last = v3 ∧
          T1371 t P (iaP P.level σ v2 ce) first v2 v3 last V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1319⟩ := by
  have hD := hS.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have h60 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s60.width (V.fr .s60))) = P.pnc := by
    rw [show RSF.s60.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.at_.fr.nc
  have h30 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s30.width (V.fr .s30))) = P.p2 := by
    rw [show RSF.s30.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.s30
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s60).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h60]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s30).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h30]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hr11 : s1.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hS.rbp, hS.r13,
      Track4.Fn.RefineP.pk_sw3264]
    exact ia_sub32 (by omega) (by omega)
  have hrax : s1.regs.rax.toBitVec = P.pnc := by subst hs1; rfl
  have hrsi : s1.regs.rsi.toBitVec = P.p2 := by subst hs1; rfl
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbx = m.regs.rbx ∧ s1.regs.rdi = m.regs.rdi ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.r13 = m.regs.r13 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e1
  rw [← e4] at hm hab
  -- 1324: ++*numcells
  have hN := nc_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hN ?_
    kaddr; exact hrax.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hN ?_
    (try kaddr); exact hrax.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  have hX' : dm1 = Mem.storeInt s1.dmem P.pnc 4
      ((1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V.nc))).toInt) := by
    rw [← hX]; refine ia_st_eq ?_ rfl; (try kaddr); exact hrax
  clear hX
  have hm1 := nc_store hm ((1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V.nc))).toInt)
  rw [ia_body_nc (w := V.nc + 1) (by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.add_comm]; exact ia_inc_bytes _), ← hX'] at hm1
  have hab1 := hab.store hN (Int.toBytes_length _ _)
    ((1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V.nc))).toInt)
  rw [← hX'] at hab1
  -- 1325-1326: ptn[v2 - 1] = level
  have h18 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s18.width (V.fr .s18))) = P.pp := by
    rw [show RSF.s18.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .s18).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h18]
  have hkn : v2 - 1 < P.n := by omega
  obtain ⟨Fp, hFp⟩ := ptn_load hm1 hkn
  have hrdi : s1.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * v2) := by rw [e10]; exact hS.rdi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
    simp only [cellAddr, hrdi, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one,
      BitVec.ofInt_toInt]
    exact ia_addr_m4 _ _ (by omega) (by omega)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  have hX' : dm2 = Mem.storeInt dm1 (cellAddr 4 P.pp (v2 - 1)) 4 (P.level : Int) := by
    rw [← hX]; refine ia_st_eq ?_ ?_
    · kaddr
      simp only [cellAddr, hrdi, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one,
        BitVec.ofInt_toInt]
      exact (ia_addr_m4 _ _ (by omega) (by omega)).symm
    · rw [e7]; exact st32_val hF.levlt _ hD.level
  clear hX
  have hm2 := ptn_store hm1 hkn (P.level : Int)
  have hab2 := hab1.store hFp (Int.toBytes_length _ _) (P.level : Int)
  rw [← hX'] at hm2 hab2
  have hnc : V.nc + 1 = ((σ.numcells + 1 : Nat) : Int) := by rw [hD.rep.nc]; push_cast; rfl
  rw [hnc] at hm2
  -- 1327-1329: rax = nactive, r10 = &ACTIVE[nactive], eax = nactive + 1
  have h24 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes RSF.s24.width
      (V.fr .s24)))) = BitVec.ofNat 64 σ.queue.size := by
    rw [show RSF.s24.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.nactive]
    exact pk_sext (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm2 .s24).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h24]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hr10 : s2.regs.r10.toBitVec = P.p2 + BitVec.ofNat 64 (4 * σ.queue.size) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hrsi,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [lea4_v (by omega)]
  have hrax2 : s2.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (σ.queue.size + 1) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Track4.Fn.RefineP.pk_sw3264]
    bv_omega
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = dm2 ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧ s2.regs.r8 = m.regs.r8 ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.rbx = m.regs.rbx ∧
      s2.regs.rbp = m.regs.rbp ∧ s2.regs.r14 = m.regs.r14 ∧ s2.regs.r13 = m.regs.r13 ∧
      s2.regs.r11 = s1.regs.r11 := by
    subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e7, e8, e9, e11, e12, e13, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := f1
  -- 1330-1331: v3 = last?
  have hbx := ia_lo32 _ _ hS.rbx
  have h14 := ia_lo32 _ _ hS.r14
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (v3 = last) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, f9, f11, hbx, h14, hS.rbx, hS.r14]
    exact ia_cmp_eq32 (by omega) (by omega)
  refine pk_ckpt fun s3 hs3 => ?_
  have g1 : s3.regs = s2.regs ∧ s3.dmem = s2.dmem ∧ s3.rom = s2.rom ∧ s3.df = s2.df ∧
      s3.status = sf := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4, g5⟩ := g1
  have hrep := ia_rep_ins hD.rep hkn hpsz hF.levlt ce
  have hT : T1371 t P (iaP P.level σ v2 ce) first v2 v3 last
      { V with
        nc := ((σ.numcells + 1 : Nat) : Int)
        ptn := upd V.ptn (v2 - 1) (P.level : Int) } s3 :=
    ⟨⟨⟨⟨by rw [g1, f1]; exact hrsp, by rw [g4, f2]; exact hD.at_.mach.df,
        ⟨by rw [g3, f3]; exact hD.at_.mach.rom.1, by rw [g2, f4]; exact hab2⟩⟩,
        hD.at_.fr, by rw [g2, f4]; exact hm2⟩,
      hrep, hD.hits, hD.code, hD.lc, by rw [g1, f6]; exact hD.lab, by rw [g1, f5]; exact hD.act,
      by rw [g1, f7]; exact hD.level, by rw [g1, f8]; exact hD.hitsp, hD.s18, hD.s30⟩,
      by rw [g1, f12]; exact hS.r13, by rw [g1, f10]; exact hS.rbp, by rw [g1, f9]; exact hS.rbx,
      by rw [g1, f11]; exact hS.r14, by rw [g1, f13]; exact hr11, by rw [g1]; exact hr10,
      by rw [g1]; exact hrax2, hS.s10⟩
  sym =>
  kstep 1
  tactic =>
  simp only [g5, hcnd]
  by_cases hc : v3 = last
  · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨_, Or.inr ⟨rfl, hc.symm, hT⟩⟩
  · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨_, Or.inl ⟨rfl, Ne.symm hc, hT⟩⟩

end

end Track4.Sp.Fn.RefineSg
