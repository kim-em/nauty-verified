import Track4.Sp.Fn.RefineSg.DistCTE

/-!
# `TailSeg`, part DtE1: 1411-1422 (`ptn[k] = level`, `MASH(k)`, `++*numcells`)
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Spec (SetRep bitAt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **1411-1422**: `ptn[k] = level`, `MASH(k)`, `++*numcells`; to 1423. -/
theorem dt_1411 (t : MachineData) (P : RP) (first last : Nat)
    (s : RefineSt P.n) (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hH : DtFH t P first last (s, bp, bs, k) V m) (hk : k + 1 < last) (hln : last ≤ P.n)
    (hps : s.ptn.size = P.n) (hqn : s.queue.size < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1423 1555) ∧ ∃ V',
        G1423 t P first last s bp bs k V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1411⟩ := by
  have hD := hH.dq
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hkn : k < P.n := by omega
  have h18 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s18.width (V.fr .s18))) = P.pp := by
    rw [show RSF.s18.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.s18
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h18]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdi : s1.regs.rdi.toBitVec = BitVec.ofNat 64 k := by
    subst hs1
    have hbx : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbx.toNat) = BitVec.ofNat 64 k := by
      show BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbx.toBitVec.toNat) = _
      rw [BitVec.ofNat_toNat, hH.rbx]; exact pk_sext (x := k) (by omega)
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hbx]
  have hrax : s1.regs.rax.toBitVec = P.pp := by subst hs1; rfl
  have hr11 : s1.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 s.queue.size := by
    subst hs1
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hH.rsi
    simp only [BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at this
    simp [this]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e1
  rw [← e4] at hm hab
  -- 1415: ptn[k] = level
  obtain ⟨Fp, hFp⟩ := ptn_load hm hkn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
    simp only [cellAddr, hrax, hrdi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  have hX' : dm1 = Mem.storeInt s1.dmem (cellAddr 4 P.pp k) 4 (P.level : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [cellAddr, hrax, hrdi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · rw [e8]; exact st32_val hF.levlt _ hD.level
  clear hX
  have hm1 := ptn_store hm hkn (P.level : Int)
  have hab1 := hab.store hFp (Int.toBytes_length _ _) (P.level : Int)
  rw [← hX'] at hm1 hab1
  obtain ⟨V1, hV1, hm1'⟩ : ∃ V1, V1 = { V with ptn := upd V.ptn k (P.level : Int) } ∧
      Body P V1 dm1 := ⟨_, rfl, hm1⟩
  clear hm1
  have hV1fr : V1.fr = V.fr := by rw [hV1]
  -- 1416-1420: slot 0x08 = MASH(longcode, k)
  have h08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V1.fr .s08))) =
      BitVec.ofNat 64 s.longcode := by
    rw [hV1fr, show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.code
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1' .s08).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h08]
  sym =>
  kstep 3
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hrax2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 (mash s.longcode k) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hrdi]
    first
      | (with_reducible exact pk_mash_bv _ _ hD.lc (by omega))
      | (rw [BitVec.add_comm]; with_reducible exact pk_mash_bv _ _ hD.lc (by omega))
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = dm1 ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧ s2.regs.rbx = m.regs.rbx ∧
      s2.regs.r8 = m.regs.r8 ∧ s2.regs.rcx = m.regs.rcx ∧ s2.regs.rsi = m.regs.rsi ∧
      s2.regs.rbp = m.regs.rbp ∧ s2.regs.r13 = m.regs.r13 ∧ s2.regs.r14 = m.regs.r14 ∧
      s2.regs.rdi = s1.regs.rdi ∧ s2.regs.r11 = s1.regs.r11 := by
    subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e7, e8, e9, e10, e11, e12, e13, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := f1
  rw [← f4] at hm1' hab1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1' .s08).choose_spec ?_
    kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1' hab1 .s08 hX
    (by kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  generalize hY : s2.regs.rax.toBitVec.toInt = y at hm2
  have hy : BitVec.ofInt 64 y = BitVec.ofNat 64 (mash s.longcode k) := by
    rw [← hY, BitVec.ofInt_toInt, hrax2]
  clear hY
  obtain ⟨V2, hV2, hm2'⟩ : ∃ V2, V2 = { V1 with fr := setF V1.fr .s08 y } ∧ Body P V2 dm2 :=
    ⟨_, rfl, hm2⟩
  clear hm2
  have hV2fr : V2.fr = setF V.fr .s08 y := by rw [hV2, hV1fr]
  -- 1421-1422: ++*numcells
  have h60 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s60.width (V2.fr .s60))) = P.pnc := by
    rw [hV2fr, setF_ne _ _ (by decide), show RSF.s60.width = 8 from rfl,
      ofInt_ofBytes_toBytes 64 8 rfl]
    exact hD.at_.fr.nc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm2' .s60).choose_spec ?_
    kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h60]
  have hN := nc_load hm2'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hN ?_
    (try kaddr); try (first | rfl | exact h60 | exact h60.symm)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hN ?_
    (try kaddr); try (first | rfl | exact h60 | exact h60.symm)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 P.pnc 4
      ((1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V2.nc))).toInt) := by
    rw [← hX]; congr 1; (try kaddr); try (first | rfl | exact h60 | exact h60.symm)
  clear hX
  have hm3 := nc_store hm2' ((1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V2.nc))).toInt)
  rw [dt_body_nc (w := V2.nc + 1) (by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.add_comm]; exact dt_inc_bytes _), ← hX'] at hm3
  have hab3 := hab2.store hN (Int.toBytes_length _ _)
    ((1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V2.nc))).toInt)
  rw [← hX'] at hab3
  refine pk_ckpt fun s3 hs3 => ?_
  have g1 : s3.regs.rsp = m.regs.rsp ∧ s3.df = m.df ∧ s3.rom = m.rom ∧ s3.dmem = dm3 ∧
      s3.regs.r15 = m.regs.r15 ∧ s3.regs.r12 = m.regs.r12 ∧ s3.regs.rbx = m.regs.rbx ∧
      s3.regs.r8 = m.regs.r8 ∧ s3.regs.rcx = m.regs.rcx ∧ s3.regs.rsi = m.regs.rsi ∧
      s3.regs.rbp = m.regs.rbp ∧ s3.regs.r13 = m.regs.r13 ∧ s3.regs.r14 = m.regs.r14 ∧
      s3.regs.rdi = s1.regs.rdi ∧ s3.regs.r11 = s1.regs.r11 := by
    subst hs3; exact ⟨f1, f2, f3, rfl, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ := g1
  have hV3 : { V2 with nc := V2.nc + 1 } = bvP1 V k P.level y := by subst hV2 hV1; rfl
  rw [hV3, ← g4] at hm3
  rw [← g4] at hab3
  have hdq := hD.pre1 hkn hps hF.levlt y hy s3 hm3 hab3 g3 g1 g2 g6 g5 g8 g9
  have k8 : ∀ g, g ≠ RSF.s08 → setF V.fr .s08 y g = V.fr g := fun g hg => setF_ne _ _ hg
  have hfr := hH.fr.mv (V' := bvP1 V k P.level y) (k8 .s28 (by decide)) (k8 .s38 (by decide))
    (k8 .s10 (by decide)) g11 g12 g13
  exact .done _ ⟨rfl, _, hdq, hfr, by rw [g7]; exact hH.rbx, by rw [g10]; exact hH.rsi,
    by rw [g14]; exact hrdi, by rw [g15]; exact hr11⟩

end
end Track4.Sp.Fn.RefineSg
