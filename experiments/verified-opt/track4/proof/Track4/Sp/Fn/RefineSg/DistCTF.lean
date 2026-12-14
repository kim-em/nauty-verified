import Track4.Sp.Fn.RefineSg.DistCTE

/-!
# `TailSeg`, part F: `nactive++`, `ADDELEMENT(active, l)` (1423-1433)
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

/-- The low half of `x + 1` for a register whose low half is `a`. -/
theorem dt_lo_inc {x : BitVec 64} {a : Nat} (hx : x.setWidth 32 = BitVec.ofNat 32 a) :
    (x + 1#64).setWidth 32 = BitVec.ofNat 32 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat hx
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢
  omega

theorem dt_lea1 {x : BitVec 64} {a : Nat} (hx : x.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.setWidth 32 (x + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)) =
      BitVec.ofNat 32 (a + 1) := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl,
    BitVec.add_zero]
  exact dt_lo_inc hx

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **1423-1433**. -/
theorem dt_1423 (t : MachineData) (P : RP) (first last : Nat)
    (s : RefineSt P.n) (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hG : G1423 t P first last s bp bs k V m) (hk : k + 1 < last) (hln : last ≤ P.n)
    (hqn : s.queue.size < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1434 1555) ∧ ∃ V',
        H1434 t P first last s bp bs k V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1423⟩ := by
  have hD := hG.dq
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  sym =>
  kstep 4
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax1 : s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    exact dt_lea1 hG.rbx
  have hrbx1 : s1.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (s.queue.size + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    refine dt_lea1 ?_
    rw [hG.rsi]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have hrdx1 : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    exact dt_lea1 hG.rbx
  have hr91 : s1.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    exact dt_lea1 hG.rbx
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 ∧
      s1.regs.rdi = m.regs.rdi ∧ s1.regs.r11 = m.regs.r11 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := e1
  rw [← e4] at hm hab
  -- 1427: slot 0x24 = |queue| + 1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s24).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  have hX' : dm1 = Mem.storeInt s1.dmem (P.r - 184#64 + BitVec.ofNat 64 RSF.s24.off) 4
      ((s.queue.size + 1 : Nat) : Int) := by
    rw [← hX]; congr 1
    · kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
    · exact st32_val (by omega) _ hrbx1
  clear hX
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s24 hX'.symm rfl rfl
  obtain ⟨V1, hV1, hm1'⟩ : ∃ V1, V1 = { V with fr := setF V.fr .s24 ((s.queue.size + 1 : Nat) : Int) } ∧
      Body P V1 dm1 := ⟨_, rfl, hm1⟩
  clear hm1
  have hV1fr : V1.fr = setF V.fr .s24 ((s.queue.size + 1 : Nat) : Int) := by rw [hV1]
  -- 1428: rbx = ACTIVE
  have h30 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s30.width (V1.fr .s30))) = P.p2 := by
    rw [hV1fr, setF_ne _ _ (by decide), show RSF.s30.width = 8 from rfl,
      ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.s30
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1' .s30).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h30]
  -- 1429: sar
  sym =>
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hrdx2 : s2.regs.rdx.toBitVec = BitVec.ofNat 64 ((k + 1) / 64) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [pk_lo32, hrdx1,
      pk_sar6 (show k + 1 < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show (k + 1) / 64 < 2147483648 by omega)]
  have hr92 : s2.regs.r9.toBitVec = BitVec.ofNat 64 ((k + 1) % 64) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact dt_and63 (k + 1) _ hr91
  have hrbx2 : s2.regs.rbx.toBitVec = P.p2 := by subst hs2; simp only [BitVec.ofInt_toInt]
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = dm1 ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧
      s2.regs.r8 = m.regs.r8 ∧ s2.regs.rcx = m.regs.rcx ∧ s2.regs.rsi = m.regs.rsi ∧
      s2.regs.rbp = m.regs.rbp ∧ s2.regs.r13 = m.regs.r13 ∧ s2.regs.r14 = m.regs.r14 ∧
      s2.regs.rdi = m.regs.rdi ∧ s2.regs.r11 = m.regs.r11 ∧ s2.regs.rax = s1.regs.rax := by
    subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := f1
  rw [← f4] at hm1' hab1
  -- 1432: bit[l % 64]
  refine dt_rom1432 _ ((k + 1) % 64) (Nat.mod_lt _ (by decide))
    (by rw [f3]; exact hD.at_.mach.rom.1) hab1 hr92 ?_
  -- 1433: active[l / 64] |= bit
  have hiM : (k + 1) / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fa, ha⟩ := aw_load hm1' hiM
  have hAa : s2.regs.r15.toBitVec + BitVec.ofInt 64 (s2.regs.rdx.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact ((k + 1) / 64) := by
    rw [f5, hD.act, hrdx2, pk_idx8 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [f5, hD.act, hrdx2, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [f5, hD.act, hrdx2, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hV8 : (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V1.aw ((k + 1) / 64)))) |||
      bitAt ((k + 1) % 64)) = V1.aw ((k + 1) / 64) ||| bitAt ((k + 1) % 64) := by
    rw [Track4.words, pk_word]
  rw [hAa, hV8]
  have hm2 := aw_store hm1' hiM (V1.aw ((k + 1) / 64) ||| bitAt ((k + 1) % 64))
  have hab2 := hab1.store ha (Int.toBytes_length _ _)
    (V1.aw ((k + 1) / 64) ||| bitAt ((k + 1) % 64)).toInt
  generalize Mem.storeInt s2.dmem (cellAddr 8 P.pact ((k + 1) / 64)) 8
    (V1.aw ((k + 1) / 64) ||| bitAt ((k + 1) % 64)).toInt = dm2 at hm2 hab2 ⊢
  refine pk_ckpt fun s3 hs3 => ?_
  have g1 : s3.regs.rsp = m.regs.rsp ∧ s3.df = m.df ∧ s3.rom = m.rom ∧ s3.dmem = dm2 ∧
      s3.regs.r15 = m.regs.r15 ∧ s3.regs.r12 = m.regs.r12 ∧
      s3.regs.r8 = m.regs.r8 ∧ s3.regs.rcx = m.regs.rcx ∧ s3.regs.rsi = m.regs.rsi ∧
      s3.regs.rbp = m.regs.rbp ∧ s3.regs.r13 = m.regs.r13 ∧ s3.regs.r14 = m.regs.r14 ∧
      s3.regs.rdi = m.regs.rdi ∧ s3.regs.r11 = m.regs.r11 ∧ s3.regs.rax = s1.regs.rax ∧
      s3.regs.rbx = s2.regs.rbx := by
    subst hs3; exact ⟨f1, f2, f3, rfl, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, rfl⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := g1
  rw [← g4] at hm2 hab2
  have hq1 := hD.setfr .s24 ((s.queue.size + 1 : Nat) : Int) (by decide)
    s2 (by rw [← hV1]; exact hm1') hab1 f3 f1 f2 f6 f5 f7 f8
  rw [← hV1] at hq1
  have hq2 := hq1.ins (v := k + 1) (by omega) s3 hm2 hab2 (by rw [g3, f3]) (by rw [g1, f1])
    (by rw [g2, f2]) (by rw [g6, f6]) (by rw [g5, f5]) (by rw [g7, f7]) (by rw [g8, f8])
  have hfr := hG.fr.mv (V' := bvIns V1 (k + 1))
    (by show V1.fr _ = _; rw [hV1fr, setF_ne _ _ (by decide)])
    (by show V1.fr _ = _; rw [hV1fr, setF_ne _ _ (by decide)])
    (by show V1.fr _ = _; rw [hV1fr, setF_ne _ _ (by decide)]) g10 g11 g12
  exact .done _ ⟨rfl, _, hq2, hfr,
    by show BitVec.ofInt 32 (V1.fr .s24) = _; rw [hV1fr, setF_self, pk_ofInt32_nat],
    by rw [g15]; exact hrax1, by rw [g16]; exact hrbx2, by rw [g9]; exact hG.rsi,
    by rw [g13]; exact hG.rdi, by rw [g14]; exact hG.r11⟩

end
end Track4.Sp.Fn.RefineSg
