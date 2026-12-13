import Track4.Sp.Fn.RefineSg.DistCTE

/-!
# `TailSeg`, part G: `ACTIVE[nactive] = l`, the fragment's key (1434-1443)

To the run loop (1452) when `l < last - 1`, else to the singleton store (1507).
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

theorem dt_lea4p (a : BitVec 64) {x : Nat} (hx : x < 2 ^ 31) :
    a + BitVec.ofInt 64 ((BitVec.ofNat 64 x).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4) = a + BitVec.ofNat 64 (4 * (x + 1)) := by
  rw [toInt_ofNat64 (by omega), show (Int64.toInt 4) = 4 from rfl,
    show ((x : Int) * ((4 : Nat) : Int)) = ((4 * x : Nat) : Int) by rw [Int.natCast_mul, Int.mul_comm],
    BitVec.ofInt_natCast, show BitVec.ofInt 64 4 = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc,
    ← BitVec.ofNat_add, show 4 * x + 4 = 4 * (x + 1) by omega]

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **1434-1443**. -/
theorem dt_1434 (t : MachineData) (P : RP) (first last : Nat)
    (s : RefineSt P.n) (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hH : H1434 t P first last s bp bs k V m) (hk : k + 1 < last) (hln : last ≤ P.n)
    (hqn : s.queue.size < P.n) (hlab : s.lab[k + 1]! < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => (m'.pc = refineSgProg.toExecutable.addrOf (min 1452 1555) ∧ k + 1 < last - 1 ∧
          ∃ V', DtRH t P first last bp bs (k + 1) s.hits[s.lab[k + 1]!]! (k + 1)
            (dtPre P.level s k) V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1507 1555) ∧ k + 1 = last - 1 ∧
          ∃ V', S1507 t P first last bp bs (k + 1) (dtPre P.level s k) V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1434⟩ := by
  have hD := hH.dq
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hr91 : s1.regs.r9.toBitVec = P.pl + BitVec.ofNat 64 (4 * (k + 1)) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hD.lab, hH.rdi]
    exact dt_lea4p _ (by omega)
  have hrdx1 : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (k + 1) := by
    subst hs1
    have hx : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rax.toNat) = BitVec.ofNat 64 (k + 1) := by
      show BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rax.toBitVec.toNat) = _
      rw [BitVec.ofNat_toNat, hH.rax]; exact pk_sext (by omega)
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hx]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 ∧
      s1.regs.rax = m.regs.rax ∧ s1.regs.r11 = m.regs.r11 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := e1
  rw [← e4] at hm hab
  -- 1436: ACTIVE[|queue|] = l
  have hqc : s.queue.size < P.c2 := Nat.lt_of_lt_of_le hqn hF.c2
  have hra : s1.regs.rbx.toBitVec + s1.regs.rsi.toBitVec * BitVec.ofInt 64 ((4 : Nat) : Int) =
      cellAddr 4 P.p2 s.queue.size := by
    rw [e7, hH.rbx, e10, hH.rsi, ← pk_ca]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm hqc).choose_spec ?_
    kaddr; first | exact hra | exact hra.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  have hX' : dm1 = Mem.storeInt s1.dmem (cellAddr 4 P.p2 s.queue.size) 4 ((k + 1 : Nat) : Int) := by
    rw [← hX]; congr 1
    · kaddr; first | exact hra | exact hra.symm
    · rw [e14]; exact st32_val (by omega) _ hH.rax
  clear hX
  obtain ⟨hm1, hab1⟩ := bw2_st hm hab hqc hX'.symm rfl
  have hdm := hD.push (v := k + 1) hH.s24 { s1 with dmem := dm1 } hm1 hab1 e3 e1 e2 e6 e5 e8 e9
  obtain ⟨V1, hV1, hdm'⟩ : ∃ V1, V1 = { V with w2 := upd V.w2 s.queue.size ((k + 1 : Nat) : Int) } ∧
      DM t P (dtPre P.level s k) V1 { s1 with dmem := dm1 } := ⟨_, rfl, hdm⟩
  clear hdm hm1
  have hm1 := hdm'.at_.mem
  -- 1437-1440
  have hl1 : k + 1 < P.n := by omega
  obtain ⟨Fl, hFl⟩ := lab_load hm1 hl1
  have hl3 : s.lab[k + 1]! < P.c3 := by have := hF.c3; omega
  obtain ⟨Fw, hFw⟩ := w3_load hm1 hl3
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V1.lab (k + 1))))) =
      BitVec.ofNat 64 s.lab[k + 1]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hdm'.rep.lab _ hl1, BitVec.ofInt_natCast]
    show BitVec.signExtend 64 (BitVec.ofNat 32 s.lab[k + 1]!) = _
    exact Track4.signExtend_ofNat32' (by omega)
  have hwv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V1.w3 s.lab[k + 1]!))) =
      BitVec.ofNat 32 s.hits[s.lab[k + 1]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hdm'.hits _ hlab, BitVec.ofInt_natCast]
    rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hr91]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    kaddr
    simp only [cellAddr, e9, hD.hitsp, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine pk_ckpt fun s2 hs2 => ?_
  have hr102 : s2.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 s.hits[s.lab[k + 1]!]! := by
    subst hs2
    simp only [hwv, ofNat_toNat_bv, pk_sw32, Track4.Fn.RefineP.pk_sw3264,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  have hrdi2 : s2.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * s.lab[k + 1]!) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
    first
      | exact pk_lea4 (by omega)
      | (simp only [show BitVec.ofInt 64 0 = 0#64 from rfl,
          show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]
         rw [toInt_ofNat64 (by omega),
           show ((s.lab[k + 1]! : Int) * ((4 : Nat) : Int)) = ((4 * s.lab[k + 1]! : Nat) : Int) by
             rw [Int.natCast_mul, Int.mul_comm], BitVec.ofInt_natCast])
  have hrbx2 : s2.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264, e14, hH.rax]
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = dm1 ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧
      s2.regs.r8 = m.regs.r8 ∧ s2.regs.rcx = m.regs.rcx ∧ s2.regs.rsi = m.regs.rsi ∧
      s2.regs.rbp = m.regs.rbp ∧ s2.regs.r13 = m.regs.r13 ∧ s2.regs.r14 = m.regs.r14 ∧
      s2.regs.rax = m.regs.rax ∧ s2.regs.r11 = m.regs.r11 ∧ s2.regs.r9 = s1.regs.r9 ∧
      s2.regs.rdx = s1.regs.rdx := by
    subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e8, e9, e10, e11, e12, e13, e14, e15, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := f1
  -- 1441: cmp
  have h10 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V1.fr .s10))) =
      BitVec.ofNat 32 (last - 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hV1]; exact hH.fr.s10
  have hm2 : s2.dmem =⋆ Body P V1 := by rw [f4]; exact hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm2 .s10 rfl).choose_spec ?_
    kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h10]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (k + 1 < last - 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      f13, hH.rax]
    rw [cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_lt]
  refine pk_ckpt fun s3 hs3 => ?_
  have g1 : s3.regs = s2.regs ∧ s3.dmem = s2.dmem ∧ s3.rom = s2.rom ∧ s3.df = s2.df ∧
      s3.status = sf := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4, g5⟩ := g1
  have hdm3 : DM t P (dtPre P.level s k) V1 s3 :=
    ⟨⟨⟨by rw [g1, f1]; exact hrsp, by rw [g4, f2]; exact hD.at_.mach.df,
        ⟨by rw [g3, f3]; exact hD.at_.mach.rom.1, by rw [g2, f4]; exact hab1⟩⟩,
      hdm'.at_.fr, by rw [g2, f4]; exact hm1⟩, hdm'.rep, hdm'.hits, hdm'.code, hdm'.lc,
      by rw [g1, f6]; exact hD.lab, by rw [g1, f5]; exact hD.act, by rw [g1, f7]; exact hD.level,
      by rw [g1, f8]; exact hD.hitsp, hdm'.s18, hdm'.s30⟩
  have hfr : FRegs P first last bp bs V1 s3 :=
    hH.fr.mv (by rw [hV1]) (by rw [hV1]) (by rw [hV1]) (by rw [g1, f10]) (by rw [g1, f11])
      (by rw [g1, f12])
  have hqs : (dtPre P.level s k).queue.size - 1 = s.queue.size := by
    simp [RefineSt.push, RefineSt.hash]
  have hrsi3 : s3.regs.rsi.toBitVec = BitVec.ofNat 64 ((dtPre P.level s k).queue.size - 1) := by
    rw [hqs, g1, f9]; exact hH.rsi
  sym =>
  kstep 1
  tactic =>
  simp only [g5]
  by_cases hc : k + 1 < last - 1
  · simp only [hcnd, decide_eq_true hc, ↓reduceIte]
    refine .done _ (Or.inl ⟨rfl, hc, V1, hdm3, hfr, by rw [g1, f16]; exact hrdx1,
      by rw [g1, f13]; exact hH.rax, by rw [g1]; exact hr102, by rw [g1, f15]; exact hr91,
      hrsi3, by rw [hqs, g1, f14]; exact hH.r11⟩)
  · simp only [hcnd, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inr ⟨rfl, by omega, V1, hdm3, hfr, by rw [g1]; exact hrbx2,
      by rw [g1]; exact hrdi2, hrsi3⟩)

end
end Track4.Sp.Fn.RefineSg
