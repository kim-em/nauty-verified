import Track4.Sp.Fn.RefineSg.NtLTR
import Track4.Sp.Fn.RefineSg.NtLTPure
import Track4.Sp.Fn.RefineSg.NtLTF

/-!
# `NtTailSeg`, part C: `v2` queued (1014-1032)

`lt_1014`: from `LtTR` (back from `sortindirect`) `ACTIVE[qs] = v2`, `ADDELEMENT(active, v2)`,
`eax = v3 - v2` into slot `0x28`, `ebp = v3 - 1`; to 1033 (`v3 - v2 ≤ v2 - first`) or 1154.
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

set_option maxHeartbeats 8000000 in
theorem lt_1014 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (σ : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j) (hF : Fixed t P)
    (hR : LtTR t P T i σ first v2 v3 last V m) (hp : NlTailPre P σ first v2 v3 last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1033 1555) ∧ ¬ (v2 - first < v3 - v2) ∧
          TB t P T i first last (ltS2 σ v2 v3 last) σ.queue.size v2 v3 V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1154 1555) ∧ v2 - first < v3 - v2 ∧
          TB t P T i first last (ltS2 σ v2 v3 last) σ.queue.size v2 v3 V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1014⟩ := by
  have hm := hR.at_.mem
  have hrsp := hR.at_.mach.rsp
  have hab := hR.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have h1 := hp.fv2; have h2 := hp.v23; have h3 := hp.v3l; have h4 := hp.ln; have h5 := hp.qb
  have hc2 := hF.c2
  have e28 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s28.width (V.fr .s28))) =
      P.p2 + BitVec.ofNat 64 (4 * σ.queue.size) := by
    rw [show RSF.s28.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hR.s28
  have e38 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s38))) =
      BitVec.ofNat 32 (v2 - first) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hR.s38
  have e48 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s48))) =
      BitVec.ofNat 32 (σ.queue.size + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hR.s48
  have e78 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s78.width (V.fr .s78))) = P.p1 := by
    rw [show RSF.s78.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hR.s78
  have epa : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr P.pact))) = P.pact := by
    rw [ofInt_ofBytes_toBytes 64 8 rfl, pk_ptr]
  obtain ⟨F28, h28⟩ := fr_load hm .s28
  obtain ⟨Fa, ha⟩ := pk_pact_load hm
  obtain ⟨F38, h38⟩ := fr_load4 hm .s38 rfl
  obtain ⟨F48, h48⟩ := fr_load4 hm .s48 rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h28 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq h38 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h48 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e28, e38, e48, epa]
  refine pk_ckpt fun s1 hs1 => ?_
  have hv2 : v2 < 2147483648 := by omega
  have hrdx1 : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (v2 % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hR.r14]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
    simp only [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hrax1 : s1.regs.rax.toBitVec = P.p2 + BitVec.ofNat 64 (4 * σ.queue.size) := by
    subst hs1; rfl
  have hrdi1 : s1.regs.rdi.toBitVec = P.pact := by subst hs1; rfl
  have hr91 : s1.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  have hr81 : s1.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (σ.queue.size + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := e1
  rw [← e4] at hm hab
  refine lt_rom1020 s1 (v2 % 64) (Nat.mod_lt _ (by decide)) (by rw [e3]; exact hR.at_.mach.rom.1)
    hab hrdx1 ?_
  obtain ⟨F78, h78⟩ := fr_load hm .s78
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h78 ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 120) = 120#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e78]
  -- 1022: ACTIVE[qs] = v2
  have hq2 : σ.queue.size < P.c2 := Nat.lt_of_lt_of_le (by omega) hF.c2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm hq2).choose_spec ?_
    kaddr; rw [hrax1]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  have hX' : dm1 = Mem.storeInt s1.dmem (cellAddr 4 P.p2 σ.queue.size) 4 (v2 : Int) := by
    rw [← hX]; congr 1
    · kaddr; rw [hrax1]; rfl
    · rw [e10]; exact lt_st32 (by omega) _ hR.r14
  clear hX
  obtain ⟨hm1, hab1⟩ := bw2_st hm hab hq2 hX'.symm rfl
  sym =>
  kstep 2
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hrax2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 (v2 / 64) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [pk_lo32, e10, hR.r14,
      pk_sar6 (show v2 < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show v2 / 64 < 2147483648 by omega)]
  have hrdx2 : s2.regs.rdx.toBitVec = bitAt (v2 % 64) := by subst hs2; rfl
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = dm1 ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧ s2.regs.rbx = m.regs.rbx ∧
      s2.regs.rbp = m.regs.rbp ∧ s2.regs.r13 = m.regs.r13 ∧ s2.regs.r14 = m.regs.r14 ∧
      s2.regs.rdi = s1.regs.rdi ∧ s2.regs.r9 = s1.regs.r9 ∧ s2.regs.r8 = s1.regs.r8 ∧
      s2.regs.r11.toBitVec = P.p1 := by
    subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e7, e8, e9, e10, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ := f1
  rw [← f4] at hm1 hab1
  -- 1026: active[v2 / 64] |= bit
  have hiM : v2 / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fa, ha⟩ := aw_load hm1 hiM
  have hrdi2 : s2.regs.rdi.toBitVec = P.pact := by rw [f11]; exact hrdi1
  have hAa : s2.regs.rdi.toBitVec + BitVec.ofInt 64 (s2.regs.rax.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact (v2 / 64) := by
    rw [hrdi2, hrax2, pk_idx8 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [hrdi2, hrax2, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [hrdi2, hrax2, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hV8 : (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V.aw (v2 / 64)))) |||
      s2.regs.rdx.toBitVec) = V.aw (v2 / 64) ||| bitAt (v2 % 64) := by
    rw [Track4.words, pk_word, hrdx2]
  rw [hAa, hV8]
  have hm3 := aw_store hm1 hiM (V.aw (v2 / 64) ||| bitAt (v2 % 64))
  have hab3 := hab1.store ha (Int.toBytes_length _ _) (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt
  generalize Mem.storeInt s2.dmem (cellAddr 8 P.pact (v2 / 64)) 8
    (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt = dm3 at hm3 hab3 ⊢
  -- 1027-1030
  sym =>
  kstep 4
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (v2 - first < v3 - v2) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      f8, f10, f12, hR.rbp, hR.r14, hr91, lt_sub32 (show v2 ≤ v3 by omega)]
    rw [cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_lt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm3 .s28 rfl).choose_spec ?_
    kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm4
  obtain ⟨hm4, hab4⟩ := bfr_st4 hm3 hab3 .s28 rfl hX
    (by kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl)
  clear hX
  obtain ⟨V4, hV4, hm4'⟩ : ∃ V4, V4 = _ ∧ Body P V4 dm4 := ⟨_, rfl, hm4⟩
  clear hm4
  refine pk_ckpt fun s3 hs3 => ?_
  have hrax3 : s3.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 - v2) := by
    subst hs3
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      f8, f10, hR.rbp, hR.r14, lt_sub32 (show v2 ≤ v3 by omega)]
  have hrbp3 : s3.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 - 1) := by
    subst hs3
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      f8, hR.rbp]
    exact lt_sub32 (show 1 ≤ v3 by omega)
  have c28 : BitVec.ofInt 32 (V4.fr .s28) = BitVec.ofNat 32 (v3 - v2) := by
    subst hV4 hs3; lt_fs; rw [ofInt32_lo32, BitVec.ofInt_toInt]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hrax3
  have g1 : s3.regs.rsp = m.regs.rsp ∧ s3.df = m.df ∧ s3.rom = m.rom ∧ s3.dmem = dm4 ∧
      s3.regs.r15 = m.regs.r15 ∧ s3.regs.r12 = m.regs.r12 ∧ s3.regs.rbx = m.regs.rbx ∧
      s3.regs.r13 = m.regs.r13 ∧ s3.regs.r9 = s1.regs.r9 ∧ s3.regs.r8 = s1.regs.r8 ∧
      s3.regs.r11.toBitVec = P.p1 ∧ s3.status = sf := by
    subst hs3; exact ⟨f1, f2, f3, rfl, f5, f6, f7, f9, f12, f13, f14, rfl⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := g1
  have cne : ∀ g, g ≠ .s28 → V4.fr g = V.fr g := fun g hg => by
    subst hV4; simp [setF, hg]
  have hq : (ltS σ v3 last).queue.size = σ.queue.size := rfl
  have hrq : RepQ P V4 (ltS2 σ v2 v3 last) := by
    subst hV4
    refine ⟨hR.rep.lab, hR.rep.ptn, hR.rep.nc, lt_aw_insert hR.rep.act (by omega), hR.rep.starts,
      ?_, ⟨hR.rep.marks.st1, hR.rep.marks.st2, hR.rep.marks.mk1, hR.rep.marks.mk2,
        hR.rep.marks.hits⟩, hR.rep.ptnSmall⟩
    intro j hj
    replace hj : j < σ.queue.size + 1 := by simpa [ltS2, ltS, RefineSt.push, RefineSt.hash] using hj
    show upd V.w2 σ.queue.size (v2 : Int) j = (((ltS σ v3 last).queue.push v2)[j]! : Int)
    rw [push_getElem! _ _ _ (by rw [hq]; omega), upd, hq]
    by_cases e : j = σ.queue.size
    · subst e; simp
    · rw [if_neg e, if_neg e]; exact hR.rep.queue j (by rw [hq]; omega)
  have hTB : TB t P T i first last (ltS2 σ v2 v3 last) σ.queue.size v2 v3 V4 s3 := by
    refine ⟨⟨⟨⟨by rw [g1]; exact hrsp, by rw [g2]; exact hR.at_.mach.df,
      ⟨by rw [g3]; exact hR.at_.mach.rom.1, by rw [g4]; exact hab4⟩⟩,
      lt_frOk hR.at_.fr fun g hg => cne g (by simp at hg; rcases hg with h|h|h|h|h|h|h|h|h|h <;> simp [h]),
      by rw [g4]; exact hm4'⟩, hrq, by subst hV4; exact hR.hits, by subst hV4; exact hR.cells,
      by rw [cne _ (by decide)]; exact hR.s74, by rw [cne _ (by decide)]; exact hR.s18,
      by rw [cne _ (by decide)]; exact hR.s30, by rw [cne _ (by decide)]; exact hR.s40,
      by rw [cne _ (by decide)]; exact hR.s10, by rw [cne _ (by decide)]; exact hR.s70,
      by rw [g5]; exact hR.lab, by rw [g7]; exact hR.hitsp, g11, by rw [g8]; exact hR.r13⟩,
      by rw [cne _ (by decide)]; exact hR.rep.nactive, by rw [cne _ (by decide)]; exact hR.code,
      c28, by rw [g9]; exact hr91, by rw [g10]; exact hr81, hrax3, hrbp3,
      by rw [g6]; exact hR.level⟩
  sym =>
  kstep 1
  tactic =>
  simp only [g12]
  by_cases hc : v2 - first < v3 - v2
  · simp only [hcnd, decide_eq_true hc, ↓reduceIte]
    exact .done _ ⟨V4, Or.inr ⟨rfl, hc, hTB⟩⟩
  · simp only [hcnd, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨V4, Or.inl ⟨rfl, hc, hTB⟩⟩

end
end Track4.Sp.Fn.RefineSg
