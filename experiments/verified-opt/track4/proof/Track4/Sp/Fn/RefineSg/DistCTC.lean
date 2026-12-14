import Track4.Sp.Fn.RefineSg.DistCTR
import Track4.Sp.Fn.RefineSg.DistCTA

/-!
# `TailSeg`, part C: `v2` queued, `big` (1383-1401)

Back from `sortindirect`: `ACTIVE[nactive] = v2`, `ADDELEMENT(active, v2)`, `bigsize = v3 - v2`
in slot `0x28`, `level`/`HITS` reloaded; `v3 - v2 > v2 - first`? (1520 or 1402).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Spec (SetRep bitAt)
open NautyVerified.Proofs.Sparse.Refine.Count (tail big replace fragStep)
open NautyVerified.Spec.SortC (iterF)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- **Before the loop (1402, 1520, 1406)**: the state `dtS` (`v2` queued) but slot `0x24`, which
holds `bpI bp`; slot `0x28` (low half) = `bs`, `ebx = v3 - 1`, `eax = nactive + 1`,
`r11d = v2 - first`. -/
structure DtE1 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (bp : Option Nat) (bs : Nat) (V : BV) (m : MachineData) : Prop where
  dq : DQ t P (dtS σ v2 v3 last) V m
  s24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofInt 32 (bpI bp)
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 bs
  s10 : BitVec.ofInt 32 (V.fr .s10) = BitVec.ofNat 32 (last - 1)
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 - 1)
  rax : m.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (σ.queue.size + 1)
  r11 : m.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first)
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last

theorem dt_aw_insert {M n : Nat} {aw : Nat → BitVec 64} {A : VSet n} (h : SetRep aw M A) {v : Nat}
    (hv : v < n) :
    SetRep (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) M (A.insert v) := by
  have e : (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) =
      (fun w => if w = v / 64 then aw w ||| bitAt (v % 64) else aw w) :=
    funext fun w => by by_cases hw : w = v / 64 <;> simp [hw]
  rw [e]; exact NautyVerified.Spec.setRep_insert h hv

theorem dt_and63 (x : Nat) (r : BitVec 32) (hr : r = BitVec.ofNat 32 x) :
    BitVec.setWidth 64 (r &&& 63#32) = BitVec.ofNat 64 (x % 64) := by
  subst hr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem dt_replace_q {n : Nat} (first : Nat) (s : RefineSt n) (bp : Option Nat) :
    (replace first true s bp).queue.size = s.queue.size := by
  unfold replace
  cases bp with
  | none => rfl
  | some p =>
    by_cases h : s.active.mem first <;> simp [h, Id.run] <;>
      first | rfl | (show (s.queue.setIfInBounds p first).size = _; simp)

theorem dt_dtB1 {n : Nat} (first : Nat) (σ : RefineSt n) (v2 v3 last : Nat) :
    (dtB first σ v2 v3 last).1 = dtS σ v2 v3 last := by
  unfold dtB big; split <;> rfl

/-- The queue before the tail has room for `v2` (`qfin`). -/
theorem dt_qlt {P : RP} {σ : RefineSt P.n} {first v2 v3 last : Nat}
    (hp : TailPre P σ first v2 v3 last) : σ.queue.size < P.n := by
  have h1 := hp.qfin
  have hv3 := hp.v3l
  rw [dt_tail_eq P.level first last σ v2 v3 (by omega), dt_replace_q] at h1
  unfold dtR at h1
  have := dt_frag_qmono P.level last (last - v3) (dtB first σ v2 v3 last)
  rw [dt_dtB1] at this
  simp only [RefineSt.push, Array.size_push] at this
  omega

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **1383-1401**. -/
theorem dt_1383 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV)
    (m : MachineData) (hF : Fixed t P) (hR : DR t P σ first v2 v3 last V m)
    (hp : TailPre P σ first v2 v3 last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1520 1555) ∧ v2 - first < v3 - v2 ∧
          DtE1 t P σ first v2 v3 last (some σ.queue.size) (v3 - v2) V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1402 1555) ∧ ¬ v2 - first < v3 - v2 ∧
          DtE1 t P σ first v2 v3 last (some σ.queue.size) (v3 - v2) V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1383⟩ := by
  have hm := hR.at_.mem
  have hrsp := hR.at_.mach.rsp
  have hab := hR.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hv3 := hp.v3l
  have hln := hp.ln
  have hf2 := hp.fv2
  have h23 := hp.v23
  have hsp := hR.sp
  have hq := dt_qlt hp
  have h28 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s28.width (V.fr .s28))) =
      P.p2 + BitVec.ofNat 64 (4 * σ.queue.size) := by
    rw [show RSF.s28.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hsp.s28
  have h40 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s40))) =
      BitVec.ofNat 32 (v2 - first) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hsp.s40
  obtain ⟨F28, hF28⟩ := fr_load hm .s28
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF28 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h28]
  obtain ⟨F40, hF40⟩ := fr_load4 hm .s40 rfl
  sym =>
  kstep 2
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF40 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h40]
  sym =>
  kstep 4
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdx : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (v2 / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_lo32, hsp.rbp,
      pk_sar6 (show v2 < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show v2 / 64 < 2147483648 by omega)]
  have hrsi : s1.regs.rsi.toBitVec = BitVec.ofNat 64 (v2 % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact dt_and63 v2 _ hsp.rbp
  have hrax : s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 - v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hsp.rbx, hsp.rbp,
      Track4.Fn.RefineP.pk_sw3264]
    exact dt_sub32 (by omega) (by omega)
  have hr10 : s1.regs.r10.toBitVec = cellAddr 4 P.p2 σ.queue.size := by
    subst hs1; simp only [cellAddr]
  have hr11 : s1.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := e1
  rw [← e4] at hm hab
  -- 1392: ACTIVE[nactive] = v2
  have hqc : σ.queue.size < P.c2 := Nat.lt_of_lt_of_le hq hF.c2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm hqc).choose_spec ?_
    kaddr; first | exact hr10 | exact hr10.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  have hX' : dm1 = Mem.storeInt s1.dmem (cellAddr 4 P.p2 σ.queue.size) 4 (v2 : Int) := by
    rw [← hX]; congr 1
    · kaddr; first | exact hr10 | exact hr10.symm
    · rw [e8]; exact st32_val (by omega) _ hsp.rbp
  clear hX
  obtain ⟨hm1, hab1⟩ := bw2_st hm hab hqc hX'.symm rfl
  -- 1393-1396
  have h38 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s38.width (V.fr .s38))) = P.p3 := by
    rw [show RSF.s38.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hsp.s38
  have h70 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes RSF.s70.width (V.fr .s70))) =
      BitVec.ofNat 32 P.level := by
    rw [show RSF.s70.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]; exact hsp.s70
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .s38).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h38]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .s70).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 112) = 112#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h70]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm1 .s28 rfl).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st4 hm1 hab1 .s28 rfl hX
    (by kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl)
  clear hX
  refine pk_ckpt fun s2 hs2 => ?_
  have hrbx2 : s2.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 - 1) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, e7, hsp.rbx,
      Track4.Fn.RefineP.pk_sw3264]
    exact dt_sub32 (b := 1) (by omega) (by omega)
  have hrcx2 : s2.regs.rcx.toBitVec = P.p3 := by
    subst hs2; simp only [BitVec.ofInt_toInt]
  have hr82 : s2.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264]
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = dm2 ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧
      s2.regs.rbp = m.regs.rbp ∧ s2.regs.r13 = m.regs.r13 ∧ s2.regs.r14 = m.regs.r14 ∧
      s2.regs.rax = s1.regs.rax ∧ s2.regs.rsi = s1.regs.rsi ∧ s2.regs.rdx = s1.regs.rdx ∧
      s2.regs.r11 = s1.regs.r11 := by
    subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e8, e9, e10, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := f1
  rw [← f4] at hm2 hab2
  -- 1397: bit[v2 % 64]
  refine dt_rom1397 _ (v2 % 64) (Nat.mod_lt _ (by decide)) (by rw [f3]; exact hR.at_.mach.rom.1)
    hab2 (by rw [f11]; exact hrsi) ?_
  -- 1398: active[v2 / 64] |= bit
  have hiM : v2 / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fa, ha⟩ := aw_load hm2 hiM
  have hAa : s2.regs.r15.toBitVec + BitVec.ofInt 64 (s2.regs.rdx.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact (v2 / 64) := by
    rw [f5, hsp.act, f12, hrdx, pk_idx8 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [f5, hsp.act, f12, hrdx, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [f5, hsp.act, f12, hrdx, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hV8 : (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V.aw (v2 / 64)))) |||
      bitAt (v2 % 64)) = V.aw (v2 / 64) ||| bitAt (v2 % 64) := by
    rw [Track4.words, pk_word]
  rw [hAa, hV8]
  have hm3 := aw_store hm2 hiM (V.aw (v2 / 64) ||| bitAt (v2 % 64))
  have hab3 := hab2.store ha (Int.toBytes_length _ _) (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt
  generalize Mem.storeInt s2.dmem (cellAddr 8 P.pact (v2 / 64)) 8
    (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt = dm3 at hm3 hab3 ⊢
  -- 1399-1401
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (v2 - first < v3 - v2) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      f10, f13, hrax, hr11]
    rw [cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_lt]
  have h48 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (setF V.fr .s28 (lo32 (V.fr .s28)
      (BitVec.ofNat 32 s1.regs.rax.toNat).toInt) .s48))) = BitVec.ofNat 32 (σ.queue.size + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, setF_ne _ _ (by decide)]; exact hsp.s48
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm3 .s48 rfl).choose_spec ?_
    kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h48]
  refine pk_ckpt fun s3 hs3 => ?_
  have hrax3 : s3.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (σ.queue.size + 1) := by
    subst hs3
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264]
  have g1 : s3.regs.rsp = m.regs.rsp ∧ s3.df = m.df ∧ s3.rom = m.rom ∧ s3.dmem = dm3 ∧
      s3.regs.r15 = m.regs.r15 ∧ s3.regs.r12 = m.regs.r12 ∧ s3.regs.r13 = m.regs.r13 ∧
      s3.regs.r14 = m.regs.r14 ∧ s3.regs.r11 = s1.regs.r11 ∧ s3.regs.rbx = s2.regs.rbx ∧
      s3.regs.r8 = s2.regs.r8 ∧ s3.regs.rcx = s2.regs.rcx ∧ s3.status = sf := by
    subst hs3; exact ⟨f1, f2, f3, rfl, f5, f6, f8, f9, f13, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := g1
  generalize hV' : ({ V with
      fr := setF V.fr .s28 (lo32 (V.fr .s28) (BitVec.ofNat 32 s1.regs.rax.toNat).toInt)
      w2 := upd V.w2 σ.queue.size (v2 : Int)
      aw := fun w => if w = v2 / 64 then V.aw (v2 / 64) ||| bitAt (v2 % 64) else V.aw w } : BV) = V'
  have hm3' : s3.dmem =⋆ Body P V' := by rw [g4, ← hV']; exact hm3
  have hab3' : Absent sparseBit 512 s3.dmem := by rw [g4]; exact hab3
  have hfr' : V'.fr = setF V.fr .s28 (lo32 (V.fr .s28) (BitVec.ofNat 32 s1.regs.rax.toNat).toInt) := by
    rw [← hV']
  have c28 : BitVec.ofInt 32 (V'.fr .s28) = BitVec.ofNat 32 (v3 - v2) := by
    rw [hfr', setF_self, ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32]; exact hrax
  have cne : ∀ g, g ≠ .s28 → V'.fr g = V.fr g := fun g hg => by rw [hfr']; simp [setF, hg]
  have hrep : Rep P { V' with fr := setF V'.fr .s24 ((dtS σ v2 v3 last).queue.size : Int) }
      (dtS σ v2 v3 last) := by
    rw [← hV']
    refine ⟨hR.rep.lab, hR.rep.ptn, hR.rep.nc, dt_aw_insert hR.rep.act (by omega), hR.rep.starts,
      ?_, ?_, ⟨hR.rep.marks.st1, hR.rep.marks.st2, hR.rep.marks.mk1, hR.rep.marks.mk2,
        hR.rep.marks.hits⟩, hR.rep.ptnSmall⟩
    · intro i hi
      replace hi : i < σ.queue.size + 1 := by simpa [RefineSt.push] using hi
      show upd V.w2 σ.queue.size (v2 : Int) i = ((σ.queue.push v2)[i]! : Int)
      rw [push_get! _ _ _ hi, upd]
      by_cases e : i = σ.queue.size
      · subst e; simp
      · rw [if_neg e, if_pos (by show i < σ.queue.size; omega)]; exact hR.rep.queue i (by show i < σ.queue.size; omega)
    · simp only [setF, ↓reduceIte, pk_ofInt32_nat]
  have hfrok : FrOk t P V'.fr := by
    rw [hfr']; exact pk_frOk hR.at_.fr .s28 _ (by decide)
  have hE : DtE1 t P σ first v2 v3 last (some σ.queue.size) (v3 - v2) V' s3 := by
    refine ⟨⟨⟨⟨by rw [g1]; exact hrsp, by rw [g2]; exact hR.at_.mach.df,
      ⟨by rw [g3]; exact hR.at_.mach.rom.1, hab3'⟩⟩, hfrok, hm3'⟩, hrep,
      by rw [← hV']; exact hR.hits, by rw [cne _ (by decide)]; exact hsp.code, hR.lc,
      by rw [g6]; exact hsp.lab, by rw [g5]; exact hsp.act, by rw [g11]; exact hr82,
      by rw [g12]; exact hrcx2, by rw [cne _ (by decide)]; exact hsp.s18,
      by rw [cne _ (by decide)]; exact hsp.s30⟩, ?_, c28, by rw [cne _ (by decide)]; exact hsp.s10,
      by rw [g10]; exact hrbx2, hrax3, by rw [g9]; exact hr11, by rw [g7]; exact hsp.r13,
      by rw [g8]; exact hsp.r14⟩
    rw [cne _ (by decide), hR.rep.nactive, bpI, pk_ofInt32_nat]
  sym =>
  kstep 1
  tactic =>
  simp only [g13]
  by_cases hc : v2 - first < v3 - v2
  · simp only [hcnd, decide_eq_true hc, ↓reduceIte]
    exact .done _ ⟨V', Or.inl ⟨rfl, hc, hE⟩⟩
  · simp only [hcnd, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨V', Or.inr ⟨rfl, hc, hE⟩⟩

end
end Track4.Sp.Fn.RefineSg
