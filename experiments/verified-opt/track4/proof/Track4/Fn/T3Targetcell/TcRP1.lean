import Track4.Fn.T3Targetcell.TcRSegs
import Track4.Fn.T3Targetcell.TcRPA
import Track4.Fn.T3Targetcell.PureBasic

/-!
# `TSegP1`: `t3_tcR`'s P1 loop (two-position rows in one word)

`.Ltr_P1` (bottom-tested, `rcx` v1, `rdx` c2): `t = gp[w] & mAB; d = (t - 1 <u mAB - 1)` by
`sbb`, `bucket[v1] += d; c2 += d`. `p1_d`: that `d` is `ISELEMENT(gp, a) != ISELEMENT(gp, b)`.
-/

namespace Track3.Targetcell
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g32 toInt_ofNat64 ofInt_ofBytes_toBytes jb_cond)

set_option linter.unusedSimpArgs false

theorem bit_twoPow (c : Nat) : bit c = BitVec.twoPow 64 (63 - c % 64) := by
  rw [Pure.bit_eq]
  unfold NautyVerified.Spec.bitAt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]

theorem twoPow_ne_zero64 {p : Nat} (hp : p < 64) : BitVec.twoPow 64 p ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_twoPow_of_lt hp] at this
  simp at this

theorem and_twoPow_ne (x : BitVec 64) {p : Nat} (hp : p < 64) :
    (x &&& BitVec.twoPow 64 p != 0#64) = x.getLsbD p := by
  rw [BitVec.and_twoPow]
  cases x.getLsbD p
  · simp
  · simp [twoPow_ne_zero64 hp]

/-- P1's `d`: with `mAB = bit a ||| bit b` (one word), `(x & mAB) - 1 <u mAB - 1` iff the two
bits of `x` differ. -/
theorem p1_d (x : BitVec 64) (a b : Nat) (hab : a / 64 = b / 64) :
    decide (((x &&& (bit a ||| bit b)) - 1#64).toNat < ((bit a ||| bit b) - 1#64).toNat) =
      ((x &&& bit a != 0#64) != (x &&& bit b != 0#64)) := by
  have hp : 63 - a % 64 < 64 := by omega
  have hq : 63 - b % 64 < 64 := by omega
  rw [bit_twoPow a, bit_twoPow b, and_twoPow_ne x hp, and_twoPow_ne x hq,
    BitVec.and_or_distrib_left, BitVec.and_twoPow, BitVec.and_twoPow]
  generalize 63 - a % 64 = p at hp
  generalize 63 - b % 64 = q at hq
  have tp := BitVec.toNat_twoPow_of_lt (w := 64) hp
  have tq := BitVec.toNat_twoPow_of_lt (w := 64) hq
  have p1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have q1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  by_cases e : p = q
  · subst e
    rw [BitVec.or_self]
    cases x.getLsbD p <;> simp [BitVec.toNat_sub] <;> omega
  · have h0 : BitVec.twoPow 64 p &&& BitVec.twoPow 64 q = 0#64 := by
      rw [BitVec.and_twoPow]
      split
      · rename_i h; rw [BitVec.getLsbD_twoPow] at h; simp at h; omega
      · rfl
    have hne : 2 ^ p ≠ 2 ^ q := by
      rcases Nat.lt_or_gt_of_ne e with h | h
      · exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) h)
      · exact Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) h)
    have hor : (BitVec.twoPow 64 p ||| BitVec.twoPow 64 q).toNat = 2 ^ p + 2 ^ q := by
      rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h0, BitVec.toNat_add, tp, tq]
      have : 2 ^ p ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ q ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      have : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
      omega
    cases hA : x.getLsbD p <;> cases hB : x.getLsbD q <;>
      simp only [BitVec.toNat_sub, hor, tp, tq, BitVec.toNat_or, BitVec.toNat_ofNat, ite_true,
        ite_false, Bool.false_eq_true, Nat.zero_or, Nat.or_zero] <;> simp <;> omega

section
variable [WellFormedLayout t3tcRProg]

set_option maxHeartbeats 1000000 in
theorem kbp1_body1 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt a b v2 v1 : Nat) (c2 : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapP1 P nnt a b v2 v1 c2 d)
    (hab : a / 64 = b / 64)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) (han : a < P.n) (hbn : b < P.n)
    (hw : 0 ≤ s.workperm (nnt + v1) ∧ s.workperm (nnt + v1) < P.n) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rA 45 ∧ At t P s fr q.data ∧ MapP1 P nnt a b v2 v1 c2 q.data ∧
        q.data.regs.rax.toBitVec = 0#64 - BitVec.ofNat 64 (kbPd P (s.workperm (nnt + v1)).toNat a b))
      ⟨d, rA rP1⟩ := by
  have hnl := hF.nlt
  have hnI : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
  have hw2 : s.workperm (nnt + v1) < 2147483648 := by omega
  obtain ⟨F, h1⟩ := wp_load ha.mem (i := nnt + v1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; rw [hm.r11, hm.rcx]; exact (rb_addrS _ _ v1 (by omega)).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    rb_sxN _ hw.1 hw2]
  sym =>
  kstep 1
  tactic =>
  rename_i pv cfv _ _ _ _
  have hpv : pv = BitVec.ofNat 64 ((s.workperm (nnt + v1)).toNat * P.M) := by
    simp only [pv, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    rw [hm.rbp, rb_mul]
  clear_value cfv pv; subst hpv
  have hMl := hF.Mlt
  have hrn : (s.workperm (nnt + v1)).toNat < P.n := (Int.toNat_lt hw.1).mpr hw.2
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  have hrow : P.M * (s.workperm (nnt + v1)).toNat + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hrn
  have ha64 : a / 64 < P.M := by have := hF.nM; omega
  obtain ⟨F1, hg1⟩ := g_load ha.mem (i := P.M * (s.workperm (nnt + v1)).toNat + a / 64) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg1 ?_
    tsimp; rw [hm.rdi]; exact rb_addrG _ _ _ _ (by
      have := Nat.mul_le_mul_left P.M (Nat.le_of_lt hrn); rw [Nat.mul_comm]; omega)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, wd,
    BitVec.ofInt_toInt]
  sym =>
  kstep 4
  tactic =>
  rename_i x4 b3 x2 st2 x1 st1 c x st
  have hc : c = (adj P.par (s.workperm (nnt + v1)).toNat a != adj P.par (s.workperm (nnt + v1)).toNat b) := by
    simp (config := {zetaDelta := true}) only [c, x1, x2, x4, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, hm.rsi, hm.r8, jb_cond]
    refine (p1_d _ a b hab).trans ?_
    simp only [adj, TP.par_g, TP.par_m, hab]
    rfl
  have hx : x = 0#64 - BitVec.ofNat 64 (kbPd P (s.workperm (nnt + v1)).toNat a b) := by
    simp only [x, BitVec.sub_self, kbPd, hc]
    cases (adj P.par (s.workperm (nnt + v1)).toNat a != adj P.par (s.workperm (nnt + v1)).toNat b) <;> rfl
  clear_value st x c st1 x1 st2 x2 x4
  subst hx
  exact .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨hm.rcx, hm.rdx, hm.rsi, hm.rdi, hm.r8, hm.r11, hm.rbp, hm.rbx, hm.r15⟩, rfl⟩

theorem rb_sub32 (x : Int) (dd : Nat) (h0 : 0 ≤ x) (h1 : x < 1073741824) (hd : dd ≤ 1) :
    (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) -
      BitVec.setWidth 32 (0#64 - BitVec.ofNat 64 dd)).toInt = x + dd := by
  have e : ∀ m : BitVec 32, m - BitVec.setWidth 32 (0#64 - BitVec.ofNat 64 dd) =
      BitVec.setWidth 32 (BitVec.ofNat 64 dd) + m := by
    rcases (show dd = 0 ∨ dd = 1 by omega) with rfl | rfl
    · intro m
      rw [show BitVec.setWidth 32 (0#64 - BitVec.ofNat 64 0) = 0#32 by decide,
        show BitVec.setWidth 32 (BitVec.ofNat 64 0) = 0#32 by decide]
      bv_omega
    · intro m
      rw [show BitVec.setWidth 32 (0#64 - BitVec.ofNat 64 1) = 0#32 - 1#32 by decide,
        show BitVec.setWidth 32 (BitVec.ofNat 64 1) = 1#32 by decide]
      bv_omega
  rw [e]; exact rb_add32 x dd h0 h1 hd

set_option maxHeartbeats 1000000 in
theorem kbp1_body2 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt a b v2 v1 : Nat) (c2 : Int) (dd : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapP1 P nnt a b v2 v1 c2 d)
    (hax : d.regs.rax.toBitVec = 0#64 - BitVec.ofNat 64 dd) (hdd : dd ≤ 1)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n)
    (hbk : 0 ≤ s.bucket v1 ∧ s.bucket v1 ≤ v2) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (v1 + 1 < v2 ∧ q.pc = rA rP1 ∧
          At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + dd) } fr q.data ∧
          MapP1 P nnt a b v2 (v1 + 1) (c2 + dd) q.data) ∨
        (v2 = v1 + 1 ∧ q.pc = rXP1 ∧
          At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + dd) } fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec = BitVec.ofInt 64 (c2 + dd)))
      ⟨d, rA 45⟩ := by
  have hnl := hF.nlt
  have hb : v1 < P.n + 2 := by omega
  have hbk2 : s.bucket v1 < 1073741824 := by
    have : ((v2 : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr (by omega)
    omega
  obtain ⟨F, h1⟩ := bucket_load ha.mem hb
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; rw [hm.r15, hm.rcx, idx_addrK 4 v1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; rw [hm.r15, hm.rcx, idx_addrK 4 v1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hm.r15, hm.rcx, idx_addrK 4 v1 (by omega), ← cellAddr, hax, rb_sub32 _ dd hbk.1 hbk2 hdd]
  have hm1 := bucket_store ha.mem hb (s.bucket v1 + dd)
  sym =>
  kstep 3
  tactic =>
  rename_i vdx _ vcx _ vc st
  have hvcx : vcx = BitVec.ofNat 64 (v1 + 1) := by
    simp only [vcx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hm.rcx]; exact rb_succ v1
  clear_value vcx; subst hvcx
  have hvdx : vdx = BitVec.ofInt 64 (c2 + dd) := by
    simp only [vdx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hm.rdx, hax, BitVec.ofInt_add,
      BitVec.ofInt_natCast]
    bv_omega
  clear_value vdx; subst hvdx
  have hl : (st.sf != st.of) = decide (v1 + 1 < v2) := by
    have := Track3.Refine.cond_l64 (BitVec.ofNat 64 (v1 + 1)) (BitVec.ofNat 64 v2)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [show decide (v1 + 1 < v2) = decide (((v1 + 1 : Nat) : Int) < ((v2 : Nat) : Int)) from
      decide_eq_decide.mpr Int.ofNat_lt.symm, ← this]
    simp (config := {zetaDelta := true}) only [st, vc, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      hm.rbx, toInt_ofNat64 (show v1 + 1 < 2^63 by omega), toInt_ofNat64 (show v2 < 2^63 by omega)]
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hc : v1 + 1 < v2
  · simp only [hl, decide_eq_true hc, ↓reduceIte]
    exact .done _ (Or.inl ⟨hc, rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩,
      ⟨rfl, by first | rfl | rw [BitVec.ofInt_add], hm.rsi, hm.rdi, hm.r8, hm.r11, hm.rbp, hm.rbx,
        hm.r15⟩⟩)
  · simp only [hl, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inr ⟨by omega, rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, ⟨hm.rbx, hm.r15⟩,
      by first | rfl | rw [BitVec.ofInt_add]⟩)

theorem kbp1_iter (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt a b v2 v1 : Nat) (c2 : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapP1 P nnt a b v2 v1 c2 d) (hab : a / 64 = b / 64)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) (han : a < P.n) (hbn : b < P.n)
    (hw : 0 ≤ s.workperm (nnt + v1) ∧ s.workperm (nnt + v1) < P.n)
    (hbk : 0 ≤ s.bucket v1 ∧ s.bucket v1 ≤ v2) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (v1 + 1 < v2 ∧ q.pc = rA rP1 ∧
          At t P { s with bucket := (upd s.bucket v1
            (s.bucket v1 + kbPd P (s.workperm (nnt + v1)).toNat a b)) } fr q.data ∧
          MapP1 P nnt a b v2 (v1 + 1) (c2 + kbPd P (s.workperm (nnt + v1)).toNat a b) q.data) ∨
        (v2 = v1 + 1 ∧ q.pc = rXP1 ∧
          At t P { s with bucket := (upd s.bucket v1
            (s.bucket v1 + kbPd P (s.workperm (nnt + v1)).toNat a b)) } fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec =
            BitVec.ofInt 64 (c2 + kbPd P (s.workperm (nnt + v1)).toNat a b)))
      ⟨d, rA rP1⟩ := by
  refine eventually_trans _ _ _ _
    (kbp1_body1 t P s fr d nnt a b v2 v1 c2 hF ha hm hab hv1 hv2 hnn han hbn hw) ?_
  rintro ⟨qd, qpc⟩ ⟨hpc, hA, hM, hax⟩
  simp only at hpc
  subst hpc
  exact kbp1_body2 t P s fr qd nnt a b v2 v1 c2 _ hF hA hM hax (kbPd_le _ _ _ _) hv1 hv2 hnn hbk

theorem kbp1_loop (t : MachineData) (P : TP) (fr : SF → Int) (nnt a b v2 : Nat)
    (hF : Fx P) (hab : a / 64 = b / 64) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) (han : a < P.n)
    (hbn : b < P.n) :
    ∀ (k v1 : Nat) (s : St) (c2 : Int) (d : MachineData),
      At t P s fr d → MapP1 P nnt a b v2 v1 c2 d → v1 < v2 → v2 - v1 ≤ k →
      (∀ v, v1 ≤ v → v < v2 → 0 ≤ s.bucket v ∧ s.bucket v ≤ v2) →
      (∀ v < v2, 0 ≤ s.workperm (nnt + v) ∧ s.workperm (nnt + v) < P.n) →
      Eventually (step1 t3tcRProg.toExecutable)
        (fun q => q.pc = rXP1 ∧
          At t P { s with bucket := (pairRow P.par s.workperm nnt a b v2 k v1 s.bucket c2).1 } fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec =
            BitVec.ofInt 64 (pairRow P.par s.workperm nnt a b v2 k v1 s.bucket c2).2)
        ⟨d, rA rP1⟩ := by
  intro k
  induction k with
  | zero => intro v1 s c2 d _ _ h1 h2; omega
  | succ k ih =>
    intro v1 s c2 d ha hm hv1 hk hbk hw
    have e : pairRow P.par s.workperm nnt a b v2 (k + 1) v1 s.bucket c2 =
        pairRow P.par s.workperm nnt a b v2 k (v1 + 1)
          (upd s.bucket v1 (s.bucket v1 + kbPd P (s.workperm (nnt + v1)).toNat a b))
          (c2 + kbPd P (s.workperm (nnt + v1)).toNat a b) := by
      simp only [pairRow, if_pos hv1, kbPd_eq]
    rw [e]
    refine eventually_trans _ _ _ _ (kbp1_iter t P s fr d nnt a b v2 v1 c2 hF ha hm hab hv1 hv2 hnn
      han hbn (hw v1 hv1) (hbk v1 (Nat.le_refl _) hv1)) ?_
    rintro ⟨qd, qpc⟩ (⟨hc, hpc, hA, hM⟩ | ⟨hc, hpc, hA, hR, hdx⟩)
    · simp only at hpc
      subst hpc
      exact ih (v1 + 1) _ _ qd hA hM hc (by omega)
        (fun v h1 h2 => by
          simp only [upd, if_neg (show v ≠ v1 by omega)]; exact hbk v (by omega) h2)
        hw
    · rw [kb_pairRow_stop _ _ _ _ _ _ k (v1 + 1) _ _ (by omega)]
      exact .done _ ⟨hpc, hA, hR, hdx⟩

/-- **P1** (`TSegP1`). -/
theorem tsegP1_ok : TSegP1 := by
  intro t P s fr d k nnt a b v2 v1 c2 bk' c2' hF ha _ hm hI hab hv1 hv2 han hbn _ _ hk hpr
  have h := kbp1_loop t P fr nnt a b v2 hF hab hv2 hI.nnt2 han hbn k v1 s c2 d ha hm hv1 hk
    (fun v _ h2 => hI.bk v (by omega)) (fun v hv => kb_rinv_wp2 hF hI v (by omega))
  rw [hpr] at h
  exact h

end

end Track3.Targetcell
