import Track4.Fn.T3Targetcell.TcRTp1Prog
import Track4.Fn.T3Targetcell.TcRP1

/-!
# `TSegT`: `t3_tp1`, `t3_tcR`'s branchy P1 loop (iteration 16, D16-TP)

`t3_tcR`'s `.Ltr_P1s` is now `jmp t3_tp1` (`t3tp1Prog`, chunk096 at `0x40c040`). `t3_tp1` does
`.Ltr_P1s`'s `orq %r8, %rsi; leaq -1(%rsi), %r8`, then the same bottom-tested loop as the old
`.Ltr_P1` (`rcx` v1, `rdx` c2): `t = gp[wa] & mAB`, and when `t - 1 <u mAB - 1` (`p1_d`: the two
bits differ) `++bucket[v1]` and `++c2` (`.Ltp_hit`); it leaves by `jmp .Ltc_R_store` (`pXT`)
with the old loop's `rdx`, bucket, `rbx`, `r15` (`MapR`). Model: `pairRow`, as for the old loop.
-/

namespace Track3.Targetcell
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g32 toInt_ofNat64 ofInt_ofBytes_toBytes jb_cond)

set_option linter.unusedSimpArgs false

abbrev pL : Nat := 2          -- `.Ltp_l` (head, bottom-tested: rcx v1, rdx c2)
abbrev pN : Nat := 10         -- `.Ltp_n` (`++v1`, the loop test)
abbrev pX : Nat := 14         -- `jmp .Ltc_R_store`
abbrev pHit : Nat := 15       -- `.Ltp_hit` (`++bucket[v1]`, `++c2`)

/-- `rb_addrS` (`TcRPA`) without its `t3tcRProg` layout argument. -/
theorem tp_addrS (p : BitVec 64) (i j : Nat) (hj : j < 2 ^ 61) :
    p + BitVec.ofNat 64 (4 * i) + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 p (i + j) := by
  rw [idx_addrK 4 j (by omega), BitVec.add_assoc, rb_add, cellAddr, Nat.mul_add]

/-- `rb_addrG` (`TcRPA`) without its `t3tcRProg` layout argument. -/
theorem tp_addrG (g : BitVec 64) (M r q : Nat) (h : r * M < 2 ^ 60) :
    cellAddr 8 g (M * r + q) =
      g + BitVec.ofNat 64 (8 * q) + BitVec.ofInt 64 ((BitVec.ofNat 64 (r * M)).toInt * ((8 : Nat) : Int)) := by
  rw [idx_addrK 8 (r * M) (by omega), BitVec.add_assoc, rb_add, cellAddr, Nat.mul_comm r M]
  congr 2; omega

/-- `rb_add32` (`TcRPA`) without its `t3tcRProg` layout argument. -/
theorem tp_add32 (x : Int) (dd : Nat) (h0 : 0 ≤ x) (h1 : x < 1073741824) (hd : dd ≤ 1) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 dd) + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))).toInt =
      x + dd := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, Track3.Refine.setWidth32_ofNat,
    show BitVec.ofInt 32 x = BitVec.ofNat 32 x.toNat by
      rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0], ← BitVec.ofNat_add,
    Track3.Refine.toInt_ofNat32 (by omega)]
  omega

theorem tp_pairRow_stop (P : Par) (wp : Nat → Int) (nnt a b v2 : Nat) :
    ∀ (k v1 : Nat) (bk : Nat → Int) (c2 : Int), ¬ v1 < v2 →
      pairRow P wp nnt a b v2 k v1 bk c2 = (bk, c2)
  | 0, _, _, _, _ => rfl
  | k + 1, v1, bk, c2, h => by simp only [pairRow, if_neg h]

theorem tp_kbPd_eq (P : TP) (r a b : Nat) :
    ((kbPd P r a b : Nat) : Int) = if adj P.par r a != adj P.par r b then 1 else 0 := by
  unfold kbPd; split <;> rfl

/-- The cached first vertices `workperm[nnt + v]` (`v < nnt`) are vertices (`kb_rinv_wp2`). -/
theorem tp_rinv_wp2 {P : TP} {nnt v2 : Nat} {s : St} (hF : Fx P) (hI : RInv P nnt v2 s) :
    ∀ v < nnt, 0 ≤ s.workperm (nnt + v) ∧ s.workperm (nnt + v) < P.n := by
  intro v hv
  have h1 := hI.wpS v hv
  rw [hI.wpC v hv]
  have hlt : (s.workperm v).toNat < P.n := by
    have : s.workperm v < (P.n : Int) := by omega
    exact (Int.toNat_lt h1.1).mpr this
  exact hF.lab _ hlt

section
variable [WellFormedLayout t3tp1Prog]

/-- The address of directive `k` of `t3tp1Prog`. -/
noncomputable abbrev pA (k : Nat) : Int64 := t3tp1Prog.toExecutable.addrOf k

/-- The exit: `jmp .Ltc_R_store`. -/
noncomputable abbrev pXT : Int64 := pA (pX + 1) + -7294

set_option maxHeartbeats 1000000 in
/-- `orq %r8, %rsi; leaq -1(%rsi), %r8`: `MapP` to `MapP1`. -/
theorem tp_setup (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt a b v2 v1 : Nat) (c2 : Int) (ha : At t P s fr d) (hm : MapP P nnt a b v2 v1 c2 d) :
    Eventually (step1 t3tp1Prog.toExecutable)
      (fun q => q.pc = pA pL ∧ At t P s fr q.data ∧ MapP1 P nnt a b v2 v1 c2 q.data)
      ⟨d, pA 0⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨hm.rcx, hm.rdx, ?_, hm.rdi, ?_, hm.r11, hm.rbp, hm.rbx, hm.r15⟩⟩
  · simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv, hm.rsi, hm.r8,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv, hm.rsi, hm.r8,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [BitVec.ofInt_toInt]
    have e : ∀ y : BitVec 64, y + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-1) = y - 1#64 := by
      intro y; bv_omega
    exact e _

set_option maxHeartbeats 1000000 in
theorem tp_body1 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt a b v2 v1 : Nat) (c2 : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapP1 P nnt a b v2 v1 c2 d)
    (hab : a / 64 = b / 64)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) (han : a < P.n) (hbn : b < P.n)
    (hw : 0 ≤ s.workperm (nnt + v1) ∧ s.workperm (nnt + v1) < P.n) :
    Eventually (step1 t3tp1Prog.toExecutable)
      (fun q => At t P s fr q.data ∧ MapP1 P nnt a b v2 v1 c2 q.data ∧
        ((kbPd P (s.workperm (nnt + v1)).toNat a b = 1 ∧ q.pc = pA pHit) ∨
         (kbPd P (s.workperm (nnt + v1)).toNat a b = 0 ∧ q.pc = pA pN)))
      ⟨d, pA pL⟩ := by
  have hnl := hF.nlt
  have hnI : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
  have hw2 : s.workperm (nnt + v1) < 2147483648 := by omega
  obtain ⟨F, h1⟩ := wp_load ha.mem (i := nnt + v1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; rw [hm.r11, hm.rcx]; exact (tp_addrS _ _ v1 (by omega)).symm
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
    tsimp; rw [hm.rdi]; exact tp_addrG _ _ _ _ (by
      have := Nat.mul_le_mul_left P.M (Nat.le_of_lt hrn); rw [Nat.mul_comm]; omega)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, wd,
    BitVec.ofInt_toInt]
  sym =>
  kstep 3
  tactic =>
  rename_i x2 st2 x1 st1 x st
  have hc : st.cf = (adj P.par (s.workperm (nnt + v1)).toNat a != adj P.par (s.workperm (nnt + v1)).toNat b) := by
    simp (config := {zetaDelta := true}) only [st, x, x1, x2, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, hm.rsi, hm.r8, jb_cond]
    refine (p1_d _ a b hab).trans ?_
    simp only [adj, TP.par_g, TP.par_m, hab]
    rfl
  clear_value st x st1 x1 x2
  sym =>
  kstep 1
  tactic =>
  by_cases hd : (adj P.par (s.workperm (nnt + v1)).toNat a != adj P.par (s.workperm (nnt + v1)).toNat b) = true
  · simp only [hc, hd, ↓reduceIte]
    exact .done _ ⟨ha.kbCongr rfl rfl rfl rfl,
      ⟨hm.rcx, hm.rdx, hm.rsi, hm.rdi, hm.r8, hm.r11, hm.rbp, hm.rbx, hm.r15⟩,
      Or.inl ⟨by simp only [kbPd, hd, ↓reduceIte], rfl⟩⟩
  · simp only [hc, hd, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨ha.kbCongr rfl rfl rfl rfl,
      ⟨hm.rcx, hm.rdx, hm.rsi, hm.rdi, hm.r8, hm.r11, hm.rbp, hm.rbx, hm.r15⟩,
      Or.inr ⟨by simp only [kbPd, hd, Bool.false_eq_true, ↓reduceIte], rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- `.Ltp_hit`: `addl $1, (%r15,%rcx,4); incq %rdx; jmp .Ltp_n`. -/
theorem tp_hit (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt a b v2 v1 : Nat) (c2 : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapP1 P nnt a b v2 v1 c2 d)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n)
    (hbk : 0 ≤ s.bucket v1 ∧ s.bucket v1 ≤ v2) :
    Eventually (step1 t3tp1Prog.toExecutable)
      (fun q => q.pc = pA pN ∧ At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + 1) } fr q.data ∧
        MapP1 P nnt a b v2 v1 (c2 + 1) q.data)
      ⟨d, pA pHit⟩ := by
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
  rw [hm.r15, hm.rcx, idx_addrK 4 v1 (by omega), ← cellAddr,
    show (1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.bucket v1)))).toInt = s.bucket v1 + 1 from by
      rw [show (1#32) = BitVec.setWidth 32 (BitVec.ofNat 64 1) from by decide]
      exact tp_add32 _ 1 hbk.1 hbk2 (by decide)]
  have hm1 := bucket_store ha.mem hb (s.bucket v1 + 1)
  sym =>
  kstep 2
  tactic =>
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩,
    ⟨hm.rcx, by
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hm.rdx,
        BitVec.ofInt_add]
      rfl, hm.rsi, hm.rdi, hm.r8, hm.r11, hm.rbp, hm.rbx, hm.r15⟩⟩

set_option maxHeartbeats 1000000 in
/-- `.Ltp_n`: `incq %rcx; cmpq %rbx, %rcx; jl .Ltp_l; jmp .Ltc_R_store`. -/
theorem tp_next (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt a b v2 v1 : Nat) (c2 : Int)
    (ha : At t P s fr d) (hm : MapP1 P nnt a b v2 v1 c2 d)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) (hnl : P.n < 1073741824) :
    Eventually (step1 t3tp1Prog.toExecutable)
      (fun q => (v1 + 1 < v2 ∧ q.pc = pA pL ∧ At t P s fr q.data ∧
          MapP1 P nnt a b v2 (v1 + 1) c2 q.data) ∨
        (v2 = v1 + 1 ∧ q.pc = pXT ∧ At t P s fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2))
      ⟨d, pA pN⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i vcx _ vc st
  have hvcx : vcx = BitVec.ofNat 64 (v1 + 1) := by
    simp only [vcx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hm.rcx]; exact rb_succ v1
  clear_value vcx; subst hvcx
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
    exact .done _ (Or.inl ⟨hc, rfl, ha.kbCongr rfl rfl rfl rfl,
      ⟨rfl, hm.rdx, hm.rsi, hm.rdi, hm.r8, hm.r11, hm.rbp, hm.rbx, hm.r15⟩⟩)
  · simp only [hl, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inr ⟨by omega, rfl, ha.kbCongr rfl rfl rfl rfl, ⟨hm.rbx, hm.r15⟩, hm.rdx⟩)

/-- One pass of the loop: `.Ltp_l` to `.Ltp_n` (through `.Ltp_hit` when the bits differ), then
the loop test. -/
theorem tp_iter (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt a b v2 v1 : Nat) (c2 : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapP1 P nnt a b v2 v1 c2 d) (hab : a / 64 = b / 64)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) (han : a < P.n) (hbn : b < P.n)
    (hw : 0 ≤ s.workperm (nnt + v1) ∧ s.workperm (nnt + v1) < P.n)
    (hbk : 0 ≤ s.bucket v1 ∧ s.bucket v1 ≤ v2) :
    Eventually (step1 t3tp1Prog.toExecutable)
      (fun q => (v1 + 1 < v2 ∧ q.pc = pA pL ∧
          At t P { s with bucket := (upd s.bucket v1
            (s.bucket v1 + kbPd P (s.workperm (nnt + v1)).toNat a b)) } fr q.data ∧
          MapP1 P nnt a b v2 (v1 + 1) (c2 + kbPd P (s.workperm (nnt + v1)).toNat a b) q.data) ∨
        (v2 = v1 + 1 ∧ q.pc = pXT ∧
          At t P { s with bucket := (upd s.bucket v1
            (s.bucket v1 + kbPd P (s.workperm (nnt + v1)).toNat a b)) } fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec =
            BitVec.ofInt 64 (c2 + kbPd P (s.workperm (nnt + v1)).toNat a b)))
      ⟨d, pA pL⟩ := by
  have hnl := hF.nlt
  refine eventually_trans _ _ _ _
    (tp_body1 t P s fr d nnt a b v2 v1 c2 hF ha hm hab hv1 hv2 hnn han hbn hw) ?_
  rintro ⟨qd, qpc⟩ ⟨hA, hM, ⟨hd, hpc⟩ | ⟨hd, hpc⟩⟩
  · simp only at hpc
    subst hpc
    rw [hd]
    refine eventually_trans _ _ _ _ (tp_hit t P s fr qd nnt a b v2 v1 c2 hF hA hM hv1 hv2 hnn hbk) ?_
    rintro ⟨qd2, qpc2⟩ ⟨hpc2, hA2, hM2⟩
    simp only at hpc2
    subst hpc2
    exact tp_next t P _ fr qd2 nnt a b v2 v1 _ hA2 hM2 hv1 hv2 hnn hnl
  · simp only at hpc
    subst hpc
    rw [hd]
    have e : upd s.bucket v1 (s.bucket v1) = s.bucket := by
      funext v; simp only [upd]; split <;> simp_all
    rw [show ((0 : Nat) : Int) = 0 from rfl]
    simp only [Int.add_zero]
    rw [e]
    exact tp_next t P s fr qd nnt a b v2 v1 c2 hA hM hv1 hv2 hnn hnl

theorem tp_loop (t : MachineData) (P : TP) (fr : SF → Int) (nnt a b v2 : Nat)
    (hF : Fx P) (hab : a / 64 = b / 64) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) (han : a < P.n)
    (hbn : b < P.n) :
    ∀ (k v1 : Nat) (s : St) (c2 : Int) (d : MachineData),
      At t P s fr d → MapP1 P nnt a b v2 v1 c2 d → v1 < v2 → v2 - v1 ≤ k →
      (∀ v, v1 ≤ v → v < v2 → 0 ≤ s.bucket v ∧ s.bucket v ≤ v2) →
      (∀ v < v2, 0 ≤ s.workperm (nnt + v) ∧ s.workperm (nnt + v) < P.n) →
      Eventually (step1 t3tp1Prog.toExecutable)
        (fun q => q.pc = pXT ∧
          At t P { s with bucket := (pairRow P.par s.workperm nnt a b v2 k v1 s.bucket c2).1 } fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec =
            BitVec.ofInt 64 (pairRow P.par s.workperm nnt a b v2 k v1 s.bucket c2).2)
        ⟨d, pA pL⟩ := by
  intro k
  induction k with
  | zero => intro v1 s c2 d _ _ h1 h2; omega
  | succ k ih =>
    intro v1 s c2 d ha hm hv1 hk hbk hw
    have e : pairRow P.par s.workperm nnt a b v2 (k + 1) v1 s.bucket c2 =
        pairRow P.par s.workperm nnt a b v2 k (v1 + 1)
          (upd s.bucket v1 (s.bucket v1 + kbPd P (s.workperm (nnt + v1)).toNat a b))
          (c2 + kbPd P (s.workperm (nnt + v1)).toNat a b) := by
      simp only [pairRow, if_pos hv1, tp_kbPd_eq]
    rw [e]
    refine eventually_trans _ _ _ _ (tp_iter t P s fr d nnt a b v2 v1 c2 hF ha hm hab hv1 hv2 hnn
      han hbn (hw v1 hv1) (hbk v1 (Nat.le_refl _) hv1)) ?_
    rintro ⟨qd, qpc⟩ (⟨hc, hpc, hA, hM⟩ | ⟨hc, hpc, hA, hR, hdx⟩)
    · simp only at hpc
      subst hpc
      exact ih (v1 + 1) _ _ qd hA hM hc (by omega)
        (fun v h1 h2 => by
          simp only [upd, if_neg (show v ≠ v1 by omega)]; exact hbk v (by omega) h2)
        hw
    · rw [tp_pairRow_stop _ _ _ _ _ _ k (v1 + 1) _ _ (by omega)]
      exact .done _ ⟨hpc, hA, hR, hdx⟩

end

/-- **TP** (`t3_tp1`, entered from `t3_tcR`'s `.Ltr_P1s` by `jmp t3_tp1` with `.Ltr_P1s`'s map
`MapP` and `a`, `b` in one word): the two-position row, by `jmp .Ltc_R_store` to `pXT`, with the
same post as the old `TSegP1`. -/
def TSegT [WellFormedLayout t3tp1Prog] : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (k nnt a b v2 v1 : Nat) (c2 : Int) (bk' : Nat → Int) (c2' : Int),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapP P nnt a b v2 v1 c2 d → RInv P nnt v2 s →
    a / 64 = b / 64 →
    v1 < v2 → v2 < nnt → a < P.n → b < P.n → 0 ≤ c2 → c2 ≤ v1 → v2 - v1 ≤ k →
    pairRow P.par s.workperm nnt a b v2 k v1 s.bucket c2 = (bk', c2') →
    Eventually (step1 t3tp1Prog.toExecutable)
      (fun st => st.pc = pXT ∧ At t P { s with bucket := bk' } fr st.data ∧
        MapR P v2 st.data ∧ st.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2')
      ⟨d, pA 0⟩

/-- **TP** proved. -/
theorem tsegT_ok [WellFormedLayout t3tp1Prog] : TSegT := by
  intro t P s fr d k nnt a b v2 v1 c2 bk' c2' hF ha _ hm hI hab hv1 hv2 han hbn _ _ hk hpr
  refine eventually_trans _ _ _ _ (tp_setup t P s fr d nnt a b v2 v1 c2 ha hm) ?_
  rintro ⟨qd, qpc⟩ ⟨hpc, hA, hM⟩
  simp only at hpc
  subst hpc
  have h := tp_loop t P fr nnt a b v2 hF hab hv2 hI.nnt2 han hbn k v1 s c2 qd hA hM hv1 hk
    (fun v _ h2 => hI.bk v (by omega)) (fun v hv => tp_rinv_wp2 hF hI v (by omega))
  rw [hpr] at h
  exact h

end Track3.Targetcell
