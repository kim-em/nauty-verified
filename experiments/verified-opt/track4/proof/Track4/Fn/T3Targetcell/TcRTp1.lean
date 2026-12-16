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

end

end Track3.Targetcell
