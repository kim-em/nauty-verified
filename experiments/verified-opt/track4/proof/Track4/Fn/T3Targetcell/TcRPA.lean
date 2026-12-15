import Track4.Fn.T3Targetcell.TcRHead

/-!
# `t3_tcR`'s P loop (two-position rows in two words), pieces (KB; ported from the it10 `SegPA`)

* `kbPd`: the row's `d` (`ISELEMENT(gp, a) != ISELEMENT(gp, b)`) as a natural;
* `kbp_body1` (`.Ltr_P` to directive 28: `rax = d`);
* `kbp_body2` (directive 28: `bucket[v1] += d; c2 += d; ++v1`, back to `.Ltr_P` or by
  `jmp .Ltc_R_store` to `rXP`).
-/

namespace Track3.Targetcell
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g32 toInt_ofNat64 ofInt_ofBytes_toBytes)

variable [WellFormedLayout t3tcRProg]
set_option linter.unusedSimpArgs false

theorem rb_addrS (p : BitVec 64) (i j : Nat) (hj : j < 2 ^ 61) :
    p + BitVec.ofNat 64 (4 * i) + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 p (i + j) := by
  rw [idx_addrK 4 j (by omega), BitVec.add_assoc, rb_add, cellAddr, Nat.mul_add]

theorem rb_addrG (g : BitVec 64) (M r q : Nat) (h : r * M < 2 ^ 60) :
    cellAddr 8 g (M * r + q) =
      g + BitVec.ofNat 64 (8 * q) + BitVec.ofInt 64 ((BitVec.ofNat 64 (r * M)).toInt * ((8 : Nat) : Int)) := by
  rw [idx_addrK 8 (r * M) (by omega), BitVec.add_assoc, rb_add, cellAddr, Nat.mul_comm r M]
  congr 2; omega

theorem rb_dval (X : BitVec 64) (A B : Bool) :
    BitVec.ofNat 32 ((BitVec.ofNat 64 ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8
      (BitVec.ofNat 64 (X.replaceLow (BitVec.ofNat 8 B.toNat)).toNat).toNat))).toNat >>> 0)).toNat >>> 0) ^^^
    BitVec.ofNat 32 ((BitVec.ofNat 64 (((BitVec.setWidth 64 (0#32)).replaceLow
      (BitVec.ofNat 8 A.toNat)).toNat >>> 0)).toNat >>> 0) =
    BitVec.ofNat 32 (if A != B then 1 else 0) := by
  simp only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat,
    Track4.Fn.setWidth_replaceLow _ _ (show 8 ≤ 64 by decide)]
  cases A <;> cases B <;> decide

/-- The P loop's `d` for row `r` (as a natural). -/
def kbPd (P : TP) (r a b : Nat) : Nat := if adj P.par r a != adj P.par r b then 1 else 0

set_option maxHeartbeats 1000000 in
theorem kbp_body1 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt a b v2 v1 : Nat) (c2 : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapP P nnt a b v2 v1 c2 d)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) (han : a < P.n) (hbn : b < P.n)
    (hw : 0 ≤ s.workperm (nnt + v1) ∧ s.workperm (nnt + v1) < P.n)
    (hbk : 0 ≤ s.bucket v1 ∧ s.bucket v1 ≤ v2) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rA 28 ∧ At t P s fr q.data ∧ MapP P nnt a b v2 v1 c2 q.data ∧
        q.data.regs.rax.toBitVec = BitVec.ofNat 64 (kbPd P (s.workperm (nnt + v1)).toNat a b))
      ⟨d, rA rP⟩ := by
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
  have hb64 : b / 64 < P.M := by have := hF.nM; omega
  obtain ⟨F1, hg1⟩ := g_load ha.mem (i := P.M * (s.workperm (nnt + v1)).toNat + a / 64) (by omega)
  obtain ⟨F2, hg2⟩ := g_load ha.mem (i := P.M * (s.workperm (nnt + v1)).toNat + b / 64) (by omega)
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg1 ?_
    tsimp; rw [hm.rdi]; exact rb_addrG _ _ _ _ (by
      have := Nat.mul_le_mul_left P.M (Nat.le_of_lt hrn); rw [Nat.mul_comm]; omega)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro af1
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg2 ?_
    tsimp; rw [hm.r9]; exact rb_addrG _ _ _ _ (by
      have := Nat.mul_le_mul_left P.M (Nat.le_of_lt hrn); rw [Nat.mul_comm]; omega)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro af2
  sym =>
  kstep 3
  tactic =>
  rename_i x3 _ x1 _
  have hx : x3 = 0#32 := by simp (config := {zetaDelta := true}) only [x3, BitVec.xor_self]
  clear_value x3; subst hx
  have hx1 : x1 = BitVec.ofNat 32 (if adj P.par (s.workperm (nnt + v1)).toNat a !=
      adj P.par (s.workperm (nnt + v1)).toNat b then 1 else 0) := by
    simp only [x1, rb_dval]
    simp only [rb_ofInt8, wd, BitVec.ofInt_toInt, hm.rsi, hm.r8, adj, TP.par_g, TP.par_m]
    rfl
  clear_value x1; subst hx1
  refine .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨hm.rcx, hm.rdx, hm.rsi, hm.rdi, hm.r8, hm.r9, hm.r11, hm.rbp, hm.rbx, hm.r15⟩, ?_⟩
  show BitVec.setWidth 64 (BitVec.ofNat 32 _) = _
  unfold kbPd; split <;> rfl

theorem rb_add32 (x : Int) (dd : Nat) (h0 : 0 ≤ x) (h1 : x < 1073741824) (hd : dd ≤ 1) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 dd) + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))).toInt =
      x + dd := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, Track3.Refine.setWidth32_ofNat,
    show BitVec.ofInt 32 x = BitVec.ofNat 32 x.toNat by
      rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0], ← BitVec.ofNat_add,
    Track3.Refine.toInt_ofNat32 (by omega)]
  omega

set_option maxHeartbeats 1000000 in
theorem kbp_body2 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt a b v2 v1 : Nat) (c2 : Int) (dd : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapP P nnt a b v2 v1 c2 d)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 dd) (hdd : dd ≤ 1)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n)
    (hbk : 0 ≤ s.bucket v1 ∧ s.bucket v1 ≤ v2) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (v1 + 1 < v2 ∧ q.pc = rA rP ∧
          At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + dd) } fr q.data ∧
          MapP P nnt a b v2 (v1 + 1) (c2 + dd) q.data) ∨
        (v2 = v1 + 1 ∧ q.pc = rXP ∧
          At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + dd) } fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec = BitVec.ofInt 64 (c2 + dd)))
      ⟨d, rA 28⟩ := by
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
  rw [hm.r15, hm.rcx, idx_addrK 4 v1 (by omega), ← cellAddr, hax, rb_add32 _ dd hbk.1 hbk2 hdd]
  have hm1 := bucket_store ha.mem hb (s.bucket v1 + dd)
  sym =>
  kstep 3
  tactic =>
  rename_i vdx _ vcx _ vc st
  have hvcx : vcx = BitVec.ofNat 64 (v1 + 1) := by
    simp only [vcx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hm.rcx]; exact rb_succ v1
  clear_value vcx; subst hvcx
  have hvdx : vdx = BitVec.ofInt 64 c2 + BitVec.ofInt 64 dd := by
    simp only [vdx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hm.rdx, hax, BitVec.ofInt_natCast]
    exact BitVec.add_comm _ _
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
      ⟨rfl, by rw [BitVec.ofInt_add], hm.rsi, hm.rdi, hm.r8, hm.r9, hm.r11, hm.rbp, hm.rbx, hm.r15⟩⟩)
  · simp only [hl, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inr ⟨by omega, rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, ⟨hm.rbx, hm.r15⟩, rfl⟩)

end Track3.Targetcell
