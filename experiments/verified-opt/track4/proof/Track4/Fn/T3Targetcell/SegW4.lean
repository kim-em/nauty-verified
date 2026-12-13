import Track4.Fn.T3Targetcell.SegW5

/-!
# `SegW4`: `.Ltc_W4` (the window row `v2`, bottom-tested over `v1`) to `.Ltc_R_store`
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq cond_l64 toInt_ofNat64 idx_addrK ofNat64_add_one ofInt_ofBytes_toBytes)

private theorem w_wpc_addr (p : BitVec 64) (nnt v1 : Nat) (hv : v1 < 2 ^ 61) :
    p + BitVec.ofNat 64 (4 * nnt) + BitVec.ofInt 64 ((BitVec.ofNat 64 v1).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 p (nnt + v1) := by
  rw [idx_addrK 4 v1 (by omega), cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 1000000 in
/-- W4's head (`.Ltc_W4` to `.Ltc_W5`): `gp = g + 8 m r` for `r = workperm[nnt + v1]`,
`w = wlo`, `s1 = s2 = 0`. -/
private theorem w4_head (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hfx : Fx P) (nnt lo hi v2 v1 : Nat) (c2 : Int) (r : Nat)
    (ha : At t P s fr d) (hm : MapW4 P nnt lo hi v2 v1 c2 d) (hidx : nnt + v1 < P.n)
    (hr : s.workperm (nnt + v1) = (r : Int)) (hrn : r < P.n) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun st' => st'.pc = tA kW5 ∧ At t P s fr st'.data ∧
        MapW5 P nnt lo hi v2 v1 c2 r lo 0#64 0#64 st'.data)
      ⟨d, tA kW4⟩ := by
  have hn := hfx.nlt
  have hMl := hfx.Mlt
  obtain ⟨F, hF⟩ := wp_load ha.mem (i := nnt + v1) hidx
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.r11, hm.rcx, w_wpc_addr _ _ _ (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hr0 : (0 : Int) ≤ (r : Int) := Int.natCast_nonneg r
  have hr1 : (r : Int) < 2 ^ 31 := by have : r < 2 ^ 31 := by omega
                                      exact_mod_cast this
  rw [hr, kcw_sx_nat hr0 hr1, Int.toNat_natCast]
  sym =>
  kstep 1
  tactic =>
  rename_i p _ _ _ _ _
  have hp : p = BitVec.ofNat 64 (r * P.M) := by
    simp (config := {zetaDelta := true}) only [hm.rbp, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      ← Nat.mul_mod]
  clear_value p; subst hp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .g) ?_
    tsimp; exact slot_eq0 ha.rsp
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.g, BitVec.ofInt_toInt]
  sym =>
  kstep 4
  tactic =>
  rename_i x9 _ x10 _
  have h9 : x9 = 0#32 := by simp (config := {zetaDelta := true}) only [x9, BitVec.xor_self]
  have h10 : x10 = 0#32 := by simp (config := {zetaDelta := true}) only [x10, BitVec.xor_self]
  clear_value x9 x10; subst h9 h10
  have hrM : r * P.M < 2 ^ 60 := by
    have := Nat.mul_lt_mul_of_lt_of_le hrn (Nat.le_refl P.M) hfx.M0
    have h2 : P.n * P.M < 1073741824 * 33554432 :=
      Nat.mul_lt_mul_of_lt_of_le hn (Nat.le_of_lt hMl) (by omega)
    omega
  refine .done _ ⟨rfl, ha.kcCongr rfl rfl rfl ha.mem,
    ⟨hm.kcCongr rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, hm.rdi, rfl, rfl⟩⟩
  tsimp
  rw [idx_addrK 8 _ (by omega), Nat.mul_comm r]

private theorem w_setnz (b : Bool) :
    (BitVec.setWidth 64 0#32).replaceLow (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 64 b.toNat := by
  cases b <;> rfl

private theorem w_setnz0 (b : Bool) :
    (0#64).replaceLow (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 64 b.toNat := by
  cases b <;> rfl

private theorem w_and_bool (b1 b2 : Bool) :
    BitVec.ofNat 32 (BitVec.ofNat 64 b1.toNat).toNat &&& BitVec.ofNat 32 (BitVec.ofNat 64 b2.toNat).toNat =
      BitVec.ofNat 32 (b1 && b2).toNat := by
  cases b1 <;> cases b2 <;> rfl

private theorem w_bump (x : Int) (b : Nat) (hx0 : 0 ≤ x) (hx1 : x + b < 2 ^ 31) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 b)) +
      BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))).toInt = x + b := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_eq, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, Int.add_comm]
  exact Track3.Refine.toInt_ofInt32 (by omega) hx1

private theorem w_zext_b (b : Nat) (hb : b ≤ 1) :
    BitVec.setWidth 64 (BitVec.ofNat 32 b) = BitVec.ofInt 64 (b : Int) := by
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- The row's increment for the pair `(v1, v2)`. -/
private def wD (S1 S2 : BitVec 64) : Int := if S1 ≠ 0 ∧ S2 ≠ 0 then 1 else 0

set_option maxHeartbeats 1000000 in
/-- W4's tail (after W5, index 195): `d = (s1 != 0) & (s2 != 0)`, `bucket[v1] += d`, `c2 += d`,
`++v1`, back to `.Ltc_W4` or on to `.Ltc_R_store`. -/
private theorem w4_tail (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hfx : Fx P) (nnt lo hi v2 v1 : Nat) (c2 : Int) (r w : Nat) (S1 S2 : BitVec 64)
    (ha : At t P s fr d) (hm : MapW5 P nnt lo hi v2 v1 c2 r w S1 S2 d) (hv : v1 < v2)
    (hv2 : v2 < P.n) (hb0 : 0 ≤ s.bucket v1) (hb1 : s.bucket v1 ≤ v2) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun st' => (v1 + 1 < v2 ∧ st'.pc = tA kW4 ∧
          At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + wD S1 S2) } fr st'.data ∧
          MapW4 P nnt lo hi v2 (v1 + 1) (c2 + wD S1 S2) st'.data) ∨
        (¬ v1 + 1 < v2 ∧ st'.pc = tA kRstore ∧
          At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + wD S1 S2) } fr st'.data ∧
          MapR P v2 st'.data ∧ st'.data.regs.rdx.toBitVec = BitVec.ofInt 64 (c2 + wD S1 S2)))
      ⟨d, tA kW5x⟩ := by
  have hn := hfx.nlt
  sym =>
  kstep 4
  tactic =>
  rename_i xa _ xb _ ta _
  have h1 : xa = 0#32 := by simp (config := {zetaDelta := true}) only [xa, BitVec.xor_self]
  have h2 : xb = 0#32 := by simp (config := {zetaDelta := true}) only [xb, BitVec.xor_self]
  have h3 : S1 = ta := by
    simp (config := {zetaDelta := true}) only [ta, hm.r9, BitVec.and_self, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
  clear_value xa xb ta; subst h1 h2 h3
  simp only [w_setnz]
  sym =>
  kstep 3
  tactic =>
  rename_i tb _ xand _
  have h4 : S2 = tb := by
    simp (config := {zetaDelta := true}) only [tb, hm.r10, BitVec.and_self, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
  clear_value tb; subst h4
  simp only [w_setnz0]
  have h5 : xand = BitVec.ofNat 32 ((!(S1 == BitVec.zero 64)) && !(S2 == BitVec.zero 64)).toNat := by
    simp (config := {zetaDelta := true}) only [xand, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      w_setnz0]
    exact w_and_bool _ _
  clear_value xand; subst h5
  generalize hb : ((!(S1 == BitVec.zero 64)) && !(S2 == BitVec.zero 64)) = b
  have hwd : wD S1 S2 = (b.toNat : Int) := by
    rw [← hb]
    unfold wD
    cases e1 : (S1 == BitVec.zero 64) <;> cases e2 : (S2 == BitVec.zero 64) <;>
      simp only [beq_iff_eq, beq_eq_false_iff_ne, BitVec.zero] at e1 e2
    all_goals first | (simp [e1, e2]; done) | (rw [if_pos ⟨e1, e2⟩]; rfl)
  rw [hwd]
  have hbl : b.toNat ≤ 1 := by cases b <;> decide
  clear hb hwd
  have hb1' : v1 < P.n + 2 := by omega
  have hv2i : (v2 : Int) < 2 ^ 30 := by
    have : v2 < 2 ^ 30 := by omega
    exact_mod_cast this
  have hbt : (b.toNat : Int) ≤ 1 := by exact_mod_cast hbl
  obtain ⟨F, hF⟩ := bucket_load ha.mem (i := v1) hb1'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.w4.r15, hm.w4.rcx, idx_addrK 4 v1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.w4.r15, hm.w4.rcx, idx_addrK 4 v1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  tsimp
  rw [hm.w4.r15, hm.w4.rcx, idx_addrK 4 v1 (by omega), ← cellAddr,
    w_bump (s.bucket v1) b.toNat hb0 (by omega)]
  have hmem := bucket_store ha.mem hb1' (s.bucket v1 + b.toNat)
  generalize Mem.storeInt d.dmem (cellAddr 4 P.pB v1) 4 (s.bucket v1 + b.toNat) = dm at hmem ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i vdx _
  have hdx : vdx = BitVec.ofInt 64 c2 + BitVec.ofInt 64 (b.toNat : Int) := by
    simp (config := {zetaDelta := true}) only [vdx, hm.w4.rdx, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, w_zext_b _ hbl]
    exact BitVec.add_comm _ _
  clear_value vdx; subst hdx
  sym =>
  kstep 1
  tactic =>
  rename_i vcx _
  have hcx : vcx = BitVec.ofNat 64 (v1 + 1) := by
    simp (config := {zetaDelta := true}) only [vcx, hm.w4.rcx, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    exact ofNat64_add_one v1
  clear_value vcx; subst hcx
  sym =>
  kstep 1
  tactic =>
  rename_i v sf
  have hc : (sf.sf != sf.of) = decide (v1 + 1 < v2) := by
    simp (config := {zetaDelta := true}) only [hm.w4.rbx, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_l64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value sf v
  have ha2 : At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + b.toNat) } fr
      { d with dmem := dm } := ha.kcCongr rfl rfl rfl hmem
  by_cases hvv : v1 + 1 < v2
  · have hd : decide (v1 + 1 < v2) = true := decide_eq_true hvv
    sym =>
    kstep 1
    tactic =>
    simp only [hc, hd, ↓reduceIte]
    refine .done _ (Or.inl ⟨hvv, rfl, ha2.kcCongr rfl rfl rfl ha2.mem,
      ⟨rfl, ?_, hm.w4.rdi, hm.w4.r8, hm.w4.r11, hm.w4.r12, hm.w4.rbp, hm.w4.rbx, hm.w4.r15⟩⟩)
    exact (BitVec.ofInt_add _ _).symm
  · have hd : decide (v1 + 1 < v2) = false := decide_eq_false hvv
    sym =>
    kstep 1
    tactic =>
    simp only [hc, hd, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨hvv, rfl, ha2.kcCongr rfl rfl rfl ha2.mem,
      ⟨hm.w4.rbx, hm.w4.r15⟩, rfl⟩)

private theorem winRow_succ (P : TP) (wp : Nat → Int) (ws : Nat → BitVec 64)
    (nnt lo hi v2 k v1 : Nat) (bk : Nat → Int) (c2 : Int) (hv : v1 < v2) :
    winRow P.par wp ws nnt lo hi v2 (k + 1) v1 bk c2 =
      winRow P.par wp ws nnt lo hi v2 k (v1 + 1)
        (upd bk v1 (bk v1 + wD (winWords P.par ws (wp (nnt + v1)).toNat hi (hi + 1 - lo) lo 0 0).1
          (winWords P.par ws (wp (nnt + v1)).toNat hi (hi + 1 - lo) lo 0 0).2))
        (c2 + wD (winWords P.par ws (wp (nnt + v1)).toNat hi (hi + 1 - lo) lo 0 0).1
          (winWords P.par ws (wp (nnt + v1)).toNat hi (hi + 1 - lo) lo 0 0).2) := by
  simp only [winRow, if_pos hv]; rfl

private theorem winRow_stop (P : TP) (wp : Nat → Int) (ws : Nat → BitVec 64)
    (nnt lo hi v2 k v1 : Nat) (bk : Nat → Int) (c2 : Int) (hv : ¬ v1 < v2) :
    winRow P.par wp ws nnt lo hi v2 k v1 bk c2 = (bk, c2) := by
  cases k <;> simp [winRow, hv]

private theorem w4_loop (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hfx : Fx P)
    (nnt lo hi v2 : Nat) (hlo : lo ≤ hi) (hM : hi < P.M) (hv2 : v2 < nnt)
    (hnnt : 2 * nnt ≤ P.n) (hr : ∀ v < v2, ∃ r : Nat, s.workperm (nnt + v) = (r : Int) ∧ r < P.n)
    (bk' : Nat → Int) (c2' : Int) :
    ∀ (k v1 : Nat) (bk : Nat → Int) (c2 : Int) (d : MachineData),
      At t P { s with bucket := bk } fr d → MapW4 P nnt lo hi v2 v1 c2 d → v1 < v2 →
      v2 - v1 ≤ k → (∀ v, v1 ≤ v → v < v2 → 0 ≤ bk v ∧ bk v ≤ v2) →
      winRow P.par s.workperm s.ws nnt lo hi v2 k v1 bk c2 = (bk', c2') →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kRstore ∧ At t P { s with bucket := bk' } fr st.data ∧
        MapR P v2 st.data ∧ st.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2')
      ⟨d, tA kW4⟩ := by
  intro k
  induction k with
  | zero => intro v1 bk c2 d _ _ hv hk; omega
  | succ k ih =>
    intro v1 bk c2 d ha hm hv hk hbk hw
    rw [winRow_succ P s.workperm s.ws nnt lo hi v2 k v1 bk c2 hv] at hw
    obtain ⟨r, hr1, hr2⟩ := hr v1 hv
    have hrt : (s.workperm (nnt + v1)).toNat = r := by rw [hr1]; rfl
    rw [hrt] at hw
    refine eventually_trans _ _ _ _
      (w4_head t P { s with bucket := bk } fr d hfx nnt lo hi v2 v1 c2 r ha hm (by omega) hr1 hr2) ?_
    rintro st1 ⟨hpc1, ha1, hm1⟩
    have e1 := segW5_ok t P { s with bucket := bk } fr st1.data (hi + 1 - lo) nnt lo hi v2 v1 c2 r
      lo 0#64 0#64 hfx ha1 hm1 hr2 hlo hM (Nat.le_refl _)
    rw [← hpc1] at e1
    refine eventually_trans _ _ _ _ e1 ?_
    rintro st2 ⟨hpc2, ha2, w', hm2⟩
    have hb := hbk v1 (Nat.le_refl _) hv
    have e2 := w4_tail t P { s with bucket := bk } fr st2.data hfx nnt lo hi v2 v1 c2 r w' _ _ ha2
      hm2 hv (by omega) hb.1 hb.2
    rw [← hpc2] at e2
    refine eventually_trans _ _ _ _ e2 ?_
    rintro st3 (⟨hvv, hpc3, ha3, hm3⟩ | ⟨hvv, hpc3, ha3, hm3, hdx3⟩)
    · have := ih (v1 + 1) _ _ st3.data ha3 hm3 hvv (by omega) (by
        intro v hv1 hv2'
        have h := hbk v (by omega) hv2'
        simp only [upd, show v ≠ v1 by omega, if_false]
        exact h) hw
      rw [← hpc3] at this
      exact this
    · rw [winRow_stop P s.workperm s.ws nnt lo hi v2 k (v1 + 1) _ _ hvv] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      exact .done _ ⟨hpc3, ha3, hm3, hdx3⟩

/-- **`SegW4`** proved. -/
theorem segW4_ok : SegW4 := by
  intro t P s fr d k nnt lo hi v2 v1 c2 bk' c2' hfx ha _ hm hri hv hv2 hlo hM _ _ hk hw
  have hr : ∀ v < v2, ∃ r : Nat, s.workperm (nnt + v) = (r : Int) ∧ r < P.n := by
    intro v hv'
    have h1 := hri.wpS v (by omega)
    have h2 := hri.wpC v (by omega)
    have h3 := hfx.lab (s.workperm v).toNat (by omega)
    refine ⟨(P.lab (s.workperm v).toNat).toNat, ?_, by omega⟩
    rw [h2]; omega
  have := w4_loop t P s fr hfx nnt lo hi v2 hlo hM hv2 hri.nnt2 hr bk' c2' k v1 s.bucket c2 d ha hm
    hv hk (fun v _ hv' => hri.bk v (by omega)) hw
  exact this

end Track3.Targetcell
