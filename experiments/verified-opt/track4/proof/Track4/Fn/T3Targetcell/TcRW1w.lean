import Track4.Fn.T3Targetcell.TcRSegs
import Track4.Fn.T3Targetcell.TcRW1
import Track4.Fn.T3Targetcell.TcRHead

/-!
# `TSegW1w`: `t3_tcR`'s one-word window row (`.Ltr_W1w`)

W3 (`.Ltr_W3`, do-while, `rsi` j, `r10` ws): `ws |= bit(lab[j])` over the cell, in a register;
then W4 (`.Ltr_W4`, bottom-tested): `d = ((gp[wlo] & ws) - 1 <u ws - 1)` (`w_d`: `ws` meets
both `gp[wlo]` and its complement), to `rXW4`. The pure facts: `w_d`, `wRange_cell`,
`wRange_wend` (the range covers the cell `st .. e`).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track3.Refine (at_eq store_eq idx_addrK cond_g32 cond_l64 toInt_ofNat64 toInt_ofNat32
  ofInt_ofBytes_toBytes jb_cond setWidth32_ofNat)

set_option linter.unusedSimpArgs false

theorem w_xor_and_eq (t g : BitVec 64) : t ^^^ (t &&& g) = t &&& ~~~g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases t.getLsbD i <;> cases g.getLsbD i <;> rfl

theorem bv_ne_zero_toNat {x : BitVec 64} : x ≠ 0#64 ↔ x.toNat ≠ 0 := by
  constructor
  · intro h h'; exact h (BitVec.eq_of_toNat_eq (by simp [h']))
  · intro h h'; subst h'; exact h rfl

/-- W1w's and W4's `d`: `(x & W) - 1 <u W - 1` iff the word `W` meets both `x` and `~x`. -/
theorem w_d (x W : BitVec 64) :
    decide (((x &&& W) - 1#64).toNat < (W - 1#64).toNat) =
      decide (W &&& x ≠ 0#64 ∧ W &&& ~~~x ≠ 0#64) := by
  have ht : (x &&& W).toNat ≤ W.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  have e2 : W &&& ~~~x = W ^^^ (x &&& W) := by
    rw [← w_xor_and_eq, BitVec.and_comm x W]
  have hx : W ^^^ (x &&& W) = 0#64 ↔ W = x &&& W := by
    constructor
    · intro h
      have := congrArg (· ^^^ (x &&& W)) h
      simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at this
      exact this
    · intro h; rw [← h, BitVec.xor_self]
  rw [e2, BitVec.and_comm W x]
  have hW := W.isLt
  apply decide_eq_decide.mpr
  generalize x &&& W = t at ht hx ⊢
  by_cases h0 : t = 0#64
  · subst h0
    simp only [ne_eq, not_true_eq_false, false_and, iff_false, Nat.not_lt]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have : (0#64).toNat = 0 := rfl
    have : (1#64).toNat = 1 := rfl
    omega
  · by_cases h1 : W = t
    · subst h1
      simp only [BitVec.xor_self, ne_eq, not_true_eq_false, and_false, iff_false]
      omega
    · have a1 := (bv_ne_zero_toNat).mp h0
      have a2 : t.toNat ≠ W.toNat := fun h => h1 (BitVec.eq_of_toNat_eq h).symm
      have a3 : W ^^^ t ≠ 0#64 := fun h => h1 (hx.mp h)
      simp only [ne_eq, h0, not_false_eq_true, a3, and_self, iff_true]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have : (1#64).toNat = 1 := rfl
      have := t.isLt
      omega

/-- W1's model: the cell after `j` ends at some `e'`, and all its positions' words are in the
returned range. -/
theorem wRange_cell (P : Par) :
    ∀ (k j lo hi lo' hi' : Nat), wRange P k j lo hi = some (lo', hi') →
      lo' ≤ lo ∧ hi ≤ hi' ∧ ∃ e', j < e' ∧ ¬ P.ptn e' > P.level ∧
        (∀ i, j < i → i < e' → P.ptn i > P.level) ∧
        ∀ i, j < i → i ≤ e' → lo' ≤ (P.lab i).toNat / 64 ∧ (P.lab i).toNat / 64 ≤ hi'
  | 0, _, _, _, _, _, h => by simp [wRange] at h
  | k + 1, j, lo, hi, lo', hi', h => by
    simp only [wRange] at h
    split at h
    · rename_i hp
      obtain ⟨a1, a2, e', b1, b2, b3, b4⟩ := wRange_cell P k (j + 1) _ _ lo' hi' h
      refine ⟨by split at a1 <;> omega, by split at a2 <;> omega, e', by omega, b2,
        fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
      · by_cases e : i = j + 1
        · subst e; exact hp
        · exact b3 i (by omega) h2
      · by_cases e : i = j + 1
        · subst e; split at a1 <;> split at a2 <;> omega
        · exact b4 i (by omega) h2
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      refine ⟨by split <;> omega, by split <;> omega, j + 1, by omega, hp, fun i h1 h2 => by omega,
        fun i h1 h2 => ?_⟩
      have : i = j + 1 := by omega
      subst this
      constructor <;> split <;> omega

/-- With `WEnd P st e`, the range covers the whole cell `st .. e`. -/
theorem wRange_wend (P : TP) {st e lo hi : Nat} (hw : WEnd P st e)
    (hr : wRange P.par P.n st ((P.lab st).toNat / 64) ((P.lab st).toNat / 64) = some (lo, hi)) :
    ∀ i, st ≤ i → i ≤ e → lo ≤ (P.lab i).toNat / 64 ∧ (P.lab i).toNat / 64 ≤ hi := by
  obtain ⟨a1, a2, e', b1, b2, b3, b4⟩ := wRange_cell P.par _ _ _ _ _ _ hr
  have he : e' = e := by
    rcases Nat.lt_trichotomy e' e with h | h | h
    · exact absurd (hw.2.2.2 e' b1 h) b2
    · exact h
    · exact absurd (b3 e hw.1 h) hw.2.2.1
  subst he
  intro i h1 h2
  by_cases h : i = st
  · subst h; exact ⟨a1, a2⟩
  · exact b4 i (by omega) h2

/-- `.Ltr_W3` (W1w's fill): `rsi` j, `r10` the word so far, `rdi` wlo, `r11` level, `r12` lab,
`r13` ptn, `rdx` 0, `rbx` v2, `r15` bucket. -/
structure MapW3w (P : TP) (v2 j lo : Nat) (acc : BitVec 64) (d : MachineData) : Prop where
  rsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 j
  r10 : d.regs.r10.toBitVec = acc
  rdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 lo
  r11 : d.regs.r11.toBitVec = BitVec.ofNat 64 P.level
  r12 : d.regs.r12.toBitVec = P.pl
  r13 : d.regs.r13.toBitVec = P.pp
  rdx : d.regs.rdx.toBitVec = 0#64
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB

theorem lea1 (j : Nat) :
    BitVec.ofNat 64 j + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1) = BitVec.ofNat 64 (j + 1) := by
  rw [show Int64.toInt 1 = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

section
variable [WellFormedLayout t3tcRProg]

set_option maxHeartbeats 1000000 in
theorem w3_body2 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hfx : Fx P) (v2 j lo : Nat) (acc : BitVec 64) (ha : At t P s fr d)
    (hm : MapW3w P v2 j lo acc d) (h9 : d.regs.r9.toBitVec = bit (P.lab j).toNat) (hj : j < P.n) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (P.ptn j > P.level ∧ q.pc = rA rW3 ∧ At t P s fr q.data ∧
          MapW3w P v2 (j + 1) lo (acc ||| bit (P.lab j).toNat) q.data) ∨
        (¬ P.ptn j > P.level ∧ q.pc = rA 143 ∧ At t P s fr q.data ∧
          MapW3w P v2 (j + 1) lo (acc ||| bit (P.lab j).toNat) q.data))
      ⟨d, rA 139⟩ := by
  have hn := hfx.nlt
  have hp := hfx.ptn j hj
  obtain ⟨F, hF⟩ := ptn_load ha.mem (i := j) hj
  sym =>
  kstep 1
  tactic =>
  rename_i v sf
  have hv : v = acc ||| bit (P.lab j).toNat := by
    simp (config := {zetaDelta := true}) only [v, hm.r10, h9, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
  clear_value v; subst hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.r13, hm.rsi, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v sf
  have hc : (!sf.zf && (sf.sf == sf.of)) = decide ((P.level : Int) < P.ptn j) := by
    simp (config := {zetaDelta := true}) only [Track3.Refine.ofNat32_toNat, hm.r11,
      setWidth32_ofNat, ofInt_ofBytes_toBytes 32 4 rfl]
    rw [cond_g32, Track3.Refine.toInt_ofInt32 (by omega) (by omega),
      toInt_ofNat32 (by have := hfx.levlt; omega)]
  clear_value sf v
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, hm.rsi,
    lea1]
  sym =>
  kstep 1
  tactic =>
  by_cases hpt : (P.level : Int) < P.ptn j
  · have hd : decide ((P.level : Int) < P.ptn j) = true := decide_eq_true hpt
    simp only [hc, hd, ↓reduceIte]
    exact .done _ (Or.inl ⟨hpt, rfl, ha.kbCongr rfl rfl rfl rfl,
      ⟨rfl, rfl, hm.rdi, hm.r11, hm.r12, hm.r13, hm.rdx, hm.rbx, hm.r15⟩⟩)
  · have hd : decide ((P.level : Int) < P.ptn j) = false := decide_eq_false hpt
    simp only [hc, hd, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨hpt, rfl, ha.kbCongr rfl rfl rfl rfl,
      ⟨rfl, rfl, hm.rdi, hm.r11, hm.r12, hm.r13, hm.rdx, hm.rbx, hm.r15⟩⟩)

set_option maxHeartbeats 1000000 in
theorem w3_iter (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hfx : Fx P) (v2 j lo : Nat) (acc : BitVec 64) (ha : At t P s fr d)
    (hm : MapW3w P v2 j lo acc d) (hj : j < P.n) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (P.ptn j > P.level ∧ q.pc = rA rW3 ∧ At t P s fr q.data ∧
          MapW3w P v2 (j + 1) lo (acc ||| bit (P.lab j).toNat) q.data) ∨
        (¬ P.ptn j > P.level ∧ q.pc = rA 143 ∧ At t P s fr q.data ∧
          MapW3w P v2 (j + 1) lo (acc ||| bit (P.lab j).toNat) q.data))
      ⟨d, rA rW3⟩ := by
  have hnl := hfx.nlt
  have hl := hfx.lab j hj
  have hnI : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
  have hl2 : P.lab j < 2147483648 := by omega
  obtain ⟨F, h3⟩ := lab_load ha.mem (i := j) hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; rw [hm.r12, hm.rsi, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_sxN _ hl.1 hl2]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcn : cnt = (P.lab j).toNat % 64 := by
    simp only [cnt, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hcn
  have key : ∀ q : MachineData, q.regs.rsp = d.regs.rsp → q.df = d.df → q.rom = d.rom →
      q.dmem = d.dmem → MapW3w P v2 j lo acc q → q.regs.r9.toBitVec = bit (P.lab j).toNat →
      Eventually (step1 t3tcRProg.toExecutable)
        (fun q => (P.ptn j > P.level ∧ q.pc = rA rW3 ∧ At t P s fr q.data ∧
          MapW3w P v2 (j + 1) lo (acc ||| bit (P.lab j).toNat) q.data) ∨
        (¬ P.ptn j > P.level ∧ q.pc = rA 143 ∧ At t P s fr q.data ∧
          MapW3w P v2 (j + 1) lo (acc ||| bit (P.lab j).toNat) q.data)) ⟨q, rA 139⟩ :=
    fun q h1 h2 h3 h4 hq h9 => w3_body2 t P s fr q hfx v2 j lo acc (ha.kbCongr h1 h2 h3 h4) hq h9 hj
  have hm' : ∀ q : MachineData, q.regs.rsi = d.regs.rsi → q.regs.r10 = d.regs.r10 →
      q.regs.rdi = d.regs.rdi → q.regs.r11 = d.regs.r11 → q.regs.r12 = d.regs.r12 →
      q.regs.r13 = d.regs.r13 → q.regs.rdx = d.regs.rdx → q.regs.rbx = d.regs.rbx →
      q.regs.r15 = d.regs.r15 → MapW3w P v2 j lo acc q :=
    fun q e1 e2 e3 e4 e5 e6 e7 e8 e9 => ⟨e1 ▸ hm.rsi, e2 ▸ hm.r10, e3 ▸ hm.rdi, e4 ▸ hm.r11,
      e5 ▸ hm.r12, e6 ▸ hm.r13, e7 ▸ hm.rdx, e8 ▸ hm.rbx, e9 ▸ hm.r15⟩
  split
  · rename_i hz
    simp only [beq_iff_eq] at hz
    refine key _ rfl rfl rfl rfl (hm' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    show _ = (1#64 <<< 63) >>> ((P.lab j).toNat % 64)
    rw [hz]; rfl
  simp only [Kraken.Effects.All]; intro af2
  split
  · split
    · exact key _ rfl rfl rfl rfl (hm' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
    · simp only [Kraken.Effects.All]; intro of
      exact key _ rfl rfl rfl rfl (hm' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
  · exfalso; omega

theorem addElt_lo (ws : Nat → BitVec 64) {c lo : Nat} (h : c / 64 = lo) :
    addElt ws c lo = ws lo ||| bit c := by
  simp only [addElt, upd, h, ↓reduceIte]

/-- The W3 loop of W1w, by induction on `wFill`'s fuel: `r10` = the model's word `lo`. -/
theorem w3_loop (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hfx : Fx P) (v2 lo e : Nat)
    (hen : e < P.n) (hpe : ¬ P.ptn e > P.level) :
    ∀ (k j : Nat) (ws ws' : Nat → BitVec 64) (d : MachineData),
      At t P s fr d → MapW3w P v2 j lo (ws lo) d → j ≤ e →
      (∀ i, j ≤ i → i ≤ e → (P.lab i).toNat / 64 = lo) →
      (∀ i, j ≤ i → i < e → P.ptn i > P.level) →
      wFill P.par k j ws = some ws' →
      Eventually (step1 t3tcRProg.toExecutable)
        (fun q => q.pc = rA 143 ∧ At t P s fr q.data ∧ MapW3w P v2 (e + 1) lo (ws' lo) q.data)
        ⟨d, rA rW3⟩ := by
  intro k
  induction k with
  | zero => intro j ws ws' d _ _ _ _ _ h; simp [wFill] at h
  | succ k ih =>
    intro j ws ws' d ha hm hje hlo hpt hw
    have hj : j < P.n := by omega
    have ea := addElt_lo ws (hlo j (Nat.le_refl _) hje)
    refine eventually_trans _ _ _ _ (w3_iter t P s fr d hfx v2 j lo (ws lo) ha hm hj) ?_
    rintro ⟨qd, qpc⟩ (⟨hc, hpc, hA, hM⟩ | ⟨hc, hpc, hA, hM⟩)
    · simp only at hpc
      subst hpc
      have hje' : j < e := by
        rcases Nat.lt_or_ge j e with h | h
        · exact h
        · exact absurd (show j = e by omega ▸ hc) hpe
      simp only [wFill, TP.par_lab, TP.par_ptn, TP.par_level] at hw
      simp only [hc, ↓reduceIte] at hw
      rw [← ea] at hM
      exact ih (j + 1) _ ws' qd hA hM (by omega) (fun i h1 h2 => hlo i (by omega) h2)
        (fun i h1 h2 => hpt i (by omega) h2) hw
    · simp only at hpc
      have hje' : j = e := by
        rcases Nat.lt_or_ge j e with h | h
        · exact absurd (hpt j (Nat.le_refl _) h) hc
        · omega
      subst hje'
      simp only [wFill, TP.par_lab, TP.par_ptn, TP.par_level] at hw
      simp only [hc, ↓reduceIte, Option.some.injEq] at hw
      subst hw
      rw [← ea] at hM
      exact .done _ ⟨hpc, hA, hM⟩

end

end Track3.Targetcell
