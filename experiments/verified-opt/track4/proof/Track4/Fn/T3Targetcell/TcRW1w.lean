import Track4.Fn.T3Targetcell.TcRSegs
import Track4.Fn.T3Targetcell.TcRW1
import Track4.Fn.T3Targetcell.TcRHead
import Track4.Fn.T3Targetcell.TcRP1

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

/-- W1w's `d` for row `r` (as a natural): the word `W` meets `gp[lo]` and its complement. -/
def kbWd (P : TP) (W : BitVec 64) (r lo : Nat) : Nat :=
  if W &&& P.gw (P.M * r + lo) ≠ 0#64 ∧ W &&& ~~~P.gw (P.M * r + lo) ≠ 0#64 then 1 else 0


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

set_option maxHeartbeats 1000000 in
theorem w1w_head (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (st v2 e lo : Nat) (ha : At t P s fr d) (hm : MapW1 P st v2 e lo lo d) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rA rW3 ∧ At t P s fr q.data ∧ MapW3w P v2 st lo 0#64 q.data)
      ⟨d, rA rW1w⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
  clear_value x; subst hx
  exact .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨by simp only [Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero, hm.c.rax], rfl, hm.rdi, hm.c.r11,
      hm.c.r12, hm.c.r13, hm.c.rdx, hm.c.rbx, hm.c.r15⟩⟩

/-- `.Ltr_W4` (W1w's rows): `rcx` v1, `rdx` c2, `rsi` g + 8 wlo, `r10` ws, `r13` ws - 1, `r11` wpc,
`rbp` m, `rbx` v2, `r15` bucket. -/
structure MapW4w (P : TP) (nnt lo v2 v1 : Nat) (c2 : Int) (W : BitVec 64) (d : MachineData) : Prop where
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 v1
  rdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 c2
  rsi : d.regs.rsi.toBitVec = P.g + BitVec.ofNat 64 (8 * lo)
  r10 : d.regs.r10.toBitVec = W
  r13 : d.regs.r13.toBitVec = W - 1#64
  r11 : d.regs.r11.toBitVec = P.pW + BitVec.ofNat 64 (4 * nnt)
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 P.M
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB

set_option maxHeartbeats 1000000 in
theorem w1w_tail (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hF : Fx P) (nnt v2 j lo : Nat) (W : BitVec 64) (ha : At t P s fr d) (hN : FrNnt P fr nnt)
    (hm : MapW3w P v2 j lo W d) (hlo : lo < P.M) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rA rW4 ∧ At t P s fr q.data ∧ MapW4w P nnt lo v2 0 0 W q.data)
      ⟨d, rA 143⟩ := by
  have hMl := hF.Mlt
  have hg := fr_load ha.mem SF.g
  have hw := fr_load ha.mem SF.wpc
  have hmm := fr_load ha.mem SF.m
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg ?_
    tsimp
    exact slot_eq0 ha.rsp
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw ?_
    tsimp; exact slot_eq ha.rsp .wpc rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hmm ?_
    tsimp; exact slot_eq ha.rsp .m rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, hN.wpc,
    ha.fix.m, ha.fix.g, BitVec.ofInt_toInt, BitVec.ofInt_natCast, Track4.Fn.ofNat_toNat_u64,
    Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, BitVec.setWidth_eq,
    hm.rdi, hm.r10, rb_lea8 _ (show lo < 2^40 by omega), address_size]
  rename_i x _
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
  clear_value x; subst hx
  refine .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨rfl, hm.rdx, rfl, hm.r10, ?_, rfl, rfl, hm.rbx, hm.r15⟩⟩
  have e : ∀ y : BitVec 64, y + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-1) = y - 1#64 := by
    intro y; bv_omega
  exact e _

set_option maxHeartbeats 1000000 in
theorem kbw4_body1 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt lo v2 v1 : Nat) (c2 : Int) (W : BitVec 64)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapW4w P nnt lo v2 v1 c2 W d) (hlo : lo < P.M)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n)
    (hw : 0 ≤ s.workperm (nnt + v1) ∧ s.workperm (nnt + v1) < P.n) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rA 157 ∧ At t P s fr q.data ∧ MapW4w P nnt lo v2 v1 c2 W q.data ∧
        q.data.regs.rax.toBitVec = 0#64 - BitVec.ofNat 64 (kbWd P W (s.workperm (nnt + v1)).toNat lo))
      ⟨d, rA rW4⟩ := by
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
  obtain ⟨F1, hg1⟩ := g_load ha.mem (i := P.M * (s.workperm (nnt + v1)).toNat + lo) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg1 ?_
    tsimp; rw [hm.rsi]; exact rb_addrG _ _ _ _ (by
      have := Nat.mul_le_mul_left P.M (Nat.le_of_lt hrn); rw [Nat.mul_comm]; omega)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, wd,
    BitVec.ofInt_toInt]
  sym =>
  kstep 4
  tactic =>
  rename_i x4 b3 x2 st2 x1 st1 c x st
  have hc : c = decide (W &&& P.gw (P.M * (s.workperm (nnt + v1)).toNat + lo) ≠ 0#64 ∧
      W &&& ~~~P.gw (P.M * (s.workperm (nnt + v1)).toNat + lo) ≠ 0#64) := by
    simp (config := {zetaDelta := true}) only [c, x1, x2, x4, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, hm.r10, hm.r13, jb_cond]
    exact w_d _ _
  have hx : x = 0#64 - BitVec.ofNat 64 (kbWd P W (s.workperm (nnt + v1)).toNat lo) := by
    simp only [x]
    rw [hc, BitVec.sub_self]
    unfold kbWd
    by_cases hp : (W &&& P.gw (P.M * (s.workperm (nnt + v1)).toNat + lo) ≠ 0#64 ∧
      W &&& ~~~P.gw (P.M * (s.workperm (nnt + v1)).toNat + lo) ≠ 0#64)
    · rw [decide_eq_true hp, if_pos hp]; rfl
    · rw [decide_eq_false hp, if_neg hp]; rfl
  clear_value st x c st1 x1 st2 x2 x4
  subst hx
  exact .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨hm.rcx, hm.rdx, hm.rsi, hm.r10, hm.r13, hm.r11, hm.rbp, hm.rbx, hm.r15⟩, rfl⟩


set_option maxHeartbeats 1000000 in
theorem kbw4_body2 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt lo v2 v1 : Nat) (c2 : Int) (W : BitVec 64) (dd : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapW4w P nnt lo v2 v1 c2 W d)
    (hax : d.regs.rax.toBitVec = 0#64 - BitVec.ofNat 64 dd) (hdd : dd ≤ 1)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n)
    (hbk : 0 ≤ s.bucket v1 ∧ s.bucket v1 ≤ v2) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (v1 + 1 < v2 ∧ q.pc = rA rW4 ∧
          At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + dd) } fr q.data ∧
          MapW4w P nnt lo v2 (v1 + 1) (c2 + dd) W q.data) ∨
        (v2 = v1 + 1 ∧ q.pc = rXW4 ∧
          At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + dd) } fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec = BitVec.ofInt 64 (c2 + dd)))
      ⟨d, rA 157⟩ := by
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
      ⟨rfl, by first | rfl | rw [BitVec.ofInt_add], hm.rsi, hm.r10, hm.r13, hm.r11, hm.rbp, hm.rbx,
        hm.r15⟩⟩)
  · simp only [hl, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inr ⟨by omega, rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, ⟨hm.rbx, hm.r15⟩,
      by first | rfl | rw [BitVec.ofInt_add]⟩)



theorem kbWd_le (P : TP) (W : BitVec 64) (r lo : Nat) : kbWd P W r lo ≤ 1 := by
  unfold kbWd; split <;> decide

theorem kb_winRow_stop (P : Par) (wp : Nat → Int) (ws : Nat → BitVec 64) (nnt lo hi v2 : Nat) :
    ∀ (k v1 : Nat) (bk : Nat → Int) (c2 : Int), ¬ v1 < v2 →
      winRow P wp ws nnt lo hi v2 k v1 bk c2 = (bk, c2)
  | 0, _, _, _, _ => rfl
  | k + 1, v1, bk, c2, h => by simp only [winRow, h, ↓reduceIte]

theorem kbWd_eq (P : TP) (ws : Nat → BitVec 64) (W : BitVec 64) (r lo : Nat) (hW : ws lo = W) :
    ((kbWd P W r lo : Nat) : Int) =
      (if (winWords P.par ws r lo (lo + 1 - lo) lo 0 0).1 ≠ 0 ∧
          (winWords P.par ws r lo (lo + 1 - lo) lo 0 0).2 ≠ 0 then 1 else 0) := by
  rw [Nat.add_sub_cancel_left]
  have h0 : ∀ x : BitVec 64, (0 : BitVec 64) ||| x = x := fun x => BitVec.zero_or
  simp only [winWords, Nat.le_refl, ↓reduceIte, h0, hW, TP.par_g, TP.par_m]
  unfold kbWd
  split <;> split
  · rfl
  · rename_i h1 h2; exact absurd h1 h2
  · rename_i h1 h2; exact absurd h2 h1
  · rfl

theorem kbw4_iter (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt lo v2 v1 : Nat) (c2 : Int) (W : BitVec 64)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapW4w P nnt lo v2 v1 c2 W d) (hlo : lo < P.M)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n)
    (hw : 0 ≤ s.workperm (nnt + v1) ∧ s.workperm (nnt + v1) < P.n)
    (hbk : 0 ≤ s.bucket v1 ∧ s.bucket v1 ≤ v2) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (v1 + 1 < v2 ∧ q.pc = rA rW4 ∧
          At t P { s with bucket := (upd s.bucket v1
            (s.bucket v1 + kbWd P W (s.workperm (nnt + v1)).toNat lo)) } fr q.data ∧
          MapW4w P nnt lo v2 (v1 + 1) (c2 + kbWd P W (s.workperm (nnt + v1)).toNat lo) W q.data) ∨
        (v2 = v1 + 1 ∧ q.pc = rXW4 ∧
          At t P { s with bucket := (upd s.bucket v1
            (s.bucket v1 + kbWd P W (s.workperm (nnt + v1)).toNat lo)) } fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec =
            BitVec.ofInt 64 (c2 + kbWd P W (s.workperm (nnt + v1)).toNat lo)))
      ⟨d, rA rW4⟩ := by
  refine eventually_trans _ _ _ _
    (kbw4_body1 t P s fr d nnt lo v2 v1 c2 W hF ha hm hlo hv1 hv2 hnn hw) ?_
  rintro ⟨qd, qpc⟩ ⟨hpc, hA, hM, hax⟩
  simp only at hpc
  subst hpc
  exact kbw4_body2 t P s fr qd nnt lo v2 v1 c2 W _ hF hA hM hax (kbWd_le _ _ _ _) hv1 hv2 hnn hbk

theorem kbw4_loop (t : MachineData) (P : TP) (fr : SF → Int) (nnt lo v2 : Nat)
    (ws : Nat → BitVec 64) (W : BitVec 64) (hW : ws lo = W)
    (hF : Fx P) (hlo : lo < P.M) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) :
    ∀ (k v1 : Nat) (s : St) (c2 : Int) (d : MachineData),
      At t P s fr d → MapW4w P nnt lo v2 v1 c2 W d → v1 < v2 → v2 - v1 ≤ k →
      (∀ v, v1 ≤ v → v < v2 → 0 ≤ s.bucket v ∧ s.bucket v ≤ v2) →
      (∀ v < v2, 0 ≤ s.workperm (nnt + v) ∧ s.workperm (nnt + v) < P.n) →
      Eventually (step1 t3tcRProg.toExecutable)
        (fun q => q.pc = rXW4 ∧
          At t P { s with bucket := (winRow P.par s.workperm ws nnt lo lo v2 k v1 s.bucket c2).1 } fr
            q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec =
            BitVec.ofInt 64 (winRow P.par s.workperm ws nnt lo lo v2 k v1 s.bucket c2).2)
        ⟨d, rA rW4⟩ := by
  intro k
  induction k with
  | zero => intro v1 s c2 d _ _ h1 h2; omega
  | succ k ih =>
    intro v1 s c2 d ha hm hv1 hk hbk hw
    have e : winRow P.par s.workperm ws nnt lo lo v2 (k + 1) v1 s.bucket c2 =
        winRow P.par s.workperm ws nnt lo lo v2 k (v1 + 1)
          (upd s.bucket v1 (s.bucket v1 + kbWd P W (s.workperm (nnt + v1)).toNat lo))
          (c2 + kbWd P W (s.workperm (nnt + v1)).toNat lo) := by
      simp only [winRow, hv1, ↓reduceIte, kbWd_eq P ws W _ lo hW]
    rw [e]
    refine eventually_trans _ _ _ _ (kbw4_iter t P s fr d nnt lo v2 v1 c2 W hF ha hm hlo hv1 hv2 hnn
      (hw v1 hv1) (hbk v1 (Nat.le_refl _) hv1)) ?_
    rintro ⟨qd, qpc⟩ (⟨hc, hpc, hA, hM⟩ | ⟨hc, hpc, hA, hR, hdx⟩)
    · simp only at hpc
      subst hpc
      exact ih (v1 + 1) _ _ qd hA hM hc (by omega)
        (fun v h1 h2 => by
          simp only [upd, if_neg (show v ≠ v1 by omega)]; exact hbk v (by omega) h2)
        hw
    · rw [kb_winRow_stop _ _ _ _ _ _ _ k (v1 + 1) _ _ (by omega)]
      exact .done _ ⟨hpc, hA, hR, hdx⟩

/-- **W1w** (`TSegW1w`). -/
theorem tsegW1w_ok : TSegW1w := by
  intro t P s fr d nnt v2 st e lo ws' hF ha hN hm hI hv2 hlo hW
  have hcell := wRange_wend P hW.wend hW.range
  have hse := hW.wend.1
  have hen := hW.wend.2.1
  have hpe := hW.wend.2.2.1
  have hpst : P.ptn st > P.level := by
    have := (hI.wpS v2 hv2).2.2; rw [hW.hst]; exact this
  have hpt : ∀ i, st ≤ i → i < e → P.ptn i > P.level := by
    intro i h1 h2
    by_cases h : i = st
    · subst h; exact hpst
    · exact hW.wend.2.2.2 i (by omega) h2
  have h0 : wClear lo (lo + 1 - lo) lo s.ws lo = 0#64 := by
    rw [Nat.add_sub_cancel_left]; simp only [wClear, Nat.le_refl, ↓reduceIte, upd]; rfl
  refine eventually_trans _ _ _ _ (w1w_head t P s fr d st v2 e lo ha hm) ?_
  rintro ⟨qd, qpc⟩ ⟨hpc, hA, hM⟩
  simp only at hpc
  subst hpc
  rw [← h0] at hM
  refine eventually_trans _ _ _ _ (w3_loop t P s fr hF v2 lo e hen hpe P.n st _ ws' qd hA hM
    (Nat.le_of_lt hse) (fun i h1 h2 => by have := hcell i h1 h2; omega) hpt hW.fill) ?_
  rintro ⟨qd, qpc⟩ ⟨hpc, hA, hM⟩
  simp only at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (w1w_tail t P s fr qd hF nnt v2 (e + 1) lo _ hA hN hM hlo) ?_
  rintro ⟨qd, qpc⟩ ⟨hpc, hA, hM⟩
  simp only at hpc
  subst hpc
  have h := kbw4_loop t P fr nnt lo v2 ws' (ws' lo) rfl hF hlo hv2 hI.nnt2 v2 0 s 0 qd hA hM
    (by have := hI.v21; omega) (by omega) (fun v _ h2 => hI.bk v (by omega))
    (fun v hv => kb_rinv_wp2 hF hI v (by omega))
  refine eventually_weaken _ _ _ _ ?_ h
  rintro q ⟨h1, h2, h3, h4⟩
  exact ⟨h1, s.ws, h2, h3, h4⟩

end

end Track3.Targetcell
