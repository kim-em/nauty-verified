import CellsBlocksC

/-!
# The search for `cell2` and the member loop

Loop lemmas in continuation-passing style: each says that from the loop head
every execution reaches the continuation's state, given what the continuation
needs of the exit state. Registers are tracked against a base record `r0`.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

variable [Kraken.WellFormedLayout cells]

/-- Sequencing a block with what follows it. -/
theorem At.seq {pc K : Nat} {s : MachineData} {r : Reg64s} {z : RegZmms} {m : DataMem} {df : Bool}
    {P : MachineState → Prop} (h1 : At pc s (Post K r z m df))
    (h2 : ∀ d : MachineData, d.regs = r → d.zmms = z → d.dmem = m → d.df = df → At K d P) :
    At pc s P := by
  unfold At at *
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨d, pc'⟩ ⟨hpc, hr, hz, hm, hdf⟩
  simp only at hpc hr hz hm hdf
  subst hpc
  exact h2 d hr hz hm hdf

/-! ## The word loop -/

/-- The first `k` words of the row of `v`. -/
def rowPart (P : Par) (v k : Nat) : Nat :=
  ((List.range k).map fun q => (P.ws (P.wlo + q) &&& P.g (v * P.m + P.wlo + q)).cpop.toNat).sum

omit [Kraken.WellFormedLayout cells] in
theorem rowPart_succ (P : Par) (v k : Nat) :
    rowPart P v (k + 1) = rowPart P v k + (P.ws (P.wlo + k) &&& P.g (v * P.m + P.wlo + k)).cpop.toNat := by
  simp [rowPart, List.range_succ, List.sum_append]

omit [Kraken.WellFormedLayout cells] in
theorem rowPart_zero (P : Par) (v : Nat) : rowPart P v 0 = 0 := by simp [rowPart]

omit [Kraken.WellFormedLayout cells] in
theorem rowPart_le (P : Par) (v k : Nat) : rowPart P v k ≤ 64 * k := by
  induction k with
  | zero => simp [rowPart]
  | succ k ih => rw [rowPart_succ]; have := BitVec.toNat_cpop_le (P.ws (P.wlo + k) &&& P.g (v * P.m + P.wlo + k)); omega

omit [Kraken.WellFormedLayout cells] in
theorem add32_cpop (c : BitVec 64) (acc : Nat) (h : acc + 64 < 2 ^ 32) :
    (c.cpop.setWidth 32 + BitVec.ofNat 32 acc).setWidth 64 = BitVec.ofNat 64 (acc + c.cpop.toNat) := by
  have := BitVec.toNat_cpop_le c
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_setWidth]
  omega

/-- Instructions 52-53: an even word count goes straight to the two-word loop. -/
theorem blk_wtest (s : MachineData) (x : BitVec 64) (hrcx : s.regs.rcx.toBitVec = x) :
    At 52 s (Post (if x &&& 1#64 = 0#64 then 59 else 54) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx]
      by_cases h : x &&& 1#64 = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_false_eq_true,
          ↓reduceIte, Kraken.Effects.All, Bool.not_false]
        kfin

/-- Instructions 54-58: the first word of an odd count. -/
theorem blk_wpeel (s : MachineData) (W R x a b : BitVec 64)
    (hr13 : s.regs.r13.toBitVec = W) (hrcx : s.regs.rcx.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = R)
    (hlw : Mem.loadInt s.dmem (W + x * 8#64) 8 = some (a.toNat : Int))
    (hlg : Mem.loadInt s.dmem (R + x * 8#64) 8 = some (b.toNat : Int)) :
    At 54 s (Post (if x + 1 = 0#64 then 70 else 59)
      { s.regs with
          rdi := .ofBitVec (a &&& b), rax := .ofBitVec (a &&& b).cpop, rcx := .ofBitVec (x + 1) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr13, hrcx]; exact kread hlw
    kstep 1
    case hread => tactic => knorm [hrdx, hrcx]; exact kread hlg
    kstep 3
    tactic =>
      knorm [hrcx, ofInt_toNat]
      by_cases h : x + 1 = 0#64
      · rw [show (x + 1 == 0#64) = true from beq_iff_eq.mpr h]
        simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · rw [show (x + 1 == 0#64) = false from beq_eq_false_iff_ne.mpr h]
        simp only [h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

omit [Kraken.WellFormedLayout cells] in
theorem addr_p8 (X x : BitVec 64) :
    X + x * 8#64 + BitVec.ofInt 64 (Int64.toInt 8) = X + (x + 1) * 8#64 := by
  rw [show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 by decide]; bv_omega

omit [Kraken.WellFormedLayout cells] in
theorem add32_cpop3 (x y : BitVec 64) (acc : Nat) (h : acc + 128 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 y.cpop + (BitVec.setWidth 32 x.cpop + BitVec.ofNat 32 acc)) =
      BitVec.ofNat 64 (acc + x.cpop.toNat + y.cpop.toNat) := by
  have := BitVec.toNat_cpop_le x
  have := BitVec.toNat_cpop_le y
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_setWidth]
  omega

/-- Instructions 60-69: two words of the row. -/
theorem blk_word2 (s : MachineData) (W R x a b c e : BitVec 64) (acc : Nat) (hacc : acc + 128 < 2 ^ 32)
    (hr13 : s.regs.r13.toBitVec = W) (hrcx : s.regs.rcx.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = R)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 acc)
    (hla : Mem.loadInt s.dmem (W + x * 8#64) 8 = some (a.toNat : Int))
    (hlb : Mem.loadInt s.dmem (R + x * 8#64) 8 = some (b.toNat : Int))
    (hlc : Mem.loadInt s.dmem (W + (x + 1) * 8#64) 8 = some (c.toNat : Int))
    (hle : Mem.loadInt s.dmem (R + (x + 1) * 8#64) 8 = some (e.toNat : Int)) :
    At 59 s (Post (if x + 2#64 = 0#64 then 70 else 59)
      { s.regs with
          rdi := .ofBitVec (c &&& e).cpop,
          rax := .ofBitVec (BitVec.ofNat 64 (acc + (a &&& b).cpop.toNat + (c &&& e).cpop.toNat)),
          rcx := .ofBitVec (x + 2#64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr13, hrcx]; exact kread hla
    kstep 1
    case hread => tactic => knorm [hrdx, hrcx]; exact kread hlb
    kstep 3
    case hread => tactic => knorm [hr13, hrcx, addr_p8]; exact kread hlc
    kstep 1
    case hread => tactic => knorm [hrdx, hrcx, addr_p8]; exact kread hle
    kstep 4
    tactic =>
      knorm [hrax, hrcx, ofInt_toNat, sw32_64, setWidth_ofNat acc (by omega), add32_cpop3 _ _ acc hacc,
        BitVec.add_comm 2#64 x]
      by_cases h : x + 2#64 = 0#64
      · rw [show (x + 2#64 == 0#64) = true from beq_iff_eq.mpr h]
        simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · rw [show (x + 2#64 == 0#64) = false from beq_eq_false_iff_ne.mpr h]
        simp only [h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

omit [Kraken.WellFormedLayout cells] in
theorem neg_and1 (wn : Nat) :
    (BitVec.ofNat 64 0 - BitVec.ofNat 64 wn) &&& 1#64 = 0#64 ↔ wn % 2 = 0 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp [Nat.and_one_is_mod] at this
    omega
  · intro e
    apply BitVec.eq_of_toNat_eq
    simp [Nat.and_one_is_mod]
    omega

omit [Kraken.WellFormedLayout cells] in
theorem sub_succ64 (k wn : Nat) (j : Nat) :
    BitVec.ofNat 64 k - BitVec.ofNat 64 wn + BitVec.ofNat 64 j = BitVec.ofNat 64 (k + j) - BitVec.ofNat 64 wn := by
  rw [BitVec.ofNat_add]; bv_omega

omit [Kraken.WellFormedLayout cells] in
theorem sub_eq0 (k wn : Nat) (hk : k ≤ wn) (hwn : wn < 2 ^ 64) :
    BitVec.ofNat 64 k - BitVec.ofNat 64 wn = 0#64 ↔ k = wn := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_sub] at this
    omega
  · intro e; subst e; simp

omit [Kraken.WellFormedLayout cells] in
theorem sub_succ1 (k wn : Nat) :
    BitVec.ofNat 64 k - BitVec.ofNat 64 wn + 1 = BitVec.ofNat 64 (k + 1) - BitVec.ofNat 64 wn :=
  sub_succ64 k wn 1

omit [Kraken.WellFormedLayout cells] in
theorem sub_succ2 (k wn : Nat) :
    BitVec.ofNat 64 k - BitVec.ofNat 64 wn + 2#64 = BitVec.ofNat 64 (k + 2) - BitVec.ofNat 64 wn :=
  sub_succ64 k wn 2

section words
variable (P : Par) (v : Nat) (W R : BitVec 64) (r0 : Reg64s) (z : RegZmms) (m : DataMem)
  (df : Bool) (Q : MachineState → Prop) (hwn : 64 * P.wn + 128 < 2 ^ 32) (hwn' : P.wn < 2 ^ 63)
  (hlw : ∀ k < P.wn, Mem.loadInt m (W + (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) * 8#64) 8 =
    some ((P.ws (P.wlo + k)).toNat : Int))
  (hlg : ∀ k < P.wn, Mem.loadInt m (R + (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) * 8#64) 8 =
    some ((P.g (v * P.m + P.wlo + k)).toNat : Int))
  (hr13 : r0.r13.toBitVec = W) (hrdx : r0.rdx.toBitVec = R)
  (cont : ∀ (d : MachineData) (w : UInt64),
    d.regs = { r0 with
      rdi := w, rax := .ofBitVec (BitVec.ofNat 64 (rowCount P v)), rcx := .ofBitVec 0#64 } →
    d.zmms = z → d.dmem = m → d.df = df → At 70 d Q)
include hwn hwn' hlw hlg hr13 hrdx cont

/-- The two-word loop `.Lword`, with `2 t` words left. -/
theorem loop_word2 :
    ∀ (t k : Nat) (d : MachineData) (w : UInt64), k + 2 * t = P.wn → 0 < t →
      d.regs = { r0 with
        rdi := w, rax := .ofBitVec (BitVec.ofNat 64 (rowPart P v k)),
        rcx := .ofBitVec (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) } →
      d.zmms = z → d.dmem = m → d.df = df → At 59 d Q := by
  intro t
  induction t with
  | zero => intro k d w _ ht; omega
  | succ t ih =>
    intro k d w hk _ hd hz hm hdf
    have hacc := rowPart_le P v k
    have e1 := sub_succ1 k P.wn
    refine At.seq (blk_word2 d W R (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) _ _ _ _ (rowPart P v k)
      (by omega) (by rw [hd]; exact hr13) (by rw [hd]) (by rw [hd]; exact hrdx) (by rw [hd])
      (by rw [hm]; exact hlw k (by omega)) (by rw [hm]; exact hlg k (by omega))
      (by rw [hm, e1]; exact hlw (k + 1) (by omega)) (by rw [hm, e1]; exact hlg (k + 1) (by omega))) ?_
    intro d' hr' hz' hm' hdf'
    have e2 : rowPart P v k + (P.ws (P.wlo + k) &&& P.g (v * P.m + P.wlo + k)).cpop.toNat +
        (P.ws (P.wlo + (k + 1)) &&& P.g (v * P.m + P.wlo + (k + 1))).cpop.toNat = rowPart P v (k + 2) := by
      rw [rowPart_succ, rowPart_succ]
    have e3 := sub_succ2 k P.wn
    rw [e2, e3] at hr'
    rw [e3]
    by_cases hx : k + 2 = P.wn
    · rw [if_pos ((sub_eq0 _ _ (by omega) (by omega)).mpr hx)]
      refine cont d' d'.regs.rdi ?_ (by rw [hz', hz]) (by rw [hm', hm]) (by rw [hdf', hdf])
      rw [hr', hd, hx, BitVec.sub_self, show rowPart P v P.wn = rowCount P v from rfl]
    · rw [if_neg (fun e => hx ((sub_eq0 _ _ (by omega) (by omega)).mp e))]
      exact ih (k + 2) d' _ (by omega) (by omega) (by rw [hr', hd]) (by rw [hz', hz]) (by rw [hm', hm])
        (by rw [hdf', hdf])

/-- The word loop from its entry: the peeled first word of an odd count, then `.Lword`. -/
theorem loop_word (hwn0 : 0 < P.wn) :
    ∀ (d : MachineData) (w : UInt64),
      d.regs = { r0 with
        rdi := w, rax := .ofBitVec (BitVec.ofNat 64 (rowPart P v 0)),
        rcx := .ofBitVec (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) } →
      d.zmms = z → d.dmem = m → d.df = df → At 52 d Q := by
  intro d w hd hz hm hdf
  refine At.seq (blk_wtest d (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) (by rw [hd])) ?_
  intro d1 hr1 hz1 hm1 hdf1
  by_cases hev : P.wn % 2 = 0
  · rw [if_pos ((neg_and1 _).mpr hev)]
    exact loop_word2 P v W R r0 z m df Q hwn hwn' hlw hlg hr13 hrdx cont (P.wn / 2) 0 d1 w (by omega)
      (by omega) (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hm1, hm]) (by rw [hdf1, hdf])
  · rw [if_neg (fun e => hev ((neg_and1 _).mp e))]
    refine At.seq (blk_wpeel d1 W R (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) _ _
      (by rw [hr1, hd]; exact hr13) (by rw [hr1, hd]) (by rw [hr1, hd]; exact hrdx)
      (by rw [hm1, hm]; exact hlw 0 hwn0) (by rw [hm1, hm]; exact hlg 0 hwn0)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have e1 : (P.ws (P.wlo + 0) &&& P.g (v * P.m + P.wlo + 0)).cpop =
        BitVec.ofNat 64 (rowPart P v 1) := by
      rw [rowPart_succ, rowPart_zero, Nat.zero_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e2 := sub_succ1 0 P.wn
    rw [e1, e2] at hr2
    rw [e2]
    by_cases hx : 0 + 1 = P.wn
    · rw [if_pos ((sub_eq0 _ _ (by omega) (by omega)).mpr hx)]
      refine cont d2 d2.regs.rdi ?_ (by rw [hz2, hz1, hz]) (by rw [hm2, hm1, hm]) (by rw [hdf2, hdf1, hdf])
      have e4 : rowPart P v 1 = rowCount P v := by rw [show rowCount P v = rowPart P v P.wn from rfl, ← hx]
      rw [hr2, hr1, hd, hx, BitVec.sub_self, e4]
    · rw [if_neg (fun e => hx ((sub_eq0 _ _ (by omega) (by omega)).mp e))]
      exact loop_word2 P v W R r0 z m df Q hwn hwn' hlw hlg hr13 hrdx cont (P.wn / 2) (0 + 1) d2 _ (by omega)
        (by omega) (by rw [hr2, hr1, hd]) (by rw [hz2, hz1, hz]) (by rw [hm2, hm1, hm]) (by rw [hdf2, hdf1, hdf])

end words

/-! ## The member loop -/

omit [Kraken.WellFormedLayout cells] in
theorem ofNat_congr64 (X Y : Nat) (h : X % 2 ^ 64 = Y % 2 ^ 64) : BitVec.ofNat 64 X = BitVec.ofNat 64 Y := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; exact h

omit [Kraken.WellFormedLayout cells] in
theorem ofNat_sub64 (k wn : Nat) (h : wn < 2 ^ 64) :
    BitVec.ofNat 64 k - BitVec.ofNat 64 wn = BitVec.ofNat 64 (k + (2 ^ 64 - wn)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

omit [Kraken.WellFormedLayout cells] in
theorem addr_ws (b : BitVec 64) (lo wn k : Nat) (hk : k < wn) (h : lo + wn < 2 ^ 40) :
    b + BitVec.ofNat 64 (8 * (lo + wn)) + (BitVec.ofNat 64 k - BitVec.ofNat 64 wn) * 8#64 =
      b + BitVec.ofNat 64 (8 * (lo + k)) := by
  rw [ofNat_sub64 _ _ (by omega), ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; apply ofNat_congr64; omega

omit [Kraken.WellFormedLayout cells] in
theorem addr_row (b : BitVec 64) (lo wn k mv : Nat) (hk : k < wn) (h : lo + wn < 2 ^ 40) (hmv : mv < 2 ^ 58) :
    b + BitVec.ofNat 64 (8 * (lo + wn)) + BitVec.ofNat 64 (8 * mv) +
        (BitVec.ofNat 64 k - BitVec.ofNat 64 wn) * 8#64 =
      b + BitVec.ofNat 64 (8 * (mv + lo + k)) := by
  rw [ofNat_sub64 _ _ (by omega), ofNat_mul, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add]
  congr 1; apply ofNat_congr64; omega

omit [Kraken.WellFormedLayout cells] in
theorem toNat_ofNat32 (v : Nat) (h : v < 2 ^ 32) : ((BitVec.ofNat 32 v).toNat : Int) = v := by
  simp [Nat.mod_eq_of_lt h]

omit [Kraken.WellFormedLayout cells] in
theorem toNat_ofInt32 (x : Int) : ((BitVec.ofInt 32 x).toNat : Int) = x % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt]; simp; omega

section members
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool) (Q : MachineState → Prop)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr13 : r1.r13.toBitVec = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr14 : r1.r14.toBitVec = -BitVec.ofNat 64 E.P.wn) (hrbx : r1.rbx.toBitVec = E.count)
  (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hr11 hr13 hr14 hrbx hr9 hcell2 hlab

theorem loop_member (res : (Nat → Int) × Nat × Nat)
    (cont : ∀ (d : MachineData) (b1 b2 b3 b4 : UInt64),
      d.regs = { r1 with
        rdx := b1, rcx := b2, rax := b3, rdi := b4, rbp := .ofBitVec (BitVec.ofNat 64 res.2.1),
        rsi := .ofBitVec (BitVec.ofNat 64 res.2.2), r8 := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
      d.zmms = z → d.df = df → E.Img { st with count := res.1 } d.dmem → At 79 d Q) :
    ∀ (k i : Nat) (cnt : Nat → Int) (mn mx : Nat) (d : MachineData) (a1 a2 a3 a4 : UInt64),
      i + k = cell2 + 1 → 0 < k → mn ≤ E.P.n + 1 → mx ≤ 64 * E.P.wn →
      members E.P st.lab k i cnt mn mx = res →
      d.regs = { r1 with
        rdx := a1, rcx := a2, rax := a3, rdi := a4, rbp := .ofBitVec (BitVec.ofNat 64 mn),
        rsi := .ofBitVec (BitVec.ofNat 64 mx), r8 := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z → d.df = df → E.Img { st with count := cnt } d.dmem → At 46 d Q := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hwn0 := h.wn_pos
  have hnle := h.n_le
  have hmlt := h.m_lt
  intro k
  induction k with
  | zero => intro i cnt mn mx d a1 a2 a3 a4 _ hk; omega
  | succ k ih =>
    intro i cnt mn mx d a1 a2 a3 a4 hk _ hmn hmx hres hd hz hdf himg
    have hi : i < E.P.n := by omega
    obtain ⟨hl0, hl1⟩ := hlab i hi
    have hv : (st.lab i).toNat < E.P.n := by omega
    have hl : Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
        some ((BitVec.ofNat 32 (st.lab i).toNat).toNat : Int) := by
      have := h.load_int himg 0 (by simp [Ctx.regions]) st.lab rfl i (by simp [Ctx.regions]; omega)
      rw [toNat_ofNat32 _ (by omega)]
      refine this.trans ?_
      congr 1; omega
    have hmv : E.P.m * (st.lab i).toNat < E.P.m * E.P.n := Nat.mul_lt_mul_of_pos_left hv (by omega)
    have hmn' : E.P.m * E.P.n ≤ 2 ^ 25 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
    refine At.seq (blk_row d E.lab (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) i (st.lab i).toNat
      E.P.m (by omega) (by omega) (by omega) (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd]; exact hr12)
      (by rw [hd]; exact hr11) hl) ?_
    intro d1 hr1' hz1 hm1 hdf1
    have hrc := rowCount_le E.P (st.lab i).toNat
    have e14 : d.regs.r14 = .ofBitVec (BitVec.ofNat 64 0 - BitVec.ofNat 64 E.P.wn) := by
      apply uint64_ext; rw [hd]; simp only [UInt64.toBitVec_ofBitVec]; rw [hr14, BitVec.zero_sub]
    refine loop_word E.P (st.lab i).toNat (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
      (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) + BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)))
      { d.regs with
          rdx := .ofBitVec (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
            BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat))),
          rcx := d.regs.r14, rax := .ofBitVec 0#64 }
      d.zmms d.dmem d.df Q (by omega) (by omega) ?_ ?_ (by rw [hd]; exact hr13) rfl ?_ hwn0 d1 d.regs.rdi
      (by rw [hr1']; simp only [e14, rowPart_zero]) hz1 hm1 hdf1
    · intro q hq
      rw [addr_ws _ _ _ _ hq (by omega)]
      exact h.load_ws himg _ (by omega)
    · intro q hq
      rw [addr_row _ _ _ _ _ hq (by omega) (by omega), Nat.mul_comm E.P.m]
      refine h.load_g himg _ ?_
      have : (st.lab i).toNat * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
        rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv
      omega
    · intro d2 w hr2 hz2 hm2 hdf2
      have hl3 : Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4 = some (cnt i % 2 ^ 32) :=
        h.load_int himg 3 (by simp [Ctx.regions]) cnt rfl i (by simp [Ctx.regions]; omega)
      have hmapped : (Mem.loadInt d2.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4).isSome := by
        rw [hm2, hl3]; rfl
      refine At.seq (blk_cnt d2 E.count (rowCount E.P (st.lab i).toNat) i mn mx cell2 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by rw [hr2]) (by rw [hr2, hd]; exact hrbx) (by rw [hr2, hd])
        (by rw [hr2, hd]) (by rw [hr2, hd]) (by rw [hr2, hd]; exact hr9) hmapped) ?_
      intro d3 hr3 hz3 hm3 hdf3
      have himg3 : E.Img { st with count := upd cnt i (rowCount E.P (st.lab i).toNat) } d3.dmem := by
        have := h.store_int himg 3 (by simp [Ctx.regions]) cnt rfl i (by simp [Ctx.regions]; omega)
          (rowCount E.P (st.lab i).toNat : Int) { st with count := upd cnt i (rowCount E.P (st.lab i).toNat) } rfl
        rw [BitVec.ofInt_natCast] at this
        rw [hm3, hm2]
        exact this
      have hres' : members E.P st.lab k (i + 1) (upd cnt i (rowCount E.P (st.lab i).toNat))
          (min mn (rowCount E.P (st.lab i).toNat)) (max mx (rowCount E.P (st.lab i).toNat)) = res := hres
      by_cases hc : i + 1 ≤ cell2
      · rw [if_pos hc]
        exact ih (i + 1) _ _ _ d3 (.ofBitVec (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
            BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)))) (.ofBitVec 0#64)
          (.ofBitVec (BitVec.ofNat 64 (rowCount E.P (st.lab i).toNat))) w (by omega) (by omega) (by omega)
          (by omega) hres' (by rw [hr3, hr2, hd]) (by rw [hz3, hz2, hz]) (by rw [hdf3, hdf2, hdf])
          himg3
      · rw [if_neg hc]
        have hk0 : k = 0 := by omega
        subst hk0
        have hi2 : i + 1 = cell2 + 1 := by omega
        subst hres'
        refine cont d3 (.ofBitVec (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
            BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)))) (.ofBitVec 0#64)
          (.ofBitVec (BitVec.ofNat 64 (rowCount E.P (st.lab i).toNat))) w ?_ (by rw [hz3, hz2, hz])
          (by rw [hdf3, hdf2, hdf]) himg3
        rw [hr3, hr2, hd, hi2]
        rfl

end members

end NautyVerified.Hybrid.CellsAsm
