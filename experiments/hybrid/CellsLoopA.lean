import CellsCountLoop

/-!
# The search for `cell2` and the member loop

Loop lemmas in continuation-passing style: each says that from the loop head
every execution reaches the continuation's state, given what the continuation
needs of the exit state. Registers are tracked against a base record `r0`.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

set_option maxHeartbeats 1000000

variable [Kraken.WellFormedLayout cells]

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

/-- (copy `F`) the row of member `i`. -/
theorem blk_row_F (s : MachineData) (lab G : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32) (hmv : 8 * (m * v) < 2 ^ 64)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int)) :
    At 251 s (Post 257
      { s.regs with
          rdx := .ofBitVec (G + BitVec.ofNat 64 (8 * (m * v))), rcx := s.regs.r14,
          rax := .ofBitVec 0#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 4
    tactic =>
      knorm [hr12, hr11, BitVec.ofInt_natCast, signExtend_ofNat v hv, BitVec.xor_self,
        BitVec.setWidth_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
      kfin

/-- (copy `F`) an even word count goes straight to the two-word loop. -/
theorem blk_wtest_F (s : MachineData) (x : BitVec 64) (hrcx : s.regs.rcx.toBitVec = x) :
    At 257 s (Post (if x &&& 1#64 = 0#64 then 264 else 259) s.regs s.zmms s.dmem s.df) := by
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

/-- (copy `F`) the first word of an odd count. -/
theorem blk_wpeel_F (s : MachineData) (W R x a b : BitVec 64)
    (hr13 : s.regs.r13.toBitVec = W) (hrcx : s.regs.rcx.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = R)
    (hlw : Mem.loadInt s.dmem (W + x * 8#64) 8 = some (a.toNat : Int))
    (hlg : Mem.loadInt s.dmem (R + x * 8#64) 8 = some (b.toNat : Int)) :
    At 259 s (Post (if x + 1 = 0#64 then 275 else 264)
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

/-- (copy `F`) two words of the row. -/
theorem blk_word2_F (s : MachineData) (W R x a b c e : BitVec 64) (acc : Nat) (hacc : acc + 128 < 2 ^ 32)
    (hr13 : s.regs.r13.toBitVec = W) (hrcx : s.regs.rcx.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = R)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 acc)
    (hla : Mem.loadInt s.dmem (W + x * 8#64) 8 = some (a.toNat : Int))
    (hlb : Mem.loadInt s.dmem (R + x * 8#64) 8 = some (b.toNat : Int))
    (hlc : Mem.loadInt s.dmem (W + (x + 1) * 8#64) 8 = some (c.toNat : Int))
    (hle : Mem.loadInt s.dmem (R + (x + 1) * 8#64) 8 = some (e.toNat : Int)) :
    At 264 s (Post (if x + 2#64 = 0#64 then 275 else 264)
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

section words_F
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
    d.zmms = z → d.dmem = m → d.df = df → At 275 d Q)
include hwn hwn' hlw hlg hr13 hrdx cont

/-- The two-word loop `.Lword`, with `2 t` words left. -/
theorem loop_word2_F :
    ∀ (t k : Nat) (d : MachineData) (w : UInt64), k + 2 * t = P.wn → 0 < t →
      d.regs = { r0 with
        rdi := w, rax := .ofBitVec (BitVec.ofNat 64 (rowPart P v k)),
        rcx := .ofBitVec (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) } →
      d.zmms = z → d.dmem = m → d.df = df → At 264 d Q := by
  intro t
  induction t with
  | zero => intro k d w _ ht; omega
  | succ t ih =>
    intro k d w hk _ hd hz hm hdf
    have hacc := rowPart_le P v k
    have e1 := sub_succ1 k P.wn
    refine At.seq (blk_word2_F d W R (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) _ _ _ _ (rowPart P v k)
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
theorem loop_word_F (hwn0 : 0 < P.wn) :
    ∀ (d : MachineData) (w : UInt64),
      d.regs = { r0 with
        rdi := w, rax := .ofBitVec (BitVec.ofNat 64 (rowPart P v 0)),
        rcx := .ofBitVec (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) } →
      d.zmms = z → d.dmem = m → d.df = df → At 257 d Q := by
  intro d w hd hz hm hdf
  refine At.seq (blk_wtest_F d (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) (by rw [hd])) ?_
  intro d1 hr1 hz1 hm1 hdf1
  by_cases hev : P.wn % 2 = 0
  · rw [if_pos ((neg_and1 _).mpr hev)]
    exact loop_word2_F P v W R r0 z m df Q hwn hwn' hlw hlg hr13 hrdx cont (P.wn / 2) 0 d1 w (by omega)
      (by omega) (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hm1, hm]) (by rw [hdf1, hdf])
  · rw [if_neg (fun e => hev ((neg_and1 _).mp e))]
    refine At.seq (blk_wpeel_F d1 W R (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) _ _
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
      exact loop_word2_F P v W R r0 z m df Q hwn hwn' hlw hlg hr13 hrdx cont (P.wn / 2) (0 + 1) d2 _ (by omega)
        (by omega) (by rw [hr2, hr1, hd]) (by rw [hz2, hz1, hz]) (by rw [hm2, hm1, hm]) (by rw [hdf2, hdf1, hdf])

end words_F
section countmem_F
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr13 : r1.r13.toBitVec = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr14 : r1.r14.toBitVec = -BitVec.ofNat 64 E.P.wn) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hr11 hr13 hr14 hcell2 hlab

/-- The count of a member in the general mode (copy `F`): its row, then the word loop. -/
theorem count_mem_F : CountBlk E st cell2 r1 z df (fun _ _ => True) 251 275 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hwn0 := h.wn_pos
  have hnle := h.n_le
  have hmlt := h.m_lt
  intro i cnt d Q a1 a2 a3 a4 X Y hi _ hd hz hdf himg cont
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
  refine At.seq (blk_row_F d E.lab (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) i (st.lab i).toNat
    E.P.m (by omega) (by omega) (by omega) (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd]; exact hr12)
    (by rw [hd]; exact hr11) hl) ?_
  intro d1 hr1' hz1 hm1 hdf1
  have hrc := rowCount_le E.P (st.lab i).toNat
  have e14 : d.regs.r14 = .ofBitVec (BitVec.ofNat 64 0 - BitVec.ofNat 64 E.P.wn) := by
    apply uint64_ext; rw [hd]; simp only [UInt64.toBitVec_ofBitVec]; rw [hr14, BitVec.zero_sub]
  refine loop_word_F E.P (st.lab i).toNat (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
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
    refine cont d2 (.ofBitVec (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
        BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)))) (.ofBitVec 0#64) w trivial ?_
      (by rw [hz2, hz]) (by rw [hdf2, hdf]) hm2
    rw [hr2, hd]

end countmem_F

/-- (copy `E`) the row of member `i`. -/
theorem blk_row_E (s : MachineData) (lab G : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32) (hmv : 8 * (m * v) < 2 ^ 64)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int)) :
    At 279 s (Post 285
      { s.regs with
          rdx := .ofBitVec (G + BitVec.ofNat 64 (8 * (m * v))), rcx := s.regs.r14,
          rax := .ofBitVec 0#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 4
    tactic =>
      knorm [hr12, hr11, BitVec.ofInt_natCast, signExtend_ofNat v hv, BitVec.xor_self,
        BitVec.setWidth_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
      kfin

/-- (copy `E`) an even word count goes straight to the two-word loop. -/
theorem blk_wtest_E (s : MachineData) (x : BitVec 64) (hrcx : s.regs.rcx.toBitVec = x) :
    At 285 s (Post (if x &&& 1#64 = 0#64 then 292 else 287) s.regs s.zmms s.dmem s.df) := by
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

/-- (copy `E`) the first word of an odd count. -/
theorem blk_wpeel_E (s : MachineData) (W R x a b : BitVec 64)
    (hr13 : s.regs.r13.toBitVec = W) (hrcx : s.regs.rcx.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = R)
    (hlw : Mem.loadInt s.dmem (W + x * 8#64) 8 = some (a.toNat : Int))
    (hlg : Mem.loadInt s.dmem (R + x * 8#64) 8 = some (b.toNat : Int)) :
    At 287 s (Post (if x + 1 = 0#64 then 303 else 292)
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

/-- (copy `E`) two words of the row. -/
theorem blk_word2_E (s : MachineData) (W R x a b c e : BitVec 64) (acc : Nat) (hacc : acc + 128 < 2 ^ 32)
    (hr13 : s.regs.r13.toBitVec = W) (hrcx : s.regs.rcx.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = R)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 acc)
    (hla : Mem.loadInt s.dmem (W + x * 8#64) 8 = some (a.toNat : Int))
    (hlb : Mem.loadInt s.dmem (R + x * 8#64) 8 = some (b.toNat : Int))
    (hlc : Mem.loadInt s.dmem (W + (x + 1) * 8#64) 8 = some (c.toNat : Int))
    (hle : Mem.loadInt s.dmem (R + (x + 1) * 8#64) 8 = some (e.toNat : Int)) :
    At 292 s (Post (if x + 2#64 = 0#64 then 303 else 292)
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

section words_E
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
    d.zmms = z → d.dmem = m → d.df = df → At 303 d Q)
include hwn hwn' hlw hlg hr13 hrdx cont

/-- The two-word loop `.Lword`, with `2 t` words left. -/
theorem loop_word2_E :
    ∀ (t k : Nat) (d : MachineData) (w : UInt64), k + 2 * t = P.wn → 0 < t →
      d.regs = { r0 with
        rdi := w, rax := .ofBitVec (BitVec.ofNat 64 (rowPart P v k)),
        rcx := .ofBitVec (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) } →
      d.zmms = z → d.dmem = m → d.df = df → At 292 d Q := by
  intro t
  induction t with
  | zero => intro k d w _ ht; omega
  | succ t ih =>
    intro k d w hk _ hd hz hm hdf
    have hacc := rowPart_le P v k
    have e1 := sub_succ1 k P.wn
    refine At.seq (blk_word2_E d W R (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) _ _ _ _ (rowPart P v k)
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
theorem loop_word_E (hwn0 : 0 < P.wn) :
    ∀ (d : MachineData) (w : UInt64),
      d.regs = { r0 with
        rdi := w, rax := .ofBitVec (BitVec.ofNat 64 (rowPart P v 0)),
        rcx := .ofBitVec (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) } →
      d.zmms = z → d.dmem = m → d.df = df → At 285 d Q := by
  intro d w hd hz hm hdf
  refine At.seq (blk_wtest_E d (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) (by rw [hd])) ?_
  intro d1 hr1 hz1 hm1 hdf1
  by_cases hev : P.wn % 2 = 0
  · rw [if_pos ((neg_and1 _).mpr hev)]
    exact loop_word2_E P v W R r0 z m df Q hwn hwn' hlw hlg hr13 hrdx cont (P.wn / 2) 0 d1 w (by omega)
      (by omega) (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hm1, hm]) (by rw [hdf1, hdf])
  · rw [if_neg (fun e => hev ((neg_and1 _).mp e))]
    refine At.seq (blk_wpeel_E d1 W R (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) _ _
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
      exact loop_word2_E P v W R r0 z m df Q hwn hwn' hlw hlg hr13 hrdx cont (P.wn / 2) (0 + 1) d2 _ (by omega)
        (by omega) (by rw [hr2, hr1, hd]) (by rw [hz2, hz1, hz]) (by rw [hm2, hm1, hm]) (by rw [hdf2, hdf1, hdf])

end words_E
section countmem_E
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr13 : r1.r13.toBitVec = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr14 : r1.r14.toBitVec = -BitVec.ofNat 64 E.P.wn) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hr11 hr13 hr14 hcell2 hlab

/-- The count of a member in the general mode (copy `E`): its row, then the word loop. -/
theorem count_mem_E : CountBlk E st cell2 r1 z df (fun _ _ => True) 279 303 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hwn0 := h.wn_pos
  have hnle := h.n_le
  have hmlt := h.m_lt
  intro i cnt d Q a1 a2 a3 a4 X Y hi _ hd hz hdf himg cont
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
  refine At.seq (blk_row_E d E.lab (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) i (st.lab i).toNat
    E.P.m (by omega) (by omega) (by omega) (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd]; exact hr12)
    (by rw [hd]; exact hr11) hl) ?_
  intro d1 hr1' hz1 hm1 hdf1
  have hrc := rowCount_le E.P (st.lab i).toNat
  have e14 : d.regs.r14 = .ofBitVec (BitVec.ofNat 64 0 - BitVec.ofNat 64 E.P.wn) := by
    apply uint64_ext; rw [hd]; simp only [UInt64.toBitVec_ofBitVec]; rw [hr14, BitVec.zero_sub]
  refine loop_word_E E.P (st.lab i).toNat (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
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
    refine cont d2 (.ofBitVec (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
        BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)))) (.ofBitVec 0#64) w trivial ?_
      (by rw [hz2, hz]) (by rw [hdf2, hdf]) hm2
    rw [hr2, hd]

end countmem_E

/-- (copy `C`) the row of member `i`. -/
theorem blk_row_C (s : MachineData) (lab G : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32) (hmv : 8 * (m * v) < 2 ^ 64)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int)) :
    At 328 s (Post 334
      { s.regs with
          rdx := .ofBitVec (G + BitVec.ofNat 64 (8 * (m * v))), rcx := s.regs.r14,
          rax := .ofBitVec 0#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 4
    tactic =>
      knorm [hr12, hr11, BitVec.ofInt_natCast, signExtend_ofNat v hv, BitVec.xor_self,
        BitVec.setWidth_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
      kfin

/-- (copy `C`) an even word count goes straight to the two-word loop. -/
theorem blk_wtest_C (s : MachineData) (x : BitVec 64) (hrcx : s.regs.rcx.toBitVec = x) :
    At 334 s (Post (if x &&& 1#64 = 0#64 then 341 else 336) s.regs s.zmms s.dmem s.df) := by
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

/-- (copy `C`) the first word of an odd count. -/
theorem blk_wpeel_C (s : MachineData) (W R x a b : BitVec 64)
    (hr13 : s.regs.r13.toBitVec = W) (hrcx : s.regs.rcx.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = R)
    (hlw : Mem.loadInt s.dmem (W + x * 8#64) 8 = some (a.toNat : Int))
    (hlg : Mem.loadInt s.dmem (R + x * 8#64) 8 = some (b.toNat : Int)) :
    At 336 s (Post (if x + 1 = 0#64 then 352 else 341)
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

/-- (copy `C`) two words of the row. -/
theorem blk_word2_C (s : MachineData) (W R x a b c e : BitVec 64) (acc : Nat) (hacc : acc + 128 < 2 ^ 32)
    (hr13 : s.regs.r13.toBitVec = W) (hrcx : s.regs.rcx.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = R)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 acc)
    (hla : Mem.loadInt s.dmem (W + x * 8#64) 8 = some (a.toNat : Int))
    (hlb : Mem.loadInt s.dmem (R + x * 8#64) 8 = some (b.toNat : Int))
    (hlc : Mem.loadInt s.dmem (W + (x + 1) * 8#64) 8 = some (c.toNat : Int))
    (hle : Mem.loadInt s.dmem (R + (x + 1) * 8#64) 8 = some (e.toNat : Int)) :
    At 341 s (Post (if x + 2#64 = 0#64 then 352 else 341)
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

section words_C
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
    d.zmms = z → d.dmem = m → d.df = df → At 352 d Q)
include hwn hwn' hlw hlg hr13 hrdx cont

/-- The two-word loop `.Lword`, with `2 t` words left. -/
theorem loop_word2_C :
    ∀ (t k : Nat) (d : MachineData) (w : UInt64), k + 2 * t = P.wn → 0 < t →
      d.regs = { r0 with
        rdi := w, rax := .ofBitVec (BitVec.ofNat 64 (rowPart P v k)),
        rcx := .ofBitVec (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) } →
      d.zmms = z → d.dmem = m → d.df = df → At 341 d Q := by
  intro t
  induction t with
  | zero => intro k d w _ ht; omega
  | succ t ih =>
    intro k d w hk _ hd hz hm hdf
    have hacc := rowPart_le P v k
    have e1 := sub_succ1 k P.wn
    refine At.seq (blk_word2_C d W R (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) _ _ _ _ (rowPart P v k)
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
theorem loop_word_C (hwn0 : 0 < P.wn) :
    ∀ (d : MachineData) (w : UInt64),
      d.regs = { r0 with
        rdi := w, rax := .ofBitVec (BitVec.ofNat 64 (rowPart P v 0)),
        rcx := .ofBitVec (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) } →
      d.zmms = z → d.dmem = m → d.df = df → At 334 d Q := by
  intro d w hd hz hm hdf
  refine At.seq (blk_wtest_C d (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) (by rw [hd])) ?_
  intro d1 hr1 hz1 hm1 hdf1
  by_cases hev : P.wn % 2 = 0
  · rw [if_pos ((neg_and1 _).mpr hev)]
    exact loop_word2_C P v W R r0 z m df Q hwn hwn' hlw hlg hr13 hrdx cont (P.wn / 2) 0 d1 w (by omega)
      (by omega) (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hm1, hm]) (by rw [hdf1, hdf])
  · rw [if_neg (fun e => hev ((neg_and1 _).mp e))]
    refine At.seq (blk_wpeel_C d1 W R (BitVec.ofNat 64 0 - BitVec.ofNat 64 P.wn) _ _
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
      exact loop_word2_C P v W R r0 z m df Q hwn hwn' hlw hlg hr13 hrdx cont (P.wn / 2) (0 + 1) d2 _ (by omega)
        (by omega) (by rw [hr2, hr1, hd]) (by rw [hz2, hz1, hz]) (by rw [hm2, hm1, hm]) (by rw [hdf2, hdf1, hdf])

end words_C
section countmem_C
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr13 : r1.r13.toBitVec = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr14 : r1.r14.toBitVec = -BitVec.ofNat 64 E.P.wn) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hr11 hr13 hr14 hcell2 hlab

/-- The count of a member in the general mode (copy `C`): its row, then the word loop. -/
theorem count_mem_C : CountBlk E st cell2 r1 z df (fun _ _ => True) 328 352 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hwn0 := h.wn_pos
  have hnle := h.n_le
  have hmlt := h.m_lt
  intro i cnt d Q a1 a2 a3 a4 X Y hi _ hd hz hdf himg cont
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
  refine At.seq (blk_row_C d E.lab (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) i (st.lab i).toNat
    E.P.m (by omega) (by omega) (by omega) (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd]; exact hr12)
    (by rw [hd]; exact hr11) hl) ?_
  intro d1 hr1' hz1 hm1 hdf1
  have hrc := rowCount_le E.P (st.lab i).toNat
  have e14 : d.regs.r14 = .ofBitVec (BitVec.ofNat 64 0 - BitVec.ofNat 64 E.P.wn) := by
    apply uint64_ext; rw [hd]; simp only [UInt64.toBitVec_ofBitVec]; rw [hr14, BitVec.zero_sub]
  refine loop_word_C E.P (st.lab i).toNat (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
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
    refine cont d2 (.ofBitVec (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
        BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)))) (.ofBitVec 0#64) w trivial ?_
      (by rw [hz2, hz]) (by rw [hdf2, hdf]) hm2
    rw [hr2, hd]

end countmem_C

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

/-- The general mode's count loop (`.LMem`, instructions 217-314), from the first member. -/
theorem loop_member (cell1 : Nat) (res : (Nat → Int) × Nat × Nat) (Y : UInt64)
    (contS : SameCont E st cell2 r1 z df Q (fun _ _ => True) 310 res Y)
    (contX : res.2.1 ≠ res.2.2 → SplitCont E st cell2 r1
      { z with zmm14 := vx Y.toBitVec } df Q (fun _ _ => True) res)
    (cnt : Nat → Int) (d : MachineData) (a1 a2 a3 a4 X : UInt64) (hc : cell1 < cell2)
    (hres : members E.P st.lab (cell2 + 1 - cell1) cell1 cnt (E.P.n + 1) 0 = res) (hmax : res.2.2 ≤ E.P.n + 1)
    (hd : d.regs = { r1 with
        rdx := a1, rcx := a2, rax := a3, rdi := a4, rbp := X, rsi := Y, r8 := .ofBitVec (BitVec.ofNat 64 cell1) })
    (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img { st with count := cnt } d.dmem) : At 251 d Q :=
  loop_first h st cell2 r1 z { z with zmm14 := vx Y.toBitVec }
    df Q (fun _ _ => True) Y hrbx hr9 hcell2
    251 275 279 303 307 310 310 324 354 328 352 362
    (count_mem_F h st cell2 r1 z df hr10 hr12 hr11 hr13 hr14 hcell2 hlab)
    (count_mem_E h st cell2 r1 z df hr10 hr12 hr11 hr13 hr14 hcell2 hlab)
    (count_mem_C h st cell2 r1
      { z with zmm14 := vx Y.toBitVec } df hr10 hr12 hr11 hr13 hr14 hcell2 hlab)
    blk_ft_mem blk_et_mem blk_ei_mem (At.here 310)
    (fun s lo _ _ _ _ _ hlo _ hs hz => blk_d_mem s lo hlo z
      Y.toBitVec (by rw [hs]) hz (by rw [hs]))
    blk_cs_mem blk_m_mem blk_jx_mem
    cell1 res contS contX cnt d a1 a2 a3 a4 X hc trivial hres hmax hd hz hdf himg

end members

end NautyVerified.Hybrid.CellsAsm
