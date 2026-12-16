import BcRow
import BcBlocksC

/-!
# The pair path of `bestcell_core`

From `blk_round`'s pair exit (instruction 95) for a two-element cell `{a, b}` (`a = lab[i]`,
`b = lab[i + 1]`): the masks, the row loop `.Lpair2` (`loop_p2`) or `.Lpair1` (`loop_p1`),
which bump `bucket[v1]` for the `v1 < v2` passing the pair test and count them in `r15`, and
`bucket[v2] += c2` (`blk_pdone`), to the next `v2` head. `pairs_eq` turns this into the model's
`pairs`.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd bit)

set_option linter.deprecated false

/-- The row loops' registers: `rcx = k = v1 - v2`, `r15 = c2`. -/
def loopR (r1 : Reg64s) (v1 v2 c : Nat) (x y : UInt64) : Reg64s :=
  { r1 with
      rax := x, rdx := y, rcx := .ofBitVec (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2),
      r15 := .ofBitVec ((BitVec.ofNat 32 c).setWidth 64) }

theorem addr_word (G : BitVec 64) (x y : Nat) :
    G + BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 (8 * y) = G + BitVec.ofNat 64 (8 * (y + x)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm y x, Nat.mul_add]

theorem row_word_lt {E : Ctx} (h : E.Ok) {r a : Nat} (hr : r < E.P.n) (ha : a < E.P.n) :
    r * E.P.m + a / 64 < E.P.m * E.P.n := by
  have := h.n_le
  have : a / 64 < E.P.m := by omega
  have : r * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
    rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  omega

theorem pairT_eq (P : Par) (nnt a b : Nat) (wp : Nat → Int) (j : Nat) :
    pairT P nnt a b wp j = ((row P (wp (nnt + j)).toNat (a / 64)).getLsbD (63 - a % 64) ^^
      (row P (wp (nnt + j)).toNat (b / 64)).getLsbD (63 - b % 64)) := pairTest_eq _ a b

theorem addT_out (T : Nat → Bool) (b : Nat → Int) (lo k j : Nat) (hj : lo + k ≤ j) : addT T b lo k j = b j := by
  simp only [addT]
  rw [if_neg (fun hh => absurd hh.2.1 (by omega))]

theorem ofInt_addNat (b : Int) (c : Nat) :
    ((BitVec.ofNat 32 c).setWidth 64).setWidth 32 + BitVec.ofInt 32 b = BitVec.ofInt 32 (b + c) := by
  have e : ((BitVec.ofNat 32 c).setWidth 64).setWidth 32 = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.add_comm]

theorem loopR_self (T : Nat → Bool) (r : Reg64s) (v2 : Nat) (hc : r.rcx.toBitVec = -BitVec.ofNat 64 v2)
    (h15 : r.r15.toBitVec = 0) : r = loopR r 0 v2 (cntT T 0 0) r.rax r.rdx := by
  cases r
  simp only [loopR, cntT, Reg64s.mk.injEq, true_and]
  constructor
  · apply uint64_ext; rw [hc]; simp
  · apply uint64_ext; rw [h15]; simp


variable [Kraken.WellFormedLayout bc]

section loops
variable {E : Ctx} (h : E.Ok) (nnt v2 a b : Nat) (st : St) (r1 : Reg64s) (z : RegZmms) (df : Bool)
  (Q : MachineState → Prop)
  (hv2 : v2 < 2 ^ 31) (hnnt : 2 * nnt ≤ E.P.n) (hv2n : v2 < nnt) (hc : Cached E.P nnt st.workperm)
  (ha : a < E.P.n) (hb : b < E.P.n)
  (hr10 : r1.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)))
  (hr14 : r1.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2))
  (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
include h hv2 hnnt hv2n hc ha hb hr10 hr14 hr12

/-- One `.Lpair2` iteration (89-102) at `v1 < v2`. -/
theorem step_p2 (hrsi : r1.rsi.toBitVec = E.g + BitVec.ofNat 64 (8 * (a / 64)))
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (b / 64)))
    (hrbx : r1.rbx.toBitVec = bit a) (hrbp : r1.rbp.toBitVec = bit b)
    (v1 : Nat) (hv1 : v1 < v2) (d : MachineData) (x y : UInt64)
    (hd : d.regs = loopR r1 v1 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v1) x y) (hz : d.zmms = z) (hdf : d.df = df)
    (himg : E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v1 } d.dmem)
    (cont : ∀ (d' : MachineData) (x' y' : UInt64),
      d'.regs = loopR r1 (v1 + 1) v2 (cntT (pairT E.P nnt a b st.workperm) 0 (v1 + 1)) x' y' →
      d'.zmms = z → d'.df = df →
      E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 (v1 + 1) } d'.dmem →
      At (if v1 + 1 = v2 then 135 else 121) d' Q) : At 121 d Q := by
  have hn := h.n_lt
  have hm := h.m_lt'
  obtain ⟨c0, c1⟩ := hc v1 (by omega)
  generalize hT : pairT E.P nnt a b st.workperm = T at *
  generalize hr : (st.workperm (nnt + v1)).toNat = r
  have hrn : r < E.P.n := by omega
  have hx := h.load_wp himg (nnt + v1) (by omega)
  rw [ofInt_eq_ofNat32 _ c0, hr, ← addr_k E.wp nnt v1 v2, ← hr10] at hx
  have hwa := h.load_g himg _ (row_word_lt h hrn ha)
  rw [← addr_word, ← hrsi] at hwa
  have hwb := h.load_g himg _ (row_word_lt h hrn hb)
  rw [← addr_word, ← hr11] at hwb
  have hy := h.load_bk himg v1 (by omega)
  rw [← addr_k0 E.bk v1 v2, ← hr14] at hy
  refine At.seq (blk_p2 d r1.r10.toBitVec r1.r14.toBitVec r1.rsi.toBitVec r1.r11.toBitVec (bit a) (bit b)
    (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2) _ _ _ r E.P.m (by omega) (by omega) (by rw [hd]; rfl) (by rw [hd]; rfl)
    (by rw [hd]; rfl) (by rw [hd]; rfl) (by rw [hd]; rfl) (by rw [hd]; exact hrbx) (by rw [hd]; exact hrbp)
    (by rw [hd]; exact hr12) hx hwa hwb hy) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hdv : ((E.P.g (r * E.P.m + a / 64) &&& bit a).cpop.setWidth 32 ^^^
      (E.P.g (r * E.P.m + b / 64) &&& bit b).cpop.setWidth 32) = if T v1 then 1#32 else 0#32 := by
    rw [pair2_d, ← hT, pairT_eq, hr]; rfl
  rw [hdv] at hr1 hm1
  have ks : BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2 + 1 = BitVec.ofNat 64 (v1 + 1) - BitVec.ofNat 64 v2 :=
    k_succ v1 v2
  rw [ks] at hr1 ⊢
  simp only [k_zero (v1 + 1) v2 (by omega) (by omega)]
  have hst := h.store_bk himg v1 (by omega) (addT T st.bucket 0 v1 v1 + if T v1 then 1 else 0)
  rw [ofInt_bump] at hst
  have e1 : upd (addT T st.bucket 0 v1) v1 (addT T st.bucket 0 v1 v1 + if T v1 then 1 else 0) =
      addT T st.bucket 0 (v1 + 1) := by
    rw [addT_succ, Nat.zero_add]
  rw [e1] at hst
  have hcnt : cntT T 0 (v1 + 1) = cntT T 0 v1 + if T v1 then 1 else 0 := by
    simp only [cntT, Nat.zero_add]
  refine cont d1 (.ofBitVec (E.P.g (r * E.P.m + b / 64) &&& bit b).cpop)
    (.ofBitVec ((if T v1 then 1#32 else 0#32).setWidth 64)) ?_ (by rw [hz1, hz]) (by rw [hdf1, hdf]) ?_
  · rw [hr1, hd]
    simp only [loopR, UInt64.toBitVec_ofBitVec]
    rw [ofNat_bump, ← hcnt]
  · rw [hm1, hr14, addr_k0]
    exact hst

/-- `.Lpair2` (121) from `v1`, to `.Lpdone`'s jump (109). -/
theorem loop_p2 (hrsi : r1.rsi.toBitVec = E.g + BitVec.ofNat 64 (8 * (a / 64)))
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (b / 64)))
    (hrbx : r1.rbx.toBitVec = bit a) (hrbp : r1.rbp.toBitVec = bit b)
    (cont : ∀ (d : MachineData) (x y : UInt64), d.regs = loopR r1 v2 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v2) x y →
      d.zmms = z → d.df = df → E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v2 } d.dmem →
      At 135 d Q) :
    ∀ k v1 (d : MachineData) (x y : UInt64), v1 + k + 1 = v2 →
      d.regs = loopR r1 v1 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v1) x y → d.zmms = z → d.df = df →
      E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v1 } d.dmem → At 121 d Q := by
  intro k
  induction k with
  | zero =>
    intro v1 d x y hk hd hz hdf himg
    refine step_p2 h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hb hr10 hr14 hr12 hrsi hr11 hrbx hrbp v1
      (by omega) d x y hd hz hdf himg ?_
    intro d' x' y' hd' hz' hdf' himg'
    rw [if_pos (by omega)]
    have e : v1 + 1 = v2 := by omega
    rw [e] at hd' himg'
    exact cont d' x' y' hd' hz' hdf' himg'
  | succ k ih =>
    intro v1 d x y hk hd hz hdf himg
    refine step_p2 h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hb hr10 hr14 hr12 hrsi hr11 hrbx hrbp v1
      (by omega) d x y hd hz hdf himg ?_
    intro d' x' y' hd' hz' hdf' himg'
    rw [if_neg (by omega)]
    exact ih (v1 + 1) d' x' y' (by omega) hd' hz' hdf' himg'
omit hb in

/-- One `.Lpair1` iteration (106-116) at `v1 < v2`. -/
theorem step_p1 (hrsi : r1.rsi.toBitVec = E.g + BitVec.ofNat 64 (8 * (a / 64)))
    (hab : a / 64 = b / 64) (hrbx : r1.rbx.toBitVec = bit a ^^^ bit b)
    (v1 : Nat) (hv1 : v1 < v2) (d : MachineData) (x y : UInt64)
    (hd : d.regs = loopR r1 v1 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v1) x y) (hz : d.zmms = z) (hdf : d.df = df)
    (himg : E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v1 } d.dmem)
    (cont : ∀ (d' : MachineData) (x' y' : UInt64),
      d'.regs = loopR r1 (v1 + 1) v2 (cntT (pairT E.P nnt a b st.workperm) 0 (v1 + 1)) x' y' →
      d'.zmms = z → d'.df = df →
      E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 (v1 + 1) } d'.dmem →
      At (if v1 + 1 = v2 then 151 else 140) d' Q) : At 140 d Q := by
  have hn := h.n_lt
  have hm := h.m_lt'
  obtain ⟨c0, c1⟩ := hc v1 (by omega)
  generalize hT : pairT E.P nnt a b st.workperm = T at *
  generalize hr : (st.workperm (nnt + v1)).toNat = r
  have hrn : r < E.P.n := by omega
  have hx := h.load_wp himg (nnt + v1) (by omega)
  rw [ofInt_eq_ofNat32 _ c0, hr, ← addr_k E.wp nnt v1 v2, ← hr10] at hx
  have hwa := h.load_g himg _ (row_word_lt h hrn ha)
  rw [← addr_word, ← hrsi] at hwa
  have hy := h.load_bk himg v1 (by omega)
  rw [← addr_k0 E.bk v1 v2, ← hr14] at hy
  refine At.seq (blk_p1 d r1.r10.toBitVec r1.r14.toBitVec r1.rsi.toBitVec (bit a ^^^ bit b)
    (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2) _ _ r E.P.m (by omega) (by omega) (by rw [hd]; rfl) (by rw [hd]; rfl)
    (by rw [hd]; rfl) (by rw [hd]; rfl) (by rw [hd]; exact hrbx)
    (by rw [hd]; exact hr12) hx hwa hy) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hdv : ((E.P.g (r * E.P.m + a / 64) &&& (bit a ^^^ bit b)).cpop.setWidth 32 &&& 1#32) =
      if T v1 then 1#32 else 0#32 := by
    rw [pair1_d, ← hT, pairT_eq, hr, ← hab]; rfl
  rw [hdv] at hr1 hm1
  have ks : BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2 + 1 = BitVec.ofNat 64 (v1 + 1) - BitVec.ofNat 64 v2 :=
    k_succ v1 v2
  rw [ks] at hr1 ⊢
  simp only [k_zero (v1 + 1) v2 (by omega) (by omega)]
  have hst := h.store_bk himg v1 (by omega) (addT T st.bucket 0 v1 v1 + if T v1 then 1 else 0)
  rw [ofInt_bump] at hst
  have e1 : upd (addT T st.bucket 0 v1) v1 (addT T st.bucket 0 v1 v1 + if T v1 then 1 else 0) =
      addT T st.bucket 0 (v1 + 1) := by
    rw [addT_succ, Nat.zero_add]
  rw [e1] at hst
  have hcnt : cntT T 0 (v1 + 1) = cntT T 0 v1 + if T v1 then 1 else 0 := by
    simp only [cntT, Nat.zero_add]
  refine cont d1 (.ofBitVec (BitVec.ofNat 64 (r * E.P.m)))
    (.ofBitVec ((if T v1 then 1#32 else 0#32).setWidth 64)) ?_ (by rw [hz1, hz]) (by rw [hdf1, hdf]) ?_
  · rw [hr1, hd]
    simp only [loopR, UInt64.toBitVec_ofBitVec]
    rw [ofNat_bump, ← hcnt]
  · rw [hm1, hr14, addr_k0]
    exact hst

omit hb in
/-- `.Lpair1` (140) from `v1`, to `.Lpdone` (151). -/
theorem loop_p1 (hrsi : r1.rsi.toBitVec = E.g + BitVec.ofNat 64 (8 * (a / 64)))
    (hab : a / 64 = b / 64) (hrbx : r1.rbx.toBitVec = bit a ^^^ bit b)
    (cont : ∀ (d : MachineData) (x y : UInt64), d.regs = loopR r1 v2 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v2) x y →
      d.zmms = z → d.df = df → E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v2 } d.dmem →
      At 151 d Q) :
    ∀ k v1 (d : MachineData) (x y : UInt64), v1 + k + 1 = v2 →
      d.regs = loopR r1 v1 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v1) x y → d.zmms = z → d.df = df →
      E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v1 } d.dmem → At 140 d Q := by
  intro k
  induction k with
  | zero =>
    intro v1 d x y hk hd hz hdf himg
    refine step_p1 h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hab hrbx v1
      (by omega) d x y hd hz hdf himg ?_
    intro d' x' y' hd' hz' hdf' himg'
    rw [if_pos (by omega)]
    have e : v1 + 1 = v2 := by omega
    rw [e] at hd' himg'
    exact cont d' x' y' hd' hz' hdf' himg'
  | succ k ih =>
    intro v1 d x y hk hd hz hdf himg
    refine step_p1 h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hab hrbx v1
      (by omega) d x y hd hz hdf himg ?_
    intro d' x' y' hd' hz' hdf' himg'
    rw [if_neg (by omega)]
    exact ih (v1 + 1) d' x' y' (by omega) hd' hz' hdf' himg'

end loops

end NautyVerified.Hybrid.BcAsm
