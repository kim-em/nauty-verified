import BcRow
import BcBlocksC

/-!
# The pair path of `bestcell_core`

From `blk_round`'s pair exit (instruction 69) for a two-element cell `{a, b}` (`a = lab[i]`,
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
      At (if v1 + 1 = v2 then 103 else 89) d' Q) : At 89 d Q := by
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

/-- `.Lpair2` (89) from `v1`, to `.Lpdone`'s jump (103). -/
theorem loop_p2 (hrsi : r1.rsi.toBitVec = E.g + BitVec.ofNat 64 (8 * (a / 64)))
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (b / 64)))
    (hrbx : r1.rbx.toBitVec = bit a) (hrbp : r1.rbp.toBitVec = bit b)
    (cont : ∀ (d : MachineData) (x y : UInt64), d.regs = loopR r1 v2 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v2) x y →
      d.zmms = z → d.df = df → E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v2 } d.dmem →
      At 103 d Q) :
    ∀ k v1 (d : MachineData) (x y : UInt64), v1 + k + 1 = v2 →
      d.regs = loopR r1 v1 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v1) x y → d.zmms = z → d.df = df →
      E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v1 } d.dmem → At 89 d Q := by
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
      At (if v1 + 1 = v2 then 117 else 106) d' Q) : At 106 d Q := by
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
/-- `.Lpair1` (106) from `v1`, to `.Lpdone` (117). -/
theorem loop_p1 (hrsi : r1.rsi.toBitVec = E.g + BitVec.ofNat 64 (8 * (a / 64)))
    (hab : a / 64 = b / 64) (hrbx : r1.rbx.toBitVec = bit a ^^^ bit b)
    (cont : ∀ (d : MachineData) (x y : UInt64), d.regs = loopR r1 v2 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v2) x y →
      d.zmms = z → d.df = df → E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v2 } d.dmem →
      At 117 d Q) :
    ∀ k v1 (d : MachineData) (x y : UInt64), v1 + k + 1 = v2 →
      d.regs = loopR r1 v1 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v1) x y → d.zmms = z → d.df = df →
      E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v1 } d.dmem → At 106 d Q := by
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

/-- `.Lpdone` (117): `bucket[v2] += c2`, to the next head. -/
theorem pdone {E : Ctx} (h : E.Ok) (nnt v2 : Nat) (st : St) (T : Nat → Bool) (r1 : Reg64s) (z : RegZmms)
    (d : MachineData) (x y : UInt64) (Q : MachineState → Prop) (hv2 : v2 < nnt) (hnnt : 2 * nnt ≤ E.P.n)
    (hrdi : r1.rdi.toBitVec = E.A) (hr8 : r1.r8.toBitVec = BitVec.ofNat 64 v2)
    (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 nnt)
    (hr10 : r1.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)))
    (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m) (hr13 : r1.r13.toBitVec = E.g)
    (hr14 : r1.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2)) (hrsp : r1.rsp = E.s0.regs.rsp)
    (hzz : z.zmm0 = vx E.s0.regs.rbx.toBitVec ∧ z.zmm1 = vx E.s0.regs.rbp.toBitVec ∧
      z.zmm2 = vx E.s0.regs.r12.toBitVec ∧ z.zmm3 = vx E.s0.regs.r13.toBitVec ∧
      z.zmm4 = vx E.s0.regs.r14.toBitVec ∧ z.zmm5 = vx E.s0.regs.r15.toBitVec ∧ z.zmm6 = vx E.A)
    (hd : d.regs = loopR r1 v2 v2 (cntT T 0 v2) x y) (hz : d.zmms = z) (hdf : d.df = E.s0.df)
    (himg : E.Img { st with bucket := addT T st.bucket 0 v2 } d.dmem)
    (cont : ∀ d' : MachineData, Row E nnt (v2 + 1) d' →
      E.Img { st with bucket := rowB T st.bucket 0 v2 v2 } d'.dmem → At 60 d' Q) : At 117 d Q := by
  have hn := h.n_lt
  have hy := h.load_bk himg v2 (by omega)
  dsimp only at hy
  rw [addT_out T st.bucket 0 v2 v2 (by omega)] at hy
  have h14 : d.regs.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2) := by rw [hd]; exact hr14
  refine At.seq (blk_pdone d _ _ h14 hy) ?_
  intro d' hr' hz' hm' hdf'
  have hst := h.store_bk himg v2 (by omega) (st.bucket v2 + cntT T 0 v2)
  have e15 : d.regs.r15.toBitVec.setWidth 32 + BitVec.ofInt 32 (st.bucket v2) =
      BitVec.ofInt 32 (st.bucket v2 + cntT T 0 v2) := by
    rw [hd]; exact ofInt_addNat _ _
  rw [e15] at hm'
  obtain ⟨z0, z1, z2, z3, z4, z5, z6⟩ := hzz
  refine cont d' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by rw [hm']; exact hst) <;>
    simp only [hr', hz', hdf', hd, hz, hdf, loopR, UInt64.toBitVec_ofBitVec, hrdi, hr8, hr9, hr10, hr12, hr13, hrsp,
      z0, z1, z2, z3, z4, z5, z6] <;> (try rfl)
  · rw [BitVec.ofNat_add]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2

/-- The pair path, from `blk_round`'s pair exit (69) when `ptn[i + 1] ≤ level`. -/
theorem pair_path : PathFrom 69 E (fun p => p ≤ E.P.level) := by
  intro nnt v2 st st' d Q h hD hM hround hside hR hrax hrdx hrcx himg cont
  have hn := h.n_lt
  have hm := h.m_lt'
  have hv2 := hM.v2_lt
  have hnnt := hM.nnt_le
  obtain ⟨s0, s1, -⟩ := hM.starts v2 hv2
  unfold round at hround
  dsimp only at hround
  rw [if_pos hside] at hround
  have hst' := Option.some.inj hround
  rw [pairs_eq _ _ _ _ _ st.workperm v2 0 st rfl (by omega)] at hst'
  subst hst'
  generalize hi : (st.workperm v2).toNat = i at *
  have hi1 : i + 1 < E.P.n := by omega
  obtain ⟨la0, la1⟩ := hD.lab i (by omega)
  obtain ⟨lb0, lb1⟩ := hD.lab (i + 1) hi1
  have hla := h.load_lab himg i (by omega)
  rw [ofInt_eq_ofNat32 _ la0] at hla
  have hlb := h.load_lab himg (i + 1) hi1
  rw [ofInt_eq_ofNat32 _ lb0] at hlb
  generalize ha : (E.P.lab i).toNat = a at *
  generalize hb : (E.P.lab (i + 1)).toNat = b at *
  have han : a < E.P.n := by omega
  have hbn : b < E.P.n := by omega
  have h8 : Mem.loadInt d.dmem (E.A + 8#64) 8 = some (E.lab.toNat : Int) := by
    rw [h.load_struct himg 8 8 (by omega)]; exact h.p_lab
  refine At.seq (blk_pairA d E.A E.lab E.g i a b (by omega) (by omega) hR.rdi hrax hR.r13 h8 hla hlb) ?_
  intro d1 hr1 hz1 hm1 hdf1
  refine At.seq (blk_shrA d1 a (by omega) (by rw [hr1])) ?_
  intro d2 hr2 hz2 hm2 hdf2
  refine At.seq (blk_shrB d2 b (by omega) (by rw [hr2, hr1])) ?_
  intro d3 hr3 hz3 hm3 hdf3
  refine At.seq (blk_pairC d3 v2 (a / 64) (b / 64) (by omega) (by omega) (by rw [hr3, hr2, hr1]; exact hR.r8)
    (by rw [hr3, hr2, hr1]) (by rw [hr3, hr2, hr1])) ?_
  intro d4 hr4 hz4 hm4 hdf4
  have himg4 : E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 0 } d4.dmem := by
    rw [addT_zero, hm4, hm3, hm2, hm1]; exact himg
  have hzz : d.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec ∧ d.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec ∧
      d.zmms.zmm2 = vx E.s0.regs.r12.toBitVec ∧ d.zmms.zmm3 = vx E.s0.regs.r13.toBitVec ∧
      d.zmms.zmm4 = vx E.s0.regs.r14.toBitVec ∧ d.zmms.zmm5 = vx E.s0.regs.r15.toBitVec ∧ d.zmms.zmm6 = vx E.A :=
    ⟨hR.z0, hR.z1, hR.z2, hR.z3, hR.z4, hR.z5, hR.z6⟩
  have hz4 : d4.zmms = d.zmms := by rw [hz4, hz3, hz2, hz1]
  have hdf4 : d4.df = E.s0.df := by rw [hdf4, hdf3, hdf2, hdf1]; exact hR.df
  have hc4 : d4.regs.rcx.toBitVec = -BitVec.ofNat 64 v2 := by rw [hr4]
  have h154 : d4.regs.r15.toBitVec = 0 := by rw [hr4]
  have q10 : d4.regs.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)) := by
    rw [hr4, hr3, hr2, hr1]; exact hR.r10
  have q14 : d4.regs.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2) := by rw [hr4, hr3, hr2, hr1]; exact hR.r14
  have q12 : d4.regs.r12.toBitVec = BitVec.ofNat 64 E.P.m := by rw [hr4, hr3, hr2, hr1]; exact hR.r12
  have qdi : d4.regs.rdi.toBitVec = E.A := by rw [hr4, hr3, hr2, hr1]; exact hR.rdi
  have q8 : d4.regs.r8.toBitVec = BitVec.ofNat 64 v2 := by rw [hr4, hr3, hr2, hr1]; exact hR.r8
  have q9 : d4.regs.r9.toBitVec = BitVec.ofNat 64 nnt := by rw [hr4, hr3, hr2, hr1]; exact hR.r9
  have q13 : d4.regs.r13.toBitVec = E.g := by rw [hr4, hr3, hr2, hr1]; exact hR.r13
  have qsp : d4.regs.rsp = E.s0.regs.rsp := by rw [hr4, hr3, hr2, hr1]; exact hR.rsp
  have qsi : d4.regs.rsi.toBitVec = E.g + BitVec.ofNat 64 (8 * (a / 64)) := by rw [hr4, hr3, hr2, hr1]
  have q11 : d4.regs.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (b / 64)) := by rw [hr4, hr3, hr2, hr1]
  have qbx : d4.regs.rbx.toBitVec = bit a := by rw [hr4, hr3, hr2]
  have qbp : d4.regs.rbp.toBitVec = bit b := by rw [hr4, hr3]
  have hc := hM.cached
  by_cases hab : a / 64 = b / 64
  · rw [if_pos hab]
    refine At.seq (blk_p1m d4) ?_
    intro d5 hr5 hz5 hm5 hdf5
    have e5 : d5.regs = loopR d5.regs 0 v2 (cntT (pairT E.P nnt a b st.workperm) 0 0) d5.regs.rax d5.regs.rdx :=
      loopR_self _ _ _ (by rw [hr5]; exact hc4) (by rw [hr5]; exact h154)
    refine loop_p1 h nnt v2 a b st d5.regs d.zmms E.s0.df Q (by omega) hnnt hv2 hc han
      (by rw [hr5]; exact q10) (by rw [hr5]; exact q14) (by rw [hr5]; exact q12) (by rw [hr5]; exact qsi) hab
      (by rw [hr5]; simp only [qbx, qbp]) ?_ (v2 - 1) 0 d5 _ _ (by have := hM.v2_pos; omega)
      e5 (by rw [hz5, hz4]) (by rw [hdf5, hdf4]) (by rw [hm5]; exact himg4)
    intro d6 x y hd6 hz6 hdf6 himg6
    exact pdone h nnt v2 st _ d5.regs d.zmms d6 x y Q hv2 hnnt (by rw [hr5]; exact qdi) (by rw [hr5]; exact q8)
      (by rw [hr5]; exact q9) (by rw [hr5]; exact q10) (by rw [hr5]; exact q12) (by rw [hr5]; exact q13)
      (by rw [hr5]; exact q14) (by rw [hr5]; exact qsp) hzz hd6 hz6 hdf6 himg6 cont
  · rw [if_neg hab]
    have e4 : d4.regs = loopR d4.regs 0 v2 (cntT (pairT E.P nnt a b st.workperm) 0 0) d4.regs.rax d4.regs.rdx :=
      loopR_self _ _ _ hc4 h154
    refine loop_p2 h nnt v2 a b st d4.regs d.zmms E.s0.df Q (by omega) hnnt hv2 hc han hbn q10 q14 q12 qsi q11
      qbx qbp ?_ (v2 - 1) 0 d4 _ _ (by have := hM.v2_pos; omega) e4 hz4 hdf4 himg4
    intro d6 x y hd6 hz6 hdf6 himg6
    refine At.seq (blk_j103 d6) ?_
    intro d7 hr7 hz7 hm7 hdf7
    exact pdone h nnt v2 st _ d4.regs d.zmms d7 x y Q hv2 hnnt qdi q8 q9 q10 q12 q13 q14 qsp hzz
      (by rw [hr7, hd6]) (by rw [hz7, hz6]) (by rw [hdf7, hdf6]) (by rw [hm7]; exact himg6) cont

end NautyVerified.Hybrid.BcAsm
