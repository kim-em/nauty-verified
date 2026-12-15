import BcWindowA
import BcPair

/-!
# The window path of `bestcell_core`: model facts and the scans

The window test by counts (`winT_cnt`: `setword1 != 0` iff `cnt != 0`, `setword2 != 0` iff
`cnt != size`, with `cnt`, `size` the sums `wcnt`, `wsize` of popcounts over `[wlo, wn)`;
`winT_one` for a one-word window), the window scans' facts (`firstNz_spec`, `lastNz_spec`),
and the loops `.Lclr` (`loop_clr`, following `clear`), `.Lfill` (`loop_fill`, following
`addCell`), `.Llo`/`.Lhi` (`loop_lo`, `loop_hi`, following `firstNz`/`lastNz`) and `.Lsize`
(`loop_size`).
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd bit addElt)

set_option linter.deprecated false

/-- `f lo + ... + f (lo + k - 1)`. -/
def csum (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => csum f lo k + f (lo + k)

theorem csum_eq_zero (f : Nat → Nat) (lo : Nat) : ∀ k, csum f lo k = 0 ↔ ∀ t < k, f (lo + t) = 0
  | 0 => by simp [csum]
  | k + 1 => by
    simp only [csum]
    rw [Nat.add_eq_zero_iff, csum_eq_zero f lo k]
    constructor
    · rintro ⟨h1, h2⟩ t ht
      by_cases e : t = k
      · subst e; exact h2
      · exact h1 t (by omega)
    · intro h; exact ⟨fun t ht => h t (by omega), h k (by omega)⟩

theorem csum_add (f g : Nat → Nat) (lo : Nat) :
    ∀ k, csum (fun t => f t + g t) lo k = csum f lo k + csum g lo k
  | 0 => rfl
  | k + 1 => by simp only [csum]; rw [csum_add f g lo k]; omega

theorem csum_le (f : Nat → Nat) (lo c : Nat) (h : ∀ t, f t ≤ c) : ∀ k, csum f lo k ≤ c * k
  | 0 => by simp [csum]
  | k + 1 => by
    simp only [csum]; have := csum_le f lo c h k; have := h (lo + k)
    rw [Nat.mul_succ]; omega

theorem csum_congr (f g : Nat → Nat) (lo : Nat) : ∀ k, (∀ t < k, f (lo + t) = g (lo + t)) → csum f lo k = csum g lo k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [csum]; rw [csum_congr f g lo k (fun t ht => h t (by omega)), h k (by omega)]

theorem or_eq_zero64 (a b : BitVec 64) : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have := congrArg (fun x => x.getLsbD i) h <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this <;>
      simp only [BitVec.getLsbD_zero] <;> cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · rintro ⟨rfl, rfl⟩; rfl

theorem orDown_fst (ws gr : Nat → BitVec 64) (lo : Nat) : ∀ k (a b : BitVec 64),
    (orDown ws gr lo k (a, b)).1 = 0#64 ↔ a = 0#64 ∧ ∀ t < k, ws (lo + t) &&& gr (lo + t) = 0#64
  | 0, a, b => by simp [orDown]
  | k + 1, a, b => by
    simp only [orDown]
    rw [orDown_fst ws gr lo k, or_eq_zero64]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun t ht => ?_⟩
      by_cases e : t = k
      · subst e; exact h2
      · exact h3 t (by omega)
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 k (by omega)⟩, fun t ht => h2 t (by omega)⟩

theorem orDown_snd (ws gr : Nat → BitVec 64) (lo : Nat) : ∀ k (a b : BitVec 64),
    (orDown ws gr lo k (a, b)).2 = 0#64 ↔ b = 0#64 ∧ ∀ t < k, ws (lo + t) &&& ~~~gr (lo + t) = 0#64
  | 0, a, b => by simp [orDown]
  | k + 1, a, b => by
    simp only [orDown]
    rw [orDown_snd ws gr lo k, or_eq_zero64]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun t ht => ?_⟩
      by_cases e : t = k
      · subst e; exact h2
      · exact h3 t (by omega)
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 k (by omega)⟩, fun t ht => h2 t (by omega)⟩

theorem cpopN_eq_zero (x : BitVec 64) : x.cpop.toNat = 0 ↔ x = 0#64 := by
  rw [← cpop_eq_zero]
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  · intro h; rw [h]; rfl

/-- The window counts of a row `gr`: `cnt` (the cell's elements in the row) and `size`. -/
def wcnt (ws gr : Nat → BitVec 64) (wlo wn : Nat) : Nat := csum (fun t => (ws t &&& gr t).cpop.toNat) wlo (wn - wlo)
def wsize (ws : Nat → BitVec 64) (wlo wn : Nat) : Nat := csum (fun t => (ws t).cpop.toNat) wlo (wn - wlo)

/-- The window test by counts: `setword1 != 0` iff `cnt != 0`, `setword2 != 0` iff `cnt != size`. -/
theorem winT_cnt (P : Par) (nnt wlo wn : Nat) (ws : Nat → BitVec 64) (wp : Nat → Int) (j : Nat) :
    winT P nnt wlo wn ws wp j = true ↔
      (wcnt ws (row P (wp (nnt + j)).toNat) wlo wn ≠ 0 ∧
        wcnt ws (row P (wp (nnt + j)).toNat) wlo wn ≠ wsize ws wlo wn) := by
  unfold winT
  dsimp only
  generalize row P (wp (nnt + j)).toNat = gr
  have hs : wsize ws wlo wn = wcnt ws gr wlo wn + csum (fun t => (ws t &&& ~~~gr t).cpop.toNat) wlo (wn - wlo) := by
    unfold wsize wcnt
    rw [← csum_add]
    apply csum_congr; intro t _; exact (cpop_split _ _).symm
  rw [hs]
  have h1 : wcnt ws gr wlo wn = 0 ↔ (orDown ws gr wlo (wn - wlo) (0#64, 0#64)).1 = 0#64 := by
    unfold wcnt
    rw [csum_eq_zero, orDown_fst]
    simp only [cpopN_eq_zero, true_and]
  have h2 : csum (fun t => (ws t &&& ~~~gr t).cpop.toNat) wlo (wn - wlo) = 0 ↔
      (orDown ws gr wlo (wn - wlo) (0#64, 0#64)).2 = 0#64 := by
    rw [csum_eq_zero, orDown_snd]
    simp only [cpopN_eq_zero, true_and]
  rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne, Ne, Ne, ← h1, ← h2]
  omega

theorem and_eq_self64 (g w : BitVec 64) : g &&& w = w ↔ w &&& ~~~g = 0#64 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at this ⊢
    cases hg : g.getLsbD i <;> cases hw : w.getLsbD i <;> simp_all
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at this ⊢
    cases hg : g.getLsbD i <;> cases hw : w.getLsbD i <;> simp_all

/-- The one-word window test: `s1 = row[wlo] & w`, `s1 != 0 && s1 != w`. -/
theorem winT_one (P : Par) (nnt wlo : Nat) (ws : Nat → BitVec 64) (wp : Nat → Int) (j : Nat) :
    winT P nnt wlo (wlo + 1) ws wp j = true ↔
      (row P (wp (nnt + j)).toNat wlo &&& ws wlo ≠ 0#64 ∧ row P (wp (nnt + j)).toNat wlo &&& ws wlo ≠ ws wlo) := by
  unfold winT
  dsimp only
  generalize row P (wp (nnt + j)).toNat = gr
  rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne, Nat.add_sub_cancel_left, Ne, Ne, orDown_fst, orDown_snd, Ne, Ne,
    and_eq_self64, BitVec.and_comm]
  simp only [true_and, Nat.lt_one_iff, forall_eq, Nat.add_zero]

theorem firstNz_spec (ws : Nat → BitVec 64) : ∀ k i j, firstNz ws k i = some j →
    i ≤ j ∧ j < i + k ∧ ws j ≠ 0#64 ∧ ∀ t, i ≤ t → t < j → ws t = 0#64
  | 0, _, _, h => by cases h
  | k + 1, i, j, h => by
    simp only [firstNz] at h
    split at h
    · rename_i h0
      obtain ⟨h1, h2, h3, h4⟩ := firstNz_spec ws k (i + 1) j h
      refine ⟨by omega, by omega, h3, fun t ht1 ht2 => ?_⟩
      by_cases e : t = i
      · subst e; exact h0
      · exact h4 t (by omega) ht2
    · rename_i h0
      cases h
      exact ⟨Nat.le_refl _, by omega, h0, fun t h1 h2 => by omega⟩

theorem lastNz_spec (ws : Nat → BitVec 64) : ∀ k j wn, lastNz ws k j = some wn →
    1 ≤ wn ∧ wn ≤ j ∧ ws (wn - 1) ≠ 0#64
  | 0, _, _, h => by cases h
  | k + 1, j, wn, h => by
    simp only [lastNz] at h
    split at h
    · cases h
    · split at h
      · obtain ⟨h1, h2, h3⟩ := lastNz_spec ws k (j - 1) wn h
        exact ⟨h1, by omega, h3⟩
      · rename_i hj h0
        cases h
        exact ⟨by omega, Nat.le_refl _, h0⟩

theorem m8 (c v : Nat) : BitVec.ofNat 64 (8 * (c + v)) = BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 v * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- `base + 8 (c + wn) + 8 (w - wn)`. -/
theorem addr8 (W : BitVec 64) (c w wn : Nat) :
    W + BitVec.ofNat 64 (8 * (c + wn)) + (BitVec.ofNat 64 w - BitVec.ofNat 64 wn) * 8#64 =
      W + BitVec.ofNat 64 (8 * (c + w)) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_mul, BitVec.neg_mul, m8 c w, m8 c wn]
  generalize BitVec.ofNat 64 w * 8#64 = p
  generalize BitVec.ofNat 64 wn * 8#64 = q
  generalize BitVec.ofNat 64 (8 * c) = r
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm p, ← BitVec.add_assoc q,
    ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]

theorem addr8_0 (W : BitVec 64) (w wn : Nat) :
    W + BitVec.ofNat 64 (8 * wn) + (BitVec.ofNat 64 w - BitVec.ofNat 64 wn) * 8#64 = W + BitVec.ofNat 64 (8 * w) := by
  have := addr8 W 0 w wn
  simpa using this

theorem ofNat_add_bv (a : Nat) (x : BitVec 64) : BitVec.ofNat 64 a + x = BitVec.ofNat 64 (a + x.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem csum_succ' (f : Nat → Nat) (lo w : Nat) (h : lo ≤ w) : csum f lo (w + 1 - lo) = csum f lo (w - lo) + f w := by
  rw [show w + 1 - lo = (w - lo) + 1 by omega, csum, show lo + (w - lo) = w by omega]

theorem rowm_lt {E : Ctx} (h : E.Ok) {r w : Nat} (hr : r < E.P.n) (hw : w < E.P.m) :
    r * E.P.m + w < E.P.m * E.P.n := by
  have : r * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
    rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  omega

variable [Kraken.WellFormedLayout bc]

/-- `.Lclr` (265): `workset[i .. m) = 0`, following `clear`. -/
theorem loop_clr {E : Ctx} (h : E.Ok) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
    (res : St) (hrsi : r0.rsi.toBitVec = E.ws) (hr12 : r0.r12.toBitVec = BitVec.ofNat 64 E.P.m)
    (cont : ∀ d : MachineData, d.regs = { r0 with r11 := .ofBitVec (BitVec.ofNat 64 E.P.m) } → d.zmms = z →
      d.df = df → E.Img res d.dmem → At 270 d Q) :
    ∀ k i (st : St) (d : MachineData), i + k + 1 = E.P.m → clear (k + 1) i st = res →
      d.regs = { r0 with r11 := .ofBitVec (BitVec.ofNat 64 i) } → d.zmms = z → d.df = df → E.Img st d.dmem →
      At 265 d Q := by
  have hm := h.m_lt'
  intro k
  induction k with
  | zero =>
    intro i st d hk hres hd hz hdf himg
    refine At.seq (blk_clr d E.ws i E.P.m (by omega) (by omega) (by rw [hd]; exact hrsi) (by rw [hd])
      (by rw [hd]; exact hr12) (h.mapped_ws himg i (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    have := h.store_ws himg i (by omega) 0#64
    rw [show (0#64).toInt = 0 by rfl] at this
    subst hres
    exact cont d1 (by rw [hr1, hd, show i + 1 = E.P.m by omega]) (by rw [hz1, hz]) (by rw [hdf1, hdf])
      (by rw [hm1]; exact this)
  | succ k ih =>
    intro i st d hk hres hd hz hdf himg
    refine At.seq (blk_clr d E.ws i E.P.m (by omega) (by omega) (by rw [hd]; exact hrsi) (by rw [hd])
      (by rw [hd]; exact hr12) (h.mapped_ws himg i (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    have := h.store_ws himg i (by omega) 0#64
    rw [show (0#64).toInt = 0 by rfl] at this
    exact ih (i + 1) _ d1 (by omega) hres (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf])
      (by rw [hm1]; exact this)

/-- `.Lfill` (272): `ADDELEMENT(workset, lab[j])` while `ptn[j] > level`, following `addCell`. It ends
    with `rax = e + 1` for the end `e` of the cell `lab[j0 .. e]`. -/
theorem loop_fill {E : Ctx} (h : E.Ok) (hD : Dom E.P) (r0 : Reg64s) (z : RegZmms) (df : Bool)
    (Q : MachineState → Prop) (res : St) (hrsi : r0.rsi.toBitVec = E.ws) (hrdx : r0.rdx.toBitVec = E.ptn)
    (hr9 : r0.r9.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64) (hr15 : r0.r15.toBitVec = E.lab)
    (hr11 : r0.r11.toBitVec = 9223372036854775808#64) (j0 : Nat)
    (cont : ∀ (d : MachineData) (e : Nat) (y c v : UInt64), j0 ≤ e → e < E.P.n →
      (∀ t, j0 ≤ t → t < e → E.P.level < E.P.ptn t) → E.P.ptn e ≤ E.P.level →
      d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 (e + 1)), rbx := y, rcx := c, rbp := v } →
      d.zmms = z → d.df = df → E.Img res d.dmem → At 282 d Q) :
    ∀ k j (st : St) (d : MachineData) (y c v : UInt64), j < E.P.n → addCell E.P k j st = some res →
      j0 ≤ j → (∀ t, j0 ≤ t → t < j → E.P.level < E.P.ptn t) →
      d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 j), rbx := y, rcx := c, rbp := v } →
      d.zmms = z → d.df = df → E.Img st d.dmem → At 272 d Q := by
  have hn := h.n_lt
  have hlast := hD.last
  intro k
  induction k with
  | zero => intro j st d y c v hj hs; cases hs
  | succ k ih =>
    intro j st d y c v hj hs hj0 hpt hd hz hdf himg
    obtain ⟨la0, la1⟩ := hD.lab j hj
    have hla := h.load_lab himg j hj
    rw [ofInt_eq_ofNat32 _ la0] at hla
    generalize ha : (E.P.lab j).toNat = a at *
    have han : a < E.P.n := by omega
    refine At.seq (blk_fillA d E.lab j a (by omega) (by rw [hd]; exact hr15) (by rw [hd]) hla) ?_
    intro d1 hr1 hz1 hm1 hdf1
    refine At.seq (blk_shrF d1 a (by omega) (by rw [hr1, hd]; exact hr11) (by rw [hr1])) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have himg2 : E.Img st d2.dmem := by rw [hm2, hm1]; exact himg
    have haw : a / 64 < E.P.m := by have := h.n_le; omega
    have hw := h.load_ws himg2 (a / 64) haw
    have hst := h.store_ws himg2 (a / 64) haw (st.workset (a / 64) ||| bit a)
    have hp := h.load_ptn hst j hj
    refine At.seq (blk_fillB d2 E.ws E.ptn (bit a) (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (E.P.ptn j))
      (st.workset (a / 64)) j a (by omega) (by omega) (by rw [hr2, hr1]) (by rw [hr2])
      (by rw [hr2, hr1, hd]; exact hrsi) (by rw [hr2, hr1, hd]) (by rw [hr2, hr1, hd]; exact hrdx)
      (by rw [hr2, hr1, hd]; exact hr9) hw hp) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [← hm3] at hst
    simp only [addCell] at hs
    rw [ha] at hs
    have e : (upd st.workset (a / 64) (st.workset (a / 64) ||| bit a)) = addElt st.workset a := rfl
    rw [e] at hst
    by_cases hq : E.P.level < E.P.ptn j
    · rw [if_pos ((ptn_gt h j hj).mpr hq)]
      rw [if_pos hq] at hs
      have hj1 : j + 1 < E.P.n := by
        by_cases e : j + 1 < E.P.n
        · exact e
        · have : j = E.P.n - 1 := by omega
          subst this; omega
      exact ih (j + 1) _ d3 _ _ _ hj1 hs (by omega)
        (fun t t1 t2 => by by_cases et : t = j; · subst et; exact hq
                           · exact hpt t t1 (by omega))
        (by rw [hr3, hr2, hr1, hd]) (by rw [hz3, hz2, hz1, hz])
        (by rw [hdf3, hdf2, hdf1, hdf]) hst
    · rw [if_neg (fun e => hq ((ptn_gt h j hj).mp e))]
      rw [if_neg hq] at hs
      cases hs
      exact cont d3 j _ _ _ hj0 hj hpt (by omega) (by rw [hr3, hr2, hr1, hd]) (by rw [hz3, hz2, hz1, hz])
        (by rw [hdf3, hdf2, hdf1, hdf]) hst

section scans
variable {E : Ctx} (h : E.Ok) (st : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
  (hrsi : r0.rsi.toBitVec = E.ws)
include h hrsi

/-- `.Llo` (284): the first nonzero word from `wlo = i`, following `firstNz`. -/
theorem loop_lo (wlo : Nat)
    (cont : ∀ (d : MachineData) (x : UInt64), d.regs = { r0 with rax := x, rbx := .ofBitVec (BitVec.ofNat 64 wlo) } →
      d.zmms = z → d.df = df → E.Img st d.dmem → At 290 d Q) :
    ∀ k i (d : MachineData) (x : UInt64), i + k = E.P.m → firstNz st.workset k i = some wlo →
      d.regs = { r0 with rax := x, rbx := .ofBitVec (BitVec.ofNat 64 i) } → d.zmms = z → d.df = df →
      E.Img st d.dmem → At 284 d Q := by
  have hm := h.m_lt'
  intro k
  induction k with
  | zero => intro i d x hk hs; cases hs
  | succ k ih =>
    intro i d x hk hs hd hz hdf himg
    refine At.seq (blk_lo d E.ws (st.workset i) i (by rw [hd]; exact hrsi) (by rw [hd])
      (h.load_ws himg i (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    simp only [firstNz] at hs
    by_cases h0 : st.workset i = 0#64
    · rw [if_pos h0]
      rw [if_pos h0] at hs
      refine At.seq (blk_lonext d1) ?_
      intro d2 hr2 hz2 hm2 hdf2
      exact ih (i + 1) d2 _ (by omega) hs (by rw [hr2, hr1, hd]; simp only [BitVec.ofNat_add]; rfl)
        (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) (by rw [hm2, hm1]; exact himg)
    · rw [if_neg h0]
      rw [if_neg h0] at hs
      cases hs
      exact cont d1 _ (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1]; exact himg)

/-- `.Lhi` (292): the last nonzero word below `wn = j`, following `lastNz`. -/
theorem loop_hi (wn : Nat)
    (cont : ∀ (d : MachineData) (x : UInt64), d.regs = { r0 with rax := x, rbp := .ofBitVec (BitVec.ofNat 64 wn) } →
      d.zmms = z → d.df = df → E.Img st d.dmem → At 298 d Q) :
    ∀ k j (d : MachineData) (x : UInt64), j ≤ E.P.m → lastNz st.workset k j = some wn →
      d.regs = { r0 with rax := x, rbp := .ofBitVec (BitVec.ofNat 64 j) } → d.zmms = z → d.df = df →
      E.Img st d.dmem → At 292 d Q := by
  have hm := h.m_lt'
  intro k
  induction k with
  | zero => intro j d x hj hs; cases hs
  | succ k ih =>
    intro j d x hj hs hd hz hdf himg
    simp only [lastNz] at hs
    by_cases j0 : j = 0
    · rw [if_pos j0] at hs; cases hs
    rw [if_neg j0] at hs
    refine At.seq (blk_hi d E.ws (st.workset (j - 1)) j (by omega) (by rw [hd]; exact hrsi) (by rw [hd])
      (h.load_ws himg (j - 1) (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    by_cases h0 : st.workset (j - 1) = 0#64
    · rw [if_pos h0]
      rw [if_pos h0] at hs
      refine At.seq (blk_hinext d1) ?_
      intro d2 hr2 hz2 hm2 hdf2
      have e : BitVec.ofNat 64 j - 1#64 = BitVec.ofNat 64 (j - 1) := by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_sub_cancel]
      exact ih (j - 1) d2 _ (by omega) hs (by rw [hr2, hr1, hd]; simp only [UInt64.toBitVec_ofBitVec, e]; rfl)
        (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) (by rw [hm2, hm1]; exact himg)
    · rw [if_neg h0]
      rw [if_neg h0] at hs
      cases hs
      exact cont d1 _ (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1]; exact himg)

omit hrsi in
/-- `.Lsize` (366): `size = popcount(workset[wlo .. wn))`, `j = w - wn` from `w` up to `wn`. -/
theorem loop_size (wlo wn : Nat) (hwn : wn ≤ E.P.m)
    (hr : r0.rsi.toBitVec = E.ws + BitVec.ofNat 64 (8 * wn))
    (cont : ∀ (d : MachineData) (x y : UInt64),
      d.regs = { r0 with rax := x, r9 := y, rbp := .ofBitVec (BitVec.ofNat 64 (wsize st.workset wlo wn)) } →
      d.zmms = z → d.df = df → E.Img st d.dmem → At 372 d Q) :
    ∀ k w (d : MachineData) (x : UInt64), wlo ≤ w → w + k + 1 = wn →
      d.regs =
        { r0 with
            rax := x, r9 := .ofBitVec (BitVec.ofNat 64 w - BitVec.ofNat 64 wn),
            rbp := .ofBitVec (BitVec.ofNat 64 (csum (fun t => (st.workset t).cpop.toNat) wlo (w - wlo))) } →
      d.zmms = z → d.df = df → E.Img st d.dmem → At 366 d Q := by
  have hm := h.m_lt'
  intro k
  induction k with
  | zero =>
    intro w d x hw hk hd hz hdf himg
    have hx := h.load_ws himg w (by omega)
    rw [← addr8_0 E.ws w wn] at hx
    refine At.seq (blk_size d (E.ws + BitVec.ofNat 64 (8 * wn)) (BitVec.ofNat 64 w - BitVec.ofNat 64 wn)
      (BitVec.ofNat 64 (csum (fun t => (st.workset t).cpop.toNat) wlo (w - wlo))) (st.workset w)
      (by rw [hd]; exact hr) (by rw [hd]) (by rw [hd]) hx) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have ks : BitVec.ofNat 64 w - BitVec.ofNat 64 wn + 1 = BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 wn :=
      k_succ w wn
    rw [ks] at hr1 ⊢
    simp only [k_zero (w + 1) wn (by omega) (by omega)]
    rw [if_pos (by omega)]
    refine cont d1 (.ofBitVec (st.workset w).cpop) (.ofBitVec (BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 wn)) ?_ (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1]; exact himg)
    rw [hr1, hd]
    simp only [UInt64.toBitVec_ofBitVec, ofNat_add_bv]
    unfold wsize
    rw [← csum_succ' _ _ _ hw, show w + 1 = wn by omega]
  | succ k ih =>
    intro w d x hw hk hd hz hdf himg
    have hx := h.load_ws himg w (by omega)
    rw [← addr8_0 E.ws w wn] at hx
    refine At.seq (blk_size d (E.ws + BitVec.ofNat 64 (8 * wn)) (BitVec.ofNat 64 w - BitVec.ofNat 64 wn)
      (BitVec.ofNat 64 (csum (fun t => (st.workset t).cpop.toNat) wlo (w - wlo))) (st.workset w)
      (by rw [hd]; exact hr) (by rw [hd]) (by rw [hd]) hx) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have ks : BitVec.ofNat 64 w - BitVec.ofNat 64 wn + 1 = BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 wn :=
      k_succ w wn
    rw [ks] at hr1 ⊢
    simp only [k_zero (w + 1) wn (by omega) (by omega)]
    rw [if_neg (by omega)]
    refine ih (w + 1) d1 (.ofBitVec (st.workset w).cpop) (by omega) (by omega) ?_ (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1]; exact himg)
    rw [hr1, hd]
    simp only [UInt64.toBitVec_ofBitVec, ofNat_add_bv]
    rw [← csum_succ' _ _ _ hw]

end scans

end NautyVerified.Hybrid.BcAsm
