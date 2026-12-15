import BcBlocksB
import BcState
import BcModel

/-!
# The loops of `bestcell_core` before and after the `v2` loop

Loop lemmas in continuation-passing style, as `TrivLoops`: from the loop head every execution
reaches the continuation's state, given what the continuation needs of the exit state.
Registers are tracked against a base record `r0`.

- `loop_scan`: the starts scan from `.Lscan` (instruction 42), following `BestcellCore.starts`
  (the skip loop `.Lskip` is `loop_skip`);
- `loop_zero`: `bucket[0 .. nnt) = 0` (`.Lzero`, 66), the closed form `zeroDown_eq`;
- `loop_cache`: `workperm[nnt + i] = lab[workperm[i]]` (`.Lcache`, 74), following `cache`;
- `loop_max`: the argmax (`.Lmax`, 256), following `argmax`.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd)

set_option linter.deprecated false

theorem toInt_ofInt32' (c : Int) (h1 : -2 ^ 31 ≤ c) (h2 : c < 2 ^ 31) : (BitVec.ofInt 32 c).toInt = c :=
  toInt_ofInt32 c h1 h2

theorem ofInt_nat32 (c : Nat) : BitVec.ofInt 32 (c : Int) = BitVec.ofNat 32 c := BitVec.ofInt_natCast ..

/-- The scan's registers: `rax = i`, `r9 = nnt`. -/
def scanR (r0 : Reg64s) (i t : Nat) : Reg64s :=
  { r0 with rax := .ofBitVec (BitVec.ofNat 64 i), r9 := .ofBitVec (BitVec.ofNat 64 t) }

variable [Kraken.WellFormedLayout bc]

/-! ## The starts scan -/

/-- `.Lsnext` (45) after the start or the skip, with `i = j`. -/
def C19 [Kraken.WellFormedLayout bc] (E : Ctx) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
    (res : Nat × St) (k : Nat) : Prop :=
  ∀ j t (st : St) (d : MachineData), j < E.P.n → 2 * t ≤ j + 1 → starts E.P k (j + 1) t st = some res →
    d.regs = scanR r0 j t → d.zmms = z → d.df = df → E.Img st d.dmem → At 45 d Q

/-- `.Lscan` (42) at `i`. -/
def C16 [Kraken.WellFormedLayout bc] (E : Ctx) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
    (res : Nat × St) (k : Nat) : Prop :=
  ∀ i t (st : St) (d : MachineData), i < E.P.n → 2 * t ≤ i → starts E.P (k + 1) i t st = some res →
    d.regs = scanR r0 i t → d.zmms = z → d.df = df → E.Img st d.dmem → At 42 d Q


section scan
variable {E : Ctx} (h : E.Ok) (hD : Dom E.P) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
  (hrsi : r0.rsi.toBitVec = E.ptn) (hr11 : r0.r11.toBitVec = E.wp)
  (hrdx : r0.rdx.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
  (hrcx : r0.rcx.toBitVec = BitVec.ofNat 64 E.P.n)
include h hD hrsi hr11 hrdx hrcx

omit hD hrsi hr11 hrdx hrcx in
theorem ptn_gt (q : Nat) (hq : q < E.P.n) :
    ((BitVec.ofInt 32 E.P.level).toInt < (BitVec.ofInt 32 (E.P.ptn q)).toInt) ↔ (E.P.level < E.P.ptn q) := by
  rw [toInt_ofInt32' _ h.level.1 h.level.2, toInt_ofInt32' _ (h.ptn_rng q hq).1 (h.ptn_rng q hq).2]

/-- The skip loop from `.Lskip` (53) with `ptn[i] > level`, to `.Lsnext` (45) with `rax` the
    first `j > i` with `ptn[j] ≤ level`. -/
theorem loop_skip (st : St) (t : Nat) (j : Nat)
    (cont : ∀ d : MachineData, d.regs = scanR r0 j t → d.zmms = z → d.df = df → E.Img st d.dmem → At 45 d Q) :
    ∀ k i (d : MachineData), skip E.P k (i + 1) = some j → E.P.level < E.P.ptn i → i < E.P.n →
      d.regs = scanR r0 i t → d.zmms = z → d.df = df → E.Img st d.dmem → At 53 d Q := by
  have hn := h.n_lt
  have hlast := hD.last
  intro k
  induction k with
  | zero => intro i d hs; cases hs
  | succ k ih =>
    intro i d hs hp hi hd hz hdf himg
    have hi1 : i + 1 < E.P.n := by
      by_cases e : i + 1 < E.P.n
      · exact e
      · have : i = E.P.n - 1 := by omega
        subst this; omega
    refine At.seq (blk_skip d E.ptn (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (E.P.ptn (i + 1))) i (by omega)
      (by rw [hd]; exact hrsi) (by rw [hd]; rfl) (by rw [hd]; exact hrdx) (h.load_ptn himg _ hi1)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    simp only [skip] at hs
    by_cases hq : E.P.level < E.P.ptn (i + 1)
    · rw [if_pos ((ptn_gt h _ hi1).mpr hq)]
      rw [if_pos hq] at hs
      exact ih (i + 1) d1 hs hq hi1 (by rw [hr1, hd]; rfl) (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1]; exact himg)
    · rw [if_neg (fun e => hq ((ptn_gt h _ hi1).mp e))]
      rw [if_neg hq] at hs
      cases hs
      refine At.seq (blk_j31 d1) ?_
      intro d2 hr2 hz2 hm2 hdf2
      exact cont d2 (by rw [hr2, hr1, hd]; rfl) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf])
        (by rw [hm2, hm1]; exact himg)

variable (res : Nat × St)
  (cont : ∀ (d : MachineData) (a : Nat), d.regs = scanR r0 a res.1 → d.zmms = z → d.df = df →
    E.Img res.2 d.dmem → At 58 d Q)
include cont

omit cont in
theorem c16_of_c19 (k : Nat) (H : C19 E r0 z df Q res k) : C16 E r0 z df Q res k := by
  have hn := h.n_lt
  intro i t st d hi ht hs hd hz hdf himg
  refine At.seq (blk_scan d E.ptn (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (E.P.ptn i)) i
    (by rw [hd]; exact hrsi) (by rw [hd]; rfl) (by rw [hd]; exact hrdx) (h.load_ptn himg _ hi)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  simp only [starts, if_pos hi] at hs
  by_cases hq : E.P.level < E.P.ptn i
  · rw [if_pos ((ptn_gt h _ hi).mpr hq)]
    rw [if_pos hq] at hs
    split at hs
    · rename_i j hj
      obtain ⟨j1, j2, -⟩ := skip_spec E.P E.P.n i j hj
      have jn := skip_lt hD hi hj
      have hij : i ≠ j := fun e => by subst e; omega
      have ht' : t < E.P.n := by omega
      refine At.seq (blk_start d1 E.wp i t (by omega) (by rw [hr1, hd]; exact hr11) (by rw [hr1, hd]; rfl)
        (by rw [hr1, hd]; rfl) (by rw [hm1]; exact h.mapped_wp himg t ht')) ?_
      intro d2 hr2 hz2 hm2 hdf2
      have himg2 : E.Img { st with workperm := upd st.workperm t i } d2.dmem := by
        rw [hm2, hm1, ← ofInt_nat32]; exact h.store_wp himg t ht' i
      have hsk : skip E.P (E.P.n - 1) (i + 1) = some j := by
        have e : E.P.n = (E.P.n - 1) + 1 := by omega
        rw [e, skip, if_pos hq] at hj
        exact hj
      refine loop_skip h hD r0 z df Q hrsi hr11 hrdx hrcx _ (t + 1) j ?_ (E.P.n - 1) i d2 hsk hq hi
        (by rw [hr2, hr1, hd]; rfl) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) himg2
      intro d3 hr3 hz3 hdf3 himg3
      exact H j (t + 1) _ d3 jn (by omega) hs hr3 hz3 hdf3 himg3
    · cases hs
  · rw [if_neg (fun e => hq ((ptn_gt h _ hi).mp e))]
    rw [if_neg hq] at hs
    exact H i t st d1 hi (by omega) hs (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1]; exact himg)

theorem c19 : ∀ k, C19 E r0 z df Q res k := by
  have hn := h.n_lt
  intro k
  induction k with
  | zero =>
    intro j t st d hj ht hs hd hz hdf himg
    refine At.seq (blk_snext d j E.P.n (by omega) (by omega) (by rw [hd]; rfl) (by rw [hd]; exact hrcx)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    simp only [starts] at hs
    split at hs
    · cases hs
    · rename_i hjn
      cases hs
      rw [if_neg hjn]
      refine At.seq (blk_j23 d1) ?_
      intro d2 hr2 hz2 hm2 hdf2
      exact cont d2 (j + 1) (by rw [hr2, hr1, hd]; rfl) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf])
        (by rw [hm2, hm1]; exact himg)
  | succ k ih =>
    have H16 := c16_of_c19 h hD r0 z df Q hrsi hr11 hrdx hrcx res k ih
    intro j t st d hj ht hs hd hz hdf himg
    refine At.seq (blk_snext d j E.P.n (by omega) (by omega) (by rw [hd]; rfl) (by rw [hd]; exact hrcx)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    by_cases hjn : j + 1 < E.P.n
    · rw [if_pos hjn]
      exact H16 (j + 1) t st d1 hjn ht hs (by rw [hr1, hd]; rfl) (by rw [hz1, hz]) (by rw [hdf1, hdf])
        (by rw [hm1]; exact himg)
    · rw [if_neg hjn]
      simp only [starts, if_neg hjn] at hs
      cases hs
      refine At.seq (blk_j23 d1) ?_
      intro d2 hr2 hz2 hm2 hdf2
      exact cont d2 (j + 1) (by rw [hr2, hr1, hd]; rfl) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf])
        (by rw [hm2, hm1]; exact himg)

/-- The starts scan from `.Lscan` (42) at `i = 0`, following `starts`. -/
theorem loop_scan (st : St) (d : MachineData) (hs : starts E.P (E.P.n + 1) 0 0 st = some res)
    (hd : d.regs = scanR r0 0 0) (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img st d.dmem) : At 42 d Q :=
  c16_of_c19 h hD r0 z df Q hrsi hr11 hrdx hrcx res _ (c19 h hD r0 z df Q hrsi hr11 hrdx hrcx res cont _)
    0 0 st d h.n_pos (Nat.le_refl _) hs hd hz hdf himg

end scan

/-! ## The clear -/

theorem zero_upd (b : Nat → Int) (i : Nat) :
    upd (fun j => if j < i then 0 else b j) i 0 = fun j => if j < i + 1 then 0 else b j := by
  funext j; simp only [upd]
  by_cases e : j = i
  · simp [e]
  · by_cases l : j < i
    · simp [e, l, show j < i + 1 by omega]
    · simp [e, l, show ¬ j < i + 1 by omega]

/-- `.Lzero` (69): `bucket[i .. nnt) = 0`. -/
theorem loop_zero {E : Ctx} (h : E.Ok) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
    (st : St) (nnt : Nat) (hnnt : nnt ≤ E.P.n)
    (hr14 : r0.r14.toBitVec = E.bk) (hr9 : r0.r9.toBitVec = BitVec.ofNat 64 nnt)
    (cont : ∀ d : MachineData, d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 nnt) } → d.zmms = z →
      d.df = df → E.Img { st with bucket := fun j => if j < nnt then 0 else st.bucket j } d.dmem → At 74 d Q) :
    ∀ k i (d : MachineData), i + k + 1 = nnt → d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z → d.df = df → E.Img { st with bucket := fun j => if j < i then 0 else st.bucket j } d.dmem →
      At 69 d Q := by
  have hn := h.n_lt
  intro k
  induction k with
  | zero =>
    intro i d hk hd hz hdf himg
    refine At.seq (blk_zero d E.bk i nnt (by omega) (by omega) (by rw [hd]; exact hr14) (by rw [hd])
      (by rw [hd]; exact hr9) (h.mapped_bk himg i (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    have := h.store_bk himg i (by omega) 0
    rw [show (BitVec.ofInt 32 (0 : Int)).toInt = 0 by decide] at this
    exact cont d1 (by rw [hr1, hd, show i + 1 = nnt by omega]) (by rw [hz1, hz]) (by rw [hdf1, hdf])
      (by rw [hm1]; dsimp only at this; rw [zero_upd, show i + 1 = nnt by omega] at this; exact this)
  | succ k ih =>
    intro i d hk hd hz hdf himg
    refine At.seq (blk_zero d E.bk i nnt (by omega) (by omega) (by rw [hd]; exact hr14) (by rw [hd])
      (by rw [hd]; exact hr9) (h.mapped_bk himg i (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    have := h.store_bk himg i (by omega) 0
    rw [show (BitVec.ofInt 32 (0 : Int)).toInt = 0 by decide] at this
    exact ih (i + 1) d1 (by omega) (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf])
      (by rw [hm1]; dsimp only at this; rw [zero_upd] at this; exact this)

/-! ## The cache -/

theorem ofInt_eq_ofNat32 (x : Int) (h : 0 ≤ x) : BitVec.ofInt 32 x = BitVec.ofNat 32 x.toNat := by
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h]

theorem addr4 (W : BitVec 64) (a b : Nat) :
    W + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * b) = W + BitVec.ofNat 64 (4 * (a + b)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- `.Lcache` (77): `workperm[nnt + i] = lab[workperm[i]]` for `i < nnt`, following `cache`. -/
theorem loop_cache {E : Ctx} (h : E.Ok) (hD : Dom E.P) (r0 : Reg64s) (z : RegZmms) (df : Bool)
    (Q : MachineState → Prop) (nnt : Nat) (hnnt : 2 * nnt ≤ E.P.n)
    (hr11 : r0.r11.toBitVec = E.wp) (hr15 : r0.r15.toBitVec = E.lab)
    (hr10 : r0.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * nnt)) (hr9 : r0.r9.toBitVec = BitVec.ofNat 64 nnt)
    (res : St)
    (cont : ∀ (d : MachineData) (c : UInt64), d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 nnt), rcx := c } →
      d.zmms = z → d.df = df → E.Img res d.dmem → At 84 d Q) :
    ∀ k i (st : St) (d : MachineData) (c : UInt64), i + k + 1 = nnt → Starts E.P nnt st.workperm →
      cache E.P nnt (k + 1) i st = res →
      d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 i), rcx := c } →
      d.zmms = z → d.df = df → E.Img st d.dmem → At 77 d Q := by
  have hn := h.n_lt
  intro k
  induction k with
  | zero =>
    intro i st d c hk hs hres hd hz hdf himg
    obtain ⟨a0, a1, -⟩ := hs i (by omega)
    have hl := hD.lab (st.workperm i).toNat (by omega)
    have hw := h.load_wp himg i (by omega)
    rw [ofInt_eq_ofNat32 _ a0] at hw
    refine At.seq (blk_cache d E.wp E.lab i nnt (st.workperm i).toNat (BitVec.ofInt 32 (E.P.lab (st.workperm i).toNat))
      (by omega) (by omega) (by omega) (by rw [hd]; exact hr11) (by rw [hd]; exact hr15) (by rw [hd]; exact hr10)
      (by rw [hd]) (by rw [hd]; exact hr9) hw (h.load_lab himg _ (by omega))
      (by rw [addr4]; exact h.mapped_wp himg _ (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    have := h.store_wp himg (nnt + i) (by omega) (E.P.lab (st.workperm i).toNat)
    rw [← addr4] at this
    subst hres
    exact cont d1 _ (by rw [hr1, hd, show i + 1 = nnt by omega]) (by rw [hz1, hz]) (by rw [hdf1, hdf])
      (by rw [hm1]; exact this)
  | succ k ih =>
    intro i st d c hk hs hres hd hz hdf himg
    obtain ⟨a0, a1, -⟩ := hs i (by omega)
    have hl := hD.lab (st.workperm i).toNat (by omega)
    have hw := h.load_wp himg i (by omega)
    rw [ofInt_eq_ofNat32 _ a0] at hw
    refine At.seq (blk_cache d E.wp E.lab i nnt (st.workperm i).toNat (BitVec.ofInt 32 (E.P.lab (st.workperm i).toNat))
      (by omega) (by omega) (by omega) (by rw [hd]; exact hr11) (by rw [hd]; exact hr15) (by rw [hd]; exact hr10)
      (by rw [hd]) (by rw [hd]; exact hr9) hw (h.load_lab himg _ (by omega))
      (by rw [addr4]; exact h.mapped_wp himg _ (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    have := h.store_wp himg (nnt + i) (by omega) (E.P.lab (st.workperm i).toNat)
    rw [← addr4] at this
    exact ih (i + 1) _ d1 _ (by omega) (starts_upd hs _ (by omega) _) hres (by rw [hr1, hd]) (by rw [hz1, hz])
      (by rw [hdf1, hdf]) (by rw [hm1]; exact this)

/-! ## The argmax -/

/-- The argmax's registers: `rax = i`, `rcx = v1`, `edx = best`. -/
def maxR (r0 : Reg64s) (i v1 : Nat) (best : Int) (c : UInt64) : Reg64s :=
  { r0 with
      rax := .ofBitVec (BitVec.ofNat 64 i), rcx := .ofBitVec (BitVec.ofNat 64 v1),
      rdx := .ofBitVec ((BitVec.ofInt 32 best).setWidth 64), rsi := c }

/-- `.Lmax` (450), following `argmax`, with the counts in `[0, 2^31)`. -/
theorem loop_max {E : Ctx} (h : E.Ok) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
    (st : St) (nnt : Nat) (hnnt : nnt ≤ E.P.n)
    (hr14 : r0.r14.toBitVec = E.bk) (hr9 : r0.r9.toBitVec = BitVec.ofNat 64 nnt)
    (hb : ∀ i < nnt, 0 ≤ st.bucket i ∧ st.bucket i < 2 ^ 31)
    (cont : ∀ (d : MachineData) (r : Reg64s), d.regs = r → r.rcx.toBitVec = BitVec.ofNat 64 (argmax st.bucket (nnt - 1) 1 0 (st.bucket 0)) →
      r.rdi = r0.rdi → r.rsp = r0.rsp → d.zmms = z → d.df = df → E.Img st d.dmem → At 459 d Q) :
    ∀ k i v1 (best : Int) (c : UInt64) (d : MachineData), i + k = nnt → 1 ≤ i → v1 < i →
      -2 ^ 31 ≤ best → best < 2 ^ 31 →
      argmax st.bucket k i v1 best = argmax st.bucket (nnt - 1) 1 0 (st.bucket 0) →
      d.regs = maxR r0 i v1 best c → d.zmms = z → d.df = df → E.Img st d.dmem → At 450 d Q := by
  have hn := h.n_lt
  intro k
  induction k with
  | zero =>
    intro i v1 best c d hk hi hv b1 b2 ha hd hz hdf himg
    refine At.seq (blk_maxtest d i nnt (by omega) (by omega) (by rw [hd]; rfl) (by rw [hd]; exact hr9)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    simp only [argmax] at ha
    exact cont d1 _ hr1 (by rw [hd, ← ha]; rfl) (by rw [hd]; rfl) (by rw [hd]; rfl) (by rw [hz1, hz])
      (by rw [hdf1, hdf])
      (by rw [hm1]; exact himg)
  | succ k ih =>
    intro i v1 best c d hk hi hv b1 b2 ha hd hz hdf himg
    refine At.seq (blk_maxtest d i nnt (by omega) (by omega) (by rw [hd]; rfl) (by rw [hd]; exact hr9)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    obtain ⟨y0, y1⟩ := hb i (by omega)
    refine At.seq (blk_maxbody d1 E.bk (BitVec.ofInt 32 best) (BitVec.ofInt 32 (st.bucket i)) i (by omega)
      (by rw [hr1, hd]; exact hr14) (by rw [hr1, hd]; rfl) (by rw [hr1, hd]; rfl)
      (by rw [hm1]; exact h.load_bk himg i (by omega))) ?_
    intro d2 hr2 hz2 hm2 hdf2
    rw [toInt_ofInt32' _ b1 b2, toInt_ofInt32' _ (by omega) (by omega)] at hr2
    simp only [argmax] at ha
    by_cases hc : best < st.bucket i
    · rw [if_pos hc] at ha
      simp only [hc, ↓reduceIte] at hr2
      exact ih (i + 1) i (st.bucket i) _ d2 (by omega) (by omega) (by omega) (by omega) (by omega) ha
        (by rw [hr2, hr1, hd]; rfl) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) (by rw [hm2, hm1]; exact himg)
    · rw [if_neg hc] at ha
      simp only [hc, ↓reduceIte] at hr2
      exact ih (i + 1) v1 best _ d2 (by omega) (by omega) (by omega) b1 b2 ha
        (by rw [hr2, hr1, hd]; rfl) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) (by rw [hm2, hm1]; exact himg)

end NautyVerified.Hybrid.BcAsm
