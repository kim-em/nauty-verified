import IgBlocksC

/-!
# The loops of `isautom_sg_core`

`Inv E v0 i st d`: the registers the loop over rows keeps (the array bases, `digraph`, `n`,
`i`, the counter `st.val` in `r13d`, the parked registers, `rsp`, DF), memory holding the
marks `st.mark` (and the entry counter `v0` in the struct), the marks below `2^16` and the
counter an `int`.

`clr_loop`: the clearing loop of `RESETMARKS1` (90). `mark_loop`: the pair loop of the marks
(49). `test_loop`: the pair loop of the tests (68).
-/

namespace NautyVerified.Hybrid.IgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.IsautomSgCore
open NautyVerified.Sparse.RefineSg (upd)

set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ## Values -/

theorem ofInt_nat32 (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) : BitVec.ofInt 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

theorem ofInt_nat64 (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).setWidth 64 = BitVec.ofNat 64 x.toNat := by
  rw [ofInt_nat32 x h0 h1, setWidth_ofNat' _ (by omega)]

theorem lo16 (y : Int) : ((BitVec.ofInt 32 y).setWidth 64).setWidth 16 = BitVec.ofInt 16 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem lo32 (y : Int) : ((BitVec.ofInt 32 y).setWidth 64).setWidth 32 = BitVec.ofInt 32 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem eq16 (a : Nat) (y : Int) (ha : a < 65536) : BitVec.ofNat 16 a = BitVec.ofInt 16 y ↔ a = lo y := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.mod_eq_of_lt ha] at this
    unfold lo; omega
  · intro e
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.mod_eq_of_lt ha, e]
    unfold lo; omega

theorem inc32 (y : Int) : BitVec.ofInt 32 y + 1 = BitVec.ofInt 32 (y + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofInt, show (1 : BitVec 32).toNat = 1 from rfl]
  omega

theorem int_eq32 (x y : Int) (hx : -2 ^ 31 ≤ x ∧ x < 2 ^ 31) (hy : -2 ^ 31 ≤ y ∧ y < 2 ^ 31) :
    BitVec.ofInt 32 x = BitVec.ofInt 32 y ↔ x = y := by
  constructor
  · intro e
    have := congrArg BitVec.toInt e
    rwa [toInt_ofInt32 x hx.1 hx.2, toInt_ofInt32 y hy.1 hy.2] at this
  · rintro rfl; rfl

theorem addr4 (B : BitVec 64) (q : Nat) : B + BitVec.ofNat 64 (4 * q) + 4 = B + BitVec.ofNat 64 (4 * (q + 1)) := by
  rw [BitVec.add_assoc, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 2

theorem addr4' (B : BitVec 64) (q : Nat) : B + BitVec.ofNat 64 (4 * q) + 4#64 = B + BitVec.ofNat 64 (4 * (q + 1)) :=
  addr4 B q

theorem addr8 (B : BitVec 64) (q : Nat) : B + BitVec.ofNat 64 (4 * q) + 8 = B + BitVec.ofNat 64 (4 * (q + 2)) := by
  rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  congr 2

/-! ## The loop invariant -/

/-- The vector registers after the entry block. -/
def Ctx.Z (E : Ctx) : RegZmms :=
  { E.s0.zmms with
      zmm0 := vx E.s0.regs.rbx.toBitVec, zmm1 := vx E.s0.regs.rbp.toBitVec,
      zmm2 := vx E.s0.regs.r12.toBitVec, zmm3 := vx E.s0.regs.r13.toBitVec,
      zmm4 := vx E.s0.regs.r14.toBitVec, zmm5 := vx E.s0.regs.r15.toBitVec, zmm6 := vx E.A }

/-- The marks below `2^16`. -/
def MarksOk (E : Ctx) (mk : Nat → Nat) : Prop := ∀ x < E.P.marksz, mk x < 65536

structure Inv (E : Ctx) (v0 : Int) (i : Nat) (st : St) (d : MachineData) : Prop where
  r8 : d.regs.r8.toBitVec = E.v
  r9 : d.regs.r9.toBitVec = E.d
  r10 : d.regs.r10.toBitVec = E.e
  r11 : d.regs.r11.toBitVec = E.p
  rbx : d.regs.rbx.toBitVec = E.M
  r12 : d.regs.r12.toBitVec = (BitVec.ofInt 32 E.P.digraph).setWidth 64
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 E.P.n
  r15 : d.regs.r15.toBitVec = BitVec.ofNat 64 i
  r13 : d.regs.r13.toBitVec = (BitVec.ofInt 32 st.val).setWidth 64
  rsp : d.regs.rsp = E.s0.regs.rsp
  zmm : d.zmms = E.Z
  df : d.df = E.s0.df
  mem : E.Img ⟨st.mark, v0⟩ d.dmem
  mok : MarksOk E st.mark
  vr : -2 ^ 31 ≤ st.val ∧ st.val < 2 ^ 31

/-- The registers `Inv` fixes, other than `r13`. -/
def SameFix (r r' : Reg64s) : Prop :=
  r.r8 = r'.r8 ∧ r.r9 = r'.r9 ∧ r.r10 = r'.r10 ∧ r.r11 = r'.r11 ∧ r.rbx = r'.rbx ∧ r.r12 = r'.r12 ∧
    r.rbp = r'.rbp ∧ r.r15 = r'.r15 ∧ r.rsp = r'.rsp

theorem Inv.fix {E : Ctx} {v0 : Int} {i : Nat} {st : St} {d d' : MachineData} (h : Inv E v0 i st d)
    (hs : SameFix d'.regs d.regs) (h13 : d'.regs.r13 = d.regs.r13) (hz : d'.zmms = d.zmms) (hdf : d'.df = d.df)
    (hm : d'.dmem = d.dmem) : Inv E v0 i st d' := by
  obtain ⟨e8, e9, e10, e11, ebx, e12, ebp, e15, esp⟩ := hs
  exact ⟨by rw [e8]; exact h.r8, by rw [e9]; exact h.r9, by rw [e10]; exact h.r10, by rw [e11]; exact h.r11,
    by rw [ebx]; exact h.rbx, by rw [e12]; exact h.r12, by rw [ebp]; exact h.rbp, by rw [e15]; exact h.r15,
    by rw [h13]; exact h.r13, by rw [esp]; exact h.rsp, by rw [hz]; exact h.zmm, by rw [hdf]; exact h.df,
    by rw [hm]; exact h.mem, h.mok, h.vr⟩

/-- Marks agreeing below `marksz` give the same image. -/
theorem Ctx.img_mark {E : Ctx} {f g : Nat → Nat} {v0 : Int} {m : DataMem} (hm : E.Img ⟨f, v0⟩ m)
    (hfg : ∀ x < E.P.marksz, f x = g x) : E.Img ⟨g, v0⟩ m := by
  intro a
  rw [hm a]
  apply view_congr
  refine ⟨⟨rfl, rfl, fun j hj => ?_⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, trivial⟩
  show mb f j = mb g j
  unfold mb
  rw [hfg (j / 2) (by simp only at hj; omega)]

/-! ## The clearing loop -/

/-- The marks with every index from `k` on cleared. -/
def clr (f : Nat → Nat) (k : Nat) (j : Nat) : Nat := if k ≤ j then 0 else f j

theorem clr_step (f : Nat → Nat) (k : Nat) (hk : 1 ≤ k) : upd (clr f k) (k - 1) (lo 0) = clr f (k - 1) := by
  funext j
  simp only [upd, clr, show lo 0 = 0 from rfl]
  by_cases h1 : j = k - 1 <;> by_cases h2 : k ≤ j <;> by_cases h3 : k - 1 ≤ j <;> simp [h1, h2, h3] <;> omega

variable [Kraken.WellFormedLayout ig]

theorem clr_loop {E : Ctx} (h : E.Ok) (v0 : Int) (f : Nat → Nat) (Q : MachineState → Prop) :
    ∀ (k : Nat) (d : MachineData), 1 ≤ k → k ≤ E.P.marksz →
      d.regs.rbx.toBitVec = E.M → d.regs.rdx.toBitVec = BitVec.ofNat 64 k → d.regs.rsi.toBitVec = 0 →
      E.Img ⟨clr f k, v0⟩ d.dmem →
      (∀ d', d'.regs = { d.regs with rdx := .ofBitVec (BitVec.ofNat 64 0) } → d'.zmms = d.zmms → d'.df = d.df →
        E.Img ⟨clr f 0, v0⟩ d'.dmem → At 94 d' Q) →
      At 90 d Q := by
  have hms := h.marksz_lt
  intro k
  induction k with
  | zero => intro d hk; omega
  | succ k ih =>
    intro d hk1 hk hbx hdx hsi hI hK
    have hmap := h.mapped_mark (s := ⟨clr f (k + 1), v0⟩) hI k (by omega)
    rw [show k = k + 1 - 1 by omega] at hmap
    refine At.seq (blk_clr d E.M (k + 1) hk1 (by omega) hbx hdx hsi hmap) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have hI1 : E.Img ⟨clr f k, v0⟩ d1.dmem := by
      have := h.store_mark hI k (by omega) 0
      rw [hm1, show k + 1 - 1 = k from rfl]
      have e := clr_step f (k + 1) hk1
      simp only [show k + 1 - 1 = k from rfl] at e
      simp only [e] at this
      exact this
    simp only [show k + 1 - 1 = k from rfl] at hr1 ⊢
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      exact hK d1 (by rw [hr1]) (by rw [hz1]) (by rw [hdf1]) hI1
    · rw [if_neg hk0]
      refine ih d1 (by omega) (by omega) (by rw [hr1]; exact hbx) (by rw [hr1]) (by rw [hr1]; exact hsi) hI1 ?_
      intro d' hr' hz' hdf' hI'
      exact hK d' (by rw [hr', hr1]) (by rw [hz', hz1]) (by rw [hdf', hdf1]) hI'

/-! ## The mark loop -/

/-- The entries `e[q .. q+c)` are neighbours in `[0, n)` within `e`. -/
def EdgesOk (E : Ctx) (q c : Nat) : Prop := ∀ j < c, q + j < E.P.elen ∧ 0 ≤ E.P.e (q + j) ∧ E.P.e (q + j) < E.P.n

theorem EdgesOk.tail {E : Ctx} {q c k : Nat} (h : EdgesOk E q (c + k)) : EdgesOk E (q + k) c := fun j hj => by
  have := h (k + j) (by omega); rwa [← Nat.add_assoc] at this

theorem EdgesOk.head {E : Ctx} {q c : Nat} (h : EdgesOk E q c) (j : Nat) (hj : j < c) :
    q + j < E.P.elen ∧ 0 ≤ E.P.e (q + j) ∧ E.P.e (q + j) < E.P.n := h j hj

/-- An edge entry, loaded natively as a natural. -/
theorem Ctx.Ok.load_en {E : Ctx} (h : E.Ok) {s : St} {m : DataMem} (hm : E.Img s m) (q : Nat)
    (hq : q < E.P.elen ∧ 0 ≤ E.P.e q ∧ E.P.e q < E.P.n) :
    Mem.loadInt m (E.e + BitVec.ofNat 64 (4 * q)) 4 = some ((BitVec.ofNat 32 (E.P.e q).toNat).toNat : Int) := by
  rw [h.load_e hm q hq.1, ofInt_nat32 _ hq.2.1 (by have := h.n_lt; omega)]

/-- `p[x]`, loaded natively as a natural. -/
theorem Ctx.Ok.load_pn {E : Ctx} (h : E.Ok) {s : St} {m : DataMem} (hm : E.Img s m) (x : Nat) (hx : x < E.P.n) :
    Mem.loadInt m (E.p + BitVec.ofNat 64 (4 * x)) 4 = some ((BitVec.ofNat 32 (E.P.p x).toNat).toNat : Int) := by
  have := h.dom.p x hx
  rw [h.load_p hm x hx, ofInt_nat32 _ this.1 (by have := h.n_lt; omega)]

theorem markLoop_two (P : Par) (t c q : Nat) (mk : Nat → Nat) :
    markLoop P t (c + 2) q mk =
      markLoop P t c (q + 2) (upd (upd mk (P.p (P.e q).toNat).toNat t) (P.p (P.e (q + 1)).toNat).toNat t) := rfl

theorem MarksOk.set {E : Ctx} {mk : Nat → Nat} (h : MarksOk E mk) (x : Nat) (y : Int) :
    MarksOk E (upd mk x (lo y)) := fun j hj => by
  unfold NautyVerified.Sparse.RefineSg.upd; split
  · exact lo_lt y
  · exact h j hj

/-- The marks after one pair. -/
abbrev mk2 (P : Par) (t q : Nat) (mk : Nat → Nat) : Nat → Nat :=
  upd (upd mk (P.p (P.e q).toNat).toNat t) (P.p (P.e (q + 1)).toNat).toNat t

/-- One round of the pair loop (49). -/
theorem mark_one {E : Ctx} (h : E.Ok) (v0 : Int) (val : Int) (Q : MachineState → Prop)
    (c q : Nat) (mk : Nat → Nat) (d : MachineData) (hE : EdgesOk E q 2) (hc2 : 2 ≤ c) (hc : c < 2 ^ 31)
    (hdx : d.regs.rdx.toBitVec = E.e + BitVec.ofNat 64 (4 * q)) (h11 : d.regs.r11.toBitVec = E.p)
    (hbx : d.regs.rbx.toBitVec = E.M) (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (h13 : d.regs.r13.toBitVec = (BitVec.ofInt 32 val).setWidth 64)
    (hI : E.Img ⟨mk, v0⟩ d.dmem)
    (hK : ∀ d', SameFix d'.regs d.regs → d'.regs.r13 = d.regs.r13 → d'.regs.rsi = d.regs.rsi →
        d'.regs.r14 = d.regs.r14 → d'.zmms = d.zmms → d'.df = d.df →
        d'.regs.rdx.toBitVec = E.e + BitVec.ofNat 64 (4 * (q + 2)) →
        d'.regs.rcx.toBitVec = BitVec.ofNat 64 (c - 2) →
        E.Img ⟨mk2 E.P (lo val) q mk, v0⟩ d'.dmem → At (if c - 2 = 0 then 59 else 49) d' Q) :
    At 49 d Q := by
  have hn := h.n_lt
  have hnm := h.dom.n_le
  obtain ⟨hq0, he0, he0'⟩ := hE 0 (by omega)
  obtain ⟨hq1, he1, he1'⟩ := hE 1 (by omega)
  simp only [Nat.add_zero] at hq0 he0 he0'
  have hp0 := h.dom.p _ (show (E.P.e q).toNat < E.P.n by omega)
  have hp1 := h.dom.p _ (show (E.P.e (q + 1)).toNat < E.P.n by omega)
  have hI1 := h.store_mark hI (E.P.p (E.P.e q).toNat).toNat (by omega) val
  refine At.seq (blk_m2 d (E.e + BitVec.ofNat 64 (4 * q)) E.p E.M (BitVec.ofInt 16 val)
    (E.P.e q).toNat (E.P.e (q + 1)).toNat (E.P.p (E.P.e q).toNat).toNat (E.P.p (E.P.e (q + 1)).toNat).toNat c
    (by omega) (by omega) (by omega) (by omega) hc2 hc hdx h11 hbx hcx (by rw [h13, lo16])
    (h.load_en hI q ⟨hq0, he0, he0'⟩) (by rw [addr4']; exact h.load_en hI (q + 1) ⟨hq1, he1, he1'⟩)
    (h.load_pn hI _ (by omega)) (h.load_pn hI _ (by omega))
    (h.mapped_mark hI _ (by omega)) (h.mapped_mark hI1 _ (by omega))) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hI2 := h.store_mark hI1 (E.P.p (E.P.e (q + 1)).toNat).toNat (by omega) val
  refine hK d1 (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rw [hr1]) (by rw [hr1])
    (by rw [hr1]) hz1 hdf1 (by rw [hr1]; show E.e + BitVec.ofNat 64 (4 * q) + 8 = _; exact addr8 _ _)
    (by rw [hr1]) (by rw [hm1]; exact hI2)

theorem mark_pairs {E : Ctx} (h : E.Ok) (v0 : Int) (val : Int) (Q : MachineState → Prop) :
    ∀ (k q : Nat) (mk : Nat → Nat) (d : MachineData), EdgesOk E q (2 * (k + 1)) → 2 * (k + 1) < 2 ^ 31 →
      d.regs.rdx.toBitVec = E.e + BitVec.ofNat 64 (4 * q) → d.regs.r11.toBitVec = E.p →
      d.regs.rbx.toBitVec = E.M → d.regs.rcx.toBitVec = BitVec.ofNat 64 (2 * (k + 1)) →
      d.regs.r13.toBitVec = (BitVec.ofInt 32 val).setWidth 64 →
      E.Img ⟨mk, v0⟩ d.dmem → MarksOk E mk →
      (∀ d', SameFix d'.regs d.regs → d'.regs.r13 = d.regs.r13 → d'.regs.rsi = d.regs.rsi →
        d'.regs.r14 = d.regs.r14 → d'.zmms = d.zmms → d'.df = d.df →
        E.Img ⟨markLoop E.P (lo val) (2 * (k + 1)) q mk, v0⟩ d'.dmem →
        MarksOk E (markLoop E.P (lo val) (2 * (k + 1)) q mk) → At 59 d' Q) →
      At 49 d Q := by
  intro k
  induction k with
  | zero =>
    intro q mk d hE hc hdx h11 hbx hcx h13 hI hM hK
    refine mark_one h v0 val Q 2 q mk d (fun j hj => hE j (by omega)) (by omega) (by omega) hdx h11 hbx hcx h13 hI ?_
    intro d' hs h13' hsi h14 hz hdf _ _ hI'
    exact hK d' hs h13' hsi h14 hz hdf hI' ((hM.set _ _).set _ _)
  | succ k ih =>
    intro q mk d hE hc hdx h11 hbx hcx h13 hI hM hK
    refine mark_one h v0 val Q (2 * (k + 1 + 1)) q mk d (fun j hj => hE j (by omega)) (by omega) (by omega)
      hdx h11 hbx hcx h13 hI ?_
    intro d' hs h13' hsi h14 hz hdf hdx' hcx' hI'
    rw [if_neg (by omega)]
    have hE' : EdgesOk E (q + 2) (2 * (k + 1)) := by
      have := hE.tail (c := 2 * (k + 1)) (k := 2); exact this
    refine ih (q + 2) _ d' hE' (by omega) hdx' (by rw [hs.2.2.2.1]; exact h11) (by rw [hs.2.2.2.2.1]; exact hbx)
      (by rw [hcx']; congr 1) (by rw [h13']; exact h13) hI' ((hM.set _ _).set _ _) ?_
    intro d2 hs2 h132 hsi2 h142 hz2 hdf2 hI2 hM2
    rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, markLoop_two] at hK
    refine hK d2 ?_ (by rw [h132, h13']) (by rw [hsi2, hsi]) (by rw [h142, h14]) (by rw [hz2, hz])
      (by rw [hdf2, hdf]) hI2 hM2
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hs
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hs2
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
      b8.trans a8, b9.trans a9⟩

/-! ## The test loop -/

/-- The registers and memory a test keeps. -/
structure Keep (d d' : MachineData) : Prop where
  fix : SameFix d'.regs d.regs
  r13 : d'.regs.r13 = d.regs.r13
  zmm : d'.zmms = d.zmms
  df : d'.df = d.df
  mem : d'.dmem = d.dmem

theorem Keep.trans {d d' d'' : MachineData} (h : Keep d d') (h' : Keep d' d'') : Keep d d'' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b, c, e, f⟩ := h
  obtain ⟨⟨a1', a2', a3', a4', a5', a6', a7', a8', a9'⟩, b', c', e', f'⟩ := h'
  exact ⟨⟨a1'.trans a1, a2'.trans a2, a3'.trans a3, a4'.trans a4, a5'.trans a5, a6'.trans a6, a7'.trans a7,
    a8'.trans a8, a9'.trans a9⟩, b'.trans b, c'.trans c, e'.trans e, f'.trans f⟩

theorem check_two (P : Par) (t : Nat) (mk : Nat → Nat) (c q : Nat) :
    check P t mk (c + 2) q = (mk (P.e q).toNat == t && (mk (P.e (q + 1)).toNat == t && check P t mk c (q + 2))) := rfl

/-- A mark, loaded natively, compared with the stamp. -/
theorem Ctx.Ok.load_mk {E : Ctx} (h : E.Ok) {mk : Nat → Nat} {v0 : Int} {m : DataMem} (hm : E.Img ⟨mk, v0⟩ m)
    (hM : MarksOk E mk) (x : Nat) (hx : x < E.P.n) :
    Mem.loadInt m (E.M + BitVec.ofNat 64 (2 * x)) 2 = some ((BitVec.ofNat 16 (mk x)).toNat : Int) := by
  have := h.dom.n_le
  exact h.load_mark hm x (by omega) (hM x (by omega))

/-- One round of the test pair loop (68). -/
theorem test_one {E : Ctx} (h : E.Ok) (v0 : Int) (val : Int) (Q : MachineState → Prop)
    (c q : Nat) (mk : Nat → Nat) (d : MachineData) (hE : EdgesOk E q 2) (hc2 : 2 ≤ c) (hc : c < 2 ^ 31)
    (hsi : d.regs.rsi.toBitVec = E.e + BitVec.ofNat 64 (4 * q))
    (hbx : d.regs.rbx.toBitVec = E.M) (h14 : d.regs.r14.toBitVec = BitVec.ofNat 64 c)
    (h13 : d.regs.r13.toBitVec = (BitVec.ofInt 32 val).setWidth 64)
    (hI : E.Img ⟨mk, v0⟩ d.dmem) (hM : MarksOk E mk)
    (hF : ¬ (mk (E.P.e q).toNat = lo val ∧ mk (E.P.e (q + 1)).toNat = lo val) → ∀ d', Keep d d' → At 97 d' Q)
    (hK : mk (E.P.e q).toNat = lo val → mk (E.P.e (q + 1)).toNat = lo val → ∀ d', Keep d d' →
        d'.regs.rsi.toBitVec = E.e + BitVec.ofNat 64 (4 * (q + 2)) →
        d'.regs.r14.toBitVec = BitVec.ofNat 64 (c - 2) → At (if c - 2 = 0 then 78 else 68) d' Q) :
    At 68 d Q := by
  have hn := h.n_lt
  obtain ⟨hq0, he0, he0'⟩ := hE 0 (by omega)
  obtain ⟨hq1, he1, he1'⟩ := hE 1 (by omega)
  simp only [Nat.add_zero] at hq0 he0 he0'
  have hm0 := hM (E.P.e q).toNat (by have := h.dom.n_le; omega)
  have hm1 := hM (E.P.e (q + 1)).toNat (by have := h.dom.n_le; omega)
  refine At.seq (blk_t2a d (E.e + BitVec.ofNat 64 (4 * q)) E.M (BitVec.ofInt 16 val)
    (BitVec.ofNat 16 (mk (E.P.e q).toNat)) (E.P.e q).toNat (E.P.e (q + 1)).toNat (by omega) (by omega)
    hsi hbx (by rw [h13, lo16]) (h.load_en hI q ⟨hq0, he0, he0'⟩)
    (by rw [addr4']; exact h.load_en hI (q + 1) ⟨hq1, he1, he1'⟩) (h.load_mk hI hM _ (by omega))) ?_
  intro d1 hr1 hz1 hm1' hdf1
  have k1 : Keep d d1 := ⟨by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [hr1], hz1, hdf1, hm1'⟩
  by_cases e0 : mk (E.P.e q).toNat = lo val
  rotate_left
  · rw [if_neg (fun e => e0 ((eq16 _ _ hm0).mp e))]
    exact hF (fun e => e0 e.1) d1 k1
  rw [if_pos ((eq16 _ _ hm0).mpr e0)]
  refine At.seq (blk_t2b d1 E.M (BitVec.ofInt 16 val) (BitVec.ofNat 16 (mk (E.P.e (q + 1)).toNat))
    (E.P.e (q + 1)).toNat (by rw [hr1]) (by rw [k1.fix.2.2.2.2.1]; exact hbx) (by rw [k1.r13, h13, lo16])
    (by rw [k1.mem]; exact h.load_mk hI hM _ (by omega))) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have k2 : Keep d d2 := k1.trans ⟨by rw [hr2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [hr2],
    hz2, hdf2, hm2⟩
  by_cases e1 : mk (E.P.e (q + 1)).toNat = lo val
  rotate_left
  · rw [if_neg (fun e => e1 ((eq16 _ _ hm1).mp e))]
    exact hF (fun e => e1 e.2) d2 k2
  rw [if_pos ((eq16 _ _ hm1).mpr e1)]
  refine At.seq (blk_t2c d2 (E.e + BitVec.ofNat 64 (4 * q)) c hc2 hc (by rw [hr2, hr1]; exact hsi)
    (by rw [hr2, hr1]; exact h14)) ?_
  intro d3 hr3 hz3 hm3 hdf3
  have k3 : Keep d d3 := k2.trans ⟨by rw [hr3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [hr3],
    hz3, hdf3, hm3⟩
  exact hK e0 e1 d3 k3 (by rw [hr3]; exact addr8 _ _) (by rw [hr3])

theorem test_pairs {E : Ctx} (h : E.Ok) (v0 : Int) (val : Int) (Q : MachineState → Prop) (mk : Nat → Nat) :
    ∀ (k q : Nat) (d : MachineData), EdgesOk E q (2 * (k + 1)) → 2 * (k + 1) < 2 ^ 31 →
      d.regs.rsi.toBitVec = E.e + BitVec.ofNat 64 (4 * q) → d.regs.rbx.toBitVec = E.M →
      d.regs.r14.toBitVec = BitVec.ofNat 64 (2 * (k + 1)) →
      d.regs.r13.toBitVec = (BitVec.ofInt 32 val).setWidth 64 →
      E.Img ⟨mk, v0⟩ d.dmem → MarksOk E mk →
      (∀ d', Keep d d' → At (if check E.P (lo val) mk (2 * (k + 1)) q then 78 else 97) d' Q) →
      At 68 d Q := by
  intro k
  induction k with
  | zero =>
    intro q d hE hc hsi hbx h14 h13 hI hM hK
    refine test_one h v0 val Q 2 q mk d (fun j hj => hE j (by omega)) (by omega) (by omega) hsi hbx h14 h13 hI hM
      (fun hne d' k' => ?_) (fun e0 e1 d' k' _ _ => ?_)
    · have := hK d' k'
      rw [show 2 * (0 + 1) = 0 + 2 from rfl, check_two] at this
      rw [if_neg (by simp only [check, Bool.and_true, Bool.and_eq_true, beq_iff_eq]; exact hne)] at this
      exact this
    · have := hK d' k'
      rw [show 2 * (0 + 1) = 0 + 2 from rfl, check_two, e0, e1] at this
      simpa [check] using this
  | succ k ih =>
    intro q d hE hc hsi hbx h14 h13 hI hM hK
    refine test_one h v0 val Q (2 * (k + 1 + 1)) q mk d (fun j hj => hE j (by omega)) (by omega) (by omega)
      hsi hbx h14 h13 hI hM (fun hne d' k' => ?_) (fun e0 e1 d' k' hsi' h14' => ?_)
    · have := hK d' k'
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, check_two] at this
      rw [if_neg (by
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact fun e => hne ⟨e.1, e.2.1⟩)] at this
      exact this
    · rw [if_neg (by omega)]
      have hE' : EdgesOk E (q + 2) (2 * (k + 1)) := hE.tail (c := 2 * (k + 1)) (k := 2)
      refine ih (q + 2) d' hE' (by omega) hsi' (by rw [k'.fix.2.2.2.2.1]; exact hbx)
        (by rw [h14']; congr 1) (by rw [k'.r13]; exact h13) (by rw [k'.mem]; exact hI) hM ?_
      intro d2 k2
      have := hK d2 (k'.trans k2)
      rwa [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, check_two, e0, e1, beq_self_eq_true,
        Bool.true_and, Bool.true_and] at this

end NautyVerified.Hybrid.IgAsm
