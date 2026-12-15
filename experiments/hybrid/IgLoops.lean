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

end NautyVerified.Hybrid.IgAsm
