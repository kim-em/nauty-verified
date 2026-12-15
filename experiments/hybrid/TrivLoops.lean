import TrivBlocksD
import TrivState

/-!
# The partition loop of `refine_trivial`

Loop lemmas in continuation-passing style, as `CellsLoopA`: from the loop head every
execution reaches the continuation's state, given what the continuation needs of the
exit state. Registers are tracked against a base record `r0`.

- `loop_have`: the partition loop from `.Lhave` (instruction 61), which computes
  `RefineTrivial.part` (`.Lin`, 56, is `blk_in` and `blk_lload` followed by it). The
  back-out chunk and the tails commit up to four steps of the C loop at once; the model
  lemmas `part_t0`-`part_t3` and `part_out4` give those steps in closed form.

Also the loads of the `int` regions and the image after an `int` store.
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineTrivial
open NautyVerified.RefineCells (upd bit isElt)

set_option linter.deprecated false

theorem toNat_ofInt32' (x : Int) : ((BitVec.ofInt 32 x).toNat : Int) = x % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt]; simp; omega

theorem load_ptn {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {m : DataMem} (hm : E.Img st m) (q : Nat)
    (hq : q < E.P.n) :
    Mem.loadInt m (E.ptn + BitVec.ofNat 64 (4 * q)) 4 = some ((BitVec.ofInt 32 (st.ptn q)).toNat : Int) := by
  rw [toNat_ofInt32']
  exact h.load_int hm 1 (by simp [Ctx.regions]) st.ptn rfl q (by show 4 * q + 4 ≤ 4 * E.P.n; omega)

theorem load_lab {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {m : DataMem} (hm : E.Img st m) (q : Nat)
    (hq : q < E.P.n) :
    Mem.loadInt m (E.lab + BitVec.ofNat 64 (4 * q)) 4 = some ((BitVec.ofInt 32 (st.lab q)).toNat : Int) := by
  rw [toNat_ofInt32']
  exact h.load_int hm 0 (by simp [Ctx.regions]) st.lab rfl q (by show 4 * q + 4 ≤ 4 * E.P.n; omega)

theorem load_count {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {m : DataMem} (hm : E.Img st m) (q : Nat)
    (hq : q < E.P.n) :
    Mem.loadInt m (E.count + BitVec.ofNat 64 (4 * q)) 4 =
      some ((BitVec.ofInt 32 (st.count q)).toNat : Int) := by
  rw [toNat_ofInt32']
  exact h.load_int hm 3 (by simp [Ctx.regions]) st.count rfl q (by show 4 * q + 4 ≤ 4 * E.P.n; omega)

theorem load_posp {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {m : DataMem} (hm : E.Img st m) (q : Nat)
    (hq : q < E.P.n) :
    Mem.loadInt m (E.posp + BitVec.ofNat 64 (4 * q)) 4 =
      some ((BitVec.ofInt 32 (st.posp q)).toNat : Int) := by
  rw [toNat_ofInt32']
  exact h.load_int hm 6 (by simp [Ctx.regions]) st.posp rfl q (by show 4 * q + 4 ≤ 4 * E.P.n; omega)

variable [Kraken.WellFormedLayout triv]

/-! ## The partition model, step by step -/

omit [Kraken.WellFormedLayout triv] in
theorem upd_self {α : Type} (f : Nat → α) (i : Nat) (v : α) : upd f i v i = v := by simp [upd]

omit [Kraken.WellFormedLayout triv] in
theorem upd_ne {α : Type} (f : Nat → α) (i j : Nat) (v : α) (h : j ≠ i) : upd f i v j = f j := by
  simp [upd, h]

omit [Kraken.WellFormedLayout triv] in
theorem ite_tt {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) : (if p then a else b) = a := if_pos h

omit [Kraken.WellFormedLayout triv] in
theorem ite_ff {α : Type} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) : (if p then a else b) = b := if_neg h

/-- Evaluate `upd` chains at points the arithmetic separates. -/
macro "updtac" : tactic => `(tactic| (simp (disch := omega) only [upd_self, upd_ne]; try assumption))


omit [Kraken.WellFormedLayout triv] in
theorem part_stop (gr : Nat → BitVec 64) (k : Nat) (lab : Nat → Int) (c1 c2 : Int) (h : c2 < c1) :
    part gr k lab c1 c2 = (lab, c1, c2) := by
  cases k with
  | zero => rfl
  | succ k => simp only [part]; rw [if_neg (by omega)]

omit [Kraken.WellFormedLayout triv] in
theorem part_in (gr : Nat → BitVec 64) (k : Nat) (lab : Nat → Int) (c1 c2 : Nat) (h : c1 ≤ c2)
    (hb : isElt gr (lab c1).toNat = true) :
    part gr (k + 1) lab c1 c2 = part gr k lab ((c1 : Int) + 1) c2 := by
  simp only [part, if_pos (show (c1 : Int) ≤ c2 by omega), Int.toNat_natCast, hb, ↓reduceIte]

omit [Kraken.WellFormedLayout triv] in
theorem part_out (gr : Nat → BitVec 64) (k : Nat) (lab : Nat → Int) (c1 c2 : Nat) (h : c1 ≤ c2)
    (hb : isElt gr (lab c1).toNat = false) :
    part gr (k + 1) lab c1 c2 = part gr k (upd (upd lab c1 (lab c2)) c2 (lab c1)) c1 ((c2 : Int) - 1) := by
  simp only [part, if_pos (show (c1 : Int) ≤ c2 by omega), Int.toNat_natCast, hb, Bool.false_eq_true, ↓reduceIte]

omit [Kraken.WellFormedLayout triv] in
theorem upd_same (f : Nat → Int) (c : Nat) : upd (upd f c (f c)) c (f c) = f := by
  funext i; simp only [upd]; by_cases hi : i = c <;> simp [hi]

omit [Kraken.WellFormedLayout triv] in
/-- `r = 0`: one step that leaves `lab` as it is. -/
theorem part_t0 (gr : Nat → BitVec 64) (k : Nat) (lab : Nat → Int) (c : Nat)
    (h0 : isElt gr (lab c).toNat = false) :
    part gr (k + 1) lab c c = (lab, (c : Int), (c : Int) - 1) := by
  rw [part_out gr k lab c c (Nat.le_refl _) h0, upd_same, part_stop gr k lab c _ (by omega)]

omit [Kraken.WellFormedLayout triv] in
/-- `r = 1`, both out: two steps. -/
theorem part_t1 (gr : Nat → BitVec 64) (k : Nat) (lab : Nat → Int) (c1 c2 : Nat) (hc : c2 = c1 + 1)
    (h0 : isElt gr (lab c1).toNat = false) (h1 : isElt gr (lab c2).toNat = false) :
    part gr (k + 2) lab c1 c2 = (upd (upd lab c2 (lab c1)) c1 (lab c2), (c1 : Int), (c2 : Int) - 2) := by
  rw [part_out gr (k + 1) lab c1 c2 (by omega) h0]
  have e1 : ((c2 : Int) - 1) = ((c1 : Nat) : Int) := by omega
  rw [e1, part_out gr k _ c1 c1 (Nat.le_refl _) (by updtac), part_stop gr k _ _ _ (by omega)]
  refine Prod.ext ?_ (Prod.ext rfl (by dsimp only; omega))
  dsimp only
  simp (disch := omega) only [upd_self, upd_ne]
  funext i
  simp only [upd]
  by_cases a : i = c1 <;> by_cases b : i = c2 <;>
    simp (disch := omega) only [ite_tt, ite_ff] <;> first | rfl | omega

omit [Kraken.WellFormedLayout triv] in
/-- `r = 2`, all out: three steps. -/
theorem part_t2 (gr : Nat → BitVec 64) (k : Nat) (lab : Nat → Int) (c1 c2 : Nat) (hc : c2 = c1 + 2)
    (h0 : isElt gr (lab c1).toNat = false) (h1 : isElt gr (lab c2).toNat = false)
    (h2 : isElt gr (lab (c2 - 1)).toNat = false) :
    part gr (k + 3) lab c1 c2 =
      (upd (upd (upd lab c2 (lab c1)) (c2 - 1) (lab c2)) c1 (lab (c2 - 1)), (c1 : Int), (c2 : Int) - 3) := by
  rw [part_out gr (k + 2) lab c1 c2 (by omega) h0]
  have e1 : ((c2 : Int) - 1) = ((c2 - 1 : Nat) : Int) := by omega
  rw [e1, part_out gr (k + 1) _ c1 (c2 - 1) (by omega) (by updtac)]
  have e2 : (((c2 - 1 : Nat) : Int) - 1) = ((c1 : Nat) : Int) := by omega
  rw [e2, part_out gr k _ c1 c1 (Nat.le_refl _) (by updtac), part_stop gr k _ _ _ (by omega)]
  refine Prod.ext ?_ (Prod.ext rfl (by dsimp only; omega))
  dsimp only
  simp (disch := omega) only [upd_self, upd_ne]
  funext i
  simp only [upd]
  by_cases a : i = c1 <;> by_cases b : i = c2 <;> by_cases c : i = c2 - 1 <;>
    simp (disch := omega) only [ite_tt, ite_ff] <;> first | rfl | omega

omit [Kraken.WellFormedLayout triv] in
/-- `r = 3`, all out: four steps. -/
theorem part_t3 (gr : Nat → BitVec 64) (k : Nat) (lab : Nat → Int) (c1 c2 : Nat) (hc : c2 = c1 + 3)
    (h0 : isElt gr (lab c1).toNat = false) (h1 : isElt gr (lab c2).toNat = false)
    (h2 : isElt gr (lab (c2 - 1)).toNat = false) (h3 : isElt gr (lab (c2 - 2)).toNat = false) :
    part gr (k + 4) lab c1 c2 =
      (upd (upd (upd (upd lab c2 (lab c1)) (c2 - 1) (lab c2)) (c2 - 2) (lab (c2 - 1))) c1 (lab (c2 - 2)),
        (c1 : Int), (c2 : Int) - 4) := by
  rw [part_out gr (k + 3) lab c1 c2 (by omega) h0]
  have e1 : ((c2 : Int) - 1) = ((c2 - 1 : Nat) : Int) := by omega
  rw [e1, part_out gr (k + 2) _ c1 (c2 - 1) (by omega) (by updtac)]
  have e2 : (((c2 - 1 : Nat) : Int) - 1) = ((c2 - 2 : Nat) : Int) := by omega
  rw [e2, part_out gr (k + 1) _ c1 (c2 - 2) (by omega) (by updtac)]
  have e3 : (((c2 - 2 : Nat) : Int) - 1) = ((c1 : Nat) : Int) := by omega
  rw [e3, part_out gr k _ c1 c1 (Nat.le_refl _) (by updtac), part_stop gr k _ _ _ (by omega)]
  refine Prod.ext ?_ (Prod.ext rfl (by dsimp only; omega))
  dsimp only
  simp (disch := omega) only [upd_self, upd_ne]
  funext i
  simp only [upd]
  by_cases a : i = c1 <;> by_cases b : i = c2 <;> by_cases c : i = c2 - 1 <;> by_cases d : i = c2 - 2 <;>
    simp (disch := omega) only [ite_tt, ite_ff] <;> first | rfl | omega

omit [Kraken.WellFormedLayout triv] in
/-- `r ≥ 4`, the first four all out: four steps, and the loop goes on. -/
theorem part_out4 (gr : Nat → BitVec 64) (k : Nat) (lab : Nat → Int) (c1 c2 : Nat) (h : c1 + 4 ≤ c2)
    (h0 : isElt gr (lab c1).toNat = false) (h1 : isElt gr (lab c2).toNat = false)
    (h2 : isElt gr (lab (c2 - 1)).toNat = false) (h3 : isElt gr (lab (c2 - 2)).toNat = false) :
    part gr (k + 4) lab c1 c2 =
      part gr k (upd (upd (upd (upd (upd lab c2 (lab c1)) (c2 - 1) (lab c2)) (c2 - 2) (lab (c2 - 1)))
        (c2 - 3) (lab (c2 - 2))) c1 (lab (c2 - 3))) c1 (((c2 - 4 : Nat) : Int)) := by
  rw [part_out gr (k + 3) lab c1 c2 (by omega) h0]
  have e1 : ((c2 : Int) - 1) = ((c2 - 1 : Nat) : Int) := by omega
  rw [e1, part_out gr (k + 2) _ c1 (c2 - 1) (by omega) (by updtac)]
  have e2 : (((c2 - 1 : Nat) : Int) - 1) = ((c2 - 2 : Nat) : Int) := by omega
  rw [e2, part_out gr (k + 1) _ c1 (c2 - 2) (by omega) (by updtac)]
  have e3 : (((c2 - 2 : Nat) : Int) - 1) = ((c2 - 3 : Nat) : Int) := by omega
  rw [e3, part_out gr k _ c1 (c2 - 3) (by omega) (by updtac)]
  have e4 : (((c2 - 3 : Nat) : Int) - 1) = ((c2 - 4 : Nat) : Int) := by omega
  rw [e4]
  simp (disch := omega) only [upd_self, upd_ne]
  congr 1
  funext i
  simp only [upd]
  by_cases a : i = c1 <;> by_cases b : i = c2 <;> by_cases c : i = c2 - 1 <;> by_cases d : i = c2 - 2 <;> by_cases e : i = c2 - 3 <;>
    simp (disch := omega) only [ite_tt, ite_ff] <;> first | rfl | omega

/-! ## The partition loop -/

omit [Kraken.WellFormedLayout triv] in
theorem sw_ofInt32 (x : Int) (h1 : 0 ≤ x) (h2 : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

omit [Kraken.WellFormedLayout triv] in
theorem addr_word (g : BitVec 64) (m v k : Nat) :
    g + BitVec.ofNat 64 (8 * (m * v)) + BitVec.ofNat 64 (8 * k) = g + BitVec.ofNat 64 (8 * (v * m + k)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm m v, Nat.mul_add]

omit [Kraken.WellFormedLayout triv] in
theorem ofInt_natCast64 (c : Nat) : BitVec.ofInt 64 ((c : Nat) : Int) = BitVec.ofNat 64 c := BitVec.ofInt_natCast ..

omit [Kraken.WellFormedLayout triv] in
theorem ofInt_subNat (c k : Nat) (h : k ≤ c) : BitVec.ofInt 64 ((c : Int) - k) = BitVec.ofNat 64 (c - k) := by
  rw [show ((c : Int) - k) = ((c - k : Nat) : Int) by omega, ofInt_natCast64]

omit [Kraken.WellFormedLayout triv] in
theorem ofInt_pred (c : Nat) (h : 1 ≤ c) : BitVec.ofInt 64 ((c : Int) - 1) = BitVec.ofNat 64 (c - 1) := by
  rw [show ((c : Int) - 1) = ((c - 1 : Nat) : Int) by omega, ofInt_natCast64]

omit [Kraken.WellFormedLayout triv] in
theorem pred_ofNat (c : Nat) : BitVec.ofNat 64 (c + 1) - 1#64 = BitVec.ofNat 64 c := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

omit [Kraken.WellFormedLayout triv] in
theorem Ctx.Ok.load_row {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {m : DataMem} (hm : E.Img st m)
    (v0 v : Nat) (hv0 : v0 < E.P.n) (hv : v < E.P.n) :
    Mem.loadInt m (E.g + BitVec.ofNat 64 (8 * (E.P.m * v0)) + BitVec.ofNat 64 (8 * (v / 64))) 8 =
      some ((row E.P v0 (v / 64)).toNat : Int) := by
  rw [addr_word]
  have := h.n_le
  have hk : v0 * E.P.m + v / 64 < E.P.m * E.P.n := by
    have : v / 64 < E.P.m := by omega
    have : v0 * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
      rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv0
    omega
  exact h.load_g hm _ hk

omit [Kraken.WellFormedLayout triv] in
theorem lab_img {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {m : DataMem} (hm : E.Img st m)
    (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { st with lab := upd st.lab i x }
      (Mem.storeInt m (E.lab + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 0 (by simp [Ctx.regions]) st.lab rfl i (by show 4 * i + 4 ≤ 4 * E.P.n; omega) x _ rfl

omit [Kraken.WellFormedLayout triv] in
/-- `lab` stays a list of labels below `n` under an update by one of them. -/
theorem lab_upd {n : Nat} {lab : Nat → Int} (hl : ∀ i < n, 0 ≤ lab i ∧ lab i < n) (j : Nat) (x : Int)
    (hx : 0 ≤ x ∧ x < n) : ∀ i < n, 0 ≤ upd lab j x i ∧ upd lab j x i < n := by
  intro i hi; simp only [upd]; split
  · exact hx
  · exact hl i hi

/-- The registers inside the partition: `r1` with the loop and scratch registers. -/
abbrev LR (r1 : Reg64s) (bp r9 cx ax r15 dx si r13 : UInt64) : Reg64s :=
  { r1 with rbp := bp, r9 := r9, rcx := cx, rax := ax, r15 := r15, rdx := dx, rsi := si, r13 := r13 }

section part
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (v0 cell1 cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool) (Q : MachineState → Prop) (res : (Nat → Int) × Int × Int)

/-- The partition loop at `.Lhave` (instruction 61) with fuel `k`: `labc1 = lab[c1]` in `rcx`,
    `c1 ≤ c2`; registers other than the loop's are those of `r1`. -/
def HaveAt (k : Nat) : Prop :=
  ∀ (lab : Nat → Int) (c1 c2 : Nat) (d : MachineData) (a2 a3 a4 a5 a6 : UInt64),
    (k : Int) = c2 - c1 + 2 → cell1 ≤ c1 → c1 ≤ c2 → c2 ≤ cell2 →
    (∀ i < E.P.n, 0 ≤ lab i ∧ lab i < E.P.n) →
    part (row E.P v0) k lab c1 c2 = res →
    d.regs = { r1 with
      rbp := .ofBitVec (BitVec.ofNat 64 c1), r9 := .ofBitVec (BitVec.ofNat 64 c2),
      rcx := .ofBitVec (BitVec.ofNat 64 (lab c1).toNat), rax := a2, r15 := a3, rdx := a4, rsi := a5,
      r13 := a6 } →
    d.zmms = z → d.df = df → E.Img { st with lab := lab } d.dmem → At 61 d Q

/-- What the loop's exit (`.Lparted`, instruction 148) needs. -/
def PartedCont : Prop :=
  ∀ (d : MachineData) (b1 b2 b3 b4 b5 b6 : UInt64),
    d.regs = { r1 with
      rbp := .ofBitVec (BitVec.ofNat 64 res.2.1.toNat), r9 := .ofBitVec (BitVec.ofInt 64 res.2.2),
      rcx := b1, rax := b2, r15 := b3, rdx := b4, rsi := b5, r13 := b6 } →
    d.zmms = z → d.df = df → E.Img { st with lab := res.1 } d.dmem → At 148 d Q

variable (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.m * v0)))
  (hv0 : v0 < E.P.n) (hcell2 : cell2 < E.P.n)
include h hr10 hr12 hv0 hcell2

/-- `.Lone1` (instruction 141): one step with `y = lab[c2]` in `edx`, then `.Lhave` or the exit. -/
theorem one1_path (cont : PartedCont (E := E) st r1 z df Q res) (k : Nat)
    (ih : ∀ m < k + 1, HaveAt (E := E) st v0 cell1 cell2 r1 z df Q res m)
    (lab : Nat → Int) (c1 c2 : Nat) (d : MachineData) (a2 a3 a5 a6 : UInt64)
    (hk : ((k + 1 : Nat) : Int) = c2 - c1 + 2) (hc1 : cell1 ≤ c1) (hc : c1 ≤ c2) (hc2 : c2 ≤ cell2)
    (hlab : ∀ i < E.P.n, 0 ≤ lab i ∧ lab i < E.P.n) (hb : isElt (row E.P v0) (lab c1).toNat = false)
    (hres : part (row E.P v0) (k + 1) lab c1 c2 = res)
    (hd : d.regs = { r1 with
      rbp := .ofBitVec (BitVec.ofNat 64 c1), r9 := .ofBitVec (BitVec.ofNat 64 c2),
      rcx := .ofBitVec (BitVec.ofNat 64 (lab c1).toNat), rax := a2, r15 := a3,
      rdx := .ofBitVec ((BitVec.ofInt 32 (lab c2)).setWidth 64), rsi := a5, r13 := a6 })
    (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img { st with lab := lab } d.dmem) : At 141 d Q := by
  have hn31 := h.n_lt
  have hc1n : c1 < E.P.n := by omega
  have hc2n : c2 < E.P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab c1 hc1n
  obtain ⟨hm0, hm1'⟩ := hlab c2 hc2n
  rw [part_out _ k lab c1 c2 hc hb] at hres
  have himg1 := lab_img h himg c1 hc1n (lab c2)
  have hmap1 : (Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * c1)) 4).isSome := by
    rw [load_lab h himg c1 hc1n]; rfl
  have hmap2 : (Mem.loadInt (Mem.storeInt d.dmem (E.lab + BitVec.ofNat 64 (4 * c1)) 4
      (BitVec.ofInt 32 (lab c2)).toInt) (E.lab + BitVec.ofNat 64 (4 * c2)) 4).isSome := by
    rw [load_lab h himg1 c2 hc2n]; rfl
  refine At.seq (blk_one1 d E.lab c1 c2 (BitVec.ofInt 32 (lab c1)) (BitVec.ofInt 32 (lab c2))
    (by omega) (by omega) (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd])
    (by rw [hd]; simp only [UInt64.toBitVec_ofBitVec, sw_ofInt32 _ hl0 (by omega)])
    (by rw [hd]) hmap1 hmap2) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have himg2 := lab_img h himg1 c2 hc2n (lab c1)
  rw [← hm2] at himg2
  have hlab' := lab_upd (lab_upd hlab c1 (lab c2) ⟨hm0, hm1'⟩) c2 (lab c1) ⟨hl0, hl1⟩
  by_cases hcc : (c1 : Int) ≤ (c2 : Int) - 1
  · rw [if_pos hcc]
    have e1 : upd (upd lab c1 (lab c2)) c2 (lab c1) c1 = lab c2 := by updtac
    have e2 : ((c2 : Int) - 1) = ((c2 - 1 : Nat) : Int) := by omega
    rw [e2] at hres
    exact ih k (by omega) _ c1 (c2 - 1) d2 _ _ _ _ _ (by omega) hc1 (by omega) (by omega) hlab' hres
      (by rw [hr2, hd, e1, sw_ofInt32 _ hm0 (by omega), ofInt_pred c2 (by omega)])
      (by rw [hz2, hz]) (by rw [hdf2, hdf]) himg2
  · rw [if_neg hcc]
    rw [part_stop _ k _ _ _ (by omega)] at hres
    subst hres
    exact cont d2 _ _ _ _ _ _ (by rw [hr2, hd, Int.toNat_natCast]) (by rw [hz2, hz]) (by rw [hdf2, hdf]) himg2

/-- The partition loop from `.Lhave` (instruction 61): it computes `RefineTrivial.part` and
    reaches `.Lparted` (148) with its result. -/
theorem loop_have (cont : PartedCont (E := E) st r1 z df Q res) :
    ∀ k, HaveAt (E := E) st v0 cell1 cell2 r1 z df Q res k := by
  have hn31 := h.n_lt
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro lab c1 c2 d a2 a3 a4 a5 a6 hk hc1 hc hc2 hlab hres hd hz hdf himg
  have hc1n : c1 < E.P.n := by omega
  have hc2n : c2 < E.P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab c1 hc1n
  obtain ⟨hm0, hm1'⟩ := hlab c2 hc2n
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hw := h.load_row himg v0 (lab c1).toNat hv0 (by omega)
  refine At.seq (blk_have d _ _ (lab c1).toNat (by omega) (by rw [hd]) (by rw [hd]; exact hr12) hw) ?_
  intro d1 hr1 hz1 hm1 hdf1
  refine At.seq (blk_hsgn d1 _ (by rw [hr1]; try rfl)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  obtain ⟨x2, x3, hd2⟩ : ∃ x2 x3, d2.regs = LR r1 (.ofBitVec (BitVec.ofNat 64 c1)) (.ofBitVec (BitVec.ofNat 64 c2))
      (.ofBitVec (BitVec.ofNat 64 (lab c1).toNat)) x2 x3 a4 a5 a6 := ⟨_, _, by rw [hr2, hr1, hd]⟩
  have hzz : d2.zmms = z := by rw [hz2, hz1, hz]
  have hdd : d2.df = df := by rw [hdf2, hdf1, hdf]
  have hmm : d2.dmem = d.dmem := by rw [hm2, hm1]
  rw [← isElt_msb']
  cases hb : isElt (row E.P v0) (lab c1).toNat
  case true =>
    simp only [↓reduceIte]
    rw [part_in _ k lab c1 c2 hc hb] at hres
    refine At.seq (blk_in d2 (c1 + 1) (c2 : Int) (by omega) (by omega) (by omega)
      (by rw [hd2, pred_ofNat]) (by rw [hd2, ofInt_natCast64])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    by_cases hcc : (c2 : Int) < ((c1 + 1 : Nat) : Int)
    · rw [if_pos hcc]
      rw [part_stop _ k _ _ _ (by omega)] at hres
      subst hres
      exact cont d3 _ _ _ _ _ _ (by rw [hr3, hd2, show ((c1 : Int) + 1).toNat = c1 + 1 by omega, ofInt_natCast64])
        (by rw [hz3, hzz]) (by rw [hdf3, hdd]) (by rw [hm3, hmm]; exact himg)
    · rw [if_neg hcc]
      have hc1n' : c1 + 1 < E.P.n := by omega
      obtain ⟨hn0, hn1⟩ := hlab (c1 + 1) hc1n'
      refine At.seq (blk_lload d3 E.lab (c1 + 1) (BitVec.ofInt 32 (lab (c1 + 1))) (by rw [hr3, hd2]; exact hr10)
        (by rw [hr3]) (by rw [hm3, hmm]; exact load_lab h himg (c1 + 1) hc1n')) ?_
      intro d4 hr4 hz4 hm4 hdf4
      exact ih k (by omega) lab (c1 + 1) c2 d4 _ _ _ _ _ (by push_cast; omega) (by omega) (by omega) hc2 hlab
        (by rw [← hres]; push_cast; try rfl) (by rw [hr4, hr3, hd2, sw_ofInt32 _ hn0 (by omega)])
        (by rw [hz4, hz3, hzz]) (by rw [hdf4, hdf3, hdd]) (by rw [hm4, hm3, hmm]; exact himg)
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrcx : (BitVec.ofInt 32 (lab c1)).setWidth 64 = BitVec.ofNat 64 (lab c1).toNat := sw_ofInt32 _ hl0 (by omega)
    refine At.seq (blk_r d2 c1 c2 hc (by omega) (by rw [hd2]) (by rw [hd2])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have hd3 : d3.regs = LR r1 (.ofBitVec (BitVec.ofNat 64 c1)) (.ofBitVec (BitVec.ofNat 64 c2))
      (.ofBitVec (BitVec.ofNat 64 (lab c1).toNat)) (.ofBitVec (BitVec.ofNat 64 (c2 - c1))) x3 a4 a5 a6 := by
      rw [hr3, hd2]
    have hmm3 : d3.dmem = d.dmem := by rw [hm3, hmm]
    have hzz3 : d3.zmms = z := by rw [hz3, hzz]
    have hdd3 : d3.df = df := by rw [hdf3, hdd]
    have himgA := lab_img h himg c2 hc2n (lab c1)
    by_cases hr3' : c2 - c1 < 3
    · rw [if_pos hr3']
      refine At.seq (blk_tail d3 (c2 - c1) (by omega) (by rw [hd3])) ?_
      intro d4 hr4 hz4 hm4 hdf4
      by_cases h0 : c2 - c1 = 0
      · rw [if_pos h0]
        have e : c2 = c1 := by omega
        subst e
        refine At.seq (blk_t0 d4 c2 (by rw [hr4, hd3])) ?_
        intro d5 hr5 hz5 hm5 hdf5
        rw [part_t0 _ k lab c2 hb] at hres
        subst hres
        exact cont d5 _ _ _ _ _ _ (by rw [hr5, hr4, hd3, Int.toNat_natCast]) (by rw [hz5, hz4, hzz3])
          (by rw [hdf5, hdf4, hdd3]) (by rw [hm5, hm4, hmm3]; exact himg)
      rw [if_neg h0]
      refine At.seq (blk_t1test d4 E.lab c2 (c2 - c1) (BitVec.ofInt 32 (lab c2)) (by omega) (by rw [hr4, hd3]; exact hr10)
        (by rw [hr4, hd3]) (by rw [hr4, hd3]) (by rw [hm4, hmm3]; exact load_lab h himg c2 hc2n)) ?_
      intro d5 hr5 hz5 hm5 hdf5
      have hd5 : d5.regs = LR r1 (.ofBitVec (BitVec.ofNat 64 c1)) (.ofBitVec (BitVec.ofNat 64 c2))
        (.ofBitVec (BitVec.ofNat 64 (lab c1).toNat)) (.ofBitVec (BitVec.ofNat 64 (c2 - c1))) x3
        (.ofBitVec ((BitVec.ofInt 32 (lab c2)).setWidth 64)) a5 a6 := by rw [hr5, hr4, hd3]
      have hmm5 : d5.dmem = d.dmem := by rw [hm5, hm4, hmm3]
      have hzz5 : d5.zmms = z := by rw [hz5, hz4, hzz3]
      have hdd5 : d5.df = df := by rw [hdf5, hdf4, hdd3]
      have himg5 : E.Img { st with lab := lab } d5.dmem := by rw [hmm5]; exact himg
      have hrdx : d5.regs.rdx.toBitVec = BitVec.ofNat 64 (lab c2).toNat := by
        rw [hd5]; exact sw_ofInt32 _ hm0 (by omega)
      by_cases h1 : c2 - c1 = 1
      · rw [if_pos h1]
        refine At.seq (blk_t1bit d5 _ _ (lab c2).toNat (by omega) hrdx (by rw [hd5]; exact hr12)
          (h.load_row himg5 v0 (lab c2).toNat hv0 (by omega))) ?_
        intro d6 hr6 hz6 hm6 hdf6
        refine At.seq (blk_t1sgn d6 _ (by rw [hr6]; try rfl)) ?_
        intro d7 hr7 hz7 hm7 hdf7
        rw [← isElt_msb']
        cases hb1 : isElt (row E.P v0) (lab c2).toNat
        case false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have himgB := lab_img h himgA c1 hc1n (lab c2)
          refine At.seq (blk_t1st d7 E.lab c1 c2 (BitVec.ofInt 32 (lab c1)) (BitVec.ofInt 32 (lab c2))
            (by rw [hr7, hr6, hd5]; exact hr10) (by rw [hr7, hr6, hd5]) (by rw [hr7, hr6, hd5])
            (by rw [hr7, hr6, hd5]; exact hrcx.symm) (by rw [hr7, hr6, hd5])
            (by rw [hm7, hm6, hmm5, load_lab h himg c2 hc2n]; try rfl)
            (by rw [hm7, hm6, hmm5, load_lab h himgA c1 hc1n]; try rfl)) ?_
          intro d8 hr8 hz8 hm8 hdf8
          rw [show k + 1 = (k - 1) + 2 by omega, part_t1 _ (k - 1) lab c1 c2 (by omega) hb hb1] at hres
          subst hres
          exact cont d8 _ _ _ _ _ _ (by rw [hr8, hr7, hr6, hd5, Int.toNat_natCast]) (by rw [hz8, hz7, hz6, hzz5])
            (by rw [hdf8, hdf7, hdf6, hdd5]) (by rw [hm8, hm7, hm6, hmm5]; exact himgB)
        case true =>
          simp only [↓reduceIte]
          exact one1_path h st v0 cell1 cell2 r1 z df Q res hr10 hr12 hv0 hcell2 cont k ih lab c1 c2 d7 _ _ _ _
            hk hc1 hc hc2 hlab hb hres (by rw [hr7, hr6, hd5]) (by rw [hz7, hz6, hzz5]) (by rw [hdf7, hdf6, hdd5])
            (by rw [hm7, hm6]; exact himg5)
      · rw [if_neg h1]
        have hc2' : 1 ≤ c2 := by omega
        have hc3n : c2 - 1 < E.P.n := by omega
        obtain ⟨hp0, hp1⟩ := hlab (c2 - 1) hc3n
        refine At.seq (blk_t2load d5 E.lab c2 (BitVec.ofInt 32 (lab (c2 - 1))) hc2' (by rw [hd5]; exact hr10)
          (by rw [hd5]) (by rw [hmm5]; exact load_lab h himg (c2 - 1) hc3n)) ?_
        intro d6 hr6 hz6 hm6 hdf6
        refine At.seq (blk_t2bit1 d6 _ _ (lab c2).toNat (by omega) (by rw [hr6]; exact hrdx)
          (by rw [hr6, hd5]; exact hr12) (h.load_row (by rw [hm6]; exact himg5) v0 (lab c2).toNat hv0 (by omega))) ?_
        intro d7 hr7 hz7 hm7 hdf7
        refine At.seq (blk_t2bit2 d7 _ _ (lab (c2 - 1)).toNat (by omega)
          (by rw [hr7, hr6]; exact sw_ofInt32 _ hp0 (by omega)) (by rw [hr7, hr6, hd5]; exact hr12)
          (h.load_row (by rw [hm7, hm6]; exact himg5) v0 (lab (c2 - 1)).toNat hv0 (by omega))) ?_
        intro d8 hr8 hz8 hm8 hdf8
        refine At.seq (blk_t2or d8 _ _ (by rw [hr8, hr7]; try rfl) (by rw [hr8]; try rfl)) ?_
        intro d9 hr9 hz9 hm9 hdf9
        have hreg9 : d9.regs = LR r1 (.ofBitVec (BitVec.ofNat 64 c1)) (.ofBitVec (BitVec.ofNat 64 c2))
            (.ofBitVec (BitVec.ofNat 64 (lab c1).toNat)) d9.regs.rax d9.regs.r15
            (.ofBitVec ((BitVec.ofInt 32 (lab c2)).setWidth 64))
            (.ofBitVec ((BitVec.ofInt 32 (lab (c2 - 1))).setWidth 64)) a6 := by
          rw [hr9, hr8, hr7, hr6, hd5]
        have hmm9 : d9.dmem = d.dmem := by rw [hm9, hm8, hm7, hm6, hmm5]
        have hzz9 : d9.zmms = z := by rw [hz9, hz8, hz7, hz6, hzz5]
        have hdd9 : d9.df = df := by rw [hdf9, hdf8, hdf7, hdf6, hdd5]
        rw [BitVec.msb_or, ← isElt_msb', ← isElt_msb']
        cases hb1 : isElt (row E.P v0) (lab c2).toNat <;> cases hb2 : isElt (row E.P v0) (lab (c2 - 1)).toNat <;>
          simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        case false.false =>
          have himgB := lab_img h himgA (c2 - 1) hc3n (lab c2)
          have himgC := lab_img h himgB c1 hc1n (lab (c2 - 1))
          refine At.seq (blk_t2st d9 E.lab c1 c2 (BitVec.ofInt 32 (lab c1)) (BitVec.ofInt 32 (lab c2))
            (BitVec.ofInt 32 (lab (c2 - 1))) hc2' (by rw [hreg9]; exact hr10) (by rw [hreg9]) (by rw [hreg9])
            (by rw [hreg9]; exact hrcx.symm) (by rw [hreg9]) (by rw [hreg9])
            (by rw [hmm9, load_lab h himg c2 hc2n]; try rfl)
            (by rw [hmm9, load_lab h himgA (c2 - 1) hc3n]; try rfl)
            (by rw [hmm9, load_lab h himgB c1 hc1n]; try rfl)) ?_
          intro d10 hr10' hz10 hm10 hdf10
          rw [show k + 1 = (k - 2) + 3 by omega, part_t2 _ (k - 2) lab c1 c2 (by omega) hb hb1 hb2] at hres
          subst hres
          exact cont d10 _ _ _ _ _ _ (by rw [hr10', hreg9, Int.toNat_natCast]) (by rw [hz10, hzz9])
            (by rw [hdf10, hdd9]) (by rw [hm10, hmm9]; exact himgC)
        all_goals
          exact one1_path h st v0 cell1 cell2 r1 z df Q res hr10 hr12 hv0 hcell2 cont k ih lab c1 c2 d9 _ _ _ _
            hk hc1 hc hc2 hlab hb hres (by rw [hreg9]) hzz9 hdd9 (by rw [hmm9]; exact himg)
    · rw [if_neg hr3']
      have hc3n : c2 - 1 < E.P.n := by omega
      have hc4n : c2 - 2 < E.P.n := by omega
      obtain ⟨hp0, hp1⟩ := hlab (c2 - 1) hc3n
      obtain ⟨hq0, hq1⟩ := hlab (c2 - 2) hc4n
      refine At.seq (blk_cload d3 E.lab c2 (BitVec.ofInt 32 (lab c2)) (BitVec.ofInt 32 (lab (c2 - 1)))
        (BitVec.ofInt 32 (lab (c2 - 2))) (by omega) (by rw [hd3]; exact hr10) (by rw [hd3])
        (by rw [hmm3]; exact load_lab h himg c2 hc2n) (by rw [hmm3]; exact load_lab h himg (c2 - 1) hc3n)
        (by rw [hmm3]; exact load_lab h himg (c2 - 2) hc4n)) ?_
      intro d4 hr4 hz4 hm4 hdf4
      have himg4 : E.Img { st with lab := lab } d4.dmem := by rw [hm4, hmm3]; exact himg
      refine At.seq (blk_cbit1 d4 _ _ (lab c2).toNat (by omega) (by rw [hr4]; exact sw_ofInt32 _ hm0 (by omega))
        (by rw [hr4, hd3]; exact hr12) (h.load_row himg4 v0 (lab c2).toNat hv0 (by omega))) ?_
      intro d5 hr5 hz5 hm5 hdf5
      refine At.seq (blk_cbit2 d5 _ _ (lab (c2 - 1)).toNat (by omega)
        (by rw [hr5, hr4]; exact sw_ofInt32 _ hp0 (by omega)) (by rw [hr5, hr4, hd3]; exact hr12)
        (h.load_row (by rw [hm5]; exact himg4) v0 (lab (c2 - 1)).toNat hv0 (by omega))) ?_
      intro d6 hr6 hz6 hm6 hdf6
      refine At.seq (blk_cor2 d6 _ _ (by rw [hr6, hr5]; try rfl) (by rw [hr6]; try rfl)) ?_
      intro d7 hr7 hz7 hm7 hdf7
      refine At.seq (blk_cbit3 d7 _ _ (lab (c2 - 2)).toNat (by omega)
        (by rw [hr7, hr6, hr5, hr4]; exact sw_ofInt32 _ hq0 (by omega)) (by rw [hr7, hr6, hr5, hr4, hd3]; exact hr12)
        (h.load_row (by rw [hm7, hm6, hm5]; exact himg4) v0 (lab (c2 - 2)).toNat hv0 (by omega))) ?_
      intro d8 hr8 hz8 hm8 hdf8
      refine At.seq (blk_cor3 d8 _ _ (by rw [hr8, hr7]; try rfl) (by rw [hr8]; try rfl)) ?_
      intro d9 hr9 hz9 hm9 hdf9
      have hreg9 : d9.regs = LR r1 (.ofBitVec (BitVec.ofNat 64 c1)) (.ofBitVec (BitVec.ofNat 64 c2))
          (.ofBitVec (BitVec.ofNat 64 (lab c1).toNat)) d9.regs.rax d9.regs.r15
          (.ofBitVec ((BitVec.ofInt 32 (lab c2)).setWidth 64))
          (.ofBitVec ((BitVec.ofInt 32 (lab (c2 - 1))).setWidth 64))
          (.ofBitVec ((BitVec.ofInt 32 (lab (c2 - 2))).setWidth 64)) := by
        rw [hr9, hr8, hr7, hr6, hr5, hr4, hd3]
      have hmm9 : d9.dmem = d.dmem := by rw [hm9, hm8, hm7, hm6, hm5, hm4, hmm3]
      have hzz9 : d9.zmms = z := by rw [hz9, hz8, hz7, hz6, hz5, hz4, hzz3]
      have hdd9 : d9.df = df := by rw [hdf9, hdf8, hdf7, hdf6, hdf5, hdf4, hdd3]
      rw [BitVec.msb_or, BitVec.msb_or, ← isElt_msb', ← isElt_msb', ← isElt_msb']
      cases hb1 : isElt (row E.P v0) (lab c2).toNat <;> cases hb2 : isElt (row E.P v0) (lab (c2 - 1)).toNat <;>
        cases hb3 : isElt (row E.P v0) (lab (c2 - 2)).toNat <;>
        simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      case false.false.false =>
        have himgB := lab_img h himgA (c2 - 1) hc3n (lab c2)
        have himgC := lab_img h himgB (c2 - 2) hc4n (lab (c2 - 1))
        refine At.seq (blk_cst d9 E.lab c1 c2 (BitVec.ofInt 32 (lab c1)) (BitVec.ofInt 32 (lab c2))
          (BitVec.ofInt 32 (lab (c2 - 1))) (by omega) (by omega) (by rw [hreg9]; exact hr10) (by rw [hreg9])
          (by rw [hreg9]) (by rw [hreg9]; exact hrcx.symm) (by rw [hreg9]) (by rw [hreg9])
          (by rw [hmm9, load_lab h himg c2 hc2n]; try rfl)
          (by rw [hmm9, load_lab h himgA (c2 - 1) hc3n]; try rfl)
          (by rw [hmm9, load_lab h himgB (c2 - 2) hc4n]; try rfl)) ?_
        intro d10 hr10' hz10 hm10 hdf10
        have himg10 : E.Img { st with lab := upd (upd (upd lab c2 (lab c1)) (c2 - 1) (lab c2)) (c2 - 2) (lab (c2 - 1)) }
            d10.dmem := by rw [hm10, chunkMem, hmm9]; exact himgC
        have hreg10 : d10.regs = LR r1 (.ofBitVec (BitVec.ofNat 64 c1)) (.ofBitVec (BitVec.ofNat 64 c2))
            (.ofBitVec (BitVec.ofNat 64 (lab c1).toNat)) (.ofBitVec (BitVec.ofNat 64 (c1 + 3))) d9.regs.r15
            (.ofBitVec ((BitVec.ofInt 32 (lab c2)).setWidth 64))
            (.ofBitVec ((BitVec.ofInt 32 (lab (c2 - 1))).setWidth 64))
            (.ofBitVec ((BitVec.ofInt 32 (lab (c2 - 2))).setWidth 64)) := by
          rw [hr10', hreg9]
        by_cases he : c2 = c1 + 3
        · rw [if_pos he]
          have himgD := lab_img h himgC c1 hc1n (lab (c2 - 2))
          refine At.seq (blk_t3 d10 E.lab c1 c2 (BitVec.ofInt 32 (lab (c2 - 2))) (by rw [hreg10]; exact hr10)
            (by rw [hreg10]) (by rw [hreg10]) (by rw [hreg10])
            (by rw [load_lab h himg10 c1 hc1n]; try rfl)) ?_
          intro d11 hr11 hz11 hm11 hdf11
          rw [show k + 1 = (k - 3) + 4 by omega, part_t3 _ (k - 3) lab c1 c2 he hb hb1 hb2 hb3] at hres
          subst hres
          exact cont d11 _ _ _ _ _ _ (by rw [hr11, hreg10, Int.toNat_natCast]) (by rw [hz11, hz10, hzz9])
            (by rw [hdf11, hdf10, hdd9]) (by rw [hm11, hm10, chunkMem, hmm9]; exact himgD)
        · rw [if_neg he]
          have hc5n : c2 - 3 < E.P.n := by omega
          obtain ⟨hs0, hs1⟩ := hlab (c2 - 3) hc5n
          have hld4 := load_lab h himg10 (c2 - 3) hc5n
          have e4 : upd (upd (upd lab c2 (lab c1)) (c2 - 1) (lab c2)) (c2 - 2) (lab (c2 - 1)) (c2 - 3) =
              lab (c2 - 3) := by updtac
          simp only [e4] at hld4
          have himgD := lab_img h himg10 (c2 - 3) hc5n (lab (c2 - 2))
          have himgE := lab_img h himgD c1 hc1n (lab (c2 - 3))
          refine At.seq (blk_c4 d10 E.lab c1 c2 (BitVec.ofInt 32 (lab (c2 - 2))) (BitVec.ofInt 32 (lab (c2 - 3)))
            (by omega) (by omega) (by rw [hreg10]; exact hr10) (by rw [hreg10]) (by rw [hreg10]) (by rw [hreg10])
            hld4 (by rw [load_lab h himgD c1 hc1n]; try rfl)) ?_
          intro d11 hr11 hz11 hm11 hdf11
          rw [show k + 1 = (k - 3) + 4 by omega, part_out4 _ (k - 3) lab c1 c2 (by omega) hb hb1 hb2 hb3] at hres
          have e5 : upd (upd (upd (upd (upd lab c2 (lab c1)) (c2 - 1) (lab c2)) (c2 - 2) (lab (c2 - 1)))
              (c2 - 3) (lab (c2 - 2))) c1 (lab (c2 - 3)) c1 = lab (c2 - 3) := by updtac
          have hlab' := lab_upd (lab_upd (lab_upd (lab_upd (lab_upd hlab c2 (lab c1) ⟨hl0, hl1⟩) (c2 - 1) (lab c2)
            ⟨hm0, hm1'⟩) (c2 - 2) (lab (c2 - 1)) ⟨hp0, hp1⟩) (c2 - 3) (lab (c2 - 2)) ⟨hq0, hq1⟩) c1 (lab (c2 - 3))
            ⟨hs0, hs1⟩
          exact ih (k - 3) (by omega) _ c1 (c2 - 4) d11 _ _ _ _ _ (by omega) hc1 (by omega) (by omega) hlab' hres
            (by rw [hr11, hreg10, e5, sw_ofInt32 _ hs0 (by omega)]) (by rw [hz11, hz10, hzz9])
            (by rw [hdf11, hdf10, hdd9]) (by rw [hm11]; exact himgE)
      all_goals
        exact one1_path h st v0 cell1 cell2 r1 z df Q res hr10 hr12 hv0 hcell2 cont k ih lab c1 c2 d9 _ _ _ _
          hk hc1 hc hc2 hlab hb hres (by rw [hreg9]) hzz9 hdd9 (by rw [hmm9]; exact himg)

end part

end NautyVerified.Hybrid.TrivAsm
