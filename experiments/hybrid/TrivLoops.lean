import TrivBlocksD
import TrivState

/-!
# The loops of `refine_trivial`: the cell end scan and the partition

Loop lemmas in continuation-passing style, as `CellsLoopA`: from the loop head every
execution reaches the continuation's state, given what the continuation needs of the
exit state. Registers are tracked against a base record `r0`.

- `loop_end`: the scan for `cell2` (`.Lend`, instructions 36-44), two `ptn` entries per
  step; it computes `RefineCells.cellEnd` given `ptn[n-1] ≤ level`.
- `loop_part`: the partition loop from `.Lhave` (instruction 50), which computes
  `RefineTrivial.part`; `.Ltest` (48) is `blk_lload` followed by it.
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineTrivial
open NautyVerified.RefineCells (upd bit isElt cellEnd)

set_option linter.deprecated false

theorem cellEnd_bounds' (ptn : Nat → Int) (lv : Int) (n : Nat) (hlast : ptn (n - 1) ≤ lv) :
    ∀ (k j : Nat), j < n → n ≤ j + k + 1 → j ≤ cellEnd ptn lv k j ∧ cellEnd ptn lv k j < n := by
  intro k
  induction k with
  | zero => intro j hj _; simp [cellEnd]; exact hj
  | succ k ih =>
    intro j hj hk
    simp only [cellEnd]
    split
    · rename_i hp
      have : j ≠ n - 1 := fun e => by rw [← e] at hlast; omega
      have := ih (j + 1) (by omega) (by omega)
      omega
    · exact ⟨Nat.le_refl _, hj⟩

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

variable [Kraken.WellFormedLayout triv]

/-! ## The cell end scan -/

theorem loop_end (PT : BitVec 64) (lv : BitVec 32) (ptn : Nat → Int) (n : Nat) (r0 : Reg64s)
    (z : RegZmms) (m : DataMem) (df : Bool) (Q : MachineState → Prop) (res : Nat) (hn : n < 2 ^ 31)
    (hr11 : r0.r11.toBitVec = PT) (hrdx : r0.rdx.toBitVec = lv.setWidth 64)
    (hld : ∀ q < n, Mem.loadInt m (PT + BitVec.ofNat 64 (4 * q)) 4 =
      some ((BitVec.ofInt 32 (ptn q)).toNat : Int))
    (hrange : ∀ q < n, -2 ^ 31 ≤ ptn q ∧ ptn q < 2 ^ 31) (hlast : ptn (n - 1) ≤ lv.toInt)
    (cont : ∀ d : MachineData, d.regs = { r0 with r14 := .ofBitVec (BitVec.ofNat 64 res) } →
      d.zmms = z → d.dmem = m → d.df = df → At 45 d Q) :
    ∀ (k j : Nat) (d : MachineData), j + 1 + k = n → j + 1 < n → cellEnd ptn lv.toInt k (j + 1) = res →
      d.regs = { r0 with r14 := .ofBitVec (BitVec.ofNat 64 j) } → d.zmms = z → d.dmem = m → d.df = df →
      At 36 d Q := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro j d hk hj hres hd hz hm hdf
    obtain ⟨hr1, hr2⟩ := hrange (j + 1) hj
    have hp := toInt_ofInt32 (ptn (j + 1)) hr1 hr2
    refine At.seq (blk_end d PT j lv (BitVec.ofInt 32 (ptn (j + 1))) (by rw [hd]; exact hr11)
      (by rw [hd]) (by rw [hd]; exact hrdx) (by rw [hm]; exact hld (j + 1) hj)) ?_
    intro d' hr' hz' hm' hdf'
    rw [hp]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [cellEnd] at hres
    by_cases hc : ptn (j + 1) ≤ lv.toInt
    · rw [if_pos hc]
      rw [if_neg (by omega)] at hres
      subst hres
      refine At.seq (blk_end1 d' j (by rw [hr', hd])) ?_
      intro d2 hr2' hz2 hm2 hdf2
      exact cont d2 (by rw [hr2', hr', hd]) (by rw [hz2, hz', hz]) (by rw [hm2, hm', hm])
        (by rw [hdf2, hdf', hdf])
    · rw [if_neg hc]
      rw [if_pos (by omega)] at hres
      have hj2 : j + 2 < n := by
        have : j + 1 ≠ n - 1 := fun e => by rw [← e] at hlast; omega
        omega
      obtain ⟨hs1, hs2⟩ := hrange (j + 2) hj2
      have hp2 := toInt_ofInt32 (ptn (j + 2)) hs1 hs2
      refine At.seq (blk_end2 d' PT j lv (BitVec.ofInt 32 (ptn (j + 2))) (by rw [hr', hd]; exact hr11)
        (by rw [hr', hd]) (by rw [hr', hd]; exact hrdx) (by rw [hm', hm]; exact hld (j + 2) hj2)) ?_
      intro d2 hr2' hz2 hm2 hdf2
      rw [hp2]
      obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
      simp only [cellEnd] at hres
      by_cases hc2 : lv.toInt < ptn (j + 2)
      · rw [if_pos hc2]
        rw [if_pos hc2] at hres
        have hj3 : j + 3 < n := by
          have : j + 2 ≠ n - 1 := fun e => by rw [← e] at hlast; omega
          omega
        exact ih k'' (by omega) (j + 2) d2 (by omega) (by omega) hres
          (by rw [hr2', hr', hd]) (by rw [hz2, hz', hz]) (by rw [hm2, hm', hm])
          (by rw [hdf2, hdf', hdf])
      · rw [if_neg hc2]
        rw [if_neg hc2] at hres
        subst hres
        refine At.seq (blk_end0 d2) ?_
        intro d3 hr3 hz3 hm3 hdf3
        exact cont d3 (by rw [hr3, hr2', hr', hd]) (by rw [hz3, hz2, hz', hz])
          (by rw [hm3, hm2, hm', hm]) (by rw [hdf3, hdf2, hdf', hdf])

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

theorem lab_img {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {m : DataMem} (hm : E.Img st m)
    (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { st with lab := upd st.lab i x }
      (Mem.storeInt m (E.lab + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 0 (by simp [Ctx.regions]) st.lab rfl i (by show 4 * i + 4 ≤ 4 * E.P.n; omega) x _ rfl

section part
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (v0 cell1 cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool) (Q : MachineState → Prop)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.m * v0)))
  (hr13 : r1.r13.toBitVec = top) (hv0 : v0 < E.P.n) (hcell2 : cell2 < E.P.n)
include h hr10 hr12 hr13 hv0 hcell2

/-- The partition loop from `.Lhave` (instruction 50): `labc1 = lab[c1]` in `rcx`, `c1 ≤ c2`. -/
theorem loop_part (res : (Nat → Int) × Int × Int)
    (cont : ∀ (d : MachineData) (b1 b2 b3 : UInt64),
      d.regs = { r1 with
        rbp := .ofBitVec (BitVec.ofNat 64 res.2.1.toNat), r9 := .ofBitVec (BitVec.ofInt 64 res.2.2),
        rcx := b1, rax := b2, r15 := b3 } →
      d.zmms = z → d.df = df → E.Img { st with lab := res.1 } d.dmem → At 69 d Q) :
    ∀ (k : Nat) (lab : Nat → Int) (c1 : Nat) (c2 : Int) (d : MachineData) (a1 a2 : UInt64),
      (k : Int) = c2 - c1 + 2 → cell1 ≤ c1 → (c1 : Int) ≤ c2 → c2 ≤ cell2 →
      (∀ i < E.P.n, 0 ≤ lab i ∧ lab i < E.P.n) →
      part (row E.P v0) k lab c1 c2 = res →
      d.regs = { r1 with
        rbp := .ofBitVec (BitVec.ofNat 64 c1), r9 := .ofBitVec (BitVec.ofInt 64 c2),
        rcx := .ofBitVec (BitVec.ofNat 64 (lab c1).toNat), rax := a1, r15 := a2 } →
      d.zmms = z → d.df = df → E.Img { st with lab := lab } d.dmem → At 50 d Q := by
  have hn31 := h.n_lt
  intro k
  induction k with
  | zero => intro lab c1 c2 d a1 a2 hk _ hc; omega
  | succ k ih =>
    intro lab c1 c2 d a1 a2 hk hc1 hc hc2 hlab hres hd hz hdf himg
    have hc1n : c1 < E.P.n := by omega
    obtain ⟨hl0, hl1⟩ := hlab c1 hc1n
    have hv : (lab c1).toNat < E.P.n := by omega
    have hw := h.load_row himg v0 (lab c1).toNat hv0 hv
    refine At.seq (blk_member d (E.g + BitVec.ofNat 64 (8 * (E.P.m * v0))) _ (lab c1).toNat (by omega)
      (by rw [hd]) (by rw [hd]; exact hr13) (by rw [hd]; exact hr12) hw) ?_
    intro d1 hr1' hz1 hm1 hdf1
    have hres' := hres
    simp only [part, if_pos hc, Int.toNat_natCast] at hres'
    by_cases hb : row E.P v0 ((lab c1).toNat / 64) &&& bit (lab c1).toNat = 0#64
    · -- not in the row: swap with `lab[c2]`
      rw [if_pos hb]
      have hnot : isElt (row E.P v0) (lab c1).toNat = false := by
        simp [isElt, hb]
      rw [hnot] at hres'
      simp only [Bool.false_eq_true, ↓reduceIte] at hres'
      obtain ⟨c2n, rfl⟩ : ∃ c2n : Nat, c2 = c2n := ⟨c2.toNat, by omega⟩
      simp only [Int.toNat_natCast] at hres'
      have hc2n : c2n < E.P.n := by omega
      obtain ⟨hm0, hm1'⟩ := hlab c2n hc2n
      have hld2 := load_lab h himg c2n hc2n
      have himg1 := lab_img h himg c1 hc1n (lab c2n)
      have hmap1 : (Mem.loadInt d1.dmem (E.lab + BitVec.ofNat 64 (4 * c1)) 4).isSome := by
        rw [hm1, load_lab h himg c1 hc1n]; rfl
      have hmap2 : (Mem.loadInt (Mem.storeInt d1.dmem (E.lab + BitVec.ofNat 64 (4 * c1)) 4
          (BitVec.ofInt 32 (lab c2n)).toInt) (E.lab + BitVec.ofNat 64 (4 * c2n)) 4).isSome := by
        rw [hm1, load_lab h himg1 c2n hc2n]; rfl
      refine At.seq (blk_swap d1 E.lab c1 c2n (BitVec.ofInt 32 (lab c1)) (BitVec.ofInt 32 (lab c2n))
        (by omega) (by omega) (by rw [hr1', hd]; exact hr10) (by rw [hr1', hd])
        (by rw [hr1', hd]; simp only [UInt64.toBitVec_ofBitVec, ofInt_natCast64])
        (by rw [hr1', hd]; simp only [UInt64.toBitVec_ofBitVec, sw_ofInt32 _ hl0 (by omega)])
        (by rw [hm1]; exact hld2) hmap1 hmap2) ?_
      intro d2 hr2 hz2 hm2 hdf2
      have himg2 := lab_img h himg1 c2n hc2n (lab c1)
      rw [← hm1, ← hm2] at himg2
      have hlab' : ∀ i < E.P.n, 0 ≤ upd (upd lab c1 (lab c2n)) c2n (lab c1) i ∧
          upd (upd lab c1 (lab c2n)) c2n (lab c1) i < E.P.n := by
        intro i hi
        simp only [upd]
        split
        · exact ⟨hl0, hl1⟩
        · split
          · exact ⟨hm0, hm1'⟩
          · exact hlab i hi
      by_cases hcc : (c1 : Int) ≤ (c2n : Int) - 1
      · rw [if_pos hcc]
        have hne : c1 ≠ c2n := by omega
        have e1 : upd (upd lab c1 (lab c2n)) c2n (lab c1) c1 = lab c2n := by
          simp only [upd, if_neg hne, if_true]
        exact ih _ c1 ((c2n : Int) - 1) d2 _ _ (by omega) hc1 hcc (by omega) hlab' hres'
          (by rw [hr2, hr1', hd, e1, sw_ofInt32 _ hm0 (by omega)]) (by rw [hz2, hz1, hz])
          (by rw [hdf2, hdf1, hdf]) himg2
      · rw [if_neg hcc]
        refine At.seq (blk_jparted d2) ?_
        intro d3 hr3 hz3 hm3 hdf3
        have hfin : part (row E.P v0) k (upd (upd lab c1 (lab c2n)) c2n (lab c1)) c1 ((c2n : Int) - 1) =
            (upd (upd lab c1 (lab c2n)) c2n (lab c1), (c1 : Int), (c2n : Int) - 1) := by
          cases k with
          | zero => rfl
          | succ k => simp only [part, if_neg hcc]
        rw [hfin] at hres'
        subst hres'
        exact cont d3 _ _ _ (by rw [hr3, hr2, hr1', hd]; rfl)
          (by rw [hz3, hz2, hz1, hz]) (by rw [hdf3, hdf2, hdf1, hdf]) (by rw [hm3]; exact himg2)
    · -- in the row: `++c1`
      rw [if_neg hb]
      have hin : isElt (row E.P v0) (lab c1).toNat = true := by
        simp only [isElt, bne_iff_ne, ne_eq]; exact hb
      rw [hin] at hres'
      simp only [↓reduceIte] at hres'
      refine At.seq (blk_in d1 c1 c2 (by omega) (by omega) (by omega) (by rw [hr1', hd])
        (by rw [hr1', hd])) ?_
      intro d2 hr2 hz2 hm2 hdf2
      by_cases hcc : (((c1 + 1 : Nat)) : Int) ≤ c2
      · rw [if_pos hcc]
        have hc1n' : c1 + 1 < E.P.n := by omega
        refine At.seq (blk_lload d2 E.lab (c1 + 1) (BitVec.ofInt 32 (lab (c1 + 1)))
          (by rw [hr2, hr1', hd]; exact hr10) (by rw [hr2])
          (by rw [hm2, hm1]; exact load_lab h himg (c1 + 1) hc1n')) ?_
        intro d3 hr3 hz3 hm3 hdf3
        obtain ⟨hn0, hn1⟩ := hlab (c1 + 1) hc1n'
        exact ih lab (c1 + 1) c2 d3 _ _ (by push_cast; omega) (by omega) hcc hc2 hlab
          (by rw [← hres']; push_cast; rfl)
          (by rw [hr3, hr2, hr1', hd, sw_ofInt32 _ hn0 (by omega)]) (by rw [hz3, hz2, hz1, hz])
          (by rw [hdf3, hdf2, hdf1, hdf]) (by rw [hm3, hm2, hm1]; exact himg)
      · rw [if_neg hcc]
        have hfin : part (row E.P v0) k lab ((c1 : Int) + 1) c2 = (lab, (c1 : Int) + 1, c2) := by
          cases k with
          | zero => rfl
          | succ k => simp only [part]; rw [if_neg (by push_cast at hcc; omega)]
        rw [hfin] at hres'
        subst hres'
        exact cont d2 _ _ _ (by rw [hr2, hr1', hd, show ((c1 : Int) + 1).toNat = c1 + 1 by omega])
          (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) (by rw [hm2, hm1]; exact himg)

end part

end NautyVerified.Hybrid.TrivAsm
