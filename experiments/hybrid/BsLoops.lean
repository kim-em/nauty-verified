import BsBlocksB
import BsState
import BsModel

/-!
# The scan and the clear of `bestcell_sg_core`

Loop lemmas in continuation-passing style, as `BcLoops`: from the loop head every execution
reaches the continuation's state, given what the continuation needs of the exit state.
Registers are tracked against a base record `r0` (the registers after `blk_entry`).

- `loop_fill`: the cell's fill loop (`.Lfill`, 40 and 46), following `fill`;
- `loop_scan`: the scan from `.Lscan` (21 and 29, unrolled by 2), following `scan`;
- `loop_zero`: `COUNT[i] = HITS[i] = 0` for `i < nnt` (`.Lzero`, 67), following `zero`.
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.BestcellSgCore
open NautyVerified.Sparse.RefineSg (upd)

set_option linter.deprecated false

theorem ofInt_nat32 (c : Nat) : BitVec.ofInt 32 (c : Int) = BitVec.ofNat 32 c := BitVec.ofInt_natCast ..

theorem ofInt_eq_ofNat32 (x : Int) (h : 0 ≤ x) : BitVec.ofInt 32 x = BitVec.ofNat 32 x.toNat := by
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h]

theorem addr4 (W : BitVec 64) (a b : Nat) :
    W + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * b) = W + BitVec.ofNat 64 (4 * (a + b)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- The scan's registers: `rax = i`, `r12 = nnt`, and the clobbered `rdx`, `rbx`. -/
def scanR (r0 : Reg64s) (i t : Nat) (dx bx : UInt64) : Reg64s :=
  { r0 with rax := .ofBitVec (BitVec.ofNat 64 i), r12 := .ofBitVec (BitVec.ofNat 64 t), rdx := dx, rbx := bx }

section scan
variable [Kraken.WellFormedLayout bs]
variable {E : Ctx} (h : E.Ok) (hD : Dom E.P) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
  (hr9 : r0.r9.toBitVec = E.ptn) (hrbp : r0.rbp.toBitVec = E.lab) (hr10 : r0.r10.toBitVec = E.w1)
  (hr11 : r0.r11.toBitVec = E.w1 + BitVec.ofNat 64 (4 * (E.P.n / 2))) (hr8 : r0.r8.toBitVec = E.w2)
  (hrsi : r0.rsi.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
  (hrcx : r0.rcx.toBitVec = BitVec.ofNat 64 E.P.n)
include h hD hr9 hrbp hr10 hr11 hr8 hrsi hrcx

omit hD hr9 hrbp hr10 hr11 hr8 hrsi hrcx in
theorem ptn_gt (q : Nat) (hq : q < E.P.n) :
    ((BitVec.ofInt 32 E.P.level).toInt < (BitVec.ofInt 32 (E.P.ptn q)).toInt) ↔ (E.P.level < E.P.ptn q) := by
  rw [toInt_ofInt32 _ h.level.1 h.level.2, toInt_ofInt32 _ (h.ptn_rng q hq).1 (h.ptn_rng q hq).2]

omit hr10 hr11 hrcx in
/-- The fill loop from `.Lfill` (40, or its second copy 46) at `j`, to `.Lfilled` (51). -/
theorem loop_fill (i t : Nat) (ht : t < E.P.n) (res : Nat × St)
    (cont : ∀ (d : MachineData) (dx : UInt64), d.regs = scanR r0 res.1 t dx (.ofBitVec (BitVec.ofNat 64 i)) →
      d.zmms = z → d.df = df → E.Img res.2 d.dmem → At 51 d Q) :
    ∀ k K T j (st : St) (d : MachineData) (dx : UInt64), (K = 40 ∧ T = 46) ∨ (K = 46 ∧ T = 40) → j < E.P.n →
      fill E.P t k j st = some res →
      d.regs = scanR r0 j t dx (.ofBitVec (BitVec.ofNat 64 i)) → d.zmms = z → d.df = df → E.Img st d.dmem →
      At K d Q := by
  have hn := h.n_lt
  intro k
  induction k with
  | zero => intro K T j st d dx _ _ hf; cases hf
  | succ k ih =>
    intro K T j st d dx hK hj hf hd hz hdf himg
    obtain ⟨l0, l1⟩ := hD.lab j hj
    have hl := h.load_lab himg j hj
    rw [ofInt_eq_ofNat32 _ l0] at hl
    have himg1 := h.store_w2 himg (E.P.lab j).toNat (by omega) t
    rw [ofInt_nat32] at himg1
    have hp := h.load_ptn himg1 j hj
    refine At.seq (blk_fill K T hK d E.lab E.w2 E.ptn (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (E.P.ptn j))
      j t (E.P.lab j).toNat (by omega) (by omega) (by rw [hd]; exact hrbp) (by rw [hd]; rfl) (by rw [hd]; exact hr8)
      (by rw [hd]; rfl) (by rw [hd]; exact hr9) (by rw [hd]; exact hrsi) hl (h.mapped_w2 himg _ (by omega)) hp) ?_
    intro d1 hr1 hz1 hm1 hdf1
    simp only [fill] at hf
    rw [← hm1] at himg1
    by_cases hq : E.P.level < E.P.ptn j
    · rw [if_pos ((ptn_gt h _ hj).mpr hq)]
      rw [if_pos hq] at hf
      have hj1 : j + 1 < E.P.n := by
        have := hD.last
        by_cases e : j + 1 < E.P.n
        · exact e
        · have : j = E.P.n - 1 := by omega
          subst this; omega
      exact ih T K (j + 1) _ d1 _ (by omega) hj1 hf (by rw [hr1, hd]; rfl) (by rw [hz1, hz]) (by rw [hdf1, hdf])
        himg1
    · rw [if_neg (fun e => hq ((ptn_gt h _ hj).mp e))]
      rw [if_neg hq] at hf
      cases hf
      exact cont d1 _ (by rw [hr1, hd]; rfl) (by rw [hz1, hz]) (by rw [hdf1, hdf]) himg1

variable (res : Nat × St)
  (cont : ∀ (d : MachineData) (a : Nat) (dx bx : UInt64), d.regs = scanR r0 a res.1 dx bx → d.zmms = z →
    d.df = df → E.Img res.2 d.dmem → At 58 d Q)
include cont

omit h hD hr9 hrbp hr10 hr11 hr8 hrsi hrcx cont in
theorem scan_end (k j t : Nat) (st : St) (hj : ¬ j < E.P.n) : scan E.P k j t st = some (t, st) := by
  cases k <;> simp [scan, hj]

/-- The scan heads `.Lscan` (21) and its second copy (29) at `i < n`, with fuel `k`. -/
def ScanHead [Kraken.WellFormedLayout bs] (E : Ctx) (r0 : Reg64s) (z : RegZmms) (df : Bool)
    (Q : MachineState → Prop) (res : Nat × St) (k : Nat) : Prop :=
  ∀ K F i t (st : St) (d : MachineData) (dx bx : UInt64), ((K = 21 ∧ F = 24) ∨ (K = 29 ∧ F = 31)) →
    i < E.P.n → 2 * t ≤ i → scan E.P k i t st = some res →
    d.regs = scanR r0 i t dx bx → d.zmms = z → d.df = df → E.Img st d.dmem → At K d Q

omit h hD hr9 hrbp hr10 hr11 hr8 hrsi hrcx cont in
theorem scan_head0 : ScanHead E r0 z df Q res 0 := by
  intro K F i t st d dx bx _ hi _ hs
  simp [scan, hi] at hs

theorem scan_head_succ (k : Nat) (ih : ScanHead E r0 z df Q res k) : ScanHead E r0 z df Q res (k + 1) := by
  have hn := h.n_lt
  have hlast := hD.last
  intro K F i t st d dx bx hK hi ht hs hd hz hdf himg
  refine At.seq (blk_scan K F hK d E.ptn (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (E.P.ptn i)) i
    (by rw [hd]; exact hr9) (by rw [hd]; rfl) (by rw [hd]; exact hrsi) (h.load_ptn himg i hi)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  rw [← hm1] at himg
  simp only [scan, if_pos hi] at hs
  by_cases hq : E.P.level < E.P.ptn i
  · -- a nonsingleton cell from `i`
    rw [if_pos ((ptn_gt h _ hi).mpr hq)]
    rw [if_pos hq] at hs
    have hi1 : i + 1 < E.P.n := by
      by_cases e : i + 1 < E.P.n
      · exact e
      · have : i = E.P.n - 1 := by omega
        subst this; omega
    have ht2 : t < E.P.n / 2 := by omega
    split at hs
    rotate_left
    · cases hs
    rename_i j s1 hf
    have hj := fill_two t _ _ _ hf hq
    have hjn : j ≤ E.P.n := fill_le hD t _ _ _ hf hi
    refine At.seq (blk_cell d1 E.w1 i t (by rw [hr1, hd]; exact hr10) (by rw [hr1, hd]; rfl) (by rw [hr1, hd]; rfl)
      (h.mapped_w1 himg t (by omega))) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have himg2 := h.store_w1 himg t (by omega) i
    rw [ofInt_nat32, ← hm2] at himg2
    refine loop_fill h hD r0 z df Q hr9 hrbp hr8 hrsi i t (by omega) (j, s1) ?_ E.P.n 40 46 i _ d2 _
      (.inl ⟨rfl, rfl⟩) hi hf (by rw [hr2, hr1, hd]; rfl) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) himg2
    intro d3 dx3 hd3 hz3 hdf3 himg3
    dsimp only at hd3 himg3
    have hsz := h.mapped_w1 himg3 (E.P.n / 2 + t) (by omega)
    rw [← addr4, ← hr11] at hsz
    refine At.seq (blk_filled d3 (r0.r11.toBitVec) i j t E.P.n (by omega) (by omega) (by omega) hn
      (by rw [hd3]; rfl) (by rw [hd3]; rfl) (by rw [hd3]; rfl) (by rw [hd3]; rfl) (by rw [hd3]; exact hrcx)
      hsz) ?_
    intro d4 hr4 hz4 hm4 hdf4
    have himg4 := h.store_w1 himg3 (E.P.n / 2 + t) (by omega) ((j - i : Nat) : Int)
    rw [ofInt_nat32, ← addr4, ← hr11, ← hm4] at himg4
    by_cases hjn' : j < E.P.n
    · rw [if_pos hjn']
      exact ih 21 24 j (t + 1) _ d4 _ _ (.inl ⟨rfl, rfl⟩) hjn' (by omega) hs (by rw [hr4, hd3]; rfl)
        (by rw [hz4, hz3]) (by rw [hdf4, hdf3]) himg4
    · rw [if_neg hjn']
      rw [scan_end k j _ _ hjn'] at hs
      cases hs
      exact cont d4 j _ _ (by rw [hr4, hd3]; rfl) (by rw [hz4, hz3]) (by rw [hdf4, hdf3]) himg4
  · -- a singleton at `i`
    rw [if_neg (fun e => hq ((ptn_gt h _ hi).mp e))]
    rw [if_neg hq] at hs
    obtain ⟨l0, l1⟩ := hD.lab i hi
    have hl := h.load_lab himg i hi
    rw [ofInt_eq_ofNat32 _ l0] at hl
    have himg1 := h.store_w2 himg (E.P.lab i).toNat (by omega) E.P.n
    rw [ofInt_nat32] at himg1
    have hK' : (F = 24 ∧ (if F = 24 then 29 else 21) = 29 ∧ (if F = 24 then 58 else 36) = 58) ∨
        (F = 31 ∧ (if F = 24 then 29 else 21) = 21 ∧ (if F = 24 then 58 else 36) = 36) := by
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inr ⟨rfl, rfl, rfl⟩
    refine At.seq (blk_sing F _ _ hK' d1 E.lab E.w2 i E.P.n (E.P.lab i).toNat (by omega) (by omega) hn
      (by rw [hr1, hd]; exact hrbp) (by rw [hr1, hd]; rfl) (by rw [hr1, hd]; exact hr8) (by rw [hr1, hd]; exact hrcx)
      hl (h.mapped_w2 himg _ (by omega))) ?_
    intro d2 hr2 hz2 hm2 hdf2
    rw [← hm2] at himg1
    by_cases hi1 : i + 1 < E.P.n
    · rw [if_pos hi1]
      refine ih _ (if F = 24 then 31 else 24) (i + 1) t _ d2 _ _ ?_ hi1 (by omega) hs (by rw [hr2, hr1, hd]; rfl)
        (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) himg1
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
    · rw [if_neg hi1]
      rw [scan_end k (i + 1) _ _ hi1] at hs
      cases hs
      have c58 := cont d2 (i + 1) _ _ (by rw [hr2, hr1, hd]; rfl) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf])
        himg1
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact c58
      · refine At.seq (blk_jmp 36 58 (.inl ⟨rfl, rfl⟩) d2) ?_
        intro d3 hr3 hz3 hm3 hdf3
        exact cont d3 (i + 1) _ _ (by rw [hr3, hr2, hr1, hd]; rfl) (by rw [hz3, hz2, hz1, hz])
          (by rw [hdf3, hdf2, hdf1, hdf]) (by rw [hm3]; exact himg1)

theorem scan_head : ∀ k, ScanHead E r0 z df Q res k := by
  intro k
  induction k with
  | zero => exact scan_head0 r0 z df Q res
  | succ k ih => exact scan_head_succ h hD r0 z df Q hr9 hrbp hr10 hr11 hr8 hrsi hrcx res cont k ih

/-- The scan from `.Lscan` (21) at `i = 0`, following `scan`. -/
theorem loop_scan (st : St) (d : MachineData) (dx bx : UInt64) (hs : scan E.P (E.P.n + 1) 0 0 st = some res)
    (hd : d.regs = scanR r0 0 0 dx bx) (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img st d.dmem) : At 21 d Q :=
  scan_head h hD r0 z df Q hr9 hrbp hr10 hr11 hr8 hrsi hrcx res cont _ 21 24 0 0 st d dx bx (.inl ⟨rfl, rfl⟩)
    hD.n_pos (Nat.le_refl _) hs hd hz hdf himg

end scan

/-! ## The clear -/

/-- `.Lzero` (67): `COUNT[i] = HITS[i] = 0` for `i < nnt`, following `zero`. -/
theorem loop_zero [Kraken.WellFormedLayout bs] {E : Ctx} (h : E.Ok) (r0 : Reg64s) (z : RegZmms) (df : Bool)
    (Q : MachineState → Prop) (res : St) (nnt : Nat) (hnnt : nnt ≤ E.P.n)
    (hrdx : r0.rdx.toBitVec = E.w4) (hr9 : r0.r9.toBitVec = E.w3) (hr12 : r0.r12.toBitVec = BitVec.ofNat 64 nnt)
    (cont : ∀ d : MachineData, d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 nnt) } → d.zmms = z →
      d.df = df → E.Img res d.dmem → At 73 d Q) :
    ∀ k i (st : St) (d : MachineData), i + k + 1 = nnt → zero (k + 1) i st = res →
      d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z → d.df = df → E.Img st d.dmem → At 67 d Q := by
  have hn := h.n_lt
  intro k
  induction k with
  | zero =>
    intro i st d hk hres hd hz hdf himg
    have h1 := h.store_w4 himg i (by omega) 0
    have h2 := h.store_w3 h1 i (by omega) 0
    rw [show (BitVec.ofInt 32 (0 : Int)).toInt = (0#32).toInt by decide] at h1 h2
    refine At.seq (blk_zero d E.w3 E.w4 i nnt (by omega) (by omega) (by rw [hd]; exact hrdx) (by rw [hd]; exact hr9)
      (by rw [hd]) (by rw [hd]; exact hr12) (h.mapped_w4 himg i (by omega)) (h.mapped_w3 h1 i (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    simp only [zero] at hres
    subst hres
    exact cont d1 (by rw [hr1, hd, show i + 1 = nnt by omega]) (by rw [hz1, hz]) (by rw [hdf1, hdf])
      (by rw [hm1]; exact h2)
  | succ k ih =>
    intro i st d hk hres hd hz hdf himg
    have h1 := h.store_w4 himg i (by omega) 0
    have h2 := h.store_w3 h1 i (by omega) 0
    rw [show (BitVec.ofInt 32 (0 : Int)).toInt = (0#32).toInt by decide] at h1 h2
    refine At.seq (blk_zero d E.w3 E.w4 i nnt (by omega) (by omega) (by rw [hd]; exact hrdx) (by rw [hd]; exact hr9)
      (by rw [hd]) (by rw [hd]; exact hr12) (h.mapped_w4 himg i (by omega)) (h.mapped_w3 h1 i (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    rw [zero] at hres
    exact ih (i + 1) _ d1 (by omega) hres (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf])
      (by rw [hm1]; exact h2)

end NautyVerified.Hybrid.BsAsm
