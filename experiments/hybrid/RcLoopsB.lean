import RcBlocksC

/-!
# Loops of `refine_core`'s main-loop body

The model (`NautyVerified/Proofs/RefineCore`, A2) is not frozen yet, so the loops are stated at
the asm level, over words, bits and indices:

- `loop_s1`: the first word scan (`R21`, 121; `nextelement(active, m, hint)`): over the words
  `wd w, wd (w+1), ..., wd (m-1)` (`wd w` the masked first word, in `rsi`; the others loaded from
  `active`), to `R19` (140) with the first nonzero one, or to `R20` (129) if all are zero.
- `loop_s2`: the second scan (`R22`, 132; `nextelement(active, m, -1)`), to 140 or to `R17` (238).
- `loop_ez`: `EMPTYSET(workset, m)` from `R27` (188), to 191 with `ezMem`.

Each loop is stated in continuation form, with the exact machine data at each exit.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 400000

/-- A register file is its own update with values it already has. -/
theorem regs_rdx_rsi (r : Reg64s) (a b : BitVec 64) (ha : r.rdx.toBitVec = a) (hb : r.rsi.toBitVec = b) :
    { r with rdx := .ofBitVec a, rsi := .ofBitVec b } = r := by
  cases r; simp only at ha hb; subst ha hb; rfl

theorem regs_rsi (r : Reg64s) (a b : BitVec 64) (hb : r.rsi.toBitVec = b) :
    { r with rdx := .ofBitVec a } = { r with rdx := .ofBitVec a, rsi := .ofBitVec b } := by
  cases r; simp only at hb; subst hb; rfl

theorem regs_r9 (r : Reg64s) (a : BitVec 64) (ha : r.r9.toBitVec = a) : { r with r9 := .ofBitVec a } = r := by
  cases r; simp only at ha; subst ha; rfl

/-- `workset[j .. j+k) = 0`, stored word by word upwards (the `EMPTYSET` loop). -/
def ezMem (mem : DataMem) (WS : BitVec 64) : Nat → Nat → DataMem
  | _, 0 => mem
  | j, k + 1 => ezMem (Mem.storeInt mem (WS + BitVec.ofNat 64 (8 * j)) 8 (0#64).toInt) WS (j + 1) k

theorem ezMem_zero (mem : DataMem) (WS : BitVec 64) (j : Nat) : ezMem mem WS j 0 = mem := by
  rw [ezMem]

theorem ezMem_succ (mem : DataMem) (WS : BitVec 64) (j k : Nat) :
    ezMem mem WS j (k + 1) = ezMem (Mem.storeInt mem (WS + BitVec.ofNat 64 (8 * j)) 8 (0#64).toInt) WS (j + 1) k := by
  rw [ezMem]

variable [Kraken.WellFormedLayout rc]

/-- The first word scan, from `R21` (121) at word `w`: to `R19` (140) at the first nonzero word
    `j ≥ w`, or to `R20` (129) with `rdx = m` if `wd w = ... = wd (m-1) = 0`. Only `rdx`, `rsi` change. -/
theorem loop_s1 (ACT : BitVec 64) (m : Nat) (hm : m < 2 ^ 31) (wd : Nat → BitVec 64) (Q : MachineState → Prop) :
    ∀ (k w : Nat) (d : MachineData), w + k + 1 = m →
      d.regs.rdx.toBitVec = BitVec.ofNat 64 w → d.regs.rsi.toBitVec = wd w →
      d.regs.r8.toBitVec = BitVec.ofNat 64 m → d.regs.r14.toBitVec = ACT →
      (∀ j, w < j → j < m → Mem.loadInt d.dmem (ACT + BitVec.ofNat 64 (8 * j)) 8 = some ((wd j).toNat : Int)) →
      (∀ j, w ≤ j → j < m → (∀ i, w ≤ i → i < j → wd i = 0) → wd j ≠ 0 →
        ∀ d' : MachineData, d'.regs = { d.regs with rdx := .ofBitVec (BitVec.ofNat 64 j), rsi := .ofBitVec (wd j) } →
          d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df → At 140 d' Q) →
      ((∀ i, w ≤ i → i < m → wd i = 0) →
        ∀ d' : MachineData, d'.regs = { d.regs with rdx := .ofBitVec (BitVec.ofNat 64 m), rsi := .ofBitVec 0#64 } →
          d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df → At 129 d' Q) →
      At 121 d Q := by
  intro k
  induction k with
  | zero =>
    intro w d hw hrdx hrsi hr8 hr14 _ hT hF
    refine At.seq (blk_s1t d (wd w) hrsi) ?_
    intro d1 hr1 hz1 hm1 hdf1
    by_cases h0 : wd w = 0
    · rw [if_pos h0]
      refine At.seq (blk_s1e d1 w m (by omega) hm (by omega) (by rw [hr1]; exact hrdx) (by rw [hr1]; exact hr8)) ?_
      intro d2 hr2 hz2 hm2 hdf2
      refine hF (fun i h1 h2 => by obtain rfl : i = w := by omega
                                   exact h0) d2 ?_ (hz2.trans hz1) (hm2.trans hm1) (hdf2.trans hdf1)
      rw [hr2, hr1, show w + 1 = m by omega, regs_rsi _ _ _ (hrsi.trans h0)]
      rfl
    · rw [if_neg h0]
      exact hT w (Nat.le_refl _) (by omega) (fun i h1 h2 => by omega) h0 d1
        (by rw [hr1, regs_rdx_rsi _ _ _ hrdx hrsi]) hz1 hm1 hdf1
  | succ k ih =>
    intro w d hw hrdx hrsi hr8 hr14 hld hT hF
    refine At.seq (blk_s1t d (wd w) hrsi) ?_
    intro d1 hr1 hz1 hm1 hdf1
    by_cases h0 : wd w = 0
    · rw [if_pos h0]
      have hl : Mem.loadInt d1.dmem (ACT + BitVec.ofNat 64 (8 * (w + 1))) 8 = some ((wd (w + 1)).toNat : Int) := by
        rw [hm1]; exact hld (w + 1) (by omega) (by omega)
      refine At.seq (blk_s1n d1 ACT (wd (w + 1)) w m (by omega) hm (by omega) (by rw [hr1]; exact hrdx)
        (by rw [hr1]; exact hr8) (by rw [hr1]; exact hr14) hl) ?_
      intro d2 hr2 hz2 hm2 hdf2
      refine ih (w + 1) d2 (by omega) (by rw [hr2]) (by rw [hr2]) (by rw [hr2, hr1]; exact hr8)
        (by rw [hr2, hr1]; exact hr14) (fun j h1 h2 => by rw [hm2, hm1]; exact hld j (by omega) h2) ?_ ?_
      · intro j h1 h2 hz hj d' hr' hz' hm' hdf'
        refine hT j (by omega) h2 (fun i i1 i2 => ?_) hj d' (by rw [hr', hr2, hr1]) (hz'.trans (hz2.trans hz1))
          (hm'.trans (hm2.trans hm1)) (hdf'.trans (hdf2.trans hdf1))
        by_cases hi : i = w
        · subst hi; exact h0
        · exact hz i (by omega) i2
      · intro hz d' hr' hz' hm' hdf'
        refine hF (fun i i1 i2 => ?_) d' (by rw [hr', hr2, hr1]) (hz'.trans (hz2.trans hz1))
          (hm'.trans (hm2.trans hm1)) (hdf'.trans (hdf2.trans hdf1))
        by_cases hi : i = w
        · subst hi; exact h0
        · exact hz i (by omega) i2
    · rw [if_neg h0]
      exact hT w (Nat.le_refl _) (by omega) (fun i h1 h2 => by omega) h0 d1
        (by rw [hr1, regs_rdx_rsi _ _ _ hrdx hrsi]) hz1 hm1 hdf1

/-- The second word scan, from `R22` (132) at word `w`: to `R19` (140) at the first nonzero word
    `j ≥ w`, or to `R17` (238) with `rdx = m` if `wd w = ... = wd (m-1) = 0`. Only `rdx`, `rsi` change. -/
theorem loop_s2 (ACT : BitVec 64) (m : Nat) (hm : m < 2 ^ 31) (wd : Nat → BitVec 64) (Q : MachineState → Prop) :
    ∀ (k w : Nat) (d : MachineData), w + k + 1 = m →
      d.regs.rdx.toBitVec = BitVec.ofNat 64 w → d.regs.rsi.toBitVec = wd w →
      d.regs.r8.toBitVec = BitVec.ofNat 64 m → d.regs.r14.toBitVec = ACT →
      (∀ j, w < j → j < m → Mem.loadInt d.dmem (ACT + BitVec.ofNat 64 (8 * j)) 8 = some ((wd j).toNat : Int)) →
      (∀ j, w ≤ j → j < m → (∀ i, w ≤ i → i < j → wd i = 0) → wd j ≠ 0 →
        ∀ d' : MachineData, d'.regs = { d.regs with rdx := .ofBitVec (BitVec.ofNat 64 j), rsi := .ofBitVec (wd j) } →
          d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df → At 140 d' Q) →
      ((∀ i, w ≤ i → i < m → wd i = 0) →
        ∀ d' : MachineData, d'.regs = { d.regs with rdx := .ofBitVec (BitVec.ofNat 64 m), rsi := .ofBitVec 0#64 } →
          d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df → At 238 d' Q) →
      At 132 d Q := by
  intro k
  induction k with
  | zero =>
    intro w d hw hrdx hrsi hr8 hr14 _ hT hF
    refine At.seq (blk_s2t d (wd w) hrsi) ?_
    intro d1 hr1 hz1 hm1 hdf1
    by_cases h0 : wd w = 0
    · rw [if_pos h0]
      refine At.seq (blk_s2e d1 w m (by omega) hm (by omega) (by rw [hr1]; exact hrdx) (by rw [hr1]; exact hr8)) ?_
      intro d2 hr2 hz2 hm2 hdf2
      refine hF (fun i h1 h2 => by obtain rfl : i = w := by omega
                                   exact h0) d2 ?_ (hz2.trans hz1) (hm2.trans hm1) (hdf2.trans hdf1)
      rw [hr2, hr1, show w + 1 = m by omega, regs_rsi _ _ _ (hrsi.trans h0)]
      rfl
    · rw [if_neg h0]
      exact hT w (Nat.le_refl _) (by omega) (fun i h1 h2 => by omega) h0 d1
        (by rw [hr1, regs_rdx_rsi _ _ _ hrdx hrsi]) hz1 hm1 hdf1
  | succ k ih =>
    intro w d hw hrdx hrsi hr8 hr14 hld hT hF
    refine At.seq (blk_s2t d (wd w) hrsi) ?_
    intro d1 hr1 hz1 hm1 hdf1
    by_cases h0 : wd w = 0
    · rw [if_pos h0]
      have hl : Mem.loadInt d1.dmem (ACT + BitVec.ofNat 64 (8 * (w + 1))) 8 = some ((wd (w + 1)).toNat : Int) := by
        rw [hm1]; exact hld (w + 1) (by omega) (by omega)
      refine At.seq (blk_s2n d1 ACT (wd (w + 1)) w m (by omega) hm (by omega) (by rw [hr1]; exact hrdx)
        (by rw [hr1]; exact hr8) (by rw [hr1]; exact hr14) hl) ?_
      intro d2 hr2 hz2 hm2 hdf2
      refine ih (w + 1) d2 (by omega) (by rw [hr2]) (by rw [hr2]) (by rw [hr2, hr1]; exact hr8)
        (by rw [hr2, hr1]; exact hr14) (fun j h1 h2 => by rw [hm2, hm1]; exact hld j (by omega) h2) ?_ ?_
      · intro j h1 h2 hz hj d' hr' hz' hm' hdf'
        refine hT j (by omega) h2 (fun i i1 i2 => ?_) hj d' (by rw [hr', hr2, hr1]) (hz'.trans (hz2.trans hz1))
          (hm'.trans (hm2.trans hm1)) (hdf'.trans (hdf2.trans hdf1))
        by_cases hi : i = w
        · subst hi; exact h0
        · exact hz i (by omega) i2
      · intro hz d' hr' hz' hm' hdf'
        refine hF (fun i i1 i2 => ?_) d' (by rw [hr', hr2, hr1]) (hz'.trans (hz2.trans hz1))
          (hm'.trans (hm2.trans hm1)) (hdf'.trans (hdf2.trans hdf1))
        by_cases hi : i = w
        · subst hi; exact h0
        · exact hz i (by omega) i2
    · rw [if_neg h0]
      exact hT w (Nat.le_refl _) (by omega) (fun i h1 h2 => by omega) h0 d1
        (by rw [hr1, regs_rdx_rsi _ _ _ hrdx hrsi]) hz1 hm1 hdf1

/-- The `EMPTYSET` loop body from `R28` (185) at `j < m`: to 191 with `workset[j .. m) = 0`. -/
theorem loop_ez185 (WS : BitVec 64) (m : Nat) (hm : m < 2 ^ 31) (Q : MachineState → Prop) :
    ∀ (k j : Nat) (d : MachineData), j + k + 1 = m →
      d.regs.rsi.toBitVec = WS → d.regs.rax.toBitVec = 0#64 → d.regs.r9.toBitVec = BitVec.ofNat 64 j →
      d.regs.r8.toBitVec = BitVec.ofNat 64 m →
      (∀ i, j ≤ i → i < m → (Mem.loadInt d.dmem (WS + BitVec.ofNat 64 (8 * i)) 8).isSome) →
      (∀ d' : MachineData, d'.regs = { d.regs with r9 := .ofBitVec (BitVec.ofNat 64 m) } →
        d'.zmms = d.zmms → d'.dmem = ezMem d.dmem WS j (k + 1) → d'.df = d.df → At 191 d' Q) →
      At 185 d Q := by
  intro k
  induction k with
  | zero =>
    intro j d hj hrsi hrax hr9 hr8 hmap hK
    refine At.seq (blk_ez d WS j m (by omega) hm hrsi hrax hr9 hr8 (hmap j (Nat.le_refl _) (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    exact hK d1 (by rw [hr1, show j + 1 = m by omega]) hz1 (by rw [hm1, ezMem_succ, ezMem_zero]) hdf1
  | succ k ih =>
    intro j d hj hrsi hrax hr9 hr8 hmap hK
    refine At.seq (blk_ez d WS j m (by omega) hm hrsi hrax hr9 hr8 (hmap j (Nat.le_refl _) (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    refine ih (j + 1) d1 (by omega) (by rw [hr1]; exact hrsi) (by rw [hr1]; exact hrax) (by rw [hr1])
      (by rw [hr1]; exact hr8) (fun i h1 h2 => by rw [hm1]; exact isSome_store _ _ _ (by decide) (hmap i (by omega) h2))
      ?_
    intro d' hr' hz' hm' hdf'
    exact hK d' (by rw [hr', hr1]) (hz'.trans hz1) (by rw [hm', hm1, ezMem_succ _ _ j]) (hdf'.trans hdf1)

/-- `EMPTYSET(workset, m)` from `R27` (188) with `j = 0` (or any `j ≤ m`): to 191 with `workset[j .. m) = 0`. -/
theorem loop_ez (WS : BitVec 64) (m : Nat) (hm : m < 2 ^ 31) (Q : MachineState → Prop) (j : Nat) (hjm : j ≤ m)
    (d : MachineData)
    (hrsi : d.regs.rsi.toBitVec = WS) (hrax : d.regs.rax.toBitVec = 0#64) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 m)
    (hmap : ∀ i, j ≤ i → i < m → (Mem.loadInt d.dmem (WS + BitVec.ofNat 64 (8 * i)) 8).isSome)
    (hK : ∀ d' : MachineData, d'.regs = { d.regs with r9 := .ofBitVec (BitVec.ofNat 64 m) } →
        d'.zmms = d.zmms → d'.dmem = ezMem d.dmem WS j (m - j) → d'.df = d.df → At 191 d' Q) :
    At 188 d Q := by
  refine At.seq (blk_ezt d j m (by omega) hm hr9 hr8) ?_
  intro d1 hr1 hz1 hm1 hdf1
  by_cases h : j < m
  · rw [if_pos h]
    refine loop_ez185 WS m hm Q (m - j - 1) j d1 (by omega) (by rw [hr1]; exact hrsi) (by rw [hr1]; exact hrax)
      (by rw [hr1]; exact hr9) (by rw [hr1]; exact hr8) (fun i h1 h2 => by rw [hm1]; exact hmap i h1 h2) ?_
    intro d' hr' hz' hm' hdf'
    exact hK d' (by rw [hr', hr1]) (hz'.trans hz1) (by rw [hm', hm1, show m - j - 1 + 1 = m - j by omega])
      (hdf'.trans hdf1)
  · rw [if_neg h]
    obtain rfl : j = m := by omega
    exact hK d1 (by rw [hr1, regs_r9 _ _ hr9]) hz1 (by rw [hm1, Nat.sub_self, ezMem_zero]) hdf1

end NautyVerified.Hybrid.RcAsm
