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
- `loop_sp` (`split2`, 155 → 160), `loop_wlo` (205 → 210), `loop_wn` (212 → 217, downwards),
  `loop_add` (`ADDELEMENT`, 194 → 204, over a caller-supplied memory invariant).
- `search` (110 → 145 or 238): the whole splitter search; `seg_split` (145 → 167 or 177):
  `DELELEMENT`, the `split2` scan and `MASH`.

Each loop is stated in continuation form, with the exact machine data at each exit.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (bit mash)
set_option linter.deprecated false
set_option maxHeartbeats 400000

/-- A register file is its own update with values it already has. -/
theorem regs_rdx_rsi (r : Reg64s) (a b : BitVec 64) (ha : r.rdx.toBitVec = a) (hb : r.rsi.toBitVec = b) :
    { r with rdx := .ofBitVec a, rsi := .ofBitVec b } = r := by
  cases r; simp only at ha hb; subst ha hb; rfl

theorem regs_rsi (r : Reg64s) (a b : BitVec 64) (hb : r.rsi.toBitVec = b) :
    { r with rdx := .ofBitVec a } = { r with rdx := .ofBitVec a, rsi := .ofBitVec b } := by
  cases r; simp only at hb; subst hb; rfl

theorem regs_rdx (r : Reg64s) (a : BitVec 64) (ha : r.rdx.toBitVec = a) : { r with rdx := .ofBitVec a } = r := by
  cases r; simp only at ha; subst ha; rfl

theorem regs_rax_b (r : Reg64s) (a : BitVec 64) (ha : r.rax.toBitVec = a) : { r with rax := .ofBitVec a } = r := by
  cases r; simp only at ha; subst ha; rfl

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

/-- The `split2` scan from `R24` (155) at `j`: to `R23` (160) at the first `j' ≥ j` with
    `ptn[j'] ≤ level`; `ptn[j + k] ≤ level` bounds it (the domain assumption `ptn[n-1] ≤ level`). -/
theorem loop_sp (PTN : BitVec 64) (lv : BitVec 32) (p : Nat → BitVec 32) (Q : MachineState → Prop) :
    ∀ (k j : Nat) (d : MachineData), j + k < 2 ^ 63 →
      d.regs.rsi.toBitVec = PTN → d.regs.rdx.toBitVec = BitVec.ofNat 64 j → d.regs.rdi.toBitVec = lv.setWidth 64 →
      (∀ i, j ≤ i → i ≤ j + k → Mem.loadInt d.dmem (PTN + BitVec.ofNat 64 (4 * i)) 4 = some ((p i).toNat : Int)) →
      (p (j + k)).toInt ≤ lv.toInt →
      (∀ j', j ≤ j' → j' ≤ j + k → (∀ i, j ≤ i → i < j' → lv.toInt < (p i).toInt) → (p j').toInt ≤ lv.toInt →
        ∀ d' : MachineData, d'.regs = { d.regs with rdx := .ofBitVec (BitVec.ofNat 64 j') } →
          d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df → At 160 d' Q) →
      At 155 d Q := by
  intro k
  induction k with
  | zero =>
    intro j d _ hrsi hrdx hrdi hld hend hT
    rw [Nat.add_zero] at hend
    refine At.seq (blk_spc d PTN j (p j) lv hrsi hrdx hrdi (hld j (Nat.le_refl _) (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos hend]
    exact hT j (Nat.le_refl _) (by omega) (fun i h1 h2 => by omega) hend d1 (by rw [hr1, regs_rdx _ _ hrdx])
      hz1 hm1 hdf1
  | succ k ih =>
    intro j d hb hrsi hrdx hrdi hld hend hT
    refine At.seq (blk_spc d PTN j (p j) lv hrsi hrdx hrdi (hld j (Nat.le_refl _) (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    by_cases hj : (p j).toInt ≤ lv.toInt
    · rw [if_pos hj]
      exact hT j (Nat.le_refl _) (by omega) (fun i h1 h2 => by omega) hj d1 (by rw [hr1, regs_rdx _ _ hrdx])
        hz1 hm1 hdf1
    · rw [if_neg hj]
      refine At.seq (blk_spi d1 j (by omega) (by rw [hr1]; exact hrdx)) ?_
      intro d2 hr2 hz2 hm2 hdf2
      refine ih (j + 1) d2 (by omega) (by rw [hr2, hr1]; exact hrsi) (by rw [hr2]) (by rw [hr2, hr1]; exact hrdi)
        (fun i h1 h2 => by rw [hm2, hm1]; exact hld i (by omega) (by omega)) (by rw [Nat.add_right_comm]; exact hend) ?_
      intro j' h1 h2 hlt hj' d' hr' hz' hm' hdf'
      refine hT j' (by omega) (by omega) (fun i i1 i2 => ?_) hj' d' (by rw [hr', hr2, hr1])
        (hz'.trans (hz2.trans hz1)) (hm'.trans (hm2.trans hm1)) (hdf'.trans (hdf2.trans hdf1))
      by_cases hi : i = j
      · subst hi; omega
      · exact hlt i (by omega) i2

/-- The `wlo` scan from `R31` (205) at `a`: to `R30` (210) at the first `a' ≥ a` with
    `workset[a'] ≠ 0`; `workset[a + k] ≠ 0` bounds it. -/
theorem loop_wlo (WS : BitVec 64) (y : Nat → BitVec 64) (Q : MachineState → Prop) :
    ∀ (k a : Nat) (d : MachineData), a + k < 2 ^ 63 →
      d.regs.rsi.toBitVec = WS → d.regs.rax.toBitVec = BitVec.ofNat 64 a →
      (∀ i, a ≤ i → i ≤ a + k → Mem.loadInt d.dmem (WS + BitVec.ofNat 64 (8 * i)) 8 = some ((y i).toNat : Int)) →
      y (a + k) ≠ 0 →
      (∀ a', a ≤ a' → a' ≤ a + k → (∀ i, a ≤ i → i < a' → y i = 0) → y a' ≠ 0 →
        ∀ d' : MachineData, d'.regs = { d.regs with rax := .ofBitVec (BitVec.ofNat 64 a') } →
          d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df → At 210 d' Q) →
      At 205 d Q := by
  intro k
  induction k with
  | zero =>
    intro a d _ hrsi hrax hld hend hT
    rw [Nat.add_zero] at hend
    refine At.seq (blk_wlo_hit d WS (y a) a hend hrsi hrax (hld a (Nat.le_refl _) (by omega))) ?_
    intro d1 hr1 hz1 hm1 hdf1
    exact hT a (Nat.le_refl _) (by omega) (fun i h1 h2 => by omega) hend d1 (by rw [hr1, regs_rax_b _ _ hrax])
      hz1 hm1 hdf1
  | succ k ih =>
    intro a d hb hrsi hrax hld hend hT
    by_cases h0 : y a = 0
    · have hl := hld a (Nat.le_refl _) (by omega)
      rw [h0] at hl
      refine At.seq (blk_wlo_miss d WS a (by omega) hrsi hrax hl) ?_
      intro d1 hr1 hz1 hm1 hdf1
      refine ih (a + 1) d1 (by omega) (by rw [hr1]; exact hrsi) (by rw [hr1])
        (fun i h1 h2 => by rw [hm1]; exact hld i (by omega) (by omega)) (by rw [Nat.add_right_comm]; exact hend) ?_
      intro a' h1 h2 hz ha' d' hr' hz' hm' hdf'
      refine hT a' (by omega) (by omega) (fun i i1 i2 => ?_) ha' d' (by rw [hr', hr1])
        (hz'.trans hz1) (hm'.trans hm1) (hdf'.trans hdf1)
      by_cases hi : i = a
      · subst hi; exact h0
      · exact hz i (by omega) i2
    · refine At.seq (blk_wlo_hit d WS (y a) a h0 hrsi hrax (hld a (Nat.le_refl _) (by omega))) ?_
      intro d1 hr1 hz1 hm1 hdf1
      exact hT a (Nat.le_refl _) (by omega) (fun i h1 h2 => by omega) h0 d1 (by rw [hr1, regs_rax_b _ _ hrax])
        hz1 hm1 hdf1

/-- The `wn` scan from `R33` (212) at `rdx = b + f + 1`, downwards: to `R32` (217) at the first
    (largest) `K' ≤ b + f + 1` with `workset[K' - 1] ≠ 0`; `workset[b] ≠ 0` bounds it. -/
theorem loop_wn (WS : BitVec 64) (y : Nat → BitVec 64) (b : Nat) (hyb : y b ≠ 0) (Q : MachineState → Prop) :
    ∀ (f : Nat) (d : MachineData),
      d.regs.rsi.toBitVec = WS → d.regs.rdx.toBitVec = BitVec.ofNat 64 (b + f + 1) →
      (∀ i, b ≤ i → i ≤ b + f → Mem.loadInt d.dmem (WS + BitVec.ofNat 64 (8 * i)) 8 = some ((y i).toNat : Int)) →
      (∀ K, b + 1 ≤ K → K ≤ b + f + 1 → (∀ i, K ≤ i → i < b + f + 1 → y i = 0) → y (K - 1) ≠ 0 →
        ∀ d' : MachineData, d'.regs = { d.regs with rdx := .ofBitVec (BitVec.ofNat 64 K) } →
          d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df → At 217 d' Q) →
      At 212 d Q := by
  intro f
  induction f with
  | zero =>
    intro d hrsi hrdx hld hT
    have hl := hld b (Nat.le_refl _) (by omega)
    rw [show b = b + 0 + 1 - 1 by omega] at hl
    refine At.seq (blk_wn_hit d WS (y b) (b + 0 + 1) (by omega) hyb hrsi hrdx hl) ?_
    intro d1 hr1 hz1 hm1 hdf1
    exact hT (b + 0 + 1) (by omega) (Nat.le_refl _) (fun i h1 h2 => by omega) (by simpa using hyb) d1
      (by rw [hr1, regs_rdx _ _ hrdx]) hz1 hm1 hdf1
  | succ f ih =>
    intro d hrsi hrdx hld hT
    have hl := hld (b + f + 1) (by omega) (by omega)
    rw [show b + f + 1 = b + (f + 1) + 1 - 1 by omega] at hl
    by_cases h0 : y (b + (f + 1) + 1 - 1) = 0
    · rw [h0] at hl
      refine At.seq (blk_wn_miss d WS (b + (f + 1) + 1) (by omega) hrsi hrdx hl) ?_
      intro d1 hr1 hz1 hm1 hdf1
      refine ih d1 (by rw [hr1]; exact hrsi) (by rw [hr1, show b + (f + 1) + 1 - 1 = b + f + 1 by omega])
        (fun i h1 h2 => by rw [hm1]; exact hld i h1 (by omega)) ?_
      intro K h1 h2 hz hK d' hr' hz' hm' hdf'
      refine hT K h1 (by omega) (fun i i1 i2 => ?_) hK d' (by rw [hr', hr1]) (hz'.trans hz1) (hm'.trans hm1)
        (hdf'.trans hdf1)
      by_cases hi : i = b + f + 1
      · subst hi; rw [show b + (f + 1) + 1 - 1 = b + f + 1 by omega] at h0; exact h0
      · exact hz i i1 (by omega)
    · refine At.seq (blk_wn_hit d WS _ (b + (f + 1) + 1) (by omega) h0 hrsi hrdx hl) ?_
      intro d1 hr1 hz1 hm1 hdf1
      exact hT (b + (f + 1) + 1) (by omega) (Nat.le_refl _) (fun i h1 h2 => by omega) h0 d1
        (by rw [hr1, regs_rdx _ _ hrdx]) hz1 hm1 hdf1

/-- The `ADDELEMENT` loop from `R29` (194) at `i ≤ e` (`e = split2`), for the labels `v`:
    to 204 with `Inv (e + 1)`. The invariant `Inv` on memory is the caller's: at each `i'` it gives
    `lab[i']` and the word `workset[v i' / 64]`, and holds again after the `or`. -/
theorem loop_add (WS LAB : BitVec 64) (e : Nat) (he : e + 1 < 2 ^ 31) (v : Nat → Nat) (hv : ∀ i, v i < 2 ^ 31)
    (Inv : Nat → DataMem → Prop)
    (hstep : ∀ i mem, i ≤ e → Inv i mem →
      Mem.loadInt mem (LAB + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 (v i)).toNat : Int) ∧
      ∃ u : BitVec 64, Mem.loadInt mem (WS + BitVec.ofNat 64 (8 * (v i / 64))) 8 = some (u.toNat : Int) ∧
        Inv (i + 1) (Mem.storeInt mem (WS + BitVec.ofNat 64 (8 * (v i / 64))) 8 (u ||| bit (v i)).toInt))
    (Q : MachineState → Prop) :
    ∀ (k i : Nat) (d : MachineData), i + k = e →
      d.regs.rsi.toBitVec = WS → d.regs.rdi.toBitVec = LAB → d.regs.r8.toBitVec = 9223372036854775808#64 →
      d.regs.r9.toBitVec = BitVec.ofNat 64 i → d.regs.r11.toBitVec = BitVec.ofNat 64 e → Inv i d.dmem →
      (∀ d' : MachineData,
        d'.regs = { d.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 (v e)), rax := .ofBitVec (BitVec.ofNat 64 (v e / 64)),
          rdx := .ofBitVec (bit (v e)), r9 := .ofBitVec (BitVec.ofNat 64 (e + 1)) } →
        d'.zmms = d.zmms → Inv (e + 1) d'.dmem → d'.df = d.df → At 204 d' Q) →
      At 194 d Q := by
  intro k
  induction k with
  | zero =>
    intro i d hi hrsi hrdi hr8 hr9 hr11 hinv hK
    simp only [Nat.add_zero] at hi
    subst hi
    obtain ⟨hl, u, hu, hinv'⟩ := hstep i d.dmem (Nat.le_refl _) hinv
    refine At.seq (blk_add1 d LAB i (v i) (hv i) hrdi hr9 hl) ?_
    intro d1 hr1 hz1 hm1 hdf1
    refine At.seq (blk_shr199 d1 9223372036854775808#64 (v i) (by rw [hr1]) (by rw [hr1]; exact hr8)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine At.seq (blk_add2 d2 WS (bit (v i)) u (v i / 64) i i (by omega) (by omega)
      (by rw [hr2, hr1]; exact hrsi) (by rw [hr2, hr1]) (by rw [hr2]; try rfl) (by rw [hr2, hr1]; exact hr9)
      (by rw [hr2, hr1]; exact hr11) (by rw [hm2, hm1]; exact hu)) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [if_neg (by omega)]
    refine hK d3 ?_ (hz3.trans (hz2.trans hz1)) (by rw [hm3, hm2, hm1]; exact hinv')
      (hdf3.trans (hdf2.trans hdf1))
    rw [hr3, hr2, hr1]; try rfl
  | succ k ih =>
    intro i d hi hrsi hrdi hr8 hr9 hr11 hinv hK
    obtain ⟨hl, u, hu, hinv'⟩ := hstep i d.dmem (by omega) hinv
    refine At.seq (blk_add1 d LAB i (v i) (hv i) hrdi hr9 hl) ?_
    intro d1 hr1 hz1 hm1 hdf1
    refine At.seq (blk_shr199 d1 9223372036854775808#64 (v i) (by rw [hr1]) (by rw [hr1]; exact hr8)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine At.seq (blk_add2 d2 WS (bit (v i)) u (v i / 64) i e (by omega) (by omega)
      (by rw [hr2, hr1]; exact hrsi) (by rw [hr2, hr1]) (by rw [hr2]; try rfl) (by rw [hr2, hr1]; exact hr9)
      (by rw [hr2, hr1]; exact hr11) (by rw [hm2, hm1]; exact hu)) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [if_pos (by omega)]
    refine ih (i + 1) d3 (by omega) (by rw [hr3, hr2, hr1]; exact hrsi) (by rw [hr3, hr2, hr1]; exact hrdi)
      (by rw [hr3, hr2, hr1]; exact hr8) (by rw [hr3]) (by rw [hr3, hr2, hr1]; exact hr11)
      (by rw [hm3, hm2, hm1]; exact hinv') ?_
    intro d' hr' hz' hm' hdf'
    exact hK d' (by rw [hr', hr3, hr2, hr1]) (hz'.trans (hz3.trans (hz2.trans hz1))) hm'
      (hdf'.trans (hdf3.trans (hdf2.trans hdf1)))

/-- The masked word sequence of the first scan: word `h / 64` masked by `BITMASK(SETBT(h))`. -/
def scanWords (act : Nat → BitVec 64) (h : Nat) (k : Nat) : BitVec 64 :=
  if k = h / 64 then act k &&& (bit h - 1) else act k

/-- The splitter search, instructions 110-144: from 110 with `hint = h` to `R18` (145) with
    `rcx = split1`, in three ways (the hint is in `active`; the first scan finds word `j`;
    the second scan finds word `j`), or to `R17` (238) if `active` is empty. -/
theorem search (d : MachineData) (A ACT : BitVec 64) (m h : Nat) (hm : m < 2 ^ 31) (hh : h < 2 ^ 31)
    (hhm : h < 64 * m)
    (act : Nat → BitVec 64) (Q : MachineState → Prop)
    (hrbx : d.regs.rbx.toBitVec = A) (hr12 : d.regs.r12.toBitVec = BitVec.ofNat 64 h)
    (hr14 : d.regs.r14.toBitVec = ACT)
    (h76 : Mem.loadInt d.dmem (A + 76#64) 4 = some ((BitVec.ofNat 32 m).toNat : Int))
    (hld : ∀ k, k < m → Mem.loadInt d.dmem (ACT + BitVec.ofNat 64 (8 * k)) 8 = some ((act k).toNat : Int))
    (hHit : act (h / 64) &&& bit h ≠ 0 →
      ∀ d' : MachineData, d'.regs = { d.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 h), rdx := .ofBitVec (BitVec.ofNat 64 (h / 64)),
          rsi := .ofBitVec (act (h / 64)), rax := .ofBitVec (bit h) } →
        d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df → At 145 d' Q)
    (hScan : act (h / 64) &&& bit h = 0 → ∀ j, h / 64 ≤ j → j < m →
      (∀ i, h / 64 ≤ i → i < j → scanWords act h i = 0) → scanWords act h j ≠ 0 →
      ∀ d' : MachineData, d'.regs = { d.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 (64 * j + (scanWords act h j).clz.toNat)),
          rdx := .ofBitVec (BitVec.ofNat 64 (64 * j)), rsi := .ofBitVec (scanWords act h j),
          rax := .ofBitVec (bit h - 1), r8 := .ofBitVec (BitVec.ofNat 64 m) } →
        d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df → At 145 d' Q)
    (hWrap : act (h / 64) &&& bit h = 0 → (∀ i, h / 64 ≤ i → i < m → scanWords act h i = 0) →
      ∀ j, j < m → (∀ i, i < j → act i = 0) → act j ≠ 0 →
      ∀ d' : MachineData, d'.regs = { d.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 (64 * j + (act j).clz.toNat)),
          rdx := .ofBitVec (BitVec.ofNat 64 (64 * j)), rsi := .ofBitVec (act j),
          rax := .ofBitVec (bit h - 1), r8 := .ofBitVec (BitVec.ofNat 64 m) } →
        d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df → At 145 d' Q)
    (hEmpty : act (h / 64) &&& bit h = 0 → (∀ i, h / 64 ≤ i → i < m → scanWords act h i = 0) →
      (∀ i, i < m → act i = 0) →
      ∀ d' : MachineData, d'.regs = { d.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 h), rdx := .ofBitVec (BitVec.ofNat 64 m), rsi := .ofBitVec 0#64,
          rax := .ofBitVec (bit h - 1), r8 := .ofBitVec (BitVec.ofNat 64 m) } →
        d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df → At 238 d' Q) :
    At 110 d Q := by
  have hw : h / 64 < m := by omega
  refine At.seq (blk_hint d ACT (act (h / 64)) h (by omega) hr12 hr14 (hld _ hw)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  refine At.seq (blk_shr115 d1 9223372036854775808#64 h (by rw [hr1]) (by rw [hr1])) ?_
  intro d2 hr2 hz2 hm2 hdf2
  refine At.seq (blk_isel d2 (act (h / 64)) (bit h) (by rw [hr2, hr1]) (by rw [hr2]; rfl)) ?_
  intro d3 hr3 hz3 hm3 hdf3
  by_cases hb : act (h / 64) &&& bit h = 0
  · rw [if_pos hb]
    refine At.seq (blk_mask d3 A (act (h / 64)) (bit h) m hm (by rw [hr3, hr2, hr1]; exact hrbx)
      (by rw [hr3, hr2, hr1]) (by rw [hr3, hr2]; rfl) (by rw [hm3, hm2, hm1]; exact h76)) ?_
    intro d4 hr4 hz4 hm4 hdf4
    have e4 : d4.dmem = d.dmem := hm4.trans (hm3.trans (hm2.trans hm1))
    have z4 : d4.zmms = d.zmms := hz4.trans (hz3.trans (hz2.trans hz1))
    have f4 : d4.df = d.df := hdf4.trans (hdf3.trans (hdf2.trans hdf1))
    refine loop_s1 ACT m hm (scanWords act h) Q (m - h / 64 - 1) (h / 64) d4 (by omega)
      (by rw [hr4, hr3, hr2, hr1]) (by rw [hr4]; simp [scanWords]) (by rw [hr4]) (by rw [hr4, hr3, hr2, hr1]; exact hr14)
      (fun j h1 h2 => by rw [e4, show scanWords act h j = act j by simp [scanWords]; omega]; exact hld j h2) ?_ ?_
    · intro j h1 h2 hz hj d5 hr5 hz5 hm5 hdf5
      refine At.seq (blk_bit d5 (scanWords act h j) j (by omega) hj (by rw [hr5]) (by rw [hr5])) ?_
      intro d6 hr6 hz6 hm6 hdf6
      exact hScan hb j h1 h2 hz hj d6 (by rw [hr6, hr5, hr4, hr3, hr2, hr1]) (hz6.trans (hz5.trans z4))
        (hm6.trans (hm5.trans e4)) (hdf6.trans (hdf5.trans f4))
    · intro hz d5 hr5 hz5 hm5 hdf5
      have h0 : Mem.loadInt d5.dmem ACT 8 = some ((act 0).toNat : Int) := by
        rw [hm5, e4]; simpa using hld 0 (by omega)
      refine At.seq (blk_wrap d5 ACT (act 0) (by rw [hr5, hr4, hr3, hr2, hr1]; exact hr14) h0) ?_
      intro d6 hr6 hz6 hm6 hdf6
      have e6 : d6.dmem = d.dmem := hm6.trans (hm5.trans e4)
      have z6 : d6.zmms = d.zmms := hz6.trans (hz5.trans z4)
      have f6 : d6.df = d.df := hdf6.trans (hdf5.trans f4)
      refine loop_s2 ACT m hm act Q (m - 1) 0 d6 (by omega) (by rw [hr6]) (by rw [hr6])
        (by rw [hr6, hr5, hr4]) (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; exact hr14)
        (fun j h1 h2 => by rw [e6]; exact hld j h2) ?_ ?_
      · intro j _ h2 hz' hj d7 hr7 hz7 hm7 hdf7
        refine At.seq (blk_bit d7 (act j) j (by omega) hj (by rw [hr7]) (by rw [hr7])) ?_
        intro d8 hr8 hz8 hm8 hdf8
        exact hWrap hb hz j h2 (fun i i2 => hz' i (Nat.zero_le _) i2) hj d8
          (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]) (hz8.trans (hz7.trans z6))
          (hm8.trans (hm7.trans e6)) (hdf8.trans (hdf7.trans f6))
      · intro hz' d7 hr7 hz7 hm7 hdf7
        exact hEmpty hb hz (fun i i2 => hz' i (Nat.zero_le _) i2) d7
          (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]) (hz7.trans z6) (hm7.trans e6) (hdf7.trans f6)
  · rw [if_neg hb]
    exact hHit hb d3 (by rw [hr3, hr2, hr1]; rfl) (hz3.trans (hz2.trans hz1)) (hm3.trans (hm2.trans hm1))
      (hdf3.trans (hdf2.trans hdf1))

theorem ofNat_mul8 (n : Nat) : BitVec.ofNat 64 n * 8#64 = BitVec.ofNat 64 (8 * n) := by
  rw [show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- Instructions 145-166: `DELELEMENT(active, split1)`, the `split2` scan, `MASH`: from `R18` (145)
    with `rcx = split1 = c` to 167 (`split2 = c`, a trivial cell) or `R25` (177). `ptn[c + k] ≤ level`
    bounds the scan. -/
theorem seg_split (d : MachineData) (A ACT PTN u : BitVec 64) (lv : BitVec 32) (p : Nat → BitVec 32)
    (c k L : Nat) (hck : 2 * c + k < 2 ^ 31) (hL : L < 2 ^ 63) (Q : MachineState → Prop)
    (hrbx : d.regs.rbx.toBitVec = A) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr14 : d.regs.r14.toBitVec = ACT) (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 L)
    (hu : Mem.loadInt d.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (u.toNat : Int))
    (h16 : Mem.loadInt (Mem.storeInt d.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 (u &&& ~~~bit c).toInt)
      (A + 16#64) 8 = some (PTN.toNat : Int))
    (h72 : Mem.loadInt (Mem.storeInt d.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 (u &&& ~~~bit c).toInt)
      (A + 72#64) 4 = some (lv.toNat : Int))
    (hp : ∀ i, c ≤ i → i ≤ c + k →
      Mem.loadInt (Mem.storeInt d.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 (u &&& ~~~bit c).toInt)
        (PTN + BitVec.ofNat 64 (4 * i)) 4 = some ((p i).toNat : Int))
    (hend : (p (c + k)).toInt ≤ lv.toInt)
    (hK : ∀ e, c ≤ e → e ≤ c + k → (∀ i, c ≤ i → i < e → lv.toInt < (p i).toInt) → (p e).toInt ≤ lv.toInt →
      ∀ d' : MachineData, d'.regs = { d.regs with
          rdx := .ofBitVec (BitVec.ofNat 64 e), rax := .ofBitVec (BitVec.ofNat 64 (c + e)),
          rbp := .ofBitVec (BitVec.ofNat 64 (mash L (c + e))), rsi := .ofBitVec PTN,
          rdi := .ofBitVec (lv.setWidth 64) } →
        d'.zmms = d.zmms →
        d'.dmem = Mem.storeInt d.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 (u &&& ~~~bit c).toInt →
        d'.df = d.df → At (if e = c then 167 else 177) d' Q) :
    At 145 d Q := by
  refine At.seq (blk_del1 d c (by omega) hrcx) ?_
  intro d1 hr1 hz1 hm1 hdf1
  refine At.seq (blk_shr149 d1 9223372036854775808#64 c (by rw [hr1]; exact hrcx) (by rw [hr1])) ?_
  intro d2 hr2 hz2 hm2 hdf2
  refine At.seq (blk_del2 d2 A ACT (ACT + BitVec.ofNat 64 (8 * (c / 64))) (bit c) u PTN lv
    (by rw [hr2, hr1]; exact hrbx) (by rw [hr2, hr1]; exact hr14) (by rw [hr2]; rfl)
    (by rw [hr2, hr1]; exact congrArg _ (ofNat_mul8 _)) (by rw [hm2, hm1]; exact hu)
    (by rw [hm2, hm1]; exact h16) (by rw [hm2, hm1]; exact h72)) ?_
  intro d3 hr3 hz3 hm3 hdf3
  rw [hm2, hm1] at hm3
  refine loop_sp PTN lv p Q k c d3 (by omega) (by rw [hr3]) (by rw [hr3, hr2, hr1]; exact hrcx) (by rw [hr3])
    (fun i h1 h2 => by rw [hm3]; exact hp i h1 h2) hend ?_
  intro e h1 h2 hlt he d4 hr4 hz4 hm4 hdf4
  refine At.seq (blk_mash d4 c e L (by omega) hL (by rw [hr4, hr3, hr2, hr1]; exact hrcx) (by rw [hr4])
    (by rw [hr4, hr3, hr2, hr1]; exact hrbp)) ?_
  intro d5 hr5 hz5 hm5 hdf5
  refine hK e h1 h2 hlt he d5 ?_ (hz5.trans (hz4.trans (hz3.trans (hz2.trans hz1))))
    (by rw [hm5, hm4, hm3]) (hdf5.trans (hdf4.trans (hdf3.trans (hdf2.trans hdf1))))
  rw [hr5, hr4, hr3, hr2, hr1]

end NautyVerified.Hybrid.RcAsm
