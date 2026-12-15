import RcBlocksA
import NautyVerified.Word.Repr

/-!
# Loops of `refine_core`: the zeroing loops

`count`, `workperm` zeroed as 16-byte blocks (`zb2`, instructions 21-27), then the words left
(`zw2`, 32-38); `bucket` as 16-byte blocks (`zb1`, 49-54), then the words left (`zw1`, 58-63).
`zero_blocks`: the memory is the one the word loops alone would leave (`pMem2`). Stated against the asm-level memory (the `RefineCore` model was not frozen
when these were written).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-- Words `k .. k + j` of `C` and of `W` zeroed, in the loop's order. -/
def zw2 (C W : BitVec 64) : DataMem → Nat → Nat → DataMem
  | m, _, 0 => m
  | m, k, j + 1 => zw2 C W (Mem.storeInt (Mem.storeInt m (C + BitVec.ofNat 64 (8 * k)) 8 0)
      (W + BitVec.ofNat 64 (8 * k)) 8 0) (k + 1) j

/-- Words `k .. k + j` of `B` zeroed. -/
def zw1 (B : BitVec 64) : DataMem → Nat → Nat → DataMem
  | m, _, 0 => m
  | m, k, j + 1 => zw1 B (Mem.storeInt m (B + BitVec.ofNat 64 (8 * k)) 8 0) (k + 1) j

/-- 16-byte blocks `k .. k + j` of `C` and of `W` zeroed, in the loop's order. -/
def zb2 (C W : BitVec 64) : DataMem → Nat → Nat → DataMem
  | m, _, 0 => m
  | m, k, j + 1 => zb2 C W (Mem.storeInt (Mem.storeInt m (C + BitVec.ofNat 64 (16 * k)) 16 0)
      (W + BitVec.ofNat 64 (16 * k)) 16 0) (k + 1) j

/-- 16-byte blocks `k .. k + j` of `B` zeroed. -/
def zb1 (B : BitVec 64) : DataMem → Nat → Nat → DataMem
  | m, _, 0 => m
  | m, k, j + 1 => zb1 B (Mem.storeInt m (B + BitVec.ofNat 64 (16 * k)) 16 0) (k + 1) j

variable [Kraken.WellFormedLayout rc]

omit [Kraken.WellFormedLayout rc] in
theorem regs_rcx (r : Reg64s) (k : Nat) (h : r.rcx.toBitVec = BitVec.ofNat 64 k) :
    { r with rcx := .ofBitVec (BitVec.ofNat 64 k) } = r := by
  cases r; simp only at h ⊢; rw [← h]

/-- The loop `.Lz1`/`.Lz1t` from `rcx = k` to `r8 = h = k + j`. -/
theorem loop_z1 (CNT WP : BitVec 64) (h : Nat) (hh : h < 2 ^ 62) :
    ∀ (j k : Nat) (s : MachineData), k + j = h →
    s.regs.rdi.toBitVec = CNT → s.regs.rsi.toBitVec = WP → s.regs.rcx.toBitVec = BitVec.ofNat 64 k →
    s.regs.r8.toBitVec = BitVec.ofNat 64 h → s.regs.rax.toBitVec = 0 →
    (∀ i, k ≤ i → i < h → (Mem.loadInt s.dmem (CNT + BitVec.ofNat 64 (8 * i)) 8).isSome ∧
      (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (8 * i)) 8).isSome) →
    At 36 s (Post 39 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 h) } s.zmms (zw2 CNT WP s.dmem k j) s.df)
  | 0, k, s, hkj, hrdi, hrsi, hrcx, hr8, hrax, hm => by
    have e : k = h := by omega
    subst e
    have := blk_z1t s k k (by omega) hh hrcx hr8
    simp only [Nat.lt_irrefl, ↓reduceIte] at this
    rw [regs_rcx _ _ hrcx]
    exact this
  | j + 1, k, s, hkj, hrdi, hrsi, hrcx, hr8, hrax, hm => by
    have h1 := blk_z1t s k h (by omega) hh hrcx hr8
    rw [if_pos (by omega)] at h1
    refine At.seq h1 fun d hr hz hmem hdf => ?_
    have h2 := blk_z1 d CNT WP k (by omega) (by rw [hr]; exact hrdi) (by rw [hr]; exact hrsi)
      (by rw [hr]; exact hrcx) (by rw [hr]; exact hrax) (by rw [hmem]; exact (hm k (Nat.le_refl _) (by omega)).1)
      (by rw [hmem]; exact (hm k (Nat.le_refl _) (by omega)).2)
    refine At.seq h2 fun e er ez emem edf => ?_
    have h3 := loop_z1 CNT WP h hh j (k + 1) e (by omega) (by rw [er, hr]; exact hrdi)
      (by rw [er, hr]; exact hrsi) (by rw [er]) (by rw [er, hr]; exact hr8) (by rw [er, hr]; exact hrax)
      (fun i hi1 hi2 => by
        rw [emem, hmem]
        exact ⟨mapped_store (mapped_store (hm i (by omega) hi2).1 _ _ _) _ _ _,
          mapped_store (mapped_store (hm i (by omega) hi2).2 _ _ _) _ _ _⟩)
    rw [emem, hmem, er, hr, ez, hz, edf, hdf] at h3
    simpa [zw2] using h3

/-- The loop `.Lz2`/`.Lz2t` from `rcx = k` to `r8 = h = k + j`. -/
theorem loop_z2 (BK : BitVec 64) (h : Nat) (hh : h < 2 ^ 62) :
    ∀ (j k : Nat) (s : MachineData), k + j = h →
    s.regs.rdx.toBitVec = BK → s.regs.rcx.toBitVec = BitVec.ofNat 64 k →
    s.regs.r8.toBitVec = BitVec.ofNat 64 h → s.regs.rax.toBitVec = 0 →
    (∀ i, k ≤ i → i < h → (Mem.loadInt s.dmem (BK + BitVec.ofNat 64 (8 * i)) 8).isSome) →
    At 61 s (Post 64 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 h) } s.zmms (zw1 BK s.dmem k j) s.df)
  | 0, k, s, hkj, hrdx, hrcx, hr8, hrax, hm => by
    have e : k = h := by omega
    subst e
    have := blk_z2t s k k (by omega) hh hrcx hr8
    simp only [Nat.lt_irrefl, ↓reduceIte] at this
    rw [regs_rcx _ _ hrcx]
    exact this
  | j + 1, k, s, hkj, hrdx, hrcx, hr8, hrax, hm => by
    have h1 := blk_z2t s k h (by omega) hh hrcx hr8
    rw [if_pos (by omega)] at h1
    refine At.seq h1 fun d hr hz hmem hdf => ?_
    have h2 := blk_z2 d BK k (by omega) (by rw [hr]; exact hrdx)
      (by rw [hr]; exact hrcx) (by rw [hr]; exact hrax) (by rw [hmem]; exact hm k (Nat.le_refl _) (by omega))
    refine At.seq h2 fun e er ez emem edf => ?_
    have h3 := loop_z2 BK h hh j (k + 1) e (by omega) (by rw [er, hr]; exact hrdx)
      (by rw [er]) (by rw [er, hr]; exact hr8) (by rw [er, hr]; exact hrax)
      (fun i hi1 hi2 => by
        rw [emem, hmem]
        exact mapped_store (hm i (by omega) hi2) _ _ _)
    rw [emem, hmem, er, hr, ez, hz, edf, hdf] at h3
    simpa [zw1] using h3

/-- The block loop `.Ly1`/`.Ly1t` from `rcx = 16 k` to `r8 = 16 h`, `h = k + j`. -/
theorem loop_y1 (CNT WP : BitVec 64) (h : Nat) (hh : 16 * h + 16 < 2 ^ 62) :
    ∀ (j k : Nat) (s : MachineData), k + j = h →
    s.regs.rdi.toBitVec = CNT → s.regs.rsi.toBitVec = WP → s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * k) →
    s.regs.r8.toBitVec = BitVec.ofNat 64 (16 * h) → s.zmms.zmm0 = 0#512 →
    (∀ i, k ≤ i → i < h → (Mem.loadInt s.dmem (CNT + BitVec.ofNat 64 (16 * i)) 16).isSome ∧
      (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (16 * i)) 16).isSome) →
    At 25 s (Post 28 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (16 * h)) } s.zmms (zb2 CNT WP s.dmem k j) s.df)
  | 0, k, s, hkj, hrdi, hrsi, hrcx, hr8, hz0, hm => by
    have e : k = h := by omega
    subst e
    have := blk_y1t s (16 * k) (16 * k) (by omega) (by omega) hrcx hr8
    simp only [Nat.lt_irrefl, ↓reduceIte] at this
    rw [regs_rcx _ _ hrcx]
    exact this
  | j + 1, k, s, hkj, hrdi, hrsi, hrcx, hr8, hz0, hm => by
    have h1 := blk_y1t s (16 * k) (16 * h) (by omega) (by omega) hrcx hr8
    rw [if_pos (by omega)] at h1
    refine At.seq h1 fun d hr hz hmem hdf => ?_
    have h2 := blk_y1 d CNT WP (16 * k) (by omega) (by rw [hr]; exact hrdi) (by rw [hr]; exact hrsi)
      (by rw [hr]; exact hrcx) (by rw [hz]; exact hz0) (by rw [hmem]; exact (hm k (Nat.le_refl _) (by omega)).1)
      (by rw [hmem]; exact (hm k (Nat.le_refl _) (by omega)).2)
    rw [show 16 * k + 16 = 16 * (k + 1) by omega] at h2
    refine At.seq h2 fun e er ez emem edf => ?_
    have h3 := loop_y1 CNT WP h hh j (k + 1) e (by omega) (by rw [er, hr]; exact hrdi)
      (by rw [er, hr]; exact hrsi) (by rw [er]) (by rw [er, hr]; exact hr8) (by rw [ez, hz]; exact hz0)
      (fun i hi1 hi2 => by
        rw [emem, hmem]
        exact ⟨mapped_store (mapped_store (hm i (by omega) hi2).1 _ _ _) _ _ _,
          mapped_store (mapped_store (hm i (by omega) hi2).2 _ _ _) _ _ _⟩)
    rw [emem, hmem, er, hr, ez, hz, edf, hdf] at h3
    simpa [zb2] using h3

/-- The block loop `.Ly2`/`.Ly2t` from `rcx = 16 k` to `r8 = 16 h`, `h = k + j`. -/
theorem loop_y2 (BK : BitVec 64) (h : Nat) (hh : 16 * h + 16 < 2 ^ 62) :
    ∀ (j k : Nat) (s : MachineData), k + j = h →
    s.regs.rdx.toBitVec = BK → s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * k) →
    s.regs.r8.toBitVec = BitVec.ofNat 64 (16 * h) → s.zmms.zmm0 = 0#512 →
    (∀ i, k ≤ i → i < h → (Mem.loadInt s.dmem (BK + BitVec.ofNat 64 (16 * i)) 16).isSome) →
    At 52 s (Post 55 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (16 * h)) } s.zmms (zb1 BK s.dmem k j) s.df)
  | 0, k, s, hkj, hrdx, hrcx, hr8, hz0, hm => by
    have e : k = h := by omega
    subst e
    have := blk_y2t s (16 * k) (16 * k) (by omega) (by omega) hrcx hr8
    simp only [Nat.lt_irrefl, ↓reduceIte] at this
    rw [regs_rcx _ _ hrcx]
    exact this
  | j + 1, k, s, hkj, hrdx, hrcx, hr8, hz0, hm => by
    have h1 := blk_y2t s (16 * k) (16 * h) (by omega) (by omega) hrcx hr8
    rw [if_pos (by omega)] at h1
    refine At.seq h1 fun d hr hz hmem hdf => ?_
    have h2 := blk_y2 d BK (16 * k) (by omega) (by rw [hr]; exact hrdx)
      (by rw [hr]; exact hrcx) (by rw [hz]; exact hz0) (by rw [hmem]; exact hm k (Nat.le_refl _) (by omega))
    rw [show 16 * k + 16 = 16 * (k + 1) by omega] at h2
    refine At.seq h2 fun e er ez emem edf => ?_
    have h3 := loop_y2 BK h hh j (k + 1) e (by omega) (by rw [er, hr]; exact hrdx)
      (by rw [er]) (by rw [er, hr]; exact hr8) (by rw [ez, hz]; exact hz0)
      (fun i hi1 hi2 => by
        rw [emem, hmem]
        exact mapped_store (hm i (by omega) hi2) _ _ _)
    rw [emem, hmem, er, hr, ez, hz, edf, hdf] at h3
    simpa [zb1] using h3

/-! ## The cell scan

`ptn` is read as `int`s `ptn i` (`BitVec.ofInt 32 (ptn i)` in memory), `level` as `lv`; the
cell ends are `RefineCells.cellEnd`, as in the `RefineCore` model's `scan`. `scanMem` is
the memory the scan leaves: `posp[cell1] = cell2` for each cell, and for each nonsingleton
cell after cell 0 `count[cell1] = n`, `count[prev] = cell1`. -/

open NautyVerified.RefineCells (cellEnd)

omit [Kraken.WellFormedLayout rc] in
/-- With `ptn (n-1) ≤ level`, the scan from `c < n` stops at a cell end `e < n`. -/
theorem cellEnd_spec (ptn : Nat → Int) (lv : Int) (n : Nat) (hlast : ptn (n - 1) ≤ lv) :
    ∀ j c, c < n → n - c = j →
      c ≤ cellEnd ptn lv j c ∧ cellEnd ptn lv j c < n ∧ ptn (cellEnd ptn lv j c) ≤ lv ∧
      ∀ i, c ≤ i → i < cellEnd ptn lv j c → lv < ptn i
  | 0, c, hc, hj => by omega
  | j + 1, c, hc, hj => by
    simp only [cellEnd]
    by_cases hp : ptn c > lv
    · rw [if_pos hp]
      have hc1 : c + 1 < n := by
        apply Classical.byContradiction; intro h
        have : c = n - 1 := by omega
        subst this; omega
      obtain ⟨a, b, d, e⟩ := cellEnd_spec ptn lv n hlast j (c + 1) hc1 (by omega)
      refine ⟨by omega, b, d, fun i hi1 hi2 => ?_⟩
      by_cases hi : i = c
      · subst hi; exact hp
      · exact e i (by omega) hi2
    · rw [if_neg hp]
      exact ⟨Nat.le_refl _, hc, by omega, fun i hi1 hi2 => by omega⟩

/-- The memory after the cell scan with at most `k` cells left. -/
def scanMem (CNT PP : BitVec 64) (ptn : Nat → Int) (lv : Int) (n : Nat) :
    Nat → Nat → Nat → DataMem → DataMem
  | 0, _, _, m => m
  | k + 1, c1, pv, m =>
    if c1 < n then
      let c2 := cellEnd ptn lv (n - c1) c1
      let m := Mem.storeInt m (PP + BitVec.ofNat 64 (4 * c1)) 4 (BitVec.ofNat 32 c2).toInt
      if c2 = c1 ∨ c1 = 0 then scanMem CNT PP ptn lv n k (c2 + 1) pv m
      else scanMem CNT PP ptn lv n k (c2 + 1) c1
        (Mem.storeInt (Mem.storeInt m (CNT + BitVec.ofNat 64 (4 * c1)) 4 (BitVec.ofNat 32 n).toInt)
          (CNT + BitVec.ofNat 64 (4 * pv)) 4 (BitVec.ofNat 32 c1).toInt)
    else m

omit [Kraken.WellFormedLayout rc] in
/-- A load in one region misses a store in a region apart from it. -/
theorem load_miss_region (m : DataMem) (B1 B2 : BitVec 64) (L1 L2 o1 o2 n k : Nat) (v : Int)
    (hap : ∀ x, Inside B1 L1 x → ¬ Inside B2 L2 x) (h1 : o1 + n ≤ L1) (h2 : o2 + k ≤ L2)
    (hL1 : L1 < 2 ^ 63) (hL2 : L2 < 2 ^ 63) :
    Mem.loadInt (Mem.storeInt m (B2 + BitVec.ofNat 64 o2) k v) (B1 + BitVec.ofNat 64 o1) n =
      Mem.loadInt m (B1 + BitVec.ofNat 64 o1) n := by
  apply load_store_apart _ _ _ _ _ _ (by omega)
  intro j hj
  apply Classical.byContradiction
  intro hlt
  generalize hd : (B1 + BitVec.ofNat 64 o1 + BitVec.ofNat 64 j - (B2 + BitVec.ofNat 64 o2)).toNat = d at hlt
  apply hap (B1 + BitVec.ofNat 64 o1 + BitVec.ofNat 64 j)
  · unfold Inside
    rw [show B1 + BitVec.ofNat 64 o1 + BitVec.ofNat 64 j - B1 = BitVec.ofNat 64 (o1 + j) by
      rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold Inside
    have e : B1 + BitVec.ofNat 64 o1 + BitVec.ofNat 64 j - B2 =
        (B1 + BitVec.ofNat 64 o1 + BitVec.ofNat 64 j - (B2 + BitVec.ofNat 64 o2)) + BitVec.ofNat 64 o2 := by
      bv_omega
    rw [e, BitVec.toNat_add, hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o2 < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The facts the scan keeps: `ptn` loads, `count` and `posp` mapped, regions apart. -/
structure ScanOk (m : DataMem) (CNT PP PT : BitVec 64) (ptn : Nat → Int) (n : Nat) : Prop where
  ptn : ∀ i < n, Mem.loadInt m (PT + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (ptn i)).toNat : Int)
  cnt : ∀ i < n, (Mem.loadInt m (CNT + BitVec.ofNat 64 (4 * i)) 4).isSome
  posp : ∀ i < n, (Mem.loadInt m (PP + BitVec.ofNat 64 (4 * i)) 4).isSome
  apC : ∀ x, Inside PT (4 * n) x → ¬ Inside CNT (4 * n) x
  apP : ∀ x, Inside PT (4 * n) x → ¬ Inside PP (4 * n) x
  n_lt : n < 2 ^ 31

omit [Kraken.WellFormedLayout rc] in
theorem ScanOk.storeC {m : DataMem} {CNT PP PT : BitVec 64} {ptn : Nat → Int} {n : Nat}
    (h : ScanOk m CNT PP PT ptn n) (j : Nat) (hj : j < n) (v : Int) :
    ScanOk (Mem.storeInt m (CNT + BitVec.ofNat 64 (4 * j)) 4 v) CNT PP PT ptn n :=
  { ptn := fun i hi => by
      rw [load_miss_region _ _ _ (4 * n) (4 * n) _ _ _ _ _ h.apC (by omega) (by omega)
        (by have := h.n_lt; omega) (by have := h.n_lt; omega)]
      exact h.ptn i hi
    cnt := fun i hi => mapped_store (h.cnt i hi) _ _ _
    posp := fun i hi => mapped_store (h.posp i hi) _ _ _
    apC := h.apC, apP := h.apP, n_lt := h.n_lt }

omit [Kraken.WellFormedLayout rc] in
theorem ScanOk.storeP {m : DataMem} {CNT PP PT : BitVec 64} {ptn : Nat → Int} {n : Nat}
    (h : ScanOk m CNT PP PT ptn n) (j : Nat) (hj : j < n) (v : Int) :
    ScanOk (Mem.storeInt m (PP + BitVec.ofNat 64 (4 * j)) 4 v) CNT PP PT ptn n :=
  { ptn := fun i hi => by
      rw [load_miss_region _ _ _ (4 * n) (4 * n) _ _ _ _ _ h.apP (by omega) (by omega)
        (by have := h.n_lt; omega) (by have := h.n_lt; omega)]
      exact h.ptn i hi
    cnt := fun i hi => mapped_store (h.cnt i hi) _ _ _
    posp := fun i hi => mapped_store (h.posp i hi) _ _ _
    apC := h.apC, apP := h.apP, n_lt := h.n_lt }

omit [Kraken.WellFormedLayout rc] in
theorem toInt_ofInt32' (c : Int) (h : NautyVerified.Word.InInt c) : (BitVec.ofInt 32 c).toInt = c :=
  toInt_ofInt32 c (by unfold NautyVerified.Word.InInt at h; omega) (by unfold NautyVerified.Word.InInt at h; omega)

/-- The inner loop `.Lc2` (instructions 110-113) from `cell2 = c` with `ptn[c] > level`: it stops
    at the cell end `c + j + 1`. -/
theorem loop_c2 (PT : BitVec 64) (ptn : Nat → Int) (lv : Int) (hlv : NautyVerified.Word.InInt lv)
    (hptn : ∀ i, NautyVerified.Word.InInt (ptn i)) :
    ∀ (j c : Nat) (s : MachineData), c + j + 1 < 2 ^ 31 →
    s.regs.r8.toBitVec = PT → s.regs.rax.toBitVec = BitVec.ofNat 64 c →
    s.regs.r9.toBitVec = (BitVec.ofInt 32 lv).setWidth 64 →
    (∀ i, c < i → i ≤ c + j + 1 →
      Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (ptn i)).toNat : Int)) →
    (∀ i, c < i → i ≤ c + j → lv < ptn i) → ptn (c + j + 1) ≤ lv →
    At 110 s (Post 114 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (c + j + 1)) } s.zmms s.dmem s.df)
  | 0, c, s, hb, hr8, hrax, hr9, hld, hgt, hle => by
    have h1 := blk_n2 s PT (BitVec.ofInt 32 lv) (BitVec.ofInt 32 (ptn (c + 1))) c (by omega) hr8 hrax hr9
      (hld (c + 1) (by omega) (by omega))
    rw [toInt_ofInt32' _ (hptn _), toInt_ofInt32' _ hlv, if_neg (by simpa using hle)] at h1
    exact h1
  | j + 1, c, s, hb, hr8, hrax, hr9, hld, hgt, hle => by
    have h1 := blk_n2 s PT (BitVec.ofInt 32 lv) (BitVec.ofInt 32 (ptn (c + 1))) c (by omega) hr8 hrax hr9
      (hld (c + 1) (by omega) (by omega))
    rw [toInt_ofInt32' _ (hptn _), toInt_ofInt32' _ hlv, if_pos (hgt (c + 1) (by omega) (by omega))] at h1
    refine At.seq h1 fun d hr hz hm hdf => ?_
    have h2 := loop_c2 PT ptn lv hlv hptn j (c + 1) d (by omega) (by rw [hr]; exact hr8) (by rw [hr])
      (by rw [hr]; exact hr9) (fun i hi1 hi2 => by rw [hm]; exact hld i (by omega) (by omega))
      (fun i hi1 hi2 => hgt i (by omega) (by omega)) (by rw [show c + 1 + j + 1 = c + (j + 1) + 1 by omega]; exact hle)
    rw [hr, hz, hm, hdf, show c + 1 + j + 1 = c + (j + 1) + 1 by omega] at h2
    exact h2

/-- The scan's registers: `cell1` (`rcx`), `prev` (`r10`), `n`, `count`, `posp`, `ptn`, `level`, `n - 3`. -/
structure SR (s : MachineData) (CNT PP PT : BitVec 64) (lv : Int) (n c1 pv : Nat) : Prop where
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c1
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 pv
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n
  rdi : s.regs.rdi.toBitVec = CNT
  rsi : s.regs.rsi.toBitVec = PP
  r8 : s.regs.r8.toBitVec = PT
  r9 : s.regs.r9.toBitVec = (BitVec.ofInt 32 lv).setWidth 64
  r11 : s.regs.r11.toBitVec = BitVec.ofInt 64 ((n : Int) - 3)

section
variable {CNT PP PT : BitVec 64} {lv : Int} {n c1 pv : Nat} {s d : MachineData}
omit [Kraken.WellFormedLayout rc]

theorem SR.ofEq (h : SR s CNT PP PT lv n c1 pv) (hd : d.regs = s.regs) : SR d CNT PP PT lv n c1 pv :=
  ⟨by rw [hd]; exact h.rcx, by rw [hd]; exact h.r10, by rw [hd]; exact h.r15, by rw [hd]; exact h.rdi,
    by rw [hd]; exact h.rsi, by rw [hd]; exact h.r8, by rw [hd]; exact h.r9, by rw [hd]; exact h.r11⟩

theorem SR.setRax (h : SR s CNT PP PT lv n c1 pv) (a : UInt64) (hd : d.regs = { s.regs with rax := a }) :
    SR d CNT PP PT lv n c1 pv :=
  ⟨by rw [hd]; exact h.rcx, by rw [hd]; exact h.r10, by rw [hd]; exact h.r15, by rw [hd]; exact h.rdi,
    by rw [hd]; exact h.rsi, by rw [hd]; exact h.r8, by rw [hd]; exact h.r9, by rw [hd]; exact h.r11⟩

theorem SR.setRcx (h : SR s CNT PP PT lv n c1 pv) (c : Nat)
    (hd : d.regs = { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 c) }) : SR d CNT PP PT lv n c pv :=
  ⟨by rw [hd], by rw [hd]; exact h.r10, by rw [hd]; exact h.r15, by rw [hd]; exact h.rdi,
    by rw [hd]; exact h.rsi, by rw [hd]; exact h.r8, by rw [hd]; exact h.r9, by rw [hd]; exact h.r11⟩

theorem SR.setNon (h : SR s CNT PP PT lv n c1 pv) (e : Nat)
    (hd : d.regs = { s.regs with
      rax := .ofBitVec (BitVec.ofNat 64 e), rcx := .ofBitVec (BitVec.ofNat 64 (e + 1)),
      r10 := (if c1 = 0 then s.regs.r10 else .ofBitVec (BitVec.ofNat 64 c1)) }) :
    SR d CNT PP PT lv n (e + 1) (if c1 = 0 then pv else c1) :=
  ⟨by rw [hd],
   by
    rw [hd]
    by_cases h0 : c1 = 0
    · simp only [h0, ↓reduceIte]; exact h.r10
    · simp only [h0, ↓reduceIte],
   by rw [hd]; exact h.r15, by rw [hd]; exact h.rdi,
    by rw [hd]; exact h.rsi, by rw [hd]; exact h.r8, by rw [hd]; exact h.r9, by rw [hd]; exact h.r11⟩

end

/-- What the scan's caller expects from the scan from `cell1 = c1`, `prev = pv` with at most `k`
    cells left in `s`: on at `.Lcdone` (123) with the memory `scanMem` and `rax`, `rcx`, `r10`
    as scratch. -/
def Kont (CNT PP : BitVec 64) (ptn : Nat → Int) (lv : Int) (n : Nat) (P : MachineState → Prop)
    (k c1 pv : Nat) (s : MachineData) : Prop :=
  ∀ d : MachineData, (∃ a c p : UInt64, d.regs = { s.regs with rax := a, rcx := c, r10 := p }) →
    d.zmms = s.zmms → d.dmem = scanMem CNT PP ptn lv n k c1 pv s.dmem → d.df = s.df → At 123 d P

theorem Kont.mono {CNT PP : BitVec 64} {ptn : Nat → Int} {lv : Int} {n : Nat} {P : MachineState → Prop}
    {k c1 pv : Nat} {s : MachineData} (h : Kont CNT PP ptn lv n P k c1 pv s) {d : MachineData} {k' c' pv' : Nat}
    (hd : ∃ a c p : UInt64, d.regs = { s.regs with rax := a, rcx := c, r10 := p }) (hz : d.zmms = s.zmms)
    (hf : d.df = s.df)
    (hm : scanMem CNT PP ptn lv n k' c' pv' d.dmem = scanMem CNT PP ptn lv n k c1 pv s.dmem) :
    Kont CNT PP ptn lv n P k' c' pv' d := by
  obtain ⟨a, c, p, hd⟩ := hd
  rintro d' ⟨a', c'', p', r'⟩ z' m' f'
  exact h d' ⟨a', c'', p', by rw [r', hd]⟩ (by rw [z', hz]) (by rw [m', hm]) (by rw [f', hf])

omit [Kraken.WellFormedLayout rc] in
theorem cellEnd_self (ptn : Nat → Int) (lv : Int) (n c : Nat) (hc : c < n) (hle : ptn c ≤ lv) :
    cellEnd ptn lv (n - c) c = c := by
  obtain ⟨j, hj⟩ : ∃ j, n - c = j + 1 := ⟨n - c - 1, by omega⟩
  rw [hj]; simp only [cellEnd]; rw [if_neg (by omega)]

omit [Kraken.WellFormedLayout rc] in
theorem scanMem_done (CNT PP : BitVec 64) (ptn : Nat → Int) (lv : Int) (n k c pv : Nat) (m : DataMem)
    (hc : n ≤ c) : scanMem CNT PP ptn lv n k c pv m = m := by
  cases k <;> simp only [scanMem, if_neg (show ¬ c < n by omega)]

omit [Kraken.WellFormedLayout rc] in
/-- A singleton cell: `posp[c] = c`. -/
theorem scanMem_single (CNT PP : BitVec 64) (ptn : Nat → Int) (lv : Int) (n k c pv : Nat) (m : DataMem)
    (hc : c < n) (hle : ptn c ≤ lv) :
    scanMem CNT PP ptn lv n (k + 1) c pv m =
      scanMem CNT PP ptn lv n k (c + 1) pv (Mem.storeInt m (PP + BitVec.ofNat 64 (4 * c)) 4 (BitVec.ofNat 32 c).toInt) := by
  simp only [scanMem, if_pos hc, cellEnd_self ptn lv n c hc hle, true_or, ↓reduceIte]

/-- The stores for a nonsingleton cell `[c, e]`: `posp[c] = e`, and after cell 0 `count[c] = n`,
    `count[prev] = c`. -/
def nonMem (CNT PP : BitVec 64) (n c pv e : Nat) (m : DataMem) : DataMem :=
  if c = 0 then Mem.storeInt m (PP + BitVec.ofNat 64 (4 * c)) 4 (BitVec.ofNat 32 e).toInt
  else Mem.storeInt (Mem.storeInt (Mem.storeInt m (PP + BitVec.ofNat 64 (4 * c)) 4 (BitVec.ofNat 32 e).toInt)
    (CNT + BitVec.ofNat 64 (4 * c)) 4 (BitVec.ofNat 32 n).toInt) (CNT + BitVec.ofNat 64 (4 * pv)) 4 (BitVec.ofNat 32 c).toInt

omit [Kraken.WellFormedLayout rc] in
theorem scanMem_non (CNT PP : BitVec 64) (ptn : Nat → Int) (lv : Int) (n k c pv : Nat) (m : DataMem)
    (hlast : ptn (n - 1) ≤ lv) (hc : c < n) (hgt : lv < ptn c) :
    scanMem CNT PP ptn lv n (k + 1) c pv m =
      scanMem CNT PP ptn lv n k (cellEnd ptn lv (n - c) c + 1) (if c = 0 then pv else c)
        (nonMem CNT PP n c pv (cellEnd ptn lv (n - c) c) m) := by
  obtain ⟨ea, eb, ec, ed⟩ := cellEnd_spec ptn lv n hlast (n - c) c hc rfl
  rw [scanMem, if_pos hc]
  simp only []
  generalize cellEnd ptn lv (n - c) c = e at ea eb ec ed ⊢
  have hne : e ≠ c := fun h => by rw [h] at ec; omega
  by_cases h0 : c = 0
  · rw [if_pos (Or.inr h0), if_pos h0]; simp only [nonMem, if_pos h0]
  · rw [if_neg (by omega), if_neg h0]; simp only [nonMem, if_neg h0]

omit [Kraken.WellFormedLayout rc] in
theorem ScanOk.nonM {m : DataMem} {CNT PP PT : BitVec 64} {ptn : Nat → Int} {n : Nat}
    (h : ScanOk m CNT PP PT ptn n) (c pv e : Nat) (hc : c < n) (hpv : pv < n) :
    ScanOk (nonMem CNT PP n c pv e m) CNT PP PT ptn n := by
  unfold nonMem
  split
  · exact h.storeP c hc _
  · exact ((h.storeP c hc _).storeC c hc _).storeC pv hpv _

/-- A nonsingleton cell `[c, e]` (instructions 108-122, `.Lcnon` .. `.Lcn`): on to `.Lct` (89) with
    `cell1 = e + 1`, `prev = c` after cell 0, and the stores `nonMem`. -/
theorem scan_non (CNT PP PT : BitVec 64) (ptn : Nat → Int) (lv : Int) (n : Nat)
    (hlv : NautyVerified.Word.InInt lv) (hptn : ∀ i, NautyVerified.Word.InInt (ptn i))
    (hlast : ptn (n - 1) ≤ lv) (P : MachineState → Prop) (c pv : Nat) (s : MachineData)
    (hc : c < n) (hpv : pv < n) (hgt : lv < ptn c)
    (sr : SR s CNT PP PT lv n c pv) (ok : ScanOk s.dmem CNT PP PT ptn n)
    (hK : ∀ d : MachineData, d.regs = { s.regs with
        rax := .ofBitVec (BitVec.ofNat 64 (cellEnd ptn lv (n - c) c)),
        rcx := .ofBitVec (BitVec.ofNat 64 (cellEnd ptn lv (n - c) c + 1)),
        r10 := (if c = 0 then s.regs.r10 else .ofBitVec (BitVec.ofNat 64 c)) } →
      d.zmms = s.zmms → d.dmem = nonMem CNT PP n c pv (cellEnd ptn lv (n - c) c) s.dmem → d.df = s.df →
      At 89 d P) :
    At 108 s P := by
  have hn := ok.n_lt
  obtain ⟨ea, eb, ec, ed⟩ := cellEnd_spec ptn lv n hlast (n - c) c hc rfl
  generalize cellEnd ptn lv (n - c) c = e at ea eb ec ed hK
  have hne : e ≠ c := fun h => by rw [h] at ec; omega
  refine At.seq (blk_n0 s) fun d1 r1 z1 m1 f1 => ?_
  have h2 := loop_c2 PT ptn lv hlv hptn (e - c - 1) c d1 (by omega) (by rw [r1]; exact sr.r8)
    (by rw [r1]; exact sr.rcx) (by rw [r1]; exact sr.r9)
    (fun i _ hi => by rw [m1]; exact ok.ptn i (by omega)) (fun i h1 h2 => ed i (by omega) (by omega))
    (by rw [show c + (e - c - 1) + 1 = e by omega]; exact ec)
  rw [show c + (e - c - 1) + 1 = e by omega] at h2
  refine At.seq h2 fun d2 r2 z2 m2 f2 => ?_
  have h3 := blk_n3 d2 PP c e (by omega) (by omega) (by rw [r2, r1]; exact sr.rsi) (by rw [r2, r1]; exact sr.rcx)
    (by rw [r2]) (by rw [m2, m1]; exact ok.posp c hc)
  have okP := ok.storeP c hc (BitVec.ofNat 32 e).toInt
  by_cases h0 : c = 0
  · rw [if_pos h0] at h3
    refine At.seq h3 fun d3 r3 z3 m3 f3 => ?_
    refine At.seq (blk_cn d3 e (by omega) (by rw [r3, r2])) fun d4 r4 z4 m4 f4 => ?_
    exact hK d4 (by rw [r4, r3, r2, r1, if_pos h0]) (by rw [z4, z3, z2, z1])
      (by rw [m4, m3, m2, m1, nonMem, if_pos h0]) (by rw [f4, f3, f2, f1])
  · rw [if_neg h0] at h3
    refine At.seq h3 fun d3 r3 z3 m3 f3 => ?_
    have h4 := blk_c5 d3 CNT c pv n (by omega) (by omega) (by omega) (by rw [r3, r2, r1]; exact sr.rdi)
      (by rw [r3, r2, r1]; exact sr.rcx) (by rw [r3, r2, r1]; exact sr.r10) (by rw [r3, r2, r1]; exact sr.r15)
      (by rw [m3, m2, m1]; exact okP.cnt c hc) (by rw [m3, m2, m1]; exact okP.cnt pv hpv)
    refine At.seq h4 fun d4 r4 z4 m4 f4 => ?_
    refine At.seq (blk_cn d4 e (by omega) (by rw [r4, r3, r2])) fun d5 r5 z5 m5 f5 => ?_
    exact hK d5 (by rw [r5, r4, r3, r2, r1, if_neg h0]) (by rw [z5, z4, z3, z2, z1])
      (by rw [m5, m4, m3, m2, m1, nonMem, if_neg h0]) (by rw [f5, f4, f3, f2, f1])

/-- The cell scan `.Lct` .. `.Lcn` (instructions 72-122) from `cell1 = c1`, `prev = pv`, with at
    most `k` cells left: it ends at `.Lcdone` (123) with the memory `scanMem`; `rax`, `rcx`, `r10`
    are left as scratch. -/
theorem loop_scan (CNT PP PT : BitVec 64) (ptn : Nat → Int) (lv : Int) (n : Nat)
    (hlv : NautyVerified.Word.InInt lv) (hptn : ∀ i, NautyVerified.Word.InInt (ptn i))
    (hlast : ptn (n - 1) ≤ lv) (P : MachineState → Prop) :
    ∀ (k c1 pv : Nat) (s : MachineData), n - c1 ≤ k → c1 ≤ n → pv < n →
    SR s CNT PP PT lv n c1 pv → ScanOk s.dmem CNT PP PT ptn n → Kont CNT PP ptn lv n P k c1 pv s →
    At 89 s P := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k IH => ?_
  intro c1 pv s hk hc1 hpv sr ok hK
  have hn := ok.n_lt
  have lv' : (BitVec.ofInt 32 lv).toInt = lv := toInt_ofInt32' _ hlv
  have pt' : ∀ i, (BitVec.ofInt 32 (ptn i)).toInt = ptn i := fun i => toInt_ofInt32' _ (hptn i)
  -- a nonsingleton cell `c` at `.Lcnon` (108), then the rest of the scan by `IH`
  have non : ∀ (c kk : Nat) (d : MachineData), kk ≤ k → c < n → n - c ≤ kk → lv < ptn c →
      SR d CNT PP PT lv n c pv → ScanOk d.dmem CNT PP PT ptn n → Kont CNT PP ptn lv n P kk c pv d → At 108 d P := by
    intro c kk d hkk hc hck hgt srd okd hKd
    obtain ⟨kk', rfl⟩ : ∃ kk', kk = kk' + 1 := ⟨kk - 1, by omega⟩
    obtain ⟨ea, eb, ec, ed⟩ := cellEnd_spec ptn lv n hlast (n - c) c hc rfl
    refine scan_non CNT PP PT ptn lv n hlv hptn hlast P c pv d hc hpv hgt srd okd ?_
    intro d' r' z' m' f'
    refine IH kk' (by omega) _ _ d' (by omega) (by omega) ?_ (srd.setNon _ r') (by rw [m']; exact okd.nonM c pv _ hc hpv) ?_
    · split <;> omega
    · refine hKd.mono ⟨_, _, _, r'⟩ z' f' ?_
      rw [m', scanMem_non CNT PP ptn lv n kk' c pv d.dmem hlast hc hgt]
  -- a singleton cell `c`: the memory after `posp[c] = c` with one cell less
  have single : ∀ (c kk : Nat) (d d' : MachineData), c < n → n - c ≤ kk → ptn c ≤ lv →
      Kont CNT PP ptn lv n P kk c pv d → (∃ x y p : UInt64, d'.regs = { d.regs with rax := x, rcx := y, r10 := p }) →
      d'.zmms = d.zmms → d'.df = d.df →
      d'.dmem = Mem.storeInt d.dmem (PP + BitVec.ofNat 64 (4 * c)) 4 (BitVec.ofNat 32 c).toInt →
      Kont CNT PP ptn lv n P (kk - 1) (c + 1) pv d' := by
    intro c kk d d' hc hck hle hKd hr hz hf hm
    refine hKd.mono hr hz hf ?_
    obtain ⟨kk', rfl⟩ : ∃ kk', kk = kk' + 1 := ⟨kk - 1, by omega⟩
    rw [hm, scanMem_single CNT PP ptn lv n kk' c pv d.dmem hc hle, Nat.add_sub_cancel]
  -- the tail loop `.Lc` (94) for the last cells
  have tail : ∀ (t c kk : Nat) (d : MachineData), n - c = t → kk ≤ k → c < n → n - c ≤ kk →
      SR d CNT PP PT lv n c pv → ScanOk d.dmem CNT PP PT ptn n → Kont CNT PP ptn lv n P kk c pv d → At 94 d P := by
    intro t
    induction t with
    | zero => intro c kk d ht; omega
    | succ t iht =>
      intro c kk d ht hkk hc hck srd okd hKd
      have h1 := blk_l d PT (BitVec.ofInt 32 lv) (BitVec.ofInt 32 (ptn c)) c (by omega) srd.r8 srd.rcx srd.r9
        (okd.ptn c hc)
      rw [lv', pt'] at h1
      by_cases g : lv < ptn c
      · rw [if_pos g] at h1
        refine At.seq h1 fun d1 r1 z1 m1 f1 => ?_
        exact non c kk d1 hkk hc hck g (srd.ofEq r1) (by rw [m1]; exact okd)
          (hKd.mono ⟨_, _, _, r1⟩ z1 f1 (by rw [m1]))
      · rw [if_neg g] at h1
        refine At.seq h1 fun d1 r1 z1 m1 f1 => ?_
        have h2 := blk_l2 d1 PP c n (by omega) (by omega) (by rw [r1]; exact srd.rsi) (by rw [r1]; exact srd.rcx)
          (by rw [r1]; exact srd.r15) (by rw [m1]; exact okd.posp c hc)
        have okP := okd.storeP c hc (BitVec.ofNat 32 c).toInt
        by_cases hc' : c + 1 < n
        · rw [if_pos hc'] at h2
          refine At.seq h2 fun d2 r2 z2 m2 f2 => ?_
          exact iht (c + 1) (kk - 1) d2 (by omega) (by omega) hc' (by omega) (srd.setRcx (c + 1) (by rw [r2, r1]))
            (by rw [m2, m1]; exact okP)
            (single c kk d d2 hc hck (by omega) hKd ⟨_, _, _, by rw [r2, r1]⟩ (by rw [z2, z1]) (by rw [f2, f1])
              (by rw [m2, m1]))
        · rw [if_neg hc'] at h2
          refine At.seq h2 fun d2 r2 z2 m2 f2 => ?_
          refine At.seq (blk_lj d2) fun d3 r3 z3 m3 f3 => ?_
          have hK2 := single c kk d d2 hc hck (by omega) hKd ⟨_, _, _, by rw [r2, r1]⟩ (by rw [z2, z1])
            (by rw [f2, f1]) (by rw [m2, m1])
          exact hK2 d3 ⟨_, _, _, by rw [r3]⟩ z3 (by rw [m3, scanMem_done _ _ _ _ _ _ _ _ _ (by omega)]) f3
  have h1 := blk_ct s c1 n (by omega) (by omega) sr.rcx sr.r11
  by_cases hc4 : c1 + 3 < n
  · rw [if_pos hc4] at h1
    refine At.seq h1 fun d r z m f => ?_
    have sr0 := sr.ofEq r
    have ok0 : ScanOk d.dmem CNT PP PT ptn n := by rw [m]; exact ok
    have hK0 : Kont CNT PP ptn lv n P k c1 pv d := hK.mono ⟨_, _, _, r⟩ z f (by rw [m])
    -- cell `c1`
    have t0 := blk_t0 d PT (BitVec.ofInt 32 lv) (BitVec.ofInt 32 (ptn c1)) c1 (by omega) sr0.r8 sr0.rcx sr0.r9
      (ok0.ptn c1 (by omega))
    rw [lv', pt'] at t0
    by_cases g0 : lv < ptn c1
    · rw [if_pos g0] at t0
      refine At.seq t0 fun d1 r1 z1 m1 f1 => ?_
      exact non c1 k d1 (Nat.le_refl _) (by omega) hk g0 (sr0.ofEq r1) (by rw [m1]; exact ok0)
        (hK0.mono ⟨_, _, _, r1⟩ z1 f1 (by rw [m1]))
    rw [if_neg g0] at t0
    refine At.seq t0 fun d1 r1 z1 m1 f1 => ?_
    have sr1 := sr0.ofEq r1
    have ok1 : ScanOk d1.dmem CNT PP PT ptn n := by rw [m1]; exact ok0
    have hK1 : Kont CNT PP ptn lv n P k c1 pv d1 := hK0.mono ⟨_, _, _, r1⟩ z1 f1 (by rw [m1])
    -- cell `c1 + 1`
    have okA := ok1.storeP c1 (by omega) (BitVec.ofNat 32 c1).toInt
    have w0 := blk_w0 d1 PP PT (BitVec.ofInt 32 lv) (BitVec.ofInt 32 (ptn (c1 + 1))) c1 (by omega) sr1.rsi sr1.r8
      sr1.rcx sr1.r9 (ok1.posp c1 (by omega)) (okA.ptn (c1 + 1) (by omega))
    rw [lv', pt'] at w0
    have K2 : ∀ d2 : MachineData, d2.regs = { d1.regs with rax := .ofBitVec (BitVec.ofNat 64 (c1 + 1)) } →
        d2.zmms = d1.zmms → d2.dmem = Mem.storeInt d1.dmem (PP + BitVec.ofNat 64 (4 * c1)) 4 (BitVec.ofNat 32 c1).toInt →
        d2.df = d1.df → SR d2 CNT PP PT lv n c1 pv ∧ ScanOk d2.dmem CNT PP PT ptn n ∧
          Kont CNT PP ptn lv n P (k - 1) (c1 + 1) pv d2 := fun d2 r2 z2 m2 f2 =>
      ⟨sr1.setRax _ r2, by rw [m2]; exact okA,
        single c1 k d1 d2 (by omega) hk (by omega) hK1 ⟨_, _, _, by rw [r2]⟩ z2 f2 m2⟩
    by_cases g1 : lv < ptn (c1 + 1)
    · rw [if_pos g1] at w0
      refine At.seq w0 fun d2 r2 z2 m2 f2 => ?_
      obtain ⟨sr2, ok2, hK2⟩ := K2 d2 r2 z2 m2 f2
      refine At.seq (blk_i1 d2 c1 (by omega) sr2.rcx) fun d3 r3 z3 m3 f3 => ?_
      exact non (c1 + 1) (k - 1) d3 (by omega) (by omega) (by omega) g1 (sr2.setRcx _ r3) (by rw [m3]; exact ok2)
        (hK2.mono ⟨_, _, _, by rw [r3]⟩ z3 f3 (by rw [m3]))
    rw [if_neg g1] at w0
    refine At.seq w0 fun d2 r2 z2 m2 f2 => ?_
    obtain ⟨sr2, ok2, hK2⟩ := K2 d2 r2 z2 m2 f2
    -- cell `c1 + 2`
    have okB := ok2.storeP (c1 + 1) (by omega) (BitVec.ofNat 32 (c1 + 1)).toInt
    have w1 := blk_w1 d2 PP PT (BitVec.ofInt 32 lv) (BitVec.ofInt 32 (ptn (c1 + 2))) c1 (by omega) sr2.rsi sr2.r8
      sr2.rcx sr2.r9 (by rw [r2]) (ok2.posp (c1 + 1) (by omega)) (okB.ptn (c1 + 2) (by omega))
    rw [lv', pt'] at w1
    have K3 : ∀ d3 : MachineData, d3.regs = { d2.regs with rax := .ofBitVec (BitVec.ofNat 64 (c1 + 2)) } →
        d3.zmms = d2.zmms →
        d3.dmem = Mem.storeInt d2.dmem (PP + BitVec.ofNat 64 (4 * (c1 + 1))) 4 (BitVec.ofNat 32 (c1 + 1)).toInt →
        d3.df = d2.df → SR d3 CNT PP PT lv n c1 pv ∧ ScanOk d3.dmem CNT PP PT ptn n ∧
          Kont CNT PP ptn lv n P (k - 1 - 1) (c1 + 2) pv d3 := fun d3 r3 z3 m3 f3 =>
      ⟨sr2.setRax _ r3, by rw [m3]; exact okB,
        single (c1 + 1) (k - 1) d2 d3 (by omega) (by omega) (by omega) hK2 ⟨_, _, _, by rw [r3]⟩ z3 f3 m3⟩
    by_cases g2 : lv < ptn (c1 + 2)
    · rw [if_pos g2] at w1
      refine At.seq w1 fun d3 r3 z3 m3 f3 => ?_
      obtain ⟨sr3, ok3, hK3⟩ := K3 d3 r3 z3 m3 f3
      refine At.seq (blk_i2 d3 c1 (by omega) sr3.rcx) fun d4 r4 z4 m4 f4 => ?_
      have sr4 := sr3.setRcx _ r4
      refine At.seq (blk_i1 d4 (c1 + 1) (by omega) sr4.rcx) fun d5 r5 z5 m5 f5 => ?_
      exact non (c1 + 2) (k - 1 - 1) d5 (by omega) (by omega) (by omega) g2 (sr4.setRcx _ r5)
        (by rw [m5, m4]; exact ok3)
        (hK3.mono ⟨_, _, _, by rw [r5, r4]⟩ (by rw [z5, z4]) (by rw [f5, f4]) (by rw [m5, m4]))
    rw [if_neg g2] at w1
    refine At.seq w1 fun d3 r3 z3 m3 f3 => ?_
    obtain ⟨sr3, ok3, hK3⟩ := K3 d3 r3 z3 m3 f3
    -- cell `c1 + 3`
    have okC := ok3.storeP (c1 + 2) (by omega) (BitVec.ofNat 32 (c1 + 2)).toInt
    have w2 := blk_w2 d3 PP PT (BitVec.ofInt 32 lv) (BitVec.ofInt 32 (ptn (c1 + 3))) c1 (by omega) sr3.rsi sr3.r8
      sr3.rcx sr3.r9 (by rw [r3]) (ok3.posp (c1 + 2) (by omega)) (okC.ptn (c1 + 3) (by omega))
    rw [lv', pt'] at w2
    have K4 : ∀ d4 : MachineData, d4.regs = { d3.regs with rax := .ofBitVec (BitVec.ofNat 64 (c1 + 3)) } →
        d4.zmms = d3.zmms →
        d4.dmem = Mem.storeInt d3.dmem (PP + BitVec.ofNat 64 (4 * (c1 + 2))) 4 (BitVec.ofNat 32 (c1 + 2)).toInt →
        d4.df = d3.df → SR d4 CNT PP PT lv n c1 pv ∧ ScanOk d4.dmem CNT PP PT ptn n ∧
          Kont CNT PP ptn lv n P (k - 1 - 1 - 1) (c1 + 3) pv d4 := fun d4 r4 z4 m4 f4 =>
      ⟨sr3.setRax _ r4, by rw [m4]; exact okC,
        single (c1 + 2) (k - 1 - 1) d3 d4 (by omega) (by omega) (by omega) hK3 ⟨_, _, _, by rw [r4]⟩ z4 f4 m4⟩
    by_cases g3 : lv < ptn (c1 + 3)
    · rw [if_pos g3] at w2
      refine At.seq w2 fun d4 r4 z4 m4 f4 => ?_
      obtain ⟨sr4, ok4, hK4⟩ := K4 d4 r4 z4 m4 f4
      refine At.seq (blk_i3 d4 c1 (by omega) sr4.rcx) fun d5 r5 z5 m5 f5 => ?_
      have sr5 := sr4.setRcx _ r5
      refine At.seq (blk_i2 d5 (c1 + 1) (by omega) sr5.rcx) fun d6 r6 z6 m6 f6 => ?_
      have sr6 := sr5.setRcx _ r6
      refine At.seq (blk_i1 d6 (c1 + 1 + 1) (by omega) sr6.rcx) fun d7 r7 z7 m7 f7 => ?_
      exact non (c1 + 3) (k - 1 - 1 - 1) d7 (by omega) (by omega) (by omega) g3 (sr6.setRcx _ r7)
        (by rw [m7, m6, m5]; exact ok4)
        (hK4.mono ⟨_, _, _, by rw [r7, r6, r5]⟩ (by rw [z7, z6, z5]) (by rw [f7, f6, f5]) (by rw [m7, m6, m5]))
    rw [if_neg g3] at w2
    refine At.seq w2 fun d4 r4 z4 m4 f4 => ?_
    obtain ⟨sr4, ok4, hK4⟩ := K4 d4 r4 z4 m4 f4
    -- the fourth singleton, `cell1 += 4`
    have okD := ok4.storeP (c1 + 3) (by omega) (BitVec.ofNat 32 (c1 + 3)).toInt
    refine At.seq (blk_w3 d4 PP c1 (by omega) sr4.rsi sr4.rcx (by rw [r4]) (ok4.posp (c1 + 3) (by omega)))
      fun d5 r5 z5 m5 f5 => ?_
    refine IH (k - 1 - 1 - 1 - 1) (by omega) (c1 + 4) pv d5 (by omega) (by omega) hpv (sr4.setRcx _ r5)
      (by rw [m5]; exact okD) ?_
    have := single (c1 + 3) (k - 1 - 1 - 1) d4 d5 (by omega) (by omega) (by omega) hK4
      ⟨_, _, _, by rw [r5]⟩ z5 f5 m5
    exact this
  · rw [if_neg hc4] at h1
    refine At.seq h1 fun d r z m f => ?_
    have h2 := blk_ct2 d c1 n (by omega) (by omega) (by rw [r]; exact sr.rcx) (by rw [r]; exact sr.r15)
    by_cases hcn : n ≤ c1
    · rw [if_pos hcn] at h2
      refine At.seq h2 fun d2 r2 z2 m2 f2 => ?_
      exact hK d2 ⟨_, _, _, by rw [r2, r]⟩ (by rw [z2, z]) (by rw [m2, m, scanMem_done _ _ _ _ _ _ _ _ _ hcn])
        (by rw [f2, f])
    · rw [if_neg hcn] at h2
      refine At.seq h2 fun d2 r2 z2 m2 f2 => ?_
      exact tail (n - c1) c1 k d2 rfl (Nat.le_refl _) (by omega) hk (sr.ofEq (by rw [r2, r]))
        (by rw [m2, m]; exact ok) (hK.mono ⟨_, _, _, by rw [r2, r]⟩ (by rw [z2, z]) (by rw [f2, f]) (by rw [m2, m]))

/-! ## The init phase: instructions 23-39 -/

/-- `count[n-1]`, `workperm[n-1]` zeroed when `n` is odd. -/
def oddMem (m : DataMem) (CNT WP : BitVec 64) (n : Nat) : DataMem :=
  if n % 2 = 0 then m else
    Mem.storeInt (Mem.storeInt m (CNT + BitVec.ofNat 64 (4 * (n - 1))) 4 0) (WP + BitVec.ofNat 64 (4 * (n - 1))) 4 0

omit [Kraken.WellFormedLayout rc] in
theorem mapped_zw2 {a : BitVec 64} {k : Nat} (C W : BitVec 64) :
    ∀ (m : DataMem) (i j : Nat), (Mem.loadInt m a k).isSome → (Mem.loadInt (zw2 C W m i j) a k).isSome
  | m, _, 0, h => h
  | m, i, j + 1, h => mapped_zw2 C W _ (i + 1) j (mapped_store (mapped_store h _ _ _) _ _ _)

omit [Kraken.WellFormedLayout rc] in
theorem mapped_zw1 {a : BitVec 64} {k : Nat} (B : BitVec 64) :
    ∀ (m : DataMem) (i j : Nat), (Mem.loadInt m a k).isSome → (Mem.loadInt (zw1 B m i j) a k).isSome
  | m, _, 0, h => h
  | m, i, j + 1, h => mapped_zw1 B _ (i + 1) j (mapped_store h _ _ _)

omit [Kraken.WellFormedLayout rc] in
theorem mapped_oddMem {a : BitVec 64} {k : Nat} {m : DataMem} (h : (Mem.loadInt m a k).isSome)
    (CNT WP : BitVec 64) (n : Nat) : (Mem.loadInt (oddMem m CNT WP n) a k).isSome := by
  unfold oddMem; split
  · exact h
  · exact mapped_store (mapped_store h _ _ _) _ _ _

/-! ## The zeroing's memory, byte by byte -/

omit [Kraken.WellFormedLayout rc] in
theorem toBytes_zero' : ∀ (k i : Nat), (Int.toBytes k 0)[i]! = 0
  | 0, i => by simp [Int.toBytes]; rfl
  | k + 1, 0 => by simp [Int.toBytes, Int.take]
  | k + 1, i + 1 => by
    simp only [Int.toBytes, Int.zero_ediv, List.getElem!_cons_succ]
    exact toBytes_zero' k i

omit [Kraken.WellFormedLayout rc] in
/-- A zero store, byte by byte. -/
theorem store0_get (m : DataMem) (a x : BitVec 64) (k : Nat) (hk : k ≤ 2 ^ 64) :
    (Mem.storeInt m a k 0)[x]? = if (x - a).toNat < k then some 0 else m[x]? := by
  rw [getElem?_storeInt _ _ _ _ _ hk]
  split
  · rw [toBytes_zero']
  · rfl

omit [Kraken.WellFormedLayout rc] in
/-- The offset of `x` from `b + o`, in terms of its offset from `b`. -/
theorem off_lt (x b : BitVec 64) (o w : Nat) (h : o + w ≤ 2 ^ 64) :
    (x - (b + BitVec.ofNat 64 o)).toNat < w ↔ o ≤ (x - b).toNat ∧ (x - b).toNat < o + w := by
  have e : x - (b + BitVec.ofNat 64 o) = (x - b) - BitVec.ofNat 64 o := by bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (x - b).isLt
  by_cases ho : o < 2 ^ 64
  · rw [Nat.mod_eq_of_lt ho]
    by_cases hw : o ≤ (x - b).toNat
    · rw [show 2 ^ 64 - o + (x - b).toNat = 2 ^ 64 + ((x - b).toNat - o) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · omega

omit [Kraken.WellFormedLayout rc] in
theorem ite_zero (P Q : Prop) [Decidable P] [Decidable Q] (v : Option UInt8) :
    (if P then some (0 : UInt8) else if Q then some 0 else v) = if P ∨ Q then some 0 else v := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

omit [Kraken.WellFormedLayout rc] in
theorem ite_iff {α : Type} {P Q : Prop} [Decidable P] [Decidable Q] (a b : α) (h : P ↔ Q) :
    (if P then a else b) = if Q then a else b := by
  by_cases hQ : Q
  · rw [if_pos (h.mpr hQ), if_pos hQ]
  · rw [if_neg (fun hP => hQ (h.mp hP)), if_neg hQ]

omit [Kraken.WellFormedLayout rc] in
theorem zw2_get (C W : BitVec 64) (x : BitVec 64) : ∀ (j k : Nat) (m : DataMem), 8 * (k + j) ≤ 2 ^ 64 →
    (zw2 C W m k j)[x]? = if (8 * k ≤ (x - C).toNat ∧ (x - C).toNat < 8 * (k + j)) ∨
      (8 * k ≤ (x - W).toNat ∧ (x - W).toNat < 8 * (k + j)) then some 0 else m[x]?
  | 0, k, m, _ => by simp only [zw2]; rw [if_neg (by omega)]
  | j + 1, k, m, h => by
    rw [zw2, zw2_get C W x j (k + 1) _ (by omega), store0_get _ _ _ _ (by omega), store0_get _ _ _ _ (by omega)]
    simp (disch := omega) only [off_lt, ite_zero]
    apply ite_iff
    omega

omit [Kraken.WellFormedLayout rc] in
theorem zb2_get (C W : BitVec 64) (x : BitVec 64) : ∀ (j k : Nat) (m : DataMem), 16 * (k + j) ≤ 2 ^ 64 →
    (zb2 C W m k j)[x]? = if (16 * k ≤ (x - C).toNat ∧ (x - C).toNat < 16 * (k + j)) ∨
      (16 * k ≤ (x - W).toNat ∧ (x - W).toNat < 16 * (k + j)) then some 0 else m[x]?
  | 0, k, m, _ => by simp only [zb2]; rw [if_neg (by omega)]
  | j + 1, k, m, h => by
    rw [zb2, zb2_get C W x j (k + 1) _ (by omega), store0_get _ _ _ _ (by omega), store0_get _ _ _ _ (by omega)]
    simp (disch := omega) only [off_lt, ite_zero]
    apply ite_iff
    omega

omit [Kraken.WellFormedLayout rc] in
theorem zw1_get (B : BitVec 64) (x : BitVec 64) : ∀ (j k : Nat) (m : DataMem), 8 * (k + j) ≤ 2 ^ 64 →
    (zw1 B m k j)[x]? = if 8 * k ≤ (x - B).toNat ∧ (x - B).toNat < 8 * (k + j) then some 0 else m[x]?
  | 0, k, m, _ => by simp only [zw1]; rw [if_neg (by omega)]
  | j + 1, k, m, h => by
    rw [zw1, zw1_get B x j (k + 1) _ (by omega), store0_get _ _ _ _ (by omega)]
    simp (disch := omega) only [off_lt, ite_zero]
    apply ite_iff
    omega

omit [Kraken.WellFormedLayout rc] in
theorem zb1_get (B : BitVec 64) (x : BitVec 64) : ∀ (j k : Nat) (m : DataMem), 16 * (k + j) ≤ 2 ^ 64 →
    (zb1 B m k j)[x]? = if 16 * k ≤ (x - B).toNat ∧ (x - B).toNat < 16 * (k + j) then some 0 else m[x]?
  | 0, k, m, _ => by simp only [zb1]; rw [if_neg (by omega)]
  | j + 1, k, m, h => by
    rw [zb1, zb1_get B x j (k + 1) _ (by omega), store0_get _ _ _ _ (by omega)]
    simp (disch := omega) only [off_lt, ite_zero]
    apply ite_iff
    omega

omit [Kraken.WellFormedLayout rc] in
theorem oddMem_get (m : DataMem) (C W x : BitVec 64) (n : Nat) (h1 : 1 ≤ n) (hn : 4 * n ≤ 2 ^ 64) :
    (oddMem m C W n)[x]? = if n % 2 = 1 ∧ ((4 * (n - 1) ≤ (x - C).toNat ∧ (x - C).toNat < 4 * n) ∨
      (4 * (n - 1) ≤ (x - W).toNat ∧ (x - W).toNat < 4 * n)) then some 0 else m[x]? := by
  unfold oddMem
  split
  · rw [if_neg (by omega)]
  · rw [store0_get _ _ _ _ (by omega), store0_get _ _ _ _ (by omega)]
    simp (disch := omega) only [off_lt, ite_zero]
    apply ite_iff
    omega

omit [Kraken.WellFormedLayout rc] in
/-- The 16-byte block loops followed by the word loops leave the memory of the word loops alone. -/
theorem zero_blocks (m : DataMem) (CNT WP BK : BitVec 64) (n : Nat) (h1 : 1 ≤ n) (hn : n < 2 ^ 31) :
    zw1 BK (zb1 BK (oddMem (zw2 CNT WP (zb2 CNT WP m 0 (n / 4)) (2 * (n / 4)) (n / 2 - 2 * (n / 4))) CNT WP n)
      0 ((n + 1) / 2)) (2 * ((n + 1) / 2)) (n + 1 - 2 * ((n + 1) / 2)) =
    zw1 BK (oddMem (zw2 CNT WP m 0 (n / 2)) CNT WP n) 0 (n + 1) := by
  apply Std.ExtHashMap.ext_getElem?
  intro x
  rw [zw1_get _ _ _ _ _ (by omega), zb1_get _ _ _ _ _ (by omega), oddMem_get _ _ _ _ _ h1 (by omega),
    zw2_get _ _ _ _ _ _ (by omega), zb2_get _ _ _ _ _ _ (by omega),
    zw1_get _ _ _ _ _ (by omega), oddMem_get _ _ _ _ _ h1 (by omega), zw2_get _ _ _ _ _ _ (by omega)]
  simp only [ite_zero]
  apply ite_iff
  omega

omit [Kraken.WellFormedLayout rc] in
theorem mapped_zb2 {a : BitVec 64} {k : Nat} (C W : BitVec 64) :
    ∀ (m : DataMem) (i j : Nat), (Mem.loadInt m a k).isSome → (Mem.loadInt (zb2 C W m i j) a k).isSome
  | m, _, 0, h => h
  | m, i, j + 1, h => mapped_zb2 C W _ (i + 1) j (mapped_store (mapped_store h _ _ _) _ _ _)

omit [Kraken.WellFormedLayout rc] in
theorem mapped_zb1 {a : BitVec 64} {k : Nat} (B : BitVec 64) :
    ∀ (m : DataMem) (i j : Nat), (Mem.loadInt m a k).isSome → (Mem.loadInt (zb1 B m i j) a k).isSome
  | m, _, 0, h => h
  | m, i, j + 1, h => mapped_zb1 B _ (i + 1) j (mapped_store h _ _ _)

omit [Kraken.WellFormedLayout rc] in
/-- Two mapped words make a mapped 16-byte block. -/
theorem mapped16 {m : DataMem} {B : BitVec 64} {i : Nat}
    (h0 : (Mem.loadInt m (B + BitVec.ofNat 64 (8 * (2 * i))) 8).isSome)
    (h1 : (Mem.loadInt m (B + BitVec.ofNat 64 (8 * (2 * i + 1))) 8).isSome) :
    (Mem.loadInt m (B + BitVec.ofNat 64 (16 * i)) 16).isSome := by
  have e : ∀ a b, B + BitVec.ofNat 64 a + BitVec.ofNat 64 b = B + BitVec.ofNat 64 (a + b) := fun a b => by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [mapped_iff] at h0 h1 ⊢
  intro j hj
  rw [e]
  by_cases hj8 : j < 8
  · have := h0 j hj8
    rwa [e, show 8 * (2 * i) + j = 16 * i + j by omega] at this
  · have := h1 (j - 8) (by omega)
    rwa [e, show 8 * (2 * i + 1) + (j - 8) = 16 * i + j by omega] at this

/-- Instructions 25-63: `count`, `workperm` (16-byte blocks, then the words up to `n >> 1`, then
    the last `int` if `n` is odd) and `bucket` (16-byte blocks, then the words up to `n + 1`)
    zeroed; the memory is the word loops' (`zero_blocks`). -/
theorem phase_zero (s : MachineData) (CNT WP BK : BitVec 64) (n : Nat) (hn0 : 0 < n) (hn : n < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = CNT) (hrsi : s.regs.rsi.toBitVec = WP) (hrdx : s.regs.rdx.toBitVec = BK)
    (hrcx : s.regs.rcx.toBitVec = 0) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (16 * (n / 4)))
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n) (hrax : s.regs.rax.toBitVec = 0)
    (hz0 : s.zmms.zmm0 = 0#512)
    (hmc : ∀ i < n / 2, (Mem.loadInt s.dmem (CNT + BitVec.ofNat 64 (8 * i)) 8).isSome ∧
      (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (8 * i)) 8).isSome)
    (hml : n % 2 = 1 → (Mem.loadInt s.dmem (CNT + BitVec.ofNat 64 (4 * (n - 1))) 4).isSome ∧
      (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * (n - 1))) 4).isSome)
    (hmb : ∀ i < n + 1, (Mem.loadInt s.dmem (BK + BitVec.ofNat 64 (8 * i)) 8).isSome) :
    At 25 s (Post 64 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (n + 1)), r8 := .ofBitVec (BitVec.ofNat 64 (n + 1)) } s.zmms
      (zw1 BK (oddMem (zw2 CNT WP s.dmem 0 (n / 2)) CNT WP n) 0 (n + 1)) s.df) := by
  rw [← zero_blocks s.dmem CNT WP BK n hn0 hn]
  have h1 := loop_y1 CNT WP (n / 4) (by omega) (n / 4) 0 s (by omega) hrdi hrsi (by rw [hrcx]; rfl) hr8 hz0
    (fun i _ hi => ⟨mapped16 (hmc (2 * i) (by omega)).1 (hmc (2 * i + 1) (by omega)).1,
      mapped16 (hmc (2 * i) (by omega)).2 (hmc (2 * i + 1) (by omega)).2⟩)
  refine At.seq h1 fun d1 r1 z1 m1 f1 => ?_
  have h2 := blk_y1e d1 (16 * (n / 4)) n (by omega) hn (by rw [r1]) (by rw [r1]; exact hr15)
  rw [show 16 * (n / 4) / 8 = 2 * (n / 4) by omega] at h2
  refine At.seq h2 fun d2 r2 z2 m2 f2 => ?_
  have h3 := loop_z1 CNT WP (n / 2) (by omega) (n / 2 - 2 * (n / 4)) (2 * (n / 4)) d2 (by omega)
    (by rw [r2, r1]; exact hrdi) (by rw [r2, r1]; exact hrsi) (by rw [r2]) (by rw [r2]) (by rw [r2, r1]; exact hrax)
    (fun i _ hi => by
      rw [m2, m1]
      exact ⟨mapped_zb2 _ _ _ _ _ (hmc i hi).1, mapped_zb2 _ _ _ _ _ (hmc i hi).2⟩)
  refine At.seq h3 fun d3 r3 z3 m3 f3 => ?_
  have h4 := blk_odd d3 n (by rw [r3, r2, r1]; exact hr15)
  -- after the odd test, at 43 with memory `oddMem`
  have h43 : ∀ d : MachineData, d.regs = d3.regs → d.zmms = s.zmms → d.dmem = oddMem d3.dmem CNT WP n →
      d.df = s.df →
      At 43 d (Post 64 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (n + 1)), r8 := .ofBitVec (BitVec.ofNat 64 (n + 1)) } s.zmms
      (zw1 BK (zb1 BK (oddMem (zw2 CNT WP (zb2 CNT WP s.dmem 0 (n / 4)) (2 * (n / 4)) (n / 2 - 2 * (n / 4))) CNT WP n)
        0 ((n + 1) / 2)) (2 * ((n + 1) / 2)) (n + 1 - 2 * ((n + 1) / 2))) s.df) := by
    intro d r z m f
    refine At.seq (blk_z2s d n hn (by rw [r, r3, r2, r1]; exact hr15)) fun d4 r4 z4 m4 f4 => ?_
    have h5 := loop_y2 BK ((n + 1) / 2) (by omega) ((n + 1) / 2) 0 d4 (by omega) (by rw [r4, r, r3, r2, r1]; exact hrdx)
      (by rw [r4]; rfl) (by rw [r4]) (by rw [z4, z]; exact hz0)
      (fun i _ hi => by
        rw [m4, m, m3, m2, m1]
        exact mapped_oddMem (mapped_zw2 _ _ _ _ _ (mapped_zb2 _ _ _ _ _
          (mapped16 (hmb (2 * i) (by omega)) (hmb (2 * i + 1) (by omega))))) _ _ _)
    refine At.seq h5 fun d5 r5 z5 m5 f5 => ?_
    have h6 := blk_y2e d5 (16 * ((n + 1) / 2)) n (by omega) hn (by rw [r5]) (by rw [r5, r4, r, r3, r2, r1]; exact hr15)
    rw [show 16 * ((n + 1) / 2) / 8 = 2 * ((n + 1) / 2) by omega] at h6
    refine At.seq h6 fun d6 r6 z6 m6 f6 => ?_
    have h7 := loop_z2 BK (n + 1) (by omega) (n + 1 - 2 * ((n + 1) / 2)) (2 * ((n + 1) / 2)) d6 (by omega)
      (by rw [r6, r5, r4, r, r3, r2, r1]; exact hrdx) (by rw [r6]) (by rw [r6])
      (by rw [r6, r5, r4, r, r3, r2, r1]; exact hrax)
      (fun i _ hi => by
        rw [m6, m5, m4, m, m3, m2, m1]
        exact mapped_zb1 _ _ _ _ (mapped_oddMem (mapped_zw2 _ _ _ _ _ (mapped_zb2 _ _ _ _ _ (hmb i hi))) _ _ _))
    rw [r6, r5, r4, r, r3, r2, r1, z6, z5, z4, z, m6, m5, m4, m, m3, m2, m1, f6, f5, f4, f] at h7
    exact h7
  by_cases hp : n % 2 = 0
  · rw [if_pos hp] at h4
    refine At.seq h4 fun d r z m f => h43 d r (by rw [z, z3, z2, z1]) (by rw [m]; unfold oddMem; rw [if_pos hp])
      (by rw [f, f3, f2, f1])
  · rw [if_neg hp] at h4
    refine At.seq h4 fun d r z m f => ?_
    obtain ⟨hc, hw⟩ := hml (by omega)
    refine At.seq (blk_oddz d CNT WP n hn0 hn (by rw [r, r3, r2, r1]; exact hrdi) (by rw [r, r3, r2, r1]; exact hrsi)
      (by rw [r, r3, r2, r1]; exact hr15) (by rw [r, r3, r2, r1]; exact hrax)
      (by rw [m, m3, m2, m1]; exact mapped_zw2 _ _ _ _ _ (mapped_zb2 _ _ _ _ _ hc))
      (by rw [m, m3, m2, m1]; exact mapped_zw2 _ _ _ _ _ (mapped_zb2 _ _ _ _ _ hw)))
      fun d' r' z' m' f' => h43 d' (by rw [r', r]) (by rw [z', z, z3, z2, z1]) (by rw [m', m]; unfold oddMem; rw [if_neg hp])
        (by rw [f', f, f3, f2, f1])

/-- Instructions 64-122: `count[0] = n`, then the cell scan from `cell1 = prev = 0`; it ends at
    `.Lcdone` (123) with the memory `scanMem` over the store. -/
theorem phase_scan (s : MachineData) (A CNT BK PT : BitVec 64) (ptn : Nat → Int) (lv : Int) (n : Nat)
    (hn0 : 0 < n) (hlv : NautyVerified.Word.InInt lv) (hptn : ∀ i, NautyVerified.Word.InInt (ptn i))
    (hlast : ptn (n - 1) ≤ lv) (P : MachineState → Prop)
    (hrbx : s.regs.rbx.toBitVec = A) (hrdi : s.regs.rdi.toBitVec = CNT) (hrdx : s.regs.rdx.toBitVec = BK)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n)
    (h16 : Mem.loadInt (Mem.storeInt s.dmem CNT 4 (BitVec.ofNat 32 n).toInt) (A + 16#64) 8 = some (PT.toNat : Int))
    (h72 : Mem.loadInt (Mem.storeInt s.dmem CNT 4 (BitVec.ofNat 32 n).toInt) (A + 72#64) 4 =
      some ((BitVec.ofInt 32 lv).toNat : Int))
    (ok : ScanOk s.dmem CNT (BK + BitVec.ofNat 64 (4 * (n + 2))) PT ptn n)
    (hK : ∀ d : MachineData, (∃ a c p : UInt64, d.regs = { s.regs with
        rsi := .ofBitVec (BK + BitVec.ofNat 64 (4 * (n + 2))), r8 := .ofBitVec PT,
        r9 := .ofBitVec ((BitVec.ofInt 32 lv).setWidth 64), r11 := .ofBitVec (BitVec.ofInt 64 ((n : Int) - 3)),
        rax := a, rcx := c, r10 := p }) →
      d.zmms = s.zmms →
      d.dmem = scanMem CNT (BK + BitVec.ofNat 64 (4 * (n + 2))) ptn lv n n 0 0
        (Mem.storeInt s.dmem CNT 4 (BitVec.ofNat 32 n).toInt) → d.df = s.df → At 123 d P) :
    At 64 s P := by
  have hn := ok.n_lt
  have e0 : CNT + BitVec.ofNat 64 (4 * 0) = CNT := by simp
  have hm : (Mem.loadInt s.dmem CNT 4).isSome := by have := ok.cnt 0 hn0; rwa [e0] at this
  refine At.seq (blk_cs0 s A CNT BK PT (BitVec.ofInt 32 lv) n hn hrbx hrdi hrdx hr15 hm h16 h72)
    fun d r z m f => ?_
  have ok' := ok.storeC 0 hn0 (BitVec.ofNat 32 n).toInt
  rw [e0] at ok'
  refine loop_scan CNT _ PT ptn lv n hlv hptn hlast P n 0 0 d (by omega) (by omega) hn0
    ⟨by rw [r]; try rfl, by rw [r]; try rfl, by rw [r]; exact hr15, by rw [r]; exact hrdi, by rw [r],
      by rw [r], by rw [r], by rw [r]⟩
    (by rw [m]; exact ok') ?_
  rintro d' ⟨a, c, p, r'⟩ z' m' f'
  exact hK d' ⟨a, c, p, by rw [r', r]⟩ (by rw [z', z]) (by rw [m', m]) (by rw [f', f])

end NautyVerified.Hybrid.RcAsm
