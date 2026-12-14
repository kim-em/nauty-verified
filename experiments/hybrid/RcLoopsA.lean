import RcBlocksA
import NautyVerified.Word.Repr

/-!
# Loops of `refine_core`: the zeroing loops

`count`, `workperm` zeroed as words (`zw2`, instructions 19-25) and `bucket` as words
(`zw1`, 34-39). Stated against the asm-level memory (the `RefineCore` model was not frozen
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
    At 23 s (Post 26 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 h) } s.zmms (zw2 CNT WP s.dmem k j) s.df)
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
    At 37 s (Post 40 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 h) } s.zmms (zw1 BK s.dmem k j) s.df)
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

omit [Kraken.WellFormedLayout rc] in
theorem regs_rax (r : Reg64s) (k : Nat) (h : r.rax.toBitVec = BitVec.ofNat 64 k) :
    { r with rax := .ofBitVec (BitVec.ofNat 64 k) } = r := by
  cases r; simp only at h ⊢; rw [← h]

/-- The inner loop `.Lc2` from `cell2 = c` to the cell end `c + j`. -/
theorem loop_c2 (PT : BitVec 64) (ptn : Nat → Int) (lv : Int) (hlv : NautyVerified.Word.InInt lv)
    (hptn : ∀ i, NautyVerified.Word.InInt (ptn i)) :
    ∀ (j c : Nat) (s : MachineData), c + j < 2 ^ 31 →
    s.regs.r8.toBitVec = PT → s.regs.rax.toBitVec = BitVec.ofNat 64 c →
    s.regs.r9.toBitVec = (BitVec.ofInt 32 lv).setWidth 64 →
    (∀ i, c ≤ i → i ≤ c + j →
      Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (ptn i)).toNat : Int)) →
    (∀ i, c ≤ i → i < c + j → lv < ptn i) → ptn (c + j) ≤ lv →
    At 49 s (Post 54 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (c + j)) } s.zmms s.dmem s.df)
  | 0, c, s, hb, hr8, hrax, hr9, hld, hgt, hle => by
    rw [Nat.add_zero, regs_rax _ _ hrax]
    exact blk_c2_le s PT (BitVec.ofInt 32 lv) (BitVec.ofInt 32 (ptn c)) c (by omega) hr8 hrax hr9
      (hld c (Nat.le_refl _) (by omega))
      (by rw [toInt_ofInt32' _ (hptn c), toInt_ofInt32' _ hlv]; simpa using hle)
  | j + 1, c, s, hb, hr8, hrax, hr9, hld, hgt, hle => by
    have h1 := blk_c2_gt s PT (BitVec.ofInt 32 lv) (BitVec.ofInt 32 (ptn c)) c (by omega) hr8 hrax hr9
      (hld c (Nat.le_refl _) (by omega))
      (by rw [toInt_ofInt32' _ (hptn c), toInt_ofInt32' _ hlv]; exact hgt c (Nat.le_refl _) (by omega))
    refine At.seq h1 fun d hr hz hm hdf => ?_
    have h2 := loop_c2 PT ptn lv hlv hptn j (c + 1) d (by omega) (by rw [hr]; exact hr8) (by rw [hr])
      (by rw [hr]; exact hr9) (fun i hi1 hi2 => by rw [hm]; exact hld i (by omega) (by omega))
      (fun i hi1 hi2 => hgt i (by omega) (by omega)) (by rw [show c + 1 + j = c + (j + 1) by omega]; exact hle)
    rw [hr, hz, hm, hdf, show c + 1 + j = c + (j + 1) by omega] at h2
    exact h2

omit [Kraken.WellFormedLayout rc] in
theorem regs_tail (r : Reg64s) (e pv : Nat) (h : r.r10.toBitVec = BitVec.ofNat 64 pv) (x : UInt64) :
    { { r with rax := x } with rax := .ofBitVec (BitVec.ofNat 64 e) } =
      { r with rax := .ofBitVec (BitVec.ofNat 64 e), r10 := .ofBitVec (BitVec.ofNat 64 pv) } := by
  cases r; simp only at h ⊢; rw [← h]

/-- The cell scan `.Lct` .. `.Lcn` (instructions 47-67) from `cell1 = c1`, `prev = pv`, with at
    most `k` cells left: it ends at 68 with the memory `scanMem`; `rax`, `rcx`, `r10` are
    left as scratch. -/
theorem loop_scan (CNT PP PT : BitVec 64) (ptn : Nat → Int) (lv : Int) (n : Nat)
    (hlv : NautyVerified.Word.InInt lv) (hptn : ∀ i, NautyVerified.Word.InInt (ptn i))
    (hlast : ptn (n - 1) ≤ lv) (P : MachineState → Prop) :
    ∀ (k c1 pv : Nat) (s : MachineData), n - c1 ≤ k → c1 ≤ n → pv < n →
    s.regs.rcx.toBitVec = BitVec.ofNat 64 c1 → s.regs.r10.toBitVec = BitVec.ofNat 64 pv →
    s.regs.r15.toBitVec = BitVec.ofNat 64 n → s.regs.rdi.toBitVec = CNT → s.regs.rsi.toBitVec = PP →
    s.regs.r8.toBitVec = PT → s.regs.r9.toBitVec = (BitVec.ofInt 32 lv).setWidth 64 →
    ScanOk s.dmem CNT PP PT ptn n →
    (∀ d : MachineData, (∃ a c p : UInt64, d.regs = { s.regs with rax := a, rcx := c, r10 := p }) →
      d.zmms = s.zmms → d.dmem = scanMem CNT PP ptn lv n k c1 pv s.dmem → d.df = s.df → At 68 d P) →
    At 65 s P
  | k, c1, pv, s, hk, hc1, hpv, hrcx, hr10, hr15, hrdi, hrsi, hr8, hr9, ok, hK => by
    have hn := ok.n_lt
    have h1 := blk_ct s c1 n (by omega) (by omega) hrcx hr15
    by_cases hc : c1 < n
    · rw [if_pos hc] at h1
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨ea, eb, ec, ed⟩ := cellEnd_spec ptn lv n hlast (n - c1) c1 hc rfl
      generalize he : cellEnd ptn lv (n - c1) c1 = e at ea eb ec ed
      refine At.seq h1 fun d hr hz hm hdf => ?_
      refine At.seq (blk_c d) fun d2 hr2 hz2 hm2 hdf2 => ?_
      have h3 := loop_c2 PT ptn lv hlv hptn (e - c1) c1 d2 (by omega) (by rw [hr2, hr]; exact hr8)
        (by rw [hr2, hr]; exact hrcx) (by rw [hr2, hr]; exact hr9)
        (fun i _ hi2 => by rw [hm2, hm]; exact ok.ptn i (by omega))
        (fun i hi1 hi2 => ed i hi1 (by omega)) (by rw [show c1 + (e - c1) = e by omega]; exact ec)
      rw [show c1 + (e - c1) = e by omega] at h3
      refine At.seq h3 fun d3 hr3 hz3 hm3 hdf3 => ?_
      have h4 := blk_c3 d3 PP c1 e (by omega) (by omega) (by rw [hr3, hr2, hr]; exact hrsi)
        (by rw [hr3, hr2, hr]; exact hrcx) (by rw [hr3])
        (by rw [hm3, hm2, hm]; exact ok.posp c1 hc)
      have okP := ok.storeP c1 hc (BitVec.ofNat 32 e).toInt
      -- the tail: `.Lcn` and the rest of the scan
      have tail : ∀ (d5 : MachineData) (pv' : Nat) (m' : DataMem), pv' < n →
          d5.regs = { s.regs with rax := .ofBitVec (BitVec.ofNat 64 e), r10 := .ofBitVec (BitVec.ofNat 64 pv') } →
          d5.zmms = s.zmms → d5.dmem = m' → d5.df = s.df → ScanOk m' CNT PP PT ptn n →
          scanMem CNT PP ptn lv n k' (e + 1) pv' m' = scanMem CNT PP ptn lv n (k' + 1) c1 pv s.dmem →
          At 63 d5 P := by
        intro d5 pv' m' hpv' r5 z5 m5 df5 ok' hsm
        have h5 := blk_cn d5 e (by omega) (by rw [r5])
        refine At.seq h5 fun d6 r6 z6 m6 df6 => ?_
        refine loop_scan CNT PP PT ptn lv n hlv hptn hlast P k' (e + 1) pv' d6 (by omega) (by omega) hpv'
          (by rw [r6]) (by rw [r6, r5]) (by rw [r6, r5]; exact hr15) (by rw [r6, r5]; exact hrdi)
          (by rw [r6, r5]; exact hrsi) (by rw [r6, r5]; exact hr8) (by rw [r6, r5]; exact hr9)
          (by rw [m6, m5]; exact ok') ?_
        rintro d7 ⟨a, c, p, r7⟩ z7 m7 df7
        refine hK d7 ⟨a, c, p, ?_⟩ (by rw [z7, z6, z5]) (by rw [m7, m6, m5, hsm]) (by rw [df7, df6, df5])
        rw [r7, r6, r5]
      by_cases hec : e = c1
      · rw [if_pos hec] at h4
        refine At.seq h4 fun d4 hr4 hz4 hm4 hdf4 => ?_
        refine tail d4 pv _ hpv ?_ (by rw [hz4, hz3, hz2, hz]) (by rw [hm4, hm3, hm2, hm]) (by rw [hdf4, hdf3, hdf2, hdf]) okP ?_
        · rw [hr4, hr3, hr2, hr]
          exact regs_tail _ e pv hr10 _
        · simp only [scanMem, if_pos hc, he]
          rw [if_pos (Or.inl hec)]
      · rw [if_neg hec] at h4
        refine At.seq h4 fun d4 hr4 hz4 hm4 hdf4 => ?_
        have h5 := blk_c4 d4 c1 (by omega) (by rw [hr4, hr3, hr2, hr]; exact hrcx)
        by_cases hz0 : c1 = 0
        · rw [if_pos hz0] at h5
          refine At.seq h5 fun d5 hr5 hz5 hm5 hdf5 => ?_
          refine tail d5 pv _ hpv ?_ (by rw [hz5, hz4, hz3, hz2, hz]) (by rw [hm5, hm4, hm3, hm2, hm])
            (by rw [hdf5, hdf4, hdf3, hdf2, hdf]) okP ?_
          · rw [hr5, hr4, hr3, hr2, hr]
            exact regs_tail _ e pv hr10 _
          · simp only [scanMem, if_pos hc, he]
            rw [if_pos (Or.inr hz0)]
        · rw [if_neg hz0] at h5
          refine At.seq h5 fun d5 hr5 hz5 hm5 hdf5 => ?_
          have h6 := blk_c5 d5 CNT c1 pv n (by omega) (by omega) (by omega)
            (by rw [hr5, hr4, hr3, hr2, hr]; exact hrdi) (by rw [hr5, hr4, hr3, hr2, hr]; exact hrcx)
            (by rw [hr5, hr4, hr3, hr2, hr]; exact hr10) (by rw [hr5, hr4, hr3, hr2, hr]; exact hr15)
            (by rw [hm5, hm4, hm3, hm2, hm]; exact okP.cnt c1 hc)
            (by rw [hm5, hm4, hm3, hm2, hm]; exact okP.cnt pv hpv)
          refine At.seq h6 fun d6 hr6 hz6 hm6 hdf6 => ?_
          refine tail d6 c1 _ hc ?_ (by rw [hz6, hz5, hz4, hz3, hz2, hz]) (by rw [hm6, hm5, hm4, hm3, hm2, hm])
            (by rw [hdf6, hdf5, hdf4, hdf3, hdf2, hdf]) ((okP.storeC c1 hc _).storeC pv hpv _) ?_
          · rw [hr6, hr5, hr4, hr3, hr2, hr]
          · simp only [scanMem, if_pos hc, he]
            rw [if_neg (by omega)]
    · rw [if_neg hc] at h1
      refine At.seq h1 fun d hr hz hm hdf => hK d ⟨s.regs.rax, s.regs.rcx, s.regs.r10, by rw [hr]⟩ hz ?_ hdf
      rw [hm]
      cases k <;> simp [scanMem, hc]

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

/-- Instructions 23-39: `count`, `workperm` (`n >> 1` words, then the last `int` if `n` is odd)
    and `bucket` (`n + 1` words) zeroed. -/
theorem phase_zero (s : MachineData) (CNT WP BK : BitVec 64) (n : Nat) (hn0 : 0 < n) (hn : n < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = CNT) (hrsi : s.regs.rsi.toBitVec = WP) (hrdx : s.regs.rdx.toBitVec = BK)
    (hrcx : s.regs.rcx.toBitVec = 0) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (n / 2))
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n) (hrax : s.regs.rax.toBitVec = 0)
    (hmc : ∀ i < n / 2, (Mem.loadInt s.dmem (CNT + BitVec.ofNat 64 (8 * i)) 8).isSome ∧
      (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (8 * i)) 8).isSome)
    (hml : n % 2 = 1 → (Mem.loadInt s.dmem (CNT + BitVec.ofNat 64 (4 * (n - 1))) 4).isSome ∧
      (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * (n - 1))) 4).isSome)
    (hmb : ∀ i < n + 1, (Mem.loadInt s.dmem (BK + BitVec.ofNat 64 (8 * i)) 8).isSome) :
    At 23 s (Post 40 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (n + 1)), r8 := .ofBitVec (BitVec.ofNat 64 (n + 1)) } s.zmms
      (zw1 BK (oddMem (zw2 CNT WP s.dmem 0 (n / 2)) CNT WP n) 0 (n + 1)) s.df) := by
  have h1 := loop_z1 CNT WP (n / 2) (by omega) (n / 2) 0 s (by omega) hrdi hrsi (by rw [hrcx]; rfl) hr8 hrax
    (fun i _ hi => hmc i hi)
  refine At.seq h1 fun d1 r1 z1 m1 f1 => ?_
  have h2 := blk_odd d1 n (by rw [r1]; exact hr15)
  -- after the odd test, at 30 with memory `oddMem`
  have h30 : ∀ d : MachineData, d.regs = d1.regs → d.zmms = s.zmms → d.dmem = oddMem d1.dmem CNT WP n →
      d.df = s.df →
      At 30 d (Post 40 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 (n + 1)), r8 := .ofBitVec (BitVec.ofNat 64 (n + 1)) } s.zmms
      (zw1 BK (oddMem (zw2 CNT WP s.dmem 0 (n / 2)) CNT WP n) 0 (n + 1)) s.df) := by
    intro d r z m f
    refine At.seq (blk_z2s d n hn (by rw [r, r1]; exact hr15)) fun d2 r2 z2 m2 f2 => ?_
    have h3 := loop_z2 BK (n + 1) (by omega) (n + 1) 0 d2 (by omega) (by rw [r2, r, r1]; exact hrdx)
      (by rw [r2]; rfl) (by rw [r2]) (by rw [r2, r, r1]; exact hrax)
      (fun i _ hi => by rw [m2, m, m1]; exact mapped_oddMem (mapped_zw2 _ _ _ _ _ (hmb i hi)) _ _ _)
    rw [r2, r, r1, z2, z, m2, m, m1, f2, f] at h3
    exact h3
  by_cases hp : n % 2 = 0
  · rw [if_pos hp] at h2
    refine At.seq h2 fun d r z m f => h30 d r (by rw [z, z1]) (by rw [m]; unfold oddMem; rw [if_pos hp])
      (by rw [f, f1])
  · rw [if_neg hp] at h2
    refine At.seq h2 fun d r z m f => ?_
    obtain ⟨hc, hw⟩ := hml (by omega)
    refine At.seq (blk_oddz d CNT WP n hn0 hn (by rw [r, r1]; exact hrdi) (by rw [r, r1]; exact hrsi)
      (by rw [r, r1]; exact hr15) (by rw [r, r1]; exact hrax)
      (by rw [m, m1]; exact mapped_zw2 _ _ _ _ _ hc) (by rw [m, m1]; exact mapped_zw2 _ _ _ _ _ hw))
      fun d' r' z' m' f' => h30 d' (by rw [r', r]) (by rw [z', z, z1]) (by rw [m', m]; unfold oddMem; rw [if_neg hp])
        (by rw [f', f, f1])

/-- Instructions 40-67: `count[0] = n`, then the cell scan from `cell1 = prev = 0`; it ends at 68
    with the memory `scanMem` over the store. -/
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
        r9 := .ofBitVec ((BitVec.ofInt 32 lv).setWidth 64), rax := a, rcx := c, r10 := p }) →
      d.zmms = s.zmms →
      d.dmem = scanMem CNT (BK + BitVec.ofNat 64 (4 * (n + 2))) ptn lv n n 0 0
        (Mem.storeInt s.dmem CNT 4 (BitVec.ofNat 32 n).toInt) → d.df = s.df → At 68 d P) :
    At 40 s P := by
  have hn := ok.n_lt
  have e0 : CNT + BitVec.ofNat 64 (4 * 0) = CNT := by simp
  have hm : (Mem.loadInt s.dmem CNT 4).isSome := by have := ok.cnt 0 hn0; rwa [e0] at this
  refine At.seq (blk_cs0 s A CNT BK PT (BitVec.ofInt 32 lv) n hn hrbx hrdi hrdx hr15 hm h16 h72)
    fun d r z m f => ?_
  have ok' := ok.storeC 0 hn0 (BitVec.ofNat 32 n).toInt
  rw [e0] at ok'
  refine loop_scan CNT _ PT ptn lv n hlv hptn hlast P n 0 0 d (by omega) (by omega) hn0
    (by rw [r]; try rfl) (by rw [r]; try rfl) (by rw [r]; exact hr15) (by rw [r]; exact hrdi) (by rw [r])
    (by rw [r]) (by rw [r])
    (by rw [m]; exact ok') ?_
  rintro d' ⟨a, c, p, r'⟩ z' m' f'
  exact hK d' ⟨a, c, p, by rw [r', r]⟩ (by rw [z', z]) (by rw [m', m]) (by rw [f', f])

end NautyVerified.Hybrid.RcAsm
