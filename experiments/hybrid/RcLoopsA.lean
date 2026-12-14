import RcBlocksA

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

end NautyVerified.Hybrid.RcAsm
