import NautyVerified.Proofs.Alloc.Words
import NautyVerified.Proofs.Refine.ActiveCopy
import NautyVerified.Proofs.Refine.CellsBytes
import NautyVerified.Logic.Footprint

/-!
# Work arrays as the bytes a footprint reads

`ints_plainAt`: an array of `int`s (`Mint32` loads giving `Vint`s) is plain bytes
(`Refine.PlainAt`); `IntsOk.plainAt`: so is the start of an `IntsOk` block.
`longs_readWords`, `LongsOk.readWords`: an array of `long`s reads as its words'
bytes (`Footprint.readWords`). A `Vlong` load does not imply plain bytes (the
word may hold a pointer's or a `long`'s fragments), so the `long` arrays get the
weaker wide reading.

These are what `refine_core`'s footprint precondition takes of `count[0 .. n)`,
`workperm[0 .. n)`, `bucket[0 .. 2n+2)` (plain) and `workset[0 .. M)`,
`active[0 .. M)` (words); `refine_footprint` states them together at `refine`'s
call of `refine_core`.
-/

namespace NautyVerified.Proofs.Alloc

open CompCert4Lean CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word

private theorem zofNat_4k (k : Nat) : ZArith.BinInt.Z.of_nat (4 * (k + 1)) =
    ZArith.BinInt.Z.add (ZArith.BinInt.Z.of_nat (4 * k)) (size_chunk .Mint32) := by
  apply intOfZ_injective
  simp only [intOfZ_add, intOfZ_of_nat]
  rw [show intOfZ (size_chunk .Mint32) = 4 from rfl]; push_cast; omega

/-- `k` `int`s at `base` are `4 * k` plain bytes. -/
theorem ints_plainAt {m : mem} {b : block} {base : Int} {v : Nat → Lib.Integers.int} :
    ∀ {k : Nat}, ArrayAt m .Mint32 b base (fun i => .Vint (v i)) k →
      Refine.PlainAt m b (zOfInt base) (4 * k)
  | 0, _ => ⟨[], Mem.loadbytes_empty _ _ _ _ (by decide)⟩
  | k + 1, h => by
    obtain ⟨ys, hys⟩ := ints_plainAt (k := k) ⟨h.base_nonneg, by
        have := h.fits; simp only [show csize .Mint32 = 4 from rfl] at this ⊢; omega,
      fun i hi => h.load i (by omega), fun i hi => h.writable i (by omega)⟩
    have he : elemOfs .Mint32 base k =
        ZArith.BinInt.Z.add (zOfInt base) (ZArith.BinInt.Z.of_nat (4 * k)) := by
      apply intOfZ_injective
      simp only [elemOfs, intOfZ_zOfInt, intOfZ_add, intOfZ_of_nat]
      rw [show csize .Mint32 = 4 from rfl]; push_cast; omega
    have h2 := RefineCells.CB.bytes_of_load32 (h.load k (by omega))
    rw [he] at h2
    refine ⟨ys ++ (RefineCells.leBytes 4 (bv32 (v k)).toNat).map RefineCells.natByte, ?_⟩
    rw [zofNat_4k, List.map_append, List.map_map]
    exact Mem.loadbytes_concat _ _ _ _ _ _ _ hys h2
      (by show intOfZ _ ≤ intOfZ _; simp only [intOfZ_of_nat]; exact Int.natCast_nonneg _)
      (by decide)

/-- The first `k` entries of an `IntsOk` block are `4 * k` plain bytes. -/
theorem IntsOk.plainAt {m : mem} {c : Nat} {b : block} (h : IntsOk m c b) {k : Nat}
    (hk : k ≤ c) : Refine.PlainAt m b (zOfInt 0) (4 * k) := by
  obtain ⟨v, hv⟩ := h
  exact ints_plainAt (v := v) ⟨hv.base_nonneg, by
      have := hv.fits; simp only [show csize .Mint32 = 4 from rfl] at this ⊢; omega,
    fun i hi => hv.load i (by omega), fun i hi => hv.writable i (by omega)⟩

/-- `k` `long`s at `base` read as their bytes, word by word. -/
theorem longs_readWords {m : mem} {b : block} {base : Int} {w : Nat → Lib.Integers.int64}
    {k : Nat} (h : ArrayAt m .Mint64 b base (fun i => .Vlong (w i)) k) :
    ∃ bs, Mem.loadbytes m b (zOfInt base) (ZArith.BinInt.Z.of_nat (8 * k)) = some bs ∧
      Hybrid.Footprint.readWords k bs =
        some ((List.range k).flatMap fun i => Hybrid.Footprint.longBytes (w i)) :=
  Hybrid.Footprint.readWords_of_loads k base w fun i hi => h.load i hi

/-- The first `k` words of a `LongsOk` block read as their bytes. -/
theorem LongsOk.readWords {m : mem} {c : Nat} {b : block} (h : LongsOk m c b) {k : Nat}
    (hk : k ≤ c) : ∃ w : Nat → Lib.Integers.int64, ∃ bs,
      Mem.loadbytes m b (zOfInt 0) (ZArith.BinInt.Z.of_nat (8 * k)) = some bs ∧
      Hybrid.Footprint.readWords k bs =
        some ((List.range k).flatMap fun i => Hybrid.Footprint.longBytes (w i)) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, longs_readWords (w := w) ⟨hw.base_nonneg, by
      have := hw.fits; simp only [show csize .Mint64 = 8 from rfl] at this ⊢; omega,
    fun i hi => hw.load i (by omega), fun i hi => hw.writable i (by omega)⟩⟩

/-- At `refine`'s call of `refine_core`: `count[0 .. n)`, `workperm[0 .. n)` and
`bucket[0 .. 2n+2)` are plain bytes, and `workset[0 .. M)` and `active[0 .. M)`
read as their words' bytes, from the work arrays' invariant (`IntsOk`, `LongsOk`,
`count`'s `int`s, `active`'s `long`s) and their capacities. -/
theorem refine_footprint {m : mem} {n M capW capS capB : Nat} {bc bW bS bB ba : block}
    {cb ab : Int}
    (hcnt : ∃ v : Nat → Lib.Integers.int, ArrayAt m .Mint32 bc cb (fun i => .Vint (v i)) n)
    (iW : IntsOk m capW bW) (iS : LongsOk m capS bS) (iB : IntsOk m capB bB)
    (hact : ∃ aw, ArrayAt m .Mint64 ba ab (Proofs.Set.longs aw) M)
    (hW : n ≤ capW) (hS : M ≤ capS) (hB : 2 * n + 2 ≤ capB) :
    Refine.PlainAt m bc (zOfInt cb) (4 * n) ∧ Refine.PlainAt m bW (zOfInt 0) (4 * n) ∧
    Refine.PlainAt m bB (zOfInt 0) (4 * (2 * n + 2)) ∧
    (∃ w : Nat → Lib.Integers.int64, ∃ bs,
      Mem.loadbytes m bS (zOfInt 0) (ZArith.BinInt.Z.of_nat (8 * M)) = some bs ∧
      Hybrid.Footprint.readWords M bs =
        some ((List.range M).flatMap fun i => Hybrid.Footprint.longBytes (w i))) ∧
    (∃ w : Nat → Lib.Integers.int64, ∃ bs,
      Mem.loadbytes m ba (zOfInt ab) (ZArith.BinInt.Z.of_nat (8 * M)) = some bs ∧
      Hybrid.Footprint.readWords M bs =
        some ((List.range M).flatMap fun i => Hybrid.Footprint.longBytes (w i))) := by
  obtain ⟨v, hv⟩ := hcnt
  obtain ⟨aw, ha⟩ := hact
  exact ⟨ints_plainAt hv, iW.plainAt hW, iB.plainAt hB, iS.readWords hS,
    ⟨aw, longs_readWords (w := aw) ha⟩⟩

end NautyVerified.Proofs.Alloc
