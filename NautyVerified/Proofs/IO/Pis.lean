import NautyVerified.Proofs.IO.Block

/-!
# `nv_pis` across frames

`PisOk m bp` (`Block.lean`): `nv_pis` (block `bp`, `NV_CAP` bytes) holds plain
bytes and is writable. `PisOk.unch`: it survives any change that leaves `bp`
alone (`Unch`). `PisOk.of_load8`: plain bytes are bytes that load as `int`s
one at a time, so the zero-initialised static `nv_pis` of the initial memory
is `PisOk`.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Common.Memdata CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word

namespace Pis

theorem zle_of_nat (k : Nat) : ZArith.BinInt.Z.le Z0 (ZArith.BinInt.Z.of_nat k) := by
  show intOfZ _ ≤ intOfZ _
  rw [intOfZ_of_nat]; exact Int.natCast_nonneg _

/-- Bytes that load as `int`s one at a time are plain. -/
theorem loadbytes_of_load8 {m : mem} {b : block} : ∀ (k : Nat) (o : Int),
    (∀ j < k, ∃ x, Mem.load .Mint8unsigned m b (zOfInt (o + j)) = some (.Vint x)) →
    ∃ ys : List byte, Mem.loadbytes m b (zOfInt o) (ZArith.BinInt.Z.of_nat k) = some (ys.map .Byte)
  | 0, o, _ => ⟨[], Mem.loadbytes_empty _ _ _ _ (by
      simp [ZArith.BinInt.Z.of_nat, intOfZ_zOfInt])⟩
  | k + 1, o, h => by
    obtain ⟨x, hx⟩ := h 0 (by omega)
    rw [show o + ((0 : Nat) : Int) = o by simp] at hx
    obtain ⟨bs, l1, d1⟩ := Mem.load_loadbytes _ _ _ _ _ hx
    obtain ⟨ys, l2⟩ := loadbytes_of_load8 k (o + 1) fun j hj => by
      have := h (j + 1) (by omega)
      rw [show o + ((j + 1 : Nat) : Int) = o + 1 + j by omega] at this
      exact this
    have len1 : bs.length = 1 := by rw [Mem.loadbytes_length _ _ _ _ _ l1]; rfl
    obtain ⟨y, rfl⟩ : ∃ y, bs = [.Byte y] := by
      rcases bs with _ | ⟨mv, _ | ⟨_, _⟩⟩
      · simp at len1
      · cases mv with
        | Byte y => exact ⟨y, rfl⟩
        | Undef => simp [decode_val, proj_bytes] at d1
        | Fragment _ _ _ => simp [decode_val, proj_bytes] at d1
      · simp at len1
    have hs : intOfZ (size_chunk .Mint8unsigned) = 1 := rfl
    have e1 : ZArith.BinInt.Z.add (zOfInt o) (size_chunk .Mint8unsigned) = zOfInt (o + 1) := by
      apply intOfZ_injective; simp only [intOfZ_add, intOfZ_zOfInt, hs]
    have l2' : Mem.loadbytes m b (ZArith.BinInt.Z.add (zOfInt o) (size_chunk .Mint8unsigned))
        (ZArith.BinInt.Z.of_nat k) = some (ys.map .Byte) := by rw [e1]; exact l2
    have c := Mem.loadbytes_concat _ _ _ _ _ _ _ l1 l2'
      (by show intOfZ _ ≤ intOfZ _; rw [hs]; decide) (zle_of_nat k)
    refine ⟨y :: ys, ?_⟩
    rw [show ZArith.BinInt.Z.of_nat (k + 1) =
        ZArith.BinInt.Z.add (size_chunk .Mint8unsigned) (ZArith.BinInt.Z.of_nat k) from ?_]
    · exact c
    · apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat, hs]; omega

/-- Plain bytes load as `int`s one at a time. -/
theorem load8_of_loadbytes {m : mem} {b : block} {o : Int} {k : Nat} {ys : List byte}
    (h : Mem.loadbytes m b (zOfInt o) (ZArith.BinInt.Z.of_nat k) = some (ys.map .Byte)) :
    ∀ j < k, ∃ x, Mem.load .Mint8unsigned m b (zOfInt (o + j)) = some (.Vint x) := by
  intro j hj
  have e1 : ZArith.BinInt.Z.of_nat k = ZArith.BinInt.Z.add (ZArith.BinInt.Z.of_nat j)
      (ZArith.BinInt.Z.of_nat (k - j)) := by
    apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat]; omega
  rw [e1] at h
  obtain ⟨b1, b2, -, h2, e2⟩ := Mem.loadbytes_split _ _ _ _ _ _ h (zle_of_nat _) (zle_of_nat _)
  have e3 : ZArith.BinInt.Z.of_nat (k - j) = ZArith.BinInt.Z.add (ZArith.BinInt.Z.of_nat 1)
      (ZArith.BinInt.Z.of_nat (k - j - 1)) := by
    apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat]; omega
  rw [e3] at h2
  obtain ⟨c1, c2, h3, -, e4⟩ := Mem.loadbytes_split _ _ _ _ _ _ h2 (zle_of_nat _) (zle_of_nat _)
  have hl := Mem.loadbytes_length _ _ _ _ _ h3
  have hz : ZArith.BinInt.Z.add (zOfInt o) (ZArith.BinInt.Z.of_nat j) = zOfInt (o + j) := by
    apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat, intOfZ_zOfInt]
  have h3' : Mem.loadbytes m b (zOfInt (o + j)) (ZArith.BinInt.Z.of_nat 1) = some c1 := by
    rw [← hz]; exact h3
  rcases c1 with _ | ⟨mv, _ | ⟨_, _⟩⟩
  · simp at hl
  · have hmem : mv ∈ ys.map memval.Byte := by rw [e2, e4]; simp
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hmem
    have hs1 : size_chunk .Mint8unsigned = ZArith.BinInt.Z.of_nat 1 := by
      apply intOfZ_injective; rw [intOfZ_of_nat]; rfl
    have hal : ZArith.BinInt.Z.divide (align_chunk .Mint8unsigned) (zOfInt (o + j)) :=
      ⟨zOfInt (o + j), by
        apply intOfZ_injective; simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul, intOfZ_mul]
        rw [show intOfZ (align_chunk .Mint8unsigned) = 1 from rfl, Int.one_mul]⟩
    have hld := Mem.loadbytes_load .Mint8unsigned m b (zOfInt (o + j)) [.Byte y]
      (by rw [hs1]; exact h3') hal
    rw [hld]
    simp only [decode_val, proj_bytes]
    exact ⟨_, rfl⟩
  · simp at hl

theorem cap_eq : ZArith.BinInt.Z.of_nat 32768 = zOfInt 32768 := by
  apply intOfZ_injective; rw [intOfZ_of_nat, intOfZ_zOfInt]; rfl

/-- A byte access inside `nv_pis`. -/
theorem va8 {m : mem} {bp : block} (hp : Mem.range_perm m bp (zOfInt 0) (zOfInt 32768) .Cur .Writable)
    {j : Nat} (hj : j < 32768) :
    Mem.valid_access m .Mint8unsigned bp (zOfInt j) .Writable := by
  refine ⟨fun o ho => hp o ?_, ⟨zOfInt j, ?_⟩⟩
  · have e1 : intOfZ (size_chunk .Mint8unsigned) = 1 := rfl
    simp only [Z_le_iff, Z_lt_iff, intOfZ_add, intOfZ_zOfInt, e1] at ho ⊢
    omega
  · apply intOfZ_injective
    simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul]
    rw [show intOfZ (align_chunk .Mint8unsigned) = 1 from rfl, Int.one_mul]

end Pis

open Pis in
/-- `PisOk` from its bytes loading as `int`s, one at a time. -/
theorem PisOk.of_load8 {m : mem} {bp : block}
    (hl : ∀ j : Nat, j < 32768 → ∃ x, Mem.load .Mint8unsigned m bp (zOfInt j) = some (.Vint x))
    (hp : Mem.range_perm m bp (zOfInt 0) (zOfInt 32768) .Cur .Writable) : PisOk m bp := by
  obtain ⟨ys, h⟩ := loadbytes_of_load8 (m := m) (b := bp) 32768 0 fun j hj => by
    simpa using hl j hj
  exact ⟨⟨ys, by rw [← cap_eq]; exact h⟩, hp⟩

open Pis in
/-- `nv_pis`'s bytes load as `int`s. -/
theorem PisOk.load8 {m : mem} {bp : block} (h : PisOk m bp) :
    ∀ j : Nat, j < 32768 → ∃ x, Mem.load .Mint8unsigned m bp (zOfInt j) = some (.Vint x) := by
  obtain ⟨⟨ys, hl⟩, -⟩ := h
  intro j hj
  simpa using load8_of_loadbytes (o := 0) (k := 32768) (by rw [cap_eq]; exact hl) j hj

open Pis in
/-- `PisOk` survives a change that leaves `nv_pis`'s block alone. -/
theorem PisOk.unch {m m' : mem} {bp : block} {W : block → Prop} (h : PisOk m bp) (hu : Unch m m' W)
    (hb : ¬ W bp) : PisOk m' bp := by
  refine PisOk.of_load8 (fun j hj => ?_) fun o ho => ?_
  · rw [hu.load _ _ _ hb]; exact h.load8 j hj
  · have hz : 0 ≤ intOfZ o ∧ intOfZ o < 32768 := by
      simp only [Z_le_iff, Z_lt_iff, intOfZ_zOfInt] at ho; omega
    have hva := hu.access _ _ _ _ hb (va8 h.2 (j := (intOfZ o).toNat) (by omega))
    have e : zOfInt (((intOfZ o).toNat : Nat) : Int) = o := by
      rw [Int.toNat_of_nonneg hz.1, zOfInt_intOfZ]
    rw [e] at hva
    refine hva.1 o ?_
    have e1 : intOfZ (size_chunk .Mint8unsigned) = 1 := rfl
    simp only [Z_le_iff, Z_lt_iff, intOfZ_add, e1]; omega

/-- `nv_pis`'s block is valid. -/
theorem PisOk.valid {m : mem} {bp : block} (h : PisOk m bp) : Mem.valid_block m bp :=
  Mem.perm_valid_block _ _ _ _ _ (h.2 (zOfInt 0) ⟨by
    show intOfZ _ ≤ intOfZ _; simp only [intOfZ_zOfInt]; omega, by
    show intOfZ _ < intOfZ _; simp only [intOfZ_zOfInt]; omega⟩)

end NautyVerified.Proofs.IO
