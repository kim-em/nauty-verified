import NautyVerified.Proofs.RefineCells.Bytes
import NautyVerified.Proofs.PutCore.Model

/-!
# A byte buffer in memory

`Mem.loadbytes m b o |L| = some (bytesOf L)`: the bytes `L` (naturals below 256) as plain
bytes at offset `o` of block `b`. `store_byte`: an `unsigned char` store at `o + i` sets
element `i`. `put_take_succ`: storing the bytes of `c` one at a time builds `put B o c`.
-/

namespace NautyVerified.Proofs.PutCore

open CompCert4Lean CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Word
open NautyVerified.RefineCells (natByte byteNat)

/-- Naturals as plain bytes. -/
def bytesOf (L : List Nat) : List memval := L.map fun v => .Byte (natByte v)

theorem length_bytesOf (L : List Nat) : (bytesOf L).length = L.length := by simp [bytesOf]

theorem zofNat' (k : Nat) : ZArith.BinInt.Z.of_nat k = zOfInt k := by
  apply intOfZ_injective; rw [intOfZ_of_nat, intOfZ_zOfInt]

theorem encode_byte {v : Nat} (hv : v < 256) :
    encode_val .Mint8unsigned (.Vint (ir (v : Int))) = [.Byte (natByte v)] := by
  show inj_bytes (encode_int 1 (Lib.Integers.Int.unsigned (ir (v : Int)))) = _
  have hu : Lib.Integers.Int.unsigned (ir (v : Int)) = zOfInt v := by
    apply intOfZ_injective
    rw [intOfZ_Int_unsigned, toNat_ir (by omega) (by omega), intOfZ_zOfInt]; simp
  rw [hu]; rfl

/-- A byte store at `o + i` sets element `i` of the buffer. -/
theorem store_byte {m m' : mem} {b : block} {o : Int} {L : List Nat} {i v : Nat}
    (hl : Mem.loadbytes m b (zOfInt o) (zOfInt L.length) = some (bytesOf L))
    (hi : i < L.length) (hv : v < 256)
    (hs : Mem.store .Mint8unsigned m b (zOfInt (o + i)) (.Vint (ir (v : Int))) = some m') :
    Mem.loadbytes m' b (zOfInt o) (zOfInt L.length) = some (bytesOf (L.set i v)) := by
  -- split the load
  have e1 : zOfInt L.length = ZArith.BinInt.Z.add (zOfInt i)
      (ZArith.BinInt.Z.add (zOfInt 1) (zOfInt (L.length - i - 1 : Nat))) := by
    apply intOfZ_injective; simp only [intOfZ_add, intOfZ_zOfInt]; omega
  rw [e1] at hl
  obtain ⟨B1, B23, h1, h23, hc⟩ := Mem.loadbytes_split _ _ _ _ _ _ hl
    (by show intOfZ _ ≤ intOfZ _; simp [intOfZ_zOfInt]) (by
      show intOfZ _ ≤ intOfZ _; simp only [intOfZ_add, intOfZ_zOfInt]; simp; omega)
  obtain ⟨B2, B3, h2, h3, hc2⟩ := Mem.loadbytes_split _ _ _ _ _ _ h23
    (by show intOfZ _ ≤ intOfZ _; simp [intOfZ_zOfInt]) (by show intOfZ _ ≤ intOfZ _; simp [intOfZ_zOfInt])
  have hB1 : B1.length = i := by
    rw [Mem.loadbytes_length _ _ _ _ _ h1]; simp [ZArith.BinInt.Z.to_nat, intOfZ_zOfInt]
  have hB2 : B2.length = 1 := by
    rw [Mem.loadbytes_length _ _ _ _ _ h2]; simp [ZArith.BinInt.Z.to_nat, intOfZ_zOfInt]
  have hoi : ZArith.BinInt.Z.add (zOfInt o) (zOfInt i) = zOfInt (o + i) := by
    apply intOfZ_injective; simp only [intOfZ_add, intOfZ_zOfInt]
  replace h2 : Mem.loadbytes m b (zOfInt (o + i)) (zOfInt 1) = some B2 := by rw [← hoi]; exact h2
  replace h3 : Mem.loadbytes m b (ZArith.BinInt.Z.add (zOfInt (o + i)) (zOfInt 1))
      (zOfInt (L.length - i - 1 : Nat)) = some B3 := by rw [← hoi]; exact h3
  -- after the store
  have g1 : Mem.loadbytes m' b (zOfInt o) (zOfInt i) = some B1 := by
    rw [Mem.loadbytes_store_other _ _ _ _ _ _ hs _ _ _ (.inr (.inr (.inl ?_)))]; exact h1
    show intOfZ _ ≤ intOfZ _; simp only [intOfZ_add, intOfZ_zOfInt, show intOfZ (size_chunk .Mint8unsigned) = 1 from rfl]; omega
  have g2 : Mem.loadbytes m' b (zOfInt (o + i)) (zOfInt 1) = some [.Byte (natByte v)] := by
    have := Mem.loadbytes_store_same _ _ _ _ _ _ hs
    rw [encode_byte hv] at this; exact this
  have g3 : Mem.loadbytes m' b (ZArith.BinInt.Z.add (zOfInt (o + i)) (zOfInt 1))
      (zOfInt (L.length - i - 1 : Nat)) = some B3 := by
    rw [Mem.loadbytes_store_other _ _ _ _ _ _ hs _ _ _ (.inr (.inr (.inr ?_)))]; exact h3
    show intOfZ _ ≤ intOfZ _; simp only [intOfZ_add, intOfZ_zOfInt, show intOfZ (size_chunk .Mint8unsigned) = 1 from rfl]; omega
  have g23 := Mem.loadbytes_concat _ _ _ _ _ _ _ g2 g3
    (by show intOfZ _ ≤ intOfZ _; simp [intOfZ_zOfInt]) (by show intOfZ _ ≤ intOfZ _; simp [intOfZ_zOfInt])
  replace g23 : Mem.loadbytes m' b (ZArith.BinInt.Z.add (zOfInt o) (zOfInt i))
      (ZArith.BinInt.Z.add (zOfInt 1) (zOfInt (L.length - i - 1 : Nat))) = some ([.Byte (natByte v)] ++ B3) := by
    rw [hoi]; exact g23
  have g := Mem.loadbytes_concat _ _ _ _ _ _ _ g1 g23
    (by show intOfZ _ ≤ intOfZ _; simp [intOfZ_zOfInt]) (by
      show intOfZ _ ≤ intOfZ _; simp only [intOfZ_add, intOfZ_zOfInt]; simp; omega)
  rw [e1]
  refine g.trans ?_
  congr 1
  -- the bytes
  have hb : bytesOf L = B1 ++ (B2 ++ B3) := by rw [hc, hc2]
  have hb1 : B1 = (bytesOf L).take i := by rw [hb, List.take_left' hB1]
  have hb3 : B3 = (bytesOf L).drop (i + 1) := by
    rw [hb, ← List.drop_drop, List.drop_left' hB1, List.drop_left' hB2]
  rw [hb1, hb3, List.set_eq_take_append_cons_drop, ite_eq_left hi]
  simp [bytesOf, List.map_take, List.map_drop]

end NautyVerified.Proofs.PutCore
