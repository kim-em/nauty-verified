import Leaf

namespace NautyVerified.Hybrid

/-- A fresh call frame, with the return slot at 8 and the consecutive setwords
    starting at 16. The row is copied from the CompCert input, in little endian. -/
def words (ws : Nat → BitVec 64) (n : Nat) : List UInt8 :=
  (List.range (8*(n+1))).map fun i =>
    (Int.toBytes 8 (if i / 8 = 0 then 0 else ((ws (i/8-1)).toNat : Int)))[i % 8]!

def marshal (ws : Nat → BitVec 64) (n : Nat) (pos : Int) : MachineData :=
  {regs := {rsp := 8, rdi := 16, rsi := n.toUInt64, rdx := UInt64.ofBitVec (BitVec.ofInt 64 pos)},
   dmem := (words ws n).At (8#64)}

theorem marshal_congr {ws vs : Nat → BitVec 64} {n : Nat} (pos : Int)
    (agree : ∀ j < n, ws j = vs j) : marshal ws n pos = marshal vs n pos := by
  unfold marshal
  congr 2
  unfold words
  apply List.map_congr_left
  intro i hi
  have limit := List.mem_range.mp hi
  by_cases zero : i / 8 = 0
  · simp [zero]
  · simp [zero, agree (i/8-1) (by omega)]

private theorem readWord (ws : Nat → BitVec 64) (n j : Nat) (hj : j ≤ n) (bound : 64*n < 2^31) :
    Mem.loadInt ((words ws n).At (8#64)) (8 + BitVec.ofNat 64 (8*j)) 8 =
      some (if j = 0 then 0 else ((ws (j-1)).toNat : Int)) := by
  let x : Int := if j = 0 then 0 else (ws (j-1)).toNat
  let bs := Int.toBytes 8 x
  have len : bs.length = 8 := Int.toBytes_length ..
  have get (i : Nat) (hi : i < 8) :
      ((words ws n).At (8#64)).get? (8 + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 i) = bs[i]? := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine Eq.trans (b := (words ws n)[8*j+i]?) ?_ ?_
    · exact get?_At_idx (words ws n) 8 (8*j+i) (by omega) (by simp [words]; omega)
    · have inRange : 8*j+i < 8*(n+1) := by omega
      simp [words, show 8*j+i < 8 ↔ j = 0 by omega, inRange, bs, x,
        show (8*j+i)/8 = j by omega, show (8*j+i)%8 = i by omega,
        List.getElem?_eq_getElem (show i < bs.length by omega), hi, Int.toBytes_length]
  have read : Mem.loadBytes ((words ws n).At (8#64)) (8 + BitVec.ofNat 64 (8*j)) 8 = some bs := by
    unfold Mem.loadBytes
    rw [show (List.range 8).map _ = bs.map some from by
      apply List.ext_getElem
      · simp [len]
      · intro i hi hi'
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range]
        rw [get i hi, List.getElem?_eq_getElem (by omega)]]
    simpa using (List.mapM_pure (m := Option) (f := id) (l := bs))
  rw [Mem.loadInt, read]
  simp only [Option.map_some, Option.some.injEq, bs, ofBytes_toBytes]
  change x % 18446744073709551616 = x
  apply Int.emod_eq_of_lt <;> dsimp [x] <;> split <;> first | omega | exact_mod_cast (ws (j-1)).isLt

theorem marshal_inputs (ws : Nat → BitVec 64) (n : Nat) (pos : Int)
    (bound : 64*n < 2^31) (lo : -1 ≤ pos) (hi : pos < 64*n) :
    let s := marshal ws n pos
    s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
    (s.regs.rdx.toBitVec.setWidth 32).toInt = pos ∧
    (∀ j < n, Mem.loadInt s.dmem (s.regs.rdi.toBitVec + BitVec.ofNat 64 j * 8) 8 =
      some ((ws j).toNat : Int)) ∧ Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (BitVec.ofNat 64 n).setWidth 32 = _
    apply BitVec.eq_of_toNat_eq
    simp
  · change ((BitVec.ofInt 64 pos).setWidth 32).toInt = pos
    rw [show (BitVec.ofInt 64 pos).setWidth 32 = BitVec.ofInt 32 pos by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
          omega]
    rw [BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le_mul_two <;> omega
  · intro j hj
    have r := readWord ws n (j+1) hj bound
    have addr : 8#64 + BitVec.ofNat 64 (8*(j+1)) = 16 + BitVec.ofNat 64 j * 8 := by
      simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.ofNat_mul]
      bv_decide
    simpa [marshal, addr] using r
  · simpa [marshal] using readWord ws n 0 (by omega) bound

end NautyVerified.Hybrid
