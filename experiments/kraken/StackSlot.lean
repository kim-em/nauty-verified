import Kraken.X64.OmniSemantics

namespace KrakenPilot

private theorem loadStoredBytes (mem : DataMem) (addr : BitVec 64) (bs : List UInt8)
    (len : bs.length ≤ 2^64) : (Mem.storeBytes mem addr bs).loadBytes addr bs.length = some bs := by
  unfold Mem.loadBytes
  have get (i : Nat) (hi : i < bs.length) :
      (Mem.storeBytes mem addr bs).get? (addr + BitVec.ofNat 64 i) = some bs[i] := by
    change (mem ∪ bs.At addr)[addr + BitVec.ofNat 64 i]? = _
    have h := get?_At_idx bs addr i (by omega) len
    rw [Std.ExtHashMap.get?_eq_getElem?] at h
    rw [Std.ExtHashMap.getElem?_union, h,
      List.getElem?_eq_getElem hi]
    rfl
  rw [show (List.range bs.length).map (fun i => (Mem.storeBytes mem addr bs).get? (addr + .ofNat 64 i))
      = bs.map some by
    apply List.ext_getElem <;> simp
    intro i hi _
    exact get i hi]
  simpa using (List.mapM_pure (m := Option) (f := id) (l := bs))

theorem loadStoredReturn (mem : DataMem) (addr : BitVec 64) (ra : Int64) :
    Mem.loadInt (Mem.storeInt mem addr 8 ra.toBitVec.toInt) addr 8 =
      some (ra.toBitVec.toNat : Int) := by
  unfold Mem.loadInt Mem.storeInt
  let r := ra.toBitVec
  have len := Int.toBytes_length 8 r.toInt
  have read := loadStoredBytes mem addr (Int.toBytes 8 r.toInt)
    (by rw [len]; decide)
  rw [len] at read
  rw [read]
  simp only [Option.map_some, Option.some.injEq, ofBytes_toBytes]
  change r.toInt % 18446744073709551616 = (r.toNat : Int)
  have := r.isLt
  simp only [BitVec.toInt_eq_msb_cond]
  split <;> omega

end KrakenPilot
