import SplitMemory
import HexGraphIso.Nauty.Search.State

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty

def counterIncrement : Directive := .instr (.regular .W64 .W64
  (.inc (.mem ⟨some (.reg .r14), none, .int64 184⟩)))

/-- A canonical replacement increments the same 64-bit counter the dense
    harness writes; covers carries through bit 31 and wraparound at bit 64. -/
theorem counter_step {p : Program} [Kraken.WellFormedLayout p] {i : Nat}
    (linked : p[i]? = some counterIncrement) (s : MachineData) (st : SearchState n κ)
    (level sr : Nat)
    (input : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 184#64) 8 =
      some ((BitVec.ofNat 64 st.canupdates).toNat : Int)) :
    Eventually (step1 p.toExecutable) (fun t => t.pc = p.toExecutable.addrOf (i+1) ∧
      t.data.regs = s.regs ∧
      Mem.loadInt t.data.dmem (s.regs.r14.toBitVec + 184#64) 8 =
        some ((BitVec.ofNat 64 (install level sr st).canupdates).toNat : Int) ∧
      ∀ a w, ByteDisjoint a w (s.regs.r14.toBitVec + 184#64) 8 →
        Mem.loadInt t.data.dmem a w = Mem.loadInt s.dmem a w) ⟨s, p.toExecutable.addrOf i⟩ := by
  apply step_at linked
  simp (config := {zetaDelta := true}) only [counterIncrement, Directive.interp, Instr.interp,
    Operation.interp, RegOrMem.interp, MachineData.set, AddrExpr.interp, Kraken.Effects.All,
    BitVec.toAddressSize, BitVec.take, BitVec.signed, Reg64s.get64,
    address_size, Width.bits, Width.bytes,
    BitVec.setWidth_eq, BitVec.ofInt_toInt, ConstExpr.interp!,
    Int64.reduceToInt, BitVec.ofInt_add, MachineData.load, MachineData.store,
    Kraken.Effects.All_require_read_access]
  have addr : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
  simp only [BitVec.extractLsb'_eq_self, addr, BitVec.add_zero, show BitVec.ofInt 64 (184 : Int) = 184#64 by rfl,
    input, Kraken.Effects.All, Kraken.Effects.All_require_write_access, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat]
  apply Eventually.done
  refine ⟨rfl, rfl, ?_, fun a w sep => load_store_other _ _ _ _ _ _ sep⟩
  let x := BitVec.ofNat 64 (st.canupdates + 1)
  have add : BitVec.ofNat 64 st.canupdates + 1 = x := by simp [x, BitVec.ofNat_add]
  simp only [BitVec.setWidth_eq] at *
  rw [add]
  change Mem.loadInt (Mem.storeInt _ _ 8 x.toInt) _ 8 = some (x.toNat : Int)
  have eqv : Int.toBytes 8 x.toInt = Int.toBytes 8 x.toNat := by
    change Int.toBytes 8 (x.toInt) = Int.toBytes 8 (x.toNat : Int)
    rw [← Int.toBytes_emod]
    congr 1
    have h : (x.toNat : Int) < 2^64 := by exact_mod_cast x.isLt
    simp [BitVec.toInt_eq_msb_cond, Int.take]
    split <;> omega
  unfold Mem.storeInt
  rw [eqv]
  exact load_store_same _ _ _ _ (by decide) (by omega) (by exact_mod_cast x.isLt)

end NautyVerified.Standalone
