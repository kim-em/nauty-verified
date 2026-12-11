import PcScalarArithmetic
import Kraken.X64.OmniSemantics

namespace NautyVerified.Hybrid.PcScalar

open CompCert4Lean

def lane (s : RegZmms) (r : RegMm) : BitVec 64 := (s.get512 r).setWidth 64

/-- Register update for the legacy (non-VEX) binary64 arithmetic encodings.
    The high 448 bits of the destination survive the scalar operation. -/
def scalarUpdate (s : MachineData) (op : Binary) (dst src : RegMm) : MachineData :=
  let old := s.zmms.get512 dst
  let value := packed op (lane s.zmms dst) (lane s.zmms src)
  { s with zmms := s.zmms.set512 dst (old.replaceLow value) }

private theorem read_write (regs : RegZmms) (dst : RegMm) (new : BitVec 512) :
    (regs.set512 dst new).get512 dst = new := by cases dst <;> rfl

private theorem replace_lane (old : BitVec 512) (new : BitVec 64) :
    (old.replaceLow new).setWidth 64 = new ∧
    (old.replaceLow new).drop 64 = old.drop 64 := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.setWidth_eq]
  bv_decide

/-- Physical scalar destination agrees with the CompCert binary64 result, and
    the high lanes, integer registers, flags, and memory have their old values. -/
theorem scalar_registers (s : MachineData) (op : Binary) (dst src : RegMm)
    (ha : nanBits (lane s.zmms dst) = false) (hb : nanBits (lane s.zmms src) = false)
    (hr : nanBits (packed op (lane s.zmms dst) (lane s.zmms src)) = false) :
    let a : Lib.Floats.float := ⟨lane s.zmms dst⟩
    let b : Lib.Floats.float := ⟨lane s.zmms src⟩
    let expected := match op with
      | .add => Lib.Floats.Float.add a b
      | .mul => Lib.Floats.Float.mul a b
      | .div => Lib.Floats.Float.div a b
    let t := scalarUpdate s op dst src
    lane t.zmms dst = expected.bits ∧
      (t.zmms.get512 dst).drop 64 = (s.zmms.get512 dst).drop 64 ∧
      t.regs = s.regs ∧ t.status = s.status ∧ t.dmem = s.dmem := by
  dsimp only
  let value := packed op (lane s.zmms dst) (lane s.zmms src)
  have pair := replace_lane (s.zmms.get512 dst) value
  have eq := binary64_agrees op _ _ ha hb hr
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · calc
      _ = value := by simpa only [scalarUpdate, lane, read_write, value] using pair.1
      _ = _ := by cases op <;> exact eq.symm
  · simpa only [scalarUpdate, read_write, value] using pair.2

end NautyVerified.Hybrid.PcScalar
