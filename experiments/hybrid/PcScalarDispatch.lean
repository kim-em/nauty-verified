import PcScalarRegisters

namespace NautyVerified.Hybrid.PcScalar.Dispatch

open CompCert4Lean Common.Values Foundation.Numbers.Rocq.Coq

/-- Sign-extended displacements are relative to the next instruction. -/
inductive Address where
  | base (reg : Reg64)
  | rip (displacement : Int64)
  deriving DecidableEq, Repr

inductive Instr where
  | load (dst : RegMm) (src : Address)
  | store (dst : Address) (src : RegMm)
  | loadGpr (dst : Reg64) (src : Address)
  | convertI32 (dst : RegMm) (src : Reg64)
  | mul (dst src : RegMm)
  | div (dst src : RegMm)
  | compare (a b : RegMm)
  | below (displacement : Int64)
  deriving DecidableEq, Repr

private def rel32 (a b c d : UInt8) : Int64 :=
  .ofInt ((BitVec.ofNat 32 (a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat)).toInt)

/-- Decode the ModR/M forms present in the linked 14-instruction group-size block. -/
def decode : List UInt8 → Option Instr
  | [0xf2,0x41,0x0f,0x10,0x0a] => some (.load .mm1 (.base .r10))
  | [0xf2,0x41,0x0f,0x2a,0xe6] => some (.convertI32 .mm4 .r14)
  | [0xf2,0x0f,0x59,0xcc] => some (.mul .mm1 .mm4)
  | [0x4c,0x8b,0x05,a,b,c,d] => some (.loadGpr .r8 (.rip (rel32 a b c d)))
  | [0xf2,0x41,0x0f,0x11,0x08] => some (.store (.base .r8) .mm1)
  | [0xf2,0x0f,0x10,0x35,a,b,c,d] => some (.load .mm6 (.rip (rel32 a b c d)))
  | [0x66,0x0f,0x2f,0xce] => some (.compare .mm1 .mm6)
  | [0x72,d] => some (.below (.ofInt d.toBitVec.toInt))
  | [0x4c,0x8b,0x1d,a,b,c,d] => some (.loadGpr .r11 (.rip (rel32 a b c d)))
  | [0xf2,0x41,0x0f,0x10,0x00] => some (.load .mm0 (.base .r8))
  | [0xf2,0x0f,0x10,0x2d,a,b,c,d] => some (.load .mm5 (.rip (rel32 a b c d)))
  | [0xf2,0x0f,0x5e,0xc5] => some (.div .mm0 .mm5)
  | [0xf2,0x41,0x0f,0x11,0x03] => some (.store (.base .r11) .mm0)
  | _ => none

private def Address.eval (a : Address) (s : MachineData) (next : Int64) : BitVec 64 :=
  match a with
  | .base r => s.regs.get64 r
  | .rip d => (next + d).toBitVec

private def read64 (s : MachineData) (a : BitVec 64) : Option (BitVec 64) :=
  (Mem.loadInt s.dmem a 8).map (BitVec.ofInt 64)

def flags (a b : BitVec 64) : StatusFlags :=
  match Lib.Floats.Float.compare ⟨a⟩ ⟨b⟩ with
  | none => ⟨true, true, false, true, false, false⟩
  | some .Lt => ⟨true, false, false, false, false, false⟩
  | some .Eq => ⟨false, false, false, true, false, false⟩
  | some .Gt => ⟨false, false, false, false, false, false⟩

/-- Upper MXCSR controls select masked exceptions, nearest-even rounding, and gradual
    underflow. Sticky bits 0..5 are projected out, as the block never reads MXCSR. -/
def supportedControl (mxcsr : UInt32) : Bool := mxcsr &&& 0xffffffc0 == 0x1f80

def arith (s : MachineData) (op : Binary) (dst src : RegMm) : Option MachineData := do
  let a := lane s.zmms dst
  let b := lane s.zmms src
  guard (!(nanBits a || nanBits b || nanBits (packed op a b)))
  return scalarUpdate s op dst src

/-- Execute one decoded operation. Scalar memory loads clear XMM bits 127..64.
    Scalar arithmetic and conversion preserve those bits. Mapped-memory access
    is required for every byte of a load or store. -/
def execute (op : Instr) (next : Int64) (s : MachineData) : Option MachineState := do
  match op with
  | .load dst src =>
    let v ← read64 s (src.eval s next)
    return ⟨{s with zmms := s.zmms.setLegacy (.xmm dst) (v.setWidth 128)}, next⟩
  | .store dst src =>
    let a := dst.eval s next
    let _ ← read64 s a
    return ⟨{s with dmem := Mem.storeInt s.dmem a 8 (lane s.zmms src).toInt}, next⟩
  | .loadGpr dst src =>
    let v ← read64 s (src.eval s next)
    return ⟨{s with regs := s.regs.set64 dst v}, next⟩
  | .convertI32 dst src =>
    let i := ((s.regs.get64 src).setWidth 32).toInt
    let f := Lib.Floats.Float.of_int (Lib.Integers.Int.repr (zOfInt i))
    let old := s.zmms.get512 dst
    return ⟨{s with zmms := s.zmms.set512 dst (old.replaceLow f.bits)}, next⟩
  | .mul dst src => return ⟨← arith s .mul dst src, next⟩
  | .div dst src => return ⟨← arith s .div dst src, next⟩
  | .compare a b =>
    return ⟨{s with status := flags (lane s.zmms a) (lane s.zmms b)}, next⟩
  | .below disp => return ⟨s, if s.status.cf then next + disp else next⟩

structure Row where
  pc : Int64
  bytes : List UInt8

def Row.run (r : Row) (control : UInt32) (s : MachineData) : Option MachineState := do
  guard (supportedControl control)
  let op ← decode r.bytes
  execute op (r.pc + Int64.ofNat r.bytes.length) s

/-- Look up the native PC, decode the bytes and execute the overlay there. All
    locations outside the block delegate to the supplied Kraken executable. -/
def step (rows : List Row) (control : UInt32) (base : Executable)
    (s : MachineState) (post : MachineState → Prop) : Prop :=
  match rows.find? (fun r => r.pc == s.pc) with
  | some r => ∃ t, r.run control s.data = some t ∧ post t
  | none => step1 base s post

end NautyVerified.Hybrid.PcScalar.Dispatch
