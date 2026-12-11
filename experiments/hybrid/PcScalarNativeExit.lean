import PcScalarMemory

namespace NautyVerified.Hybrid.PcScalar.Dispatch

open CompCert4Lean Foundation.Numbers.Rocq.Coq

private theorem runFrom (c : UInt32) (mode : supportedControl c = true)
    (pc next : Int64) (op : Instr) (s : MachineData) (n : Nat) (r : Row)
    (fetch : linkedRows.find? (fun r => r.pc == pc) = some r)
    (instruction : decode r.bytes = some op) (size : r.pc + Int64.ofNat r.bytes.length = next) :
    run c (n+1) ⟨s,pc⟩ = (execute op next s).bind (run c n) := by
  simp [run, fetch, Row.run, mode, guard, instruction, size]

private theorem at387 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x402159⟩ = (execute (.load .mm1 (.base .r10)) 0x40215e s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x402159,[0xf2,0x41,0xf,0x10,0xa]⟩ rfl rfl rfl

private theorem at388 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x40215e⟩ = (execute (.convertI32 .mm4 .r14) 0x402163 s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x40215e,[0xf2,0x41,0xf,0x2a,0xe6]⟩ rfl rfl rfl

private theorem at389 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x402163⟩ = (execute (.mul .mm1 .mm4) 0x402167 s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x402163,[0xf2,0xf,0x59,0xcc]⟩ rfl rfl rfl

private theorem at390 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x402167⟩ = (execute (.loadGpr .r8 (.rip 0xd83a)) 0x40216e s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x402167,[0x4c,0x8b,0x5,0x3a,0xd8,0x0,0x0]⟩ rfl rfl rfl

private theorem at391 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x40216e⟩ = (execute (.store (.base .r8) .mm1) 0x402173 s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x40216e,[0xf2,0x41,0xf,0x11,0x8]⟩ rfl rfl rfl

private theorem at392 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x402173⟩ = (execute (.load .mm6 (.rip 0x9e9d)) 0x40217b s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x402173,[0xf2,0xf,0x10,0x35,0x9d,0x9e,0x0,0x0]⟩ rfl rfl rfl

private theorem at393 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x40217b⟩ = (execute (.compare .mm1 .mm6) 0x40217f s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x40217b,[0x66,0xf,0x2f,0xce]⟩ rfl rfl rfl

private theorem at394 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x40217f⟩ = (execute (.below 0x3e) 0x402181 s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x40217f,[0x72,0x3e]⟩ rfl rfl rfl

private theorem at395 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x402181⟩ = (execute (.loadGpr .r11 (.rip 0xd820)) 0x402188 s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x402181,[0x4c,0x8b,0x1d,0x20,0xd8,0x0,0x0]⟩ rfl rfl rfl

private theorem at396 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x402188⟩ = (execute (.loadGpr .r8 (.rip 0xd819)) 0x40218f s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x402188,[0x4c,0x8b,0x5,0x19,0xd8,0x0,0x0]⟩ rfl rfl rfl

private theorem at397 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x40218f⟩ = (execute (.load .mm0 (.base .r8)) 0x402194 s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x40218f,[0xf2,0x41,0xf,0x10,0x0]⟩ rfl rfl rfl

private theorem at398 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x402194⟩ = (execute (.load .mm5 (.rip 0x9e7c)) 0x40219c s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x402194,[0xf2,0xf,0x10,0x2d,0x7c,0x9e,0x0,0x0]⟩ rfl rfl rfl

private theorem at399 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x40219c⟩ = (execute (.div .mm0 .mm5) 0x4021a0 s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x40219c,[0xf2,0xf,0x5e,0xc5]⟩ rfl rfl rfl

private theorem at400 (c : UInt32) (h : supportedControl c = true) (s : MachineData) (n : Nat) :
    run c (n+1) ⟨s,0x4021a0⟩ = (execute (.store (.base .r11) .mm0) 0x4021a5 s).bind (run c n) :=
  runFrom c h _ _ _ s n ⟨0x4021a0,[0xf2,0x41,0xf,0x11,0x3]⟩ rfl rfl rfl

def threshold : BitVec 64 := 4756540486875873280#64

def signedFactor (s : MachineData) : BitVec 64 :=
  (Lib.Floats.Float.of_int (Lib.Integers.Int.repr
    (zOfInt ((s.regs.get64 .r14).setWidth 32).toInt))).bits

def slotRead (m : DataMem) (address value : BitVec 64) :=
  Mem.loadInt m address 8 = some (value.toNat : Int)

def writeField (m : DataMem) (addr v : BitVec 64) := Mem.storeInt m addr 8 v.toInt

private theorem written (m : DataMem) (addr v : BitVec 64) :
    slotRead (writeField m addr v) addr v :=
  KrakenPilot.loadStoredReturn m addr (Int64.ofBitVec v)

private theorem low64 (w : BitVec 512) (v : BitVec 64) : (w.replaceLow v).setWidth 64 = v := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.setWidth_eq]
  bv_decide

private theorem low128 (w : BitVec 512) (v : BitVec 64) :
    (w.replaceLow (v.setWidth 128)).setWidth 64 = v := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.setWidth_eq]
  bv_decide

private theorem lane_write (rs : RegZmms) (r d : RegMm) (v : AvxWidth.W512.type) :
    lane (rs.set512 d v) r = (if r = d then v.setWidth 64 else lane rs r) := by
  cases r <;> cases d <;> rfl

private theorem low64x (v : AvxWidth.W512.type) (x : BitVec 64) :
    (v.replaceLow x).setWidth 64 = x := low64 _ _

private theorem lowLoad (rs : RegZmms) (r d : RegMm) (x : BitVec 64) :
    lane (rs.setLegacy (.xmm d) (x.setWidth 128)) r = (if r = d then x else lane rs r) := by
  change lane (rs.set512 d ((rs.get512 d).replaceLow (x.setWidth 128))) r = _
  rw [lane_write]
  split <;> first | exact low128 _ _ | rfl

private theorem readGpr (rs : Reg64s) (d r : Reg64) (v : BitVec 64) :
    (rs.set64 d v).get64 r = (if r = d then v else rs.get64 r) := by
  cases d <;> cases r <;> rfl

/-- The full memory and exit PC reached by the decoder on symbolic entry data. -/
def nativeResult (c : UInt32) (n : Nat) (s : MachineData) : Option (Int64 × DataMem) := do
  let t ← run c n ⟨s, entry⟩
  return (t.pc, t.data.dmem)

def nativeWithRegs (c : UInt32) (n : Nat) (s : MachineData) : Option (Int64 × DataMem × Reg64s) := do
  let t ← run c n ⟨s, entry⟩
  return (t.pc, t.data.dmem, t.data.regs)

def outputGprs (regs : Reg64s) (addr : BitVec 64) (small : Bool) :=
  let first := regs.set64 .r8 addr
  if small then first else (first.set64 .r11 addr).set64 .r8 addr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem native_exit_regs (c : UInt32) (mode : supportedControl c = true) (s : MachineData)
    (addr initial : BitVec 64) (r10 : s.regs.get64 .r10 = addr)
    (stats : slotRead s.dmem 0x40f9a8 addr) (field : slotRead s.dmem addr initial)
    (literal : slotRead s.dmem 0x40c018 threshold)
    (apartPtr : Apart 0x40f9a8 addr) (apartLit : Apart 0x40c018 addr)
    (ha : nanBits initial = false) (hb : nanBits (signedFactor s) = false)
    (hp : nanBits (packed .mul initial (signedFactor s)) = false)
    (hq : nanBits (packed .div (packed .mul initial (signedFactor s)) threshold) = false) :
    let prod := packed .mul initial (signedFactor s)
    let scaled := packed .div prod threshold
    let taken := (flags prod threshold).cf
    nativeWithRegs c (if taken then 8 else 14) s =
      some (if taken then exitSmall else exitScaled,
        let updated := writeField s.dmem addr prod
        (if taken then updated else writeField updated addr scaled), outputGprs s.regs addr taken) := by
  dsimp only
  let factor := signedFactor s
  let prod := packed .mul initial factor
  let scaled := packed .div prod threshold
  let updated := writeField s.dmem addr prod
  have ptrAfter : slotRead updated 0x40f9a8 addr := (load_other prod apartPtr).trans stats
  have litAfter : slotRead updated 0x40c018 threshold := (load_other prod apartLit).trans literal
  have fieldAfter : slotRead updated addr prod := written s.dmem addr prod
  have nthr : nanBits threshold = false := by decide +kernel
  simp only [slotRead] at stats field literal ptrAfter litAfter fieldAfter
  change nativeWithRegs c (if (flags prod threshold).cf then 8 else 14) s =
    some (if (flags prod threshold).cf then exitSmall else exitScaled,
      (if (flags prod threshold).cf then updated else writeField updated addr scaled), outputGprs s.regs addr (flags prod threshold).cf)
  have fac : (Lib.Floats.Float.of_int (Lib.Integers.Int.repr
       (zOfInt ((s.regs.get64 .r14).setWidth 32).toInt))).bits = factor := rfl
  have hprod : packed .mul initial factor = prod := rfl
  have hscaled : packed .div prod threshold = scaled := rfl
  change nanBits factor = false at hb
  change nanBits prod = false at hp
  change nanBits scaled = false at hq
  have pdef : Mem.storeInt s.dmem addr 8 prod.toInt = updated := rfl
  cases taken : (flags prod threshold).cf <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals
    simp only [nativeWithRegs, entry, at387 _ mode, execute, Address.eval, read64, r10, field,
      Option.map_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Option.bind_some, pure, Bind.bind]
  all_goals
    simp only [at388 _ mode, at389 _ mode, execute, arith, fac, scalarUpdate, lane_write,
      lowLoad, low64x, hprod, reduceCtorEq, ite_false, ite_true, ha, hb, hp,
      guard, Bool.false_or, Bool.not_false, Option.bind_some, pure, Bind.bind]

  all_goals
    simp only [at390 _ mode, at391 _ mode, at392 _ mode, at393 _ mode, at394 _ mode, execute,
      Address.eval, read64, readGpr, lane_write, low64x, lowLoad, taken,
      show (0x40216e + 0xd83a : Int64).toBitVec = (0x40f9a8 : BitVec 64) from rfl,
      show (0x40217b + 0x9e9d : Int64).toBitVec = (0x40c018 : BitVec 64) from rfl,
      stats, field, pdef, litAfter, reduceCtorEq, ite_false, ite_true,
      Bool.false_eq_true, Option.map_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Option.bind_some, pure, Bind.bind]
  · simp only [at395 _ mode, at396 _ mode, at397 _ mode, at398 _ mode, at399 _ mode, at400 _ mode,
      execute, arith, Address.eval, read64, readGpr, lowLoad, lane_write, low64x, scalarUpdate,
      show (0x402188 + 0xd820 : Int64).toBitVec = (0x40f9a8 : BitVec 64) from rfl,
      show (0x40218f + 0xd819 : Int64).toBitVec = (0x40f9a8 : BitVec 64) from rfl,
      show (0x40219c + 0x9e7c : Int64).toBitVec = (0x40c018 : BitVec 64) from rfl,
      ptrAfter, fieldAfter, litAfter, hscaled, hp, nthr, hq, guard,
      reduceCtorEq, ite_false, ite_true, Bool.false_or, Bool.not_false,
      Option.map_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Option.bind_some, pure, Bind.bind]
    rfl
  · rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem native_exit (c : UInt32) (mode : supportedControl c = true) (s : MachineData)
    (addr initial : BitVec 64) (r10 : s.regs.get64 .r10 = addr)
    (stats : slotRead s.dmem 0x40f9a8 addr) (field : slotRead s.dmem addr initial)
    (literal : slotRead s.dmem 0x40c018 threshold)
    (apartPtr : Apart 0x40f9a8 addr) (apartLit : Apart 0x40c018 addr)
    (ha : nanBits initial = false) (hb : nanBits (signedFactor s) = false)
    (hp : nanBits (packed .mul initial (signedFactor s)) = false)
    (hq : nanBits (packed .div (packed .mul initial (signedFactor s)) threshold) = false) :
    let prod := packed .mul initial (signedFactor s)
    let scaled := packed .div prod threshold
    let taken := (flags prod threshold).cf
    nativeResult c (if taken then 8 else 14) s =
      some (if taken then exitSmall else exitScaled,
        let updated := writeField s.dmem addr prod
        if taken then updated else writeField updated addr scaled) := by
  have full := native_exit_regs c mode s addr initial r10 stats field literal apartPtr apartLit ha hb hp hq
  dsimp only at full ⊢
  cases h : run c (if (flags (packed .mul initial (signedFactor s)) threshold).cf then 8 else 14) ⟨s,entry⟩ <;> simp [nativeResult,nativeWithRegs,h] at full ⊢
  exact ⟨full.1,full.2.1⟩

end NautyVerified.Hybrid.PcScalar.Dispatch
