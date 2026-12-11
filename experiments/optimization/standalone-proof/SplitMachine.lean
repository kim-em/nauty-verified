import Kraken.Tactics
import SplitProgram

namespace NautyVerified.Standalone

local instance : Kraken.WellFormedLayout splitProgram := splitLayout

abbrev splitExe := splitProgram.toExecutable
abbrev SplitAt (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 splitExe) P ⟨s, splitExe.addrOf pc⟩

private theorem branch {k dest : Nat} {label : String} {cc : CondCode}
    (s : MachineData) {P : MachineState → Prop}
    (op : splitProgram[k]? = some (.instr (.regular .W64 .W64 (.jcc cc label))))
    (atLabel : splitProgram.findIdx? (·.isLabel label) = some dest)
    (go : SplitAt (if cc.interp s.status then dest else k+1) s P) : SplitAt k s P := by
  unfold SplitAt
  apply step_at op
  letI := splitExe.labels
  change Kraken.Effects.All _ (if cc.interp s.status then
    .done ⟨s, Kraken.label! label⟩ else .done ⟨s, splitExe.addrOf (k+1)⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf atLabel)]
  cases h : cc.interp s.status <;>
    simpa only [h, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, SplitAt] using go

/-- Entry restores the intended unsigned 32-bit interpretation of both indices. -/
theorem split_entry (s : MachineData) :
    SplitAt 1 s fun t => t.pc = splitExe.addrOf 3 ∧ t.data.dmem = s.dmem ∧
      t.data.regs = {s.regs with
        rdx := .ofBitVec (s.regs.rdx.toBitVec.setWidth 32 |>.setWidth 64),
        rcx := .ofBitVec (s.regs.rcx.toBitVec.setWidth 32 |>.setWidth 64)} := by
  unfold SplitAt
  sym => kstep 2; tactic =>
    exact Eventually.done _ ⟨rfl, rfl, rfl⟩

/-- The signed pointer test also handles the exhausted range ending at -1. -/
theorem split_compare (s : MachineData) (left right : Int)
    (hleft : s.regs.rdx.toBitVec = BitVec.ofInt 64 left)
    (hright : s.regs.rcx.toBitVec = BitVec.ofInt 64 right)
    (lb : 0 ≤ left) (lu : left < 2^32) (rb : -1 ≤ right) (ru : right < 2^32) :
    SplitAt 4 s fun t => t.pc = splitExe.addrOf (if right < left then 22 else 6) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  have sx : (BitVec.ofInt 64 left).toInt = left :=
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have sy : (BitVec.ofInt 64 right).toInt = right :=
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have diff : (BitVec.ofInt 64 left - BitVec.ofInt 64 right).toInt = left - right := by
    rw [BitVec.toInt_sub, sx, sy, Int.bmod_eq_of_le] <;> omega
  have sf : (BitVec.ofInt 64 left - BitVec.ofInt 64 right).msb = decide (left < right) := by
    rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero, diff]
    change decide (left - right < 0) = decide (left < right)
    have test : left - right < 0 ↔ left < right := by omega
    simp only [test]
  have zf : (BitVec.ofInt 64 left - BitVec.ofInt 64 right == BitVec.zero 64) = decide (left = right) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toInt_inj, diff]
    change left - right = 0 ↔ left = right
    omega
  have isZero : BitVec.ofInt 64 left - BitVec.ofInt 64 right = 0#64 ↔ left = right := by
    rw [← BitVec.toInt_inj, diff, BitVec.toInt_zero]
    omega
  unfold SplitAt
  sym => kstep 1; tactic =>
    apply branch (cc := .g) (label := "L38") _ rfl (dest := 22) rfl
    apply Eventually.done
    refine ⟨?_, rfl, rfl⟩
    simp (config := {zetaDelta := true}) only [CondCode.interp, hleft, hright,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.signed, sf, zf, sx, sy, diff]
    simp (config := {zetaDelta := true}) [hleft, hright, sf, zf, sx, sy, diff]
    simp only [isZero]
    by_cases gt : right < left
    · simp [gt, show right ≤ left by omega, show left ≠ right by omega]
    · by_cases eq : left = right
      · simp [gt, eq]
      · simp [gt, eq, show ¬right ≤ left by omega]

/-- The stored graph word uses nauty's MSB-first bit numbering. -/
def member (word : BitVec 64) (v : BitVec 32) : Bool :=
  word.getLsbD (v.toNat % 64 ^^^ 63)

/-- A split iteration reads the left label and tests membership in the row.
Neither input array is mutated at the end of this phase. -/
theorem split_test (s : MachineData) (v : BitVec 32) (word : BitVec 64)
    (hl : Mem.loadInt s.dmem (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec * 4#64) 4 =
      some (v.toNat : Int))
    (hr : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + BitVec.ofNat 64 (v >>> (6 : Nat)).toNat * 8#64) 8 =
      some (word.toNat : Int)) :
    SplitAt 6 s fun t =>
      t.pc = splitExe.addrOf (if member word v then 13 else 15) ∧
      t.data.dmem = s.dmem ∧
      t.data.regs = {s.regs with
        rax := .ofNat (v.toNat ^^^ 63),
        r8 := .ofBitVec (word ^^^ (1#64 <<< ((v.toNat ^^^ 63) % 64)))} := by
  unfold SplitAt
  sym => kstep 1; tactic =>
    simp only [address_size, BitVec.setWidth_eq, BitVec.ofInt_mul, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, Width.bits,
      MachineData.load, Width.bytes, Kraken.Effects.All_require_read_access, hl, Kraken.Effects.All]
    sym => kstep 2; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      repeat' apply And.intro
      all_goals sym => kstep 1; tactic =>
        sym => kstep 1; tactic =>
          have bound := v.isLt
          have m32 : v.toNat % 4294967296 = v.toNat := Nat.mod_eq_of_lt bound
          have m64 : v.toNat % 18446744073709551616 = v.toNat := by omega
          simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
            BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
            show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl,
            show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
            UInt64.toNat_shiftRight, UInt64.reduceToNat, BitVec.toNat_setWidth,
            BitVec.toNat_ofNat, m32, m64, MachineData.load, Width.bytes,
            Kraken.Effects.All_require_read_access]
          simp only [BitVec.toNat_ushiftRight] at hr
          simp only [BitVec.ofNat_toNat, UInt64.toNat, BitVec.toNat_setWidth,
            show 6 % 64 = 6 by decide, Nat.mod_eq_of_lt bound,
            Nat.mod_eq_of_lt (show v.toNat < 2^64 by omega), hr, Width.bits,
            BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt, Kraken.Effects.All]
          sym => kstep 1; tactic =>
            apply branch (cc := .ae) (label := "L25") _ rfl (dest := 15) rfl
            apply Eventually.done
            refine ⟨?_, rfl, ?_⟩
            · simp (config := {zetaDelta := true}) [CondCode.interp, member, Nat.shiftRight_zero, m64]
              rw [show (v.toNat ^^^ 63) % 64 = v.toNat % 64 ^^^ 63 from Nat.xor_mod_two_pow (n := 6)]
              split <;> rename_i h <;> simp [h]
            · simp (config := {zetaDelta := true}) [m64]
              apply UInt64.toBitVec_inj.mp
              apply BitVec.eq_of_toNat_eq
              exact BitVec.toNat_setWidth _ _

/-- A neighbour advances the left pointer without touching memory. -/
theorem split_advance (s : MachineData) :
    SplitAt 13 s fun t => t.pc = splitExe.addrOf 3 ∧
      t.data.regs = {s.regs with rdx := s.regs.rdx + 1} ∧ t.data.dmem = s.dmem := by
  unfold SplitAt
  sym => kstep 2; tactic =>
    apply Eventually.done
    refine ⟨rfl, ?_, rfl⟩
    simp (config := {zetaDelta := true}) <;> rfl

/-- The exact two stores of a swap, including the single-slot boundary case. -/
def swapMemory (mem : DataMem) (a b : BitVec 64) (left right : BitVec 32) : DataMem :=
  Mem.storeInt (Mem.storeInt mem a 4 right.toInt) b 4 left.toInt

/-- A non-neighbour is swapped into the final available slot. -/
theorem split_swap (s : MachineData) (left right : BitVec 32)
    (hax : s.regs.rax = UInt64.ofNat (left.toNat ^^^ 63))
    (lr : Mem.loadInt s.dmem (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 =
      some (right.toNat : Int))
    (ll : ∃ old, Mem.loadInt s.dmem (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec * 4#64) 4 =
      some old)
    (writable : ∃ old, Mem.loadInt
      (Mem.storeInt s.dmem (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec * 4#64) 4 right.toInt)
      (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 = some old) :
    SplitAt 16 s fun t => t.pc = splitExe.addrOf 3 ∧
      t.data.regs = {s.regs with
        rax := UInt64.ofNat left.toNat
        r8 := .ofBitVec (right.setWidth 64)
        rcx := s.regs.rcx - 1} ∧
      t.data.dmem = swapMemory s.dmem (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec * 4#64)
        (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64) left right := by
  obtain ⟨oldl, ll⟩ := ll
  obtain ⟨oldr, writable⟩ := writable
  unfold SplitAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq, BitVec.ofInt_mul,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, Width.bits,
      MachineData.load, Width.bytes, Kraken.Effects.All_require_read_access, lr, Kraken.Effects.All]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq, BitVec.ofInt_mul,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
        show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, Width.bits,
        MachineData.store, Width.bytes, Kraken.Effects.All_require_write_access, ll, Kraken.Effects.All,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show right.toNat < 2^64 from by have := right.isLt; omega)]
      sym => kstep 1; tactic =>
        simp (config := {zetaDelta := true}) [Kraken.Effects.All]
        repeat' apply And.intro
        all_goals sym => kstep 1; tactic =>
          simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq, BitVec.ofInt_mul,
            BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
            show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
            show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, Width.bits,
            MachineData.store, Width.bytes, Kraken.Effects.All_require_write_access, writable,
            Kraken.Effects.All]
          sym => kstep 2; tactic =>
            apply Eventually.done
            refine ⟨rfl, ?_, ?_⟩ <;> simp (config := {zetaDelta := true}) [swapMemory, hax]
            all_goals
              have bound := left.isLt
              simp only [Nat.mod_eq_of_lt (show left.toNat < 2^64 by omega),
                Nat.mod_eq_of_lt bound, BitVec.ofNat_toNat]
              first
              | solve
                | apply UInt64.toBitVec_inj.mp
                  change ((left.setWidth 32).setWidth 64 ^^^ 63#64 ^^^ 63#64) =
                    BitVec.ofNat 64 left.toNat
                  rw [BitVec.setWidth_eq, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
              | have numeral : UInt64.toNat (OfNat.ofNat 63) = 63 := rfl
                simp only [numeral, show 63 % 4294967296 = 63 by decide,
                  Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, BitVec.toInt_eq_toNat_bmod]

/-- The return uses the incoming stack and leaves all data memory intact. -/
theorem split_return (s : MachineData) (ra : Int64)
    (slot : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    SplitAt 23 s fun t => t.pc = ra ∧ t.data.dmem = s.dmem ∧
      t.data.regs = {s.regs with
        rax := .ofBitVec (s.regs.rdx.toBitVec.setWidth 32 |>.setWidth 64)
        rsp := s.regs.rsp + 8} := by
  unfold SplitAt
  sym => kstep 2; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load, Width.bytes, slot,
      Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    apply Eventually.done
    simp (config := {zetaDelta := true}) <;> rfl

end NautyVerified.Standalone
