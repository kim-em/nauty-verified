import Kraken.Tactics
import DiscreteProgram
import DiscreteWord

namespace DiscreteMachine

local instance : Kraken.WellFormedLayout program := layout

/-- The linked BTC/ADC pair appends the selected bit to the accumulator,
    independently of the values of the flags that BTC leaves undefined. -/
theorem append_bit (s : MachineData) :
    let exe := program.toExecutable
    Eventually (step1 exe)
      (fun t => t.pc = exe.addrOf 49 ∧
        t.data.regs.rax.toBitVec = s.regs.rax.toBitVec + s.regs.rax.toBitVec +
          (BitVec.ofBool (s.regs.r8.toBitVec.getLsbD (s.regs.rcx.toNat % 64))).setWidth 64)
      ⟨s, exe.addrOf 47⟩ := by
  dsimp only
  sym => kstep 2; tactic =>
    apply Eventually.done
    constructor
    · rfl
    · simp (config := {zetaDelta := true})
      cases s.regs.r8.toBitVec.getLsbD (s.regs.rcx.toNat % 64) <;> rfl

open NautyVerified.Optimization.DiscreteWord

private abbrev bitsExe := program.toExecutable
private abbrev BitsAt (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 bitsExe) P ⟨s, bitsExe.addrOf pc⟩

/-- Fields carried by an inner iteration from the surrounding loops. -/
def BitFrame (s t : MachineData) : Prop :=
  {t.regs with rax := s.regs.rax, rcx := s.regs.rcx, rdx := s.regs.rdx, r8 := s.regs.r8} =
    s.regs ∧ t.dmem = s.dmem ∧ t.df = s.df ∧ t.zmms = s.zmms

theorem BitFrame.trans {s t u : MachineData} (st : BitFrame s t) (tu : BitFrame t u) :
    BitFrame s u := by
  rcases st with ⟨st, hm, hdf, hz⟩
  rcases tu with ⟨tu, hm', hdf', hz'⟩
  refine ⟨?_, hm'.trans hm, hdf'.trans hdf, hz'.trans hz⟩
  rw [← st, ← tu]

/-- An actual label load, row load and BTC/ADC on the linked executable. -/
theorem load_append_bit (s : MachineData) (lab : Nat → BitVec 32) (row : Nat → BitVec 64)
    (col : Nat) (hc : s.regs.rdx = UInt64.ofNat col)
    (hl : Mem.loadInt s.dmem (s.regs.rsi.toBitVec + BitVec.ofNat 64 col * 4#64) 4 =
      some ((lab col).toNat : Int))
    (hr : let i := (lab col >>> (6 : Nat)).toNat
      Mem.loadInt s.dmem (s.regs.rbx.toBitVec + BitVec.ofNat 64 i * 8#64) 8 =
        some ((row i).toNat : Int)) :
    BitsAt 42 s fun t => t.pc = bitsExe.addrOf 49 ∧ BitFrame s t.data ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rax.toBitVec = adc s.regs.rax.toBitVec (extract row (lab col)) := by
  unfold BitsAt
  sym => kstep 1; tactic =>
    simp only [address_size, BitVec.setWidth_eq, BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt,
      BitVec.ofNat_uInt64ToNat, hc, show (UInt64.ofNat col).toBitVec = BitVec.ofNat 64 col from rfl,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, Width.bits, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt,
      MachineData.load, Width.bytes, Kraken.Effects.All_require_read_access]
    rw [hl]
    simp only [Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt]
    sym => kstep 2; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      repeat' apply And.intro
      all_goals sym => kstep 2; tactic =>
        have bound := (lab col).isLt
        have m32 : (lab col).toNat % 4294967296 = (lab col).toNat := Nat.mod_eq_of_lt bound
        have m64 : (lab col).toNat % 18446744073709551616 = (lab col).toNat := by omega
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
          Nat.mod_eq_of_lt (show (lab col).toNat < 2^64 by omega), hr, Width.bits, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt, Kraken.Effects.All]
        sym => kstep 2; tactic =>
          apply Eventually.done
          refine ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
          simp (config := {zetaDelta := true}) [adc, extract, Nat.shiftRight_zero, m64]
          rw [show ((lab col).toNat ^^^ 63) % 64 = (lab col).toNat % 64 ^^^ 63 from
            Nat.xor_mod_two_pow (n := 6)]
          cases (row ((lab col).toNat >>> 6)).getLsbD ((lab col).toNat % 64 ^^^ 63) <;> rfl

private theorem branchBits {k dest : Nat} {label : String} {cc : CondCode}
    (s : MachineData) {P : MachineState → Prop}
    (op : program[k]? = some (.instr (.regular .W64 .W64 (.jcc cc label))))
    (atLabel : program.findIdx? (·.isLabel label) = some dest)
    (go : BitsAt (if cc.interp s.status then dest else k+1) s P) : BitsAt k s P := by
  unfold BitsAt
  apply step_at op
  letI := bitsExe.labels
  change Kraken.Effects.All _ (if cc.interp s.status then
    .done ⟨s, Kraken.label! label⟩ else .done ⟨s, bitsExe.addrOf (k+1)⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf atLabel)]
  cases h : cc.interp s.status <;>
    simpa only [h, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, BitsAt] using go

private theorem reduce (v : BitVec 32) :
    (BitVec.ofNat 64 (v.toNat % 2^64)).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hv := v.isLt
  omega

private theorem carry (x y : BitVec 32) :
    (((x-y).toNat : Int) != (x.toNat : Int) - y.toNat) = true ↔ x < y := by
  rw [bne_iff_ne, BitVec.lt_def, BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  omega

/-- Advance the column and follow the boundary or comparison branch. -/
theorem bit_control (s : MachineData) (col n : BitVec 32)
    (hc : s.regs.rdx.toBitVec.setWidth 32 = col) (hn : s.regs.r10.toBitVec.setWidth 32 = n) :
    let next := col + 1#32
    BitsAt 49 s fun t =>
      t.pc = bitsExe.addrOf (if (next &&& 63#32) == 0#32 then 57 else
        if next < n then 41 else 54) ∧
      BitFrame s t.data ∧ t.data.regs.rdx.toBitVec = next.setWidth 64 ∧
      t.data.regs.rax = s.regs.rax := by
  intro next
  unfold BitsAt
  sym => kstep 2; tactic =>
    apply branchBits (k := 51) (cc := .z) (label := "Lb6") _ rfl (dest := 57) rfl
    have a : BitVec.ofNat 32 (s.regs.rdx.toBitVec.toNat) = col := hc
    have b : BitVec.ofNat 32 (s.regs.r10.toBitVec.toNat) = n := hn
    simp (config := {zetaDelta := true}) only [CondCode.interp, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.toNat_setWidth, BitVec.setWidth_eq, a]
    simp only [reduce]
    simp only [show (1 : BitVec 32) = 1#32 from rfl]
    simp only [show BitVec.zero 32 = 0#32 from rfl]
    by_cases h : (col + 1#32 &&& 63#32) = 0#32
    · simp only [h, beq_self_eq_true, ite_true]
      exact Eventually.done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · have hh : (col + 1#32 &&& 63#32 == 0#32) = false := by simpa using h
      simp only [hh, Bool.false_eq_true, ite_false]
      unfold BitsAt
      sym => kstep 1; tactic =>
        apply branchBits (k := 53) (cc := .b) (label := "L88") _ rfl (dest := 41) rfl
        simp (config := {zetaDelta := true}) only [CondCode.interp, Nat.shiftRight_zero,
          BitVec.ofNat_toNat, BitVec.toNat_setWidth, BitVec.setWidth_eq, b, reduce,
          BitVec.unsigned]
        simp only [carry]
        exact Eventually.done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The linked variable shift pads a partial accumulator. -/
theorem bit_padding (s : MachineData) (col : BitVec 32)
    (hc : s.regs.rdx.toBitVec.setWidth 32 = col) :
    BitsAt 54 s fun t =>
      t.pc = bitsExe.addrOf 57 ∧ BitFrame s t.data ∧
      t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rax.toBitVec = s.regs.rax.toBitVec <<< shiftCount col := by
  unfold BitsAt
  sym => kstep 3; tactic =>
    have a : BitVec.ofNat 32 (s.regs.rdx.toBitVec.toNat) = col := hc
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.toNat_setWidth, UInt64.toNat, a, reduce]
    have count (v : BitVec 32) :
        (BitVec.ofNat 8 (v.toNat % 2^64)).toNat &&& 63 = (v.setWidth 6).toNat := by
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth,
        show 63 = 2^6-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      omega
    simp only [count, show ((-col).setWidth 6).toNat = shiftCount col from rfl]
    have hlt : shiftCount col < 64 := ((-col).setWidth 6).isLt
    by_cases zero : shiftCount col = 0
    · simp only [zero, beq_self_eq_true, ite_true, Kraken.Effects.All, BitVec.shiftLeft_zero]
      exact Eventually.done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · have nz : (shiftCount col == 0) = false := by simpa using zero
      simp only [nz, Bool.false_eq_true, ↓reduceIte, hlt, Kraken.Effects.All]
      intro af
      split
      · exact Eventually.done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · intro of
        exact Eventually.done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- STOSQ stores the accumulated word and advances the destination by eight bytes. -/
theorem store_word (s : MachineData) (forward : s.df = false)
    (slot : ∃ value, Mem.loadInt s.dmem s.regs.rdi.toBitVec 8 = some value) :
    BitsAt 57 s fun t => t.pc = bitsExe.addrOf 59 ∧
      t.data.regs = {s.regs with rdi := ⟨s.regs.rdi.toBitVec + BitVec.ofInt 64 8⟩} ∧
      t.data.dmem = Mem.storeInt s.dmem s.regs.rdi.toBitVec 8 s.regs.rax.toBitVec.toInt ∧
      t.data.df = s.df ∧ t.data.zmms = s.zmms := by
  obtain ⟨value, hv⟩ := slot
  unfold BitsAt
  sym => kstep 1; tactic =>
    have ptr : @MachineData.stringPtr ⟨.W64⟩ s .rdi = s.regs.rdi.toBitVec := by
      simp [MachineData.stringPtr, Reg64s.get, Reg64s.get64, Reg.base, Reg.offset,
        BitVec.drop, BitVec.take, address_size]
    simp (config := {zetaDelta := true}) only [ite_false, forward, Bool.false_eq_true,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, ptr, MachineData.store, Width.bytes, Kraken.Effects.All_require_write_access,
      hv, Kraken.Effects.All]
    apply Eventually.done
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    simp [MachineData.stepString, Reg64s.get, Reg64s.set, Reg64s.get64, Reg64s.set64,
      Reg.base, Reg.offset, BitVec.drop, BitVec.take, address_size]

private theorem col_eq (col : BitVec 32) :
    (UInt64.ofNat col.toNat).toBitVec = col.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  rfl

private theorem col_low (col : BitVec 32) : (col.setWidth 64).setWidth 32 = col := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have h := col.isLt
  omega

private theorem at_state {pc : Nat} {s : MachineState} {P : MachineState → Prop}
    (h : s.pc = bitsExe.addrOf pc) (run : BitsAt pc s.data P) :
    Eventually (step1 bitsExe) P s := by
  cases s
  cases h
  exact run

/-- A successful result of the pure instruction loop is realized by the linked
    instructions, with all memory and surrounding loop registers preserved. -/
theorem execute_bits (s : MachineData) (row : Nat → BitVec 64) (lab : Nat → BitVec 32)
    (n : BitVec 32) (fuel : Nat) (col : BitVec 32) (acc : BitVec 64)
    (finish : BitVec 32) (word : BitVec 64)
    (hc : s.regs.rdx = UInt64.ofNat col.toNat) (hn : s.regs.r10.toBitVec.setWidth 32 = n)
    (ha : s.regs.rax.toBitVec = acc)
    (within : col < n)
    (hl : ∀ i, i < n.toNat → Mem.loadInt s.dmem (s.regs.rsi.toBitVec + BitVec.ofNat 64 i * 4#64) 4 =
      some ((lab i).toNat : Int))
    (hr : ∀ j, j < n.toNat → let i := (lab j >>> (6 : Nat)).toNat
      Mem.loadInt s.dmem (s.regs.rbx.toBitVec + BitVec.ofNat 64 i * 8#64) 8 =
        some ((row i).toNat : Int))
    (run : runBits row lab n fuel col acc = some (finish, word)) :
    BitsAt 42 s fun t => t.pc = bitsExe.addrOf 57 ∧ BitFrame s t.data ∧
      t.data.regs.rdx.toBitVec = finish.setWidth 64 ∧ t.data.regs.rax.toBitVec = word := by
  induction fuel generalizing s col acc with
  | zero => simp [runBits] at run
  | succ fuel ih =>
    have pre := load_append_bit s lab row col.toNat hc (hl _ within) (hr _ within)
    apply eventually_trans _ _ _ _ pre
    rintro a ⟨apc, af, adx, aax⟩
    have ac : a.data.regs.rdx.toBitVec.setWidth 32 = col := by
      rw [adx, hc, col_eq, col_low]
    have an : a.data.regs.r10.toBitVec.setWidth 32 = n := by
      rw [show a.data.regs.r10 = s.regs.r10 by simpa only using congrArg Reg64s.r10 af.1, hn]
    have control := bit_control a.data col n ac an
    apply eventually_trans _ _ _ _ (at_state apc control)
    rintro b ⟨bpc, bf, bdx, bax⟩
    have frame := af.trans bf
    have accum : b.data.regs.rax.toBitVec = adc acc (extract row (lab col.toNat)) := by
      rw [bax, aax, ha]
    have newCol : b.data.regs.rdx = UInt64.ofNat (col + 1#32).toNat := by
      apply UInt64.toBitVec_inj.mp
      rw [bdx, col_eq]
    by_cases boundary : (col + 1#32 &&& 63#32) = 0#32
    · simp [runBits, repeats, pad, boundary] at run
      simp only [boundary, beq_self_eq_true, ite_true] at bpc
      exact Eventually.done _ ⟨bpc, frame, run.1 ▸ bdx, run.2 ▸ accum⟩
    · by_cases repeatBit : col + 1#32 < n
      · simp [runBits, repeats, boundary, repeatBit] at run
        have bb : (col + 1#32 &&& 63#32 == 0#32) = false := by simpa using boundary
        simp only [bb, Bool.false_eq_true, ite_false, repeatBit, ite_true] at bpc
        have bn : b.data.regs.r10.toBitVec.setWidth 32 = n := by
          rw [show b.data.regs.r10 = s.regs.r10 by simpa only using congrArg Reg64s.r10 frame.1, hn]
        have bl : ∀ i, i < n.toNat → Mem.loadInt b.data.dmem (b.data.regs.rsi.toBitVec + BitVec.ofNat 64 i * 4#64) 4 =
            some ((lab i).toNat : Int) := by
          intro i hi
          rw [frame.2.1, show b.data.regs.rsi = s.regs.rsi by simpa only using congrArg Reg64s.rsi frame.1]
          exact hl i hi
        have br : ∀ j, j < n.toNat → let i := (lab j >>> (6 : Nat)).toNat
            Mem.loadInt b.data.dmem (b.data.regs.rbx.toBitVec + BitVec.ofNat 64 i * 8#64) 8 =
              some ((row i).toNat : Int) := by
          intro j hj
          dsimp only
          rw [frame.2.1, show b.data.regs.rbx = s.regs.rbx by simpa only using congrArg Reg64s.rbx frame.1]
          exact hr j hj
        have rest := ih b.data (col + 1#32) _ newCol bn accum repeatBit bl br run
        have bpc' : b.pc = bitsExe.addrOf 42 :=
          bpc.trans (show bitsExe.addrOf 41 = bitsExe.addrOf 42 by decide)
        exact eventually_weaken _ _ _ _ (fun t ⟨pc, fr, dx, ax⟩ => ⟨pc, frame.trans fr, dx, ax⟩)
          (at_state bpc' rest)
      · simp [runBits, repeats, pad, boundary, repeatBit] at run
        have bb : (col + 1#32 &&& 63#32 == 0#32) = false := by simpa using boundary
        simp only [bb, Bool.false_eq_true, ite_false, repeatBit] at bpc
        have padding := bit_padding b.data (col + 1#32) (by rw [bdx, col_low])
        refine eventually_weaken _ _ _ _ ?_ (at_state bpc padding)
        rintro t ⟨pc, fr, dx, ax⟩
        rw [dx, bdx]
        rw [accum] at ax
        exact ⟨pc, frame.trans fr, congrArg (BitVec.setWidth 64) run.1, run.2 ▸ ax⟩

private theorem clear_accumulator (s : MachineData) :
    BitsAt 40 s fun t => t.pc = bitsExe.addrOf 42 ∧
      t.data.regs = {s.regs with rax := 0} ∧ t.data.dmem = s.dmem ∧
      t.data.df = s.df ∧ t.data.zmms = s.zmms := by
  unfold BitsAt
  sym => kstep 1; tactic =>
    apply Eventually.done
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    simp (config := {zetaDelta := true})

/-- Starting at the linked XOR EAX,EAX, compute the next canonical word
    and store it at the output pointer. The model accounts for a partial
    final word and for every intermediate memory load. -/
theorem execute_word (s : MachineData) (row : Nat → BitVec 64) (lab : Nat → BitVec 32)
    (start n : Nat) (aligned : start % 64 = 0) (before : start < n) (fits : n < 2^32)
    (hc : s.regs.rdx = UInt64.ofNat start) (hn : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hl : ∀ i, i < n → Mem.loadInt s.dmem (s.regs.rsi.toBitVec + BitVec.ofNat 64 i * 4#64) 4 =
      some ((lab i).toNat : Int))
    (hr : ∀ j, j < n → let i := (lab j >>> (6 : Nat)).toNat
      Mem.loadInt s.dmem (s.regs.rbx.toBitVec + BitVec.ofNat 64 i * 8#64) 8 =
        some ((row i).toNat : Int))
    (forward : s.df = false)
    (slot : ∃ value, Mem.loadInt s.dmem s.regs.rdi.toBitVec 8 = some value) :
    let finish := start + min 64 (n-start)
    let word := machineWord row lab start (min 64 (n-start))
    BitsAt 40 s fun t =>
      t.pc = bitsExe.addrOf 59 ∧
      {t.data.regs with
        rax := s.regs.rax, rcx := s.regs.rcx, rdx := s.regs.rdx, r8 := s.regs.r8,
         rdi := s.regs.rdi} = s.regs ∧
      t.data.dmem = Mem.storeInt s.dmem s.regs.rdi.toBitVec 8 word.toInt ∧
      t.data.regs.rdx = UInt64.ofNat finish ∧
      t.data.regs.rax.toBitVec = word ∧
      t.data.regs.rdi.toBitVec = s.regs.rdi.toBitVec + 8#64 ∧
      t.data.df = s.df ∧ t.data.zmms = s.zmms := by
  dsimp only
  apply eventually_trans _ _ _ _ (clear_accumulator s)
  rintro a ⟨apc, ar, am, adf, az⟩
  have nf : (BitVec.ofNat 32 n).toNat = n := Nat.mod_eq_of_lt fits
  have sf : (BitVec.ofNat 32 start).toNat = start := Nat.mod_eq_of_lt (by omega)
  have fromBits := execute_bits a.data row lab (BitVec.ofNat 32 n) 64 (BitVec.ofNat 32 start)
    0#64 _ _
      (by rw [sf, ar]; exact hc)
      (by rw [ar]; exact hn)
      (by rw [ar]; rfl)
      (BitVec.lt_def.mpr (by rw [sf, nf]; exact before))
      (by rw [nf, ar, am]; exact hl)
      (by rw [nf, ar, am]; exact hr)
      (runWord_correct row lab start n aligned before fits)
  apply eventually_trans _ _ _ _ (at_state apc fromBits)
  rintro b ⟨bpc, bf, bdx, bax⟩
  have bd : b.data.regs.rdi = s.regs.rdi := by
    have same := congrArg Reg64s.rdi bf.1
    simpa only [ar] using same
  have bm := bf.2.1.trans am
  have store := store_word b.data (bf.2.2.1.trans (adf.trans forward))
    (by rw [bm, bd]; exact slot)
  refine eventually_weaken _ _ _ _ ?_ (at_state bpc store)
  rintro t ⟨tpc, tr, tm, tdf, tz⟩
  refine ⟨tpc, ?_, by rw [tm, bm, bd, bax], ?_, by simpa only [tr] using bax,
    by simp only [tr, bd]; rfl, tdf.trans (bf.2.2.1.trans adf), tz.trans (bf.2.2.2.trans az)⟩
  · rw [tr]
    have same := bf.1
    rw [ar] at same
    exact congrArg (fun regs : Reg64s => {regs with rax := s.regs.rax, rdi := s.regs.rdi}) same
  · apply UInt64.toBitVec_inj.mp
    rw [tr]
    dsimp only
    rw [bdx, ← col_eq, show (BitVec.ofNat 32 (start + min 64 (n-start))).toNat =
      start + min 64 (n-start) from Nat.mod_eq_of_lt (by omega)]

/-- The comparison after STOSQ restarts the word loop or reaches the row increment. -/
theorem word_control (s : MachineData) (col n : BitVec 32)
    (hc : s.regs.rdx.toBitVec.setWidth 32 = col) (hn : s.regs.r10.toBitVec.setWidth 32 = n) :
    BitsAt 59 s fun t => t.pc = bitsExe.addrOf (if col < n then 39 else 61) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem ∧
      t.data.df = s.df ∧ t.data.zmms = s.zmms := by
  unfold BitsAt
  sym => kstep 1; tactic =>
    apply branchBits (k := 60) (cc := .b) (label := "L86") _ rfl (dest := 39) rfl
    simp (config := {zetaDelta := true}) only [CondCode.interp, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.unsigned, hc, hn, carry]
    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The word passed to STOSQ stores the canonical adjacency values in MSB-first order. -/
theorem canonical_word_bit (row : Nat → BitVec 64) (lab : Nat → BitVec 32)
    (start n : Nat) (aligned : start % 64 = 0) (before : start < n)
    (i : Nat) (inWord : i < 64) :
    (machineWord row lab start (min 64 (n-start))).getLsbD (63-i) =
      (if start+i < n then
        let vertex := (lab (start+i)).toNat
        (row (vertex / 64)).getLsbD (63 - vertex % 64)
       else false) := by
  rw [machineWord_correct _ _ _ _ _ aligned (by omega) inWord]
  simp only [show i < min 64 (n-start) ↔ start+i < n by omega]
end DiscreteMachine
