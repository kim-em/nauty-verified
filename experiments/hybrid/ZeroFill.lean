import Leaf

namespace NautyVerified.Hybrid.ZeroFill

private def address (base : Reg64) (offset : Int64) (idx : Option AddrIndex := none) : AddrExpr :=
  ⟨some (.reg base), idx, .int64 offset⟩

/-- The instruction suffix beginning at the return PC of malloc. It zero-fills
`size / 8` words, then the remaining `size % 8` bytes. -/
def code : Program := [
  .instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.jcc .z "return")),
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.reg (.low .rbx .W64)))),
  .instr (.regular .W64 .W64 (.shr (.reg (.low .rcx .W64)) (.imm8 (.int64 3)))),
  .instr (.regular .W64 .W64 (.xor (.reg (.low .rdi .W64)) (.reg (.low .rdi .W64)))),
  .label "words",
  .instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.reg (.low .rcx .W64)))),
  .instr (.regular .W64 .W64 (.jcc .nc "tail")),
  .instr (.regular .W64 .W64 (.xor (.reg (.low .rdx .W64)) (.reg (.low .rdx .W64)))),
  .instr (.regular .W64 .W64 (.mov (.mem (address .rax 0 (some ⟨.rdi, .W64⟩))) (.reg (.low .rdx .W64)))),
  .instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (address .rdi 1))),
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label "words") .after_current_instruction)))),
  .label "tail",
  .instr (.regular .W64 .W64 (.lea (.low .rdx .W64) ⟨none, some ⟨.rcx, .W64⟩, .int64 0⟩)),
  .label "bytes",
  .instr (.regular .W64 .W64 (.cmp (.reg (.low .rdx .W64)) (.reg (.low .rbx .W64)))),
  .instr (.regular .W64 .W64 (.jcc .nc "return")),
  .instr (.regular .W64 .W32 (.xor (.reg (.low .rsi .W32)) (.reg (.low .rsi .W32)))),
  .instr (.regular .W64 .W8 (.mov (.mem (address .rax 0 (some ⟨.rdx, .W8⟩))) (.reg (.low .rsi .W8)))),
  .instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (address .rdx 1))),
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label "bytes") .after_current_instruction)))),
  .label "return",
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.mem (address .rsp 8)))),
  .instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 24)))),
  .instr (.regular .W64 .W64 .ret)]

private theorem scale8 (x : BitVec 64) : BitVec.ofInt 64 (x.toInt * 8) = x * 8#64 := by
  simp [BitVec.ofInt_mul]

section
variable [Kraken.WellFormedLayout code]

private abbrev At (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 code.toExecutable) P ⟨s, code.toExecutable.addrOf pc⟩

private theorem enter (s : MachineData) (nonnull : s.regs.rax.toBitVec ≠ 0) :
    At 0 s fun t => t.pc = code.toExecutable.addrOf 4 ∧
      t.data.regs = {s.regs with rcx := s.regs.rbx >>> 3} ∧ t.data.dmem = s.dmem := by
  unfold At
  sym => kstep 2; tactic =>
    have nz : s.regs.rax.toBitVec ≠ 0#64 := nonnull
    simp (config := {zetaDelta := true}) [nz, Kraken.Effects.All]
    sym => kstep 2; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      and_intros <;> exact Eventually.done _ ⟨rfl, rfl, rfl⟩

private theorem clear (s : MachineData) :
    At 4 s fun t => t.pc = code.toExecutable.addrOf 5 ∧
      t.data.regs = {s.regs with rdi := 0} ∧ t.data.dmem = s.dmem := by
  unfold At
  sym => kstep 1; tactic =>
    apply Eventually.done
    exact ⟨rfl, by simp (config := {zetaDelta := true}), rfl⟩

private theorem word_test (s : MachineData) :
    At 5 s fun t => t.pc = code.toExecutable.addrOf
      (if s.regs.rdi.toNat < s.regs.rcx.toNat then 8 else 12) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold At
  sym => kstep 2; tactic =>
    let u := s.regs.rdi.toBitVec
    let m := s.regs.rcx.toBitVec
    have carry : ((u-m).unsigned != u.unsigned - m.unsigned) = decide (u.toNat < m.toNat) := by
      have hu := u.isLt
      have hm := m.isLt
      by_cases h : u.toNat < m.toNat <;> simp [BitVec.unsigned, BitVec.toNat_sub, h] <;> omega
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    dsimp [u, m] at carry
    rw [carry]
    by_cases h : s.regs.rdi.toNat < s.regs.rcx.toNat <;>
      simp [h, Kraken.Effects.All] <;>
      exact Eventually.done _ ⟨rfl,rfl,rfl⟩

private theorem word_step (s : MachineData) (v : Int)
    (slot : Mem.loadInt s.dmem (s.regs.rax.toBitVec + s.regs.rdi.toBitVec * 8#64) 8 = some v) :
    At 8 s fun t => t.pc = code.toExecutable.addrOf 5 ∧
      t.data.regs = {s.regs with rdi := s.regs.rdi + 1, rdx := 0} ∧
      t.data.dmem = Mem.storeInt s.dmem (s.regs.rax.toBitVec + s.regs.rdi.toBitVec * 8#64) 8 0 := by
  unfold At
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [BitVec.ofNat_toNat, BitVec.xor_self]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) [address, MachineData.store, Width.bytes,
        Kraken.Effects.All_require_write_access, Int64.toInt, ConstExpr.interp!, scale8, slot]
      sym => kstep 2; tactic =>
        apply Eventually.done
        refine ⟨rfl, ?_, rfl⟩
        simp (config := {zetaDelta := true}) [address, Int64.toInt, ConstExpr.interp!]

private theorem tail (s : MachineData) :
    At 12 s fun t => t.pc = code.toExecutable.addrOf 14 ∧
      t.data.regs = {s.regs with rdx := s.regs.rcx * 8} ∧ t.data.dmem = s.dmem := by
  unfold At
  sym => kstep 1; tactic =>
    apply Eventually.done
    refine ⟨rfl, ?_, rfl⟩
    simp (config := {zetaDelta := true}) [Int64.toInt]
    exact congrArg UInt64.ofBitVec (scale8 _)

private theorem byte_test (s : MachineData) :
    At 14 s fun t => t.pc = code.toExecutable.addrOf
      (if s.regs.rdx.toNat < s.regs.rbx.toNat then 17 else 21) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold At
  sym => kstep 2; tactic =>
    let u := s.regs.rdx.toBitVec
    let m := s.regs.rbx.toBitVec
    have carry : ((u-m).unsigned != u.unsigned - m.unsigned) = decide (u.toNat < m.toNat) := by
      have hu := u.isLt
      have hm := m.isLt
      by_cases h : u.toNat < m.toNat <;> simp [BitVec.unsigned, BitVec.toNat_sub, h] <;> omega
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    dsimp [u, m] at carry
    rw [carry]
    by_cases h : s.regs.rdx.toNat < s.regs.rbx.toNat <;>
      simp [h, Kraken.Effects.All] <;>
      exact Eventually.done _ ⟨rfl,rfl,rfl⟩

private theorem byte_step (s : MachineData) (v : Int)
    (slot : Mem.loadInt s.dmem (s.regs.rax.toBitVec + s.regs.rdx.toBitVec) 1 = some v) :
    At 17 s fun t => t.pc = code.toExecutable.addrOf 14 ∧
      t.data.regs = {s.regs with rdx := s.regs.rdx + 1, rsi := 0} ∧
      t.data.dmem = Mem.storeInt s.dmem (s.regs.rax.toBitVec + s.regs.rdx.toBitVec) 1 0 := by
  unfold At
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [BitVec.ofNat_toNat, BitVec.xor_self]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) [address, MachineData.store, Width.bytes, slot,
        Kraken.Effects.All_require_write_access, Kraken.Effects.All, Int64.toInt, ConstExpr.interp!]
      sym => kstep 2; tactic =>
        apply Eventually.done
        refine ⟨rfl, ?_, rfl⟩
        simp (config := {zetaDelta := true}) [address, Int64.toInt, ConstExpr.interp!]

end

/-- The flat memory after writing the first n bytes, including wraparound addresses. -/
def filled (mem : DataMem) (base : BitVec 64) (n : Nat) : DataMem :=
  Mem.storeBytes mem base (List.replicate n 0)

private theorem filled_zero (mem : DataMem) (base : BitVec 64) :
    filled mem base 0 = mem := by
  apply Std.ExtHashMap.ext_getElem?
  intro p
  simp [filled, Mem.storeBytes, List.At, Std.ExtHashMap.getElem?_union]

private theorem filled_add (mem : DataMem) (base : BitVec 64) (i k : Nat) (hik : i + k ≤ 2^64) :
    Mem.storeBytes (filled mem base i) (base + .ofNat 64 i) (List.replicate k 0) =
      filled mem base (i+k) := by
  unfold filled Mem.storeBytes
  rw [← List.replicate_append_replicate, List.At_append _ _ _ (by simp; omega)]
  apply Std.ExtHashMap.ext_getElem?
  intro p
  simp only [List.length_replicate, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  exact Option.or_assoc.symm

private theorem filled_next (mem : DataMem) (base : BitVec 64) (i : Nat) (hi : i < 2^64) :
    Mem.storeInt (filled mem base i) (base + .ofNat 64 i) 1 0 = filled mem base (i+1) :=
  filled_add mem base i 1 (by omega)

/-- One 8-byte zero store writes the same memory as eight 1-byte zero stores. -/
private theorem filled_word (mem : DataMem) (base : BitVec 64) (i : Nat) (hi : i + 8 ≤ 2^64) :
    Mem.storeInt (filled mem base i) (base + .ofNat 64 i) 8 0 = filled mem base (i+8) :=
  filled_add mem base i 8 hi

theorem outside (mem : DataMem) (base p : BitVec 64) (len : Nat)
    (apart : ∀ i < len, p ≠ base + .ofNat 64 i) :
    (filled mem base len).get? p = mem.get? p := by
  have disjoint : p ∉ (List.replicate len (0 : UInt8)).At base := by
    rw [mem_At_iff]
    rintro ⟨i, hi, eqn⟩
    exact apart i (by simpa using hi) eqn
  simp [filled, Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_union_of_not_mem_right disjoint]

private theorem load_outside (mem : DataMem) (base addr : BitVec 64) (len width : Nat)
    (apart : ∀ j < width, ∀ i < len, addr + .ofNat 64 j ≠ base + .ofNat 64 i) :
    Mem.loadInt (filled mem base len) addr width = Mem.loadInt mem addr width := by
  unfold Mem.loadInt Mem.loadBytes
  congr 2
  apply List.map_congr_left
  exact fun j hj => outside mem base _ len (apart j (List.mem_range.mp hj))

private theorem mapM_some {α : Type} : ∀ l : List (Option α), (∀ o ∈ l, o.isSome) →
    ∃ r, l.mapM id = some r
  | [], _ => ⟨[], rfl⟩
  | o :: l, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h o (by simp))
    obtain ⟨r, hr⟩ := mapM_some l fun o' mem => h o' (by simp [mem])
    exact ⟨x :: r, by simp [List.mapM_cons, hx, hr]⟩

/-- A multi-byte load succeeds when each of its bytes is mapped. -/
private theorem load_some (mem : DataMem) (addr : BitVec 64) (width : Nat)
    (bytes : ∀ j < width, ∃ v, Mem.loadInt mem (addr + .ofNat 64 j) 1 = some v) :
    ∃ v, Mem.loadInt mem addr width = some v := by
  obtain ⟨r, hr⟩ := mapM_some ((List.range width).map fun j => mem.get? (addr + .ofNat 64 j)) (by
    simp only [List.mem_map, List.mem_range]
    rintro o ⟨j, hj, rfl⟩
    obtain ⟨v, hv⟩ := bytes j hj
    revert hv
    simp only [Mem.loadInt, Mem.loadBytes]
    cases h : mem.get? (addr + .ofNat 64 j) <;> simp_all)
  exact ⟨_, by simp only [Mem.loadInt, Mem.loadBytes, hr]; rfl⟩

private theorem ofNat_ne (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) (ne : a ≠ b) (base : BitVec 64) :
    base + .ofNat 64 a ≠ base + .ofNat 64 b := by
  intro eqn
  have same : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
    have := congrArg (· - base) eqn
    simpa [BitVec.add_comm base] using this
  have eqNat := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at eqNat
  exact ne eqNat

variable [Kraken.WellFormedLayout code]

private theorem restore (s : MachineData) (rbx : UInt64) (ra : Int64)
    (saved : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 8) 8 = some (rbx.toNat : Int))
    (ret : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 24) 8 = some (ra.toBitVec.toNat : Int)) :
    At 21 s fun t => t.pc = ra ∧ t.data.regs = {s.regs with rbx := rbx, rsp := s.regs.rsp + 32} ∧
      t.data.dmem = s.dmem := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => simpa (config := {zetaDelta := true}) [address, Int64.toInt, ConstExpr.interp!] using saved
    kstep 1
    kstep 1
    case hread => tactic => simpa (config := {zetaDelta := true}) [BitVec.add_comm] using ret
    kstep 0
    tactic =>
      apply Eventually.done
      refine ⟨by simp, ?_, rfl⟩
      simp (config := {zetaDelta := true}) [UInt64.add_comm]
      change (8 : UInt64) + (s.regs.rsp + 24) = s.regs.rsp + 32
      bv_decide

/-- The word loop: after `i` iterations the first `8*i` bytes are zero. -/
private theorem words (before : DataMem) (base sp : UInt64) (size : Nat)
    (small : size < 2^62)
    (allocated : ∀ i < size, ∃ v, Mem.loadInt before (base.toBitVec + .ofNat 64 i) 1 = some v)
    (fuel i : Nat) (s : MachineData) (remaining : i + fuel = size / 8)
    (ptr : s.regs.rax = base) (bound : s.regs.rbx.toNat = size) (count : s.regs.rcx.toNat = size / 8)
    (stack : s.regs.rsp = sp) (index : s.regs.rdi.toNat = i)
    (filledMem : s.dmem = filled before base.toBitVec (8*i)) :
    At 5 s fun t => t.pc = code.toExecutable.addrOf 12 ∧ t.data.regs.rax = base ∧
      t.data.regs.rbx.toNat = size ∧ t.data.regs.rcx.toNat = size / 8 ∧
      t.data.regs.rsp = sp ∧ t.data.dmem = filled before base.toBitVec (8 * (size / 8)) := by
  refine eventually_trans _ _ _ _ (word_test s) ?_
  rintro ⟨tested, pc⟩ ⟨rfl, regs, mem⟩
  dsimp only at *
  rw [index, count]
  cases fuel with
  | zero =>
    simp only [Nat.add_zero] at remaining
    rw [ite_eq_right (by omega)]
    exact Eventually.done _ ⟨rfl, regs ▸ ptr, regs ▸ bound, regs ▸ count, regs ▸ stack,
      by rw [mem, filledMem, remaining]⟩
  | succ fuel =>
    have lt : i < size / 8 := by omega
    rw [ite_eq_left lt]
    have addressEq : tested.regs.rax.toBitVec + tested.regs.rdi.toBitVec * 8#64 =
        base.toBitVec + .ofNat 64 (8*i) := by
      rw [regs, ptr]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      change s.regs.rdi.toNat * 8 % 2^64 = 8 * i % 2^64
      rw [index, Nat.mul_comm]
    have untouched := load_outside before base.toBitVec (base.toBitVec + .ofNat 64 (8*i)) (8*i) 8 (by
      intro j hj k hk
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ofNat_ne _ _ (by omega) (by omega) (by omega) _)
    obtain ⟨v, allocatedWord⟩ := load_some before (base.toBitVec + .ofNat 64 (8*i)) 8 (by
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact allocated _ (by omega))
    refine eventually_trans _ _ _ _ (word_step tested v (by
      rw [addressEq, mem, filledMem, untouched, allocatedWord])) ?_
    rintro ⟨next, pc⟩ ⟨rfl, regNext, memNext⟩
    dsimp only at *
    apply words before base sp size small allocated fuel (i+1) next (by omega)
    · simp only [regNext, regs, ptr]
    · simp only [regNext, regs, bound]
    · simp only [regNext, regs, count]
    · simp only [regNext, regs, stack]
    · simp only [regNext, regs, UInt64.toNat_add, index]
      change (i+1)%2^64 = i+1
      exact Nat.mod_eq_of_lt (by omega)
    · rw [memNext, addressEq, mem, filledMem, filled_word _ _ _ (by omega), Nat.mul_succ]
termination_by fuel

/-- The byte loop over the remaining `size % 8` bytes. -/
private theorem bytes (before : DataMem) (base sp : UInt64) (size : Nat)
    (small : size < 2^62)
    (allocated : ∀ i < size, ∃ v, Mem.loadInt before (base.toBitVec + .ofNat 64 i) 1 = some v)
    (fuel i : Nat) (s : MachineData) (remaining : i + fuel = size)
    (ptr : s.regs.rax = base) (bound : s.regs.rbx.toNat = size) (stack : s.regs.rsp = sp)
    (index : s.regs.rdx.toNat = i) (filledMem : s.dmem = filled before base.toBitVec i) :
    At 14 s fun t => t.pc = code.toExecutable.addrOf 21 ∧ t.data.regs.rax = base ∧
      t.data.regs.rsp = sp ∧ t.data.dmem = filled before base.toBitVec size := by
  refine eventually_trans _ _ _ _ (byte_test s) ?_
  rintro ⟨tested, pc⟩ ⟨rfl, regs, mem⟩
  dsimp only at *
  rw [index, bound]
  cases fuel with
  | zero =>
    simp only [Nat.add_zero] at remaining
    rw [← remaining, ite_eq_right (Nat.lt_irrefl i)]
    exact Eventually.done _ ⟨rfl, regs ▸ ptr, regs ▸ stack, mem.trans filledMem⟩
  | succ fuel =>
    have lt : i < size := by omega
    rw [ite_eq_left lt]
    have addressEq : tested.regs.rax.toBitVec + tested.regs.rdx.toBitVec =
        base.toBitVec + .ofNat 64 i := by
      rw [regs, ptr, ← index]
      simp
    have untouched := load_outside before base.toBitVec (base.toBitVec + .ofNat 64 i) i 1 (by
      intro j hj k hk
      obtain rfl : j = 0 := by omega
      simpa using ofNat_ne i k (by omega) (by omega) (by omega) base.toBitVec)
    obtain ⟨v, allocatedByte⟩ := allocated i lt
    refine eventually_trans _ _ _ _ (byte_step tested v (by rw [addressEq, mem, filledMem, untouched, allocatedByte])) ?_
    rintro ⟨next, pc⟩ ⟨rfl, regNext, memNext⟩
    dsimp only at *
    apply bytes before base sp size small allocated fuel (i+1) next (by omega)
    · simp only [regNext, regs, ptr]
    · simp only [regNext, regs, bound]
    · simp only [regNext, regs, stack]
    · simp only [regNext, regs, UInt64.toNat_add, index]
      change (i+1)%2^64 = i+1
      exact Nat.mod_eq_of_lt (by omega)
    · rw [memNext, addressEq, mem, filledMem, filled_next _ _ _ (by omega)]
termination_by fuel

/-- From the PC immediately following a successful malloc, execute every loop
iteration and RET. The allocation is mapped initially and disjoint from the
two live stack slots. The exact final memory determines all off-block bytes.
No alignment is needed: each 8-byte store only requires its 8 bytes to be mapped. -/
theorem after_malloc (s : MachineData) (size : Nat) (saved : UInt64) (ra : Int64)
    (small : size < 2^62) (nonnull : s.regs.rax.toBitVec ≠ 0) (sz : s.regs.rbx.toNat = size)
    (allocated : ∀ i < size, ∃ v, Mem.loadInt s.dmem (s.regs.rax.toBitVec + .ofNat 64 i) 1 = some v)
    (apart : ∀ d ∈ [8, 24], ∀ j < 8, ∀ i < size,
      s.regs.rsp.toBitVec + .ofNat 64 d + .ofNat 64 j ≠ s.regs.rax.toBitVec + .ofNat 64 i)
    (savedSlot : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 8) 8 = some (saved.toNat : Int))
    (returnSlot : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 24) 8 = some (ra.toBitVec.toNat : Int)) :
    At 0 s fun t => t.pc = ra ∧ t.data.regs.rax = s.regs.rax ∧ t.data.regs.rbx = saved ∧
      t.data.regs.rsp = s.regs.rsp + 32 ∧ t.data.dmem = filled s.dmem s.regs.rax.toBitVec size := by
  refine eventually_trans _ _ _ _ (enter s nonnull) ?_
  rintro ⟨shifted, pc⟩ ⟨rfl, regs, mem⟩
  dsimp only at *
  refine eventually_trans _ _ _ _ (clear shifted) ?_
  rintro ⟨start, pc⟩ ⟨rfl, regs', mem'⟩
  dsimp only at *
  refine eventually_trans _ _ _ _ (words s.dmem s.regs.rax s.regs.rsp size small allocated
    (size / 8) 0 start (by omega) (by simp [regs', regs]) (by simpa [regs', regs] using sz)
    ?_ (by simp [regs', regs]) (by simp [regs']) (by rw [mem', mem, Nat.mul_zero, filled_zero])) ?_
  · simp only [regs', regs, UInt64.toNat_shiftRight, sz]
    exact Nat.shiftRight_eq_div_pow size 3
  rintro ⟨worded, pc⟩ ⟨rfl, ptr, bound, count, sp, wordMem⟩
  dsimp only at *
  refine eventually_trans _ _ _ _ (tail worded) ?_
  rintro ⟨tailed, pc⟩ ⟨rfl, regsT, memT⟩
  dsimp only at *
  refine eventually_trans _ _ _ _ (bytes s.dmem s.regs.rax s.regs.rsp size small allocated
    (size - 8 * (size / 8)) (8 * (size / 8)) tailed (by omega) (by simp [regsT, ptr])
    (by simp [regsT, bound]) (by simp [regsT, sp]) ?_ (by rw [memT, wordMem])) ?_
  · simp only [regsT, UInt64.toNat_mul, count]
    change size / 8 * 8 % 2^64 = 8 * (size / 8)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rintro ⟨done, pc⟩ ⟨rfl, ptr', sp', finalMem⟩
  dsimp only at *
  refine eventually_trans _ _ _ _ (restore done saved ra ?_ ?_) ?_
  · rw [sp', finalMem]
    exact (load_outside s.dmem _ _ _ _ (apart 8 (by simp))).trans savedSlot
  · rw [sp', finalMem]
    exact (load_outside s.dmem _ _ _ _ (apart 24 (by simp))).trans returnSlot
  · rintro ⟨result, pc⟩ ⟨rfl, returned, same⟩
    dsimp only at *
    apply Eventually.done
    simp [returned, ptr', sp', same, finalMem]

end NautyVerified.Hybrid.ZeroFill
