import Leaf

namespace NautyVerified.Hybrid.ZeroFill

private def address (base : Reg64) (offset : Int64) (idx : Option AddrIndex := none) : AddrExpr :=
  ⟨some (.reg base), idx, .int64 offset⟩

/-- The instruction suffix beginning at the return PC of malloc. -/
def code : Program := [
  .instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.jcc .z "return")),
  .instr (.regular .W64 .W64 (.xor (.reg (.low .rdx .W64)) (.reg (.low .rdx .W64)))),
  .label "loop",
  .instr (.regular .W64 .W64 (.cmp (.reg (.low .rdx .W64)) (.reg (.low .rbx .W64)))),
  .instr (.regular .W64 .W64 (.jcc .nc "return")),
  .instr (.regular .W64 .W32 (.xor (.reg (.low .rcx .W32)) (.reg (.low .rcx .W32)))),
  .instr (.regular .W64 .W8 (.mov (.mem (address .rax 0 (some ⟨.rdx, .W8⟩))) (.reg (.low .rcx .W8)))),
  .instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (address .rdx 1))),
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label "loop") .after_current_instruction)))),
  .label "return",
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.mem (address .rsp 8)))),
  .instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 24)))),
  .instr (.regular .W64 .W64 .ret)]

section
variable [Kraken.WellFormedLayout code]

private abbrev At (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 code.toExecutable) P ⟨s, code.toExecutable.addrOf pc⟩

private theorem enter (s : MachineData) (nonnull : s.regs.rax.toBitVec ≠ 0) :
    At 0 s fun t => t.pc = code.toExecutable.addrOf 3 ∧ t.data.regs = {s.regs with rdx := 0} ∧
      t.data.dmem = s.dmem := by
  unfold At
  sym => kstep 2; tactic =>
    have nz : s.regs.rax.toBitVec ≠ 0#64 := nonnull
    simp (config := {zetaDelta := true}) [nz, Kraken.Effects.All]
    sym => kstep 1; tactic =>
      apply Eventually.done
      exact ⟨rfl, by simp (config := {zetaDelta := true}), rfl⟩

private theorem test (s : MachineData) :
    At 3 s fun t => t.pc = code.toExecutable.addrOf
      (if s.regs.rdx.toNat < s.regs.rbx.toNat then 6 else 10) ∧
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
    At 6 s fun t => t.pc = code.toExecutable.addrOf 3 ∧
      t.data.regs = {s.regs with rdx := s.regs.rdx + 1, rcx := 0} ∧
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

private theorem filled_next (mem : DataMem) (base : BitVec 64) (i : Nat) (hi : i < 2^64) :
    Mem.storeInt (filled mem base i) (base + .ofNat 64 i) 1 0 = filled mem base (i+1) := by
  unfold filled Mem.storeInt Mem.storeBytes
  rw [show Int.toBytes 1 0 = [0] from rfl, List.replicate_succ', List.At_append _ _ _ (by simp; omega)]
  apply Std.ExtHashMap.ext_getElem?
  intro p
  simp only [List.length_replicate, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  exact Option.or_assoc.symm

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

variable [Kraken.WellFormedLayout code]

private theorem restore (s : MachineData) (rbx : UInt64) (ra : Int64)
    (saved : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 8) 8 = some (rbx.toNat : Int))
    (ret : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 24) 8 = some (ra.toBitVec.toNat : Int)) :
    At 10 s fun t => t.pc = ra ∧ t.data.regs = {s.regs with rbx := rbx, rsp := s.regs.rsp + 32} ∧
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

private theorem loop (before : DataMem) (base sp : UInt64) (size : Nat)
    (small : size < 2^62)
    (allocated : ∀ i < size, ∃ v, Mem.loadInt before (base.toBitVec + .ofNat 64 i) 1 = some v)
    (fuel i : Nat) (s : MachineData) (remaining : i + fuel = size)
    (ptr : s.regs.rax = base) (bound : s.regs.rbx.toNat = size) (stack : s.regs.rsp = sp)
    (index : s.regs.rdx.toNat = i) (filledMem : s.dmem = filled before base.toBitVec i) :
    At 3 s fun t => t.pc = code.toExecutable.addrOf 10 ∧ t.data.regs.rax = base ∧
      t.data.regs.rsp = sp ∧ t.data.dmem = filled before base.toBitVec size := by
  refine eventually_trans _ _ _ _ (test s) ?_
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
      intro j hj k hk eqn
      obtain rfl : j = 0 := by omega
      have same : BitVec.ofNat 64 i = BitVec.ofNat 64 k := by bv_decide
      have eqNat := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
        Nat.mod_eq_of_lt (show k < 2^64 by omega)] at eqNat
      omega)
    obtain ⟨v, allocatedByte⟩ := allocated i lt
    refine eventually_trans _ _ _ _ (byte_step tested v (by rw [addressEq, mem, filledMem, untouched, allocatedByte])) ?_
    rintro ⟨next, pc⟩ ⟨rfl, regNext, memNext⟩
    dsimp only at *
    apply loop before base sp size small allocated fuel (i+1) next (by omega)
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
two live stack slots. The exact final memory determines all off-block bytes. -/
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
  rintro ⟨start, pc⟩ ⟨rfl, regs, mem⟩
  dsimp only at *
  refine eventually_trans _ _ _ _ (loop s.dmem s.regs.rax s.regs.rsp size small allocated
    size 0 start (by omega) (by simp [regs]) (by simpa [regs] using sz) (by simp [regs])
    (by simp [regs]) (by rw [mem, filled_zero])) ?_
  rintro ⟨done, pc⟩ ⟨rfl, ptr, sp, finalMem⟩
  dsimp only at *
  refine eventually_trans _ _ _ _ (restore done saved ra ?_ ?_) ?_
  · rw [sp, finalMem]
    exact (load_outside s.dmem _ _ _ _ (apart 8 (by simp))).trans savedSlot
  · rw [sp, finalMem]
    exact (load_outside s.dmem _ _ _ _ (apart 24 (by simp))).trans returnSlot
  · rintro ⟨result, pc⟩ ⟨rfl, returned, same⟩
    dsimp only at *
    apply Eventually.done
    simp [returned, ptr, sp, same, finalMem]

end NautyVerified.Hybrid.ZeroFill
