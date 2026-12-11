import NativeFrame
import ExternalTarget

namespace NautyVerified.Hybrid.NativeFrame

open CompCert4Lean Common.AST Common.Events Common.Globalenvs Common.Values
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq

structure Entry where
  caller : Nat
  size : Nat
  ra : Nat
  link : Nat
  take : Nat
  start : Int64
  pc1 : Int64
  pc2 : Int64
  finish : Int64
  lengths : Array Nat

def Entry.code (e : Entry) : Program :=
  prologue (.ofNat e.take) (.ofNat e.link)

@[instance_reducible]
def Entry.layout (e : Entry) : Kraken.Layout e.code where
  start := e.start
  instrSize i := max 1 (e.lengths[i]?.getD 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)

def internalIds : List Nat := externalTarget.prog_defs.filterMap fun (id, gd) =>
  match gd with
  | .Gfun (.Internal _) => some (posToNat id)
  | _ => none

def Entry.checked (e : Entry) : Bool := Id.run do
  let some b := Genv.find_symbol targetEnv (posOfNatDirect e.caller) | return false
  let some (.Internal f) := Genv.find_funct_ptr targetEnv b | return false
  let some (.Pallocframe size ra link) := X86.Asm.find_instr
      (Ptrofs.unsigned Ptrofs.zero) f.fn_code | return false
  return decide (size = zOfInt e.size ∧ ra = siteOffset e.ra ∧ link = siteOffset e.link)

def Entry.TargetStep (e : Entry) : Prop :=
  ∀ (rs : X86.Asm.regset) (m : Common.Memory.mem)
    (_pc : rs .PC = Genv.symbol_address targetEnv (posOfNatDirect e.caller) Ptrofs.zero)
    (xi : Common.ExternalCalls.ExternalCalls)
    (m2 m3 : Common.Memory.mem)
    (_link : let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt e.size)
      Common.Memory.Mem.storev Mptr mm.1 (Val.offset_ptr (.Vptr mm.2 Ptrofs.zero) (siteOffset e.link))
        (rs (.IR .RSP)) = some m2)
    (_ra : let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt e.size)
      Common.Memory.Mem.storev Mptr m2 (Val.offset_ptr (.Vptr mm.2 Ptrofs.zero) (siteOffset e.ra))
        (rs .RA) = some m3),
    let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt e.size)
    let sp := val.Vptr mm.2 Ptrofs.zero
    X86.Asm.step Build.config xi targetEnv (.State rs m) E0
      (.State (X86.Asm.nextinstr
        (X86.Asm.Pregmap.set (.IR .RAX) (rs (.IR .RSP))
          (X86.Asm.Pregmap.set (.IR .RSP) sp rs))) m3)

set_option maxRecDepth 100000 in
/-- Execute the checked target instruction from the function symbol. -/
theorem Entry.target_step {e : Entry} (checked : e.checked = true) : e.TargetStep := by
  intro rs m pc xi m2 m3 link ra
  unfold Entry.checked at checked
  simp only [Id.run, pure] at checked
  split at checked <;> try contradiction
  rename_i b hb
  split at checked <;> try contradiction
  rename_i f hf
  split at checked <;> try contradiction
  rename_i sz r l hop
  obtain ⟨rfl, rfl, rfl⟩ := (by simpa using checked :
    sz = zOfInt e.size ∧ r = siteOffset e.ra ∧ l = siteOffset e.link)
  refine .exec_step_internal _ _ _ _ _ _ _ _ (by change rs .PC = _; simpa [Genv.symbol_address, hb] using pc) hf hop ?_
  simp only [X86.Asm.exec_instr]
  erw [link]
  dsimp only
  erw [ra]
  rfl

/-- The stack-link store preserves the hardware return slot, even if the
    translation from the native frame base wraps modulo 2^64. -/
theorem return_slot_unchanged (mem : DataMem) (base : BitVec 64) (take link : Nat)
    (disjoint : link + 8 ≤ take) (bound : take + 8 ≤ 2^64)
    (v : _root_.Int) :
    _root_.Mem.loadInt (_root_.Mem.storeInt mem (base + BitVec.ofNat 64 link) 8 v)
      (base + BitVec.ofNat 64 take) 8 =
    _root_.Mem.loadInt mem (base + BitVec.ofNat 64 take) 8 := by
  unfold _root_.Mem.loadInt _root_.Mem.loadBytes
  congr 2
  apply List.map_congr_left
  intro i hi
  have outside : base + BitVec.ofNat 64 take + BitVec.ofNat 64 i ∉
      (Int.toBytes 8 v).At (base + BitVec.ofNat 64 link) := by
    rw [mem_At_iff]
    rintro ⟨j, hj, eq⟩
    rw [Int.toBytes_length] at hj
    rw [BitVec.add_assoc, BitVec.add_assoc] at eq
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add] at same
    simp only [BitVec.toNat_ofNat] at same
    have hi' := List.mem_range.mp hi
    rw [Nat.mod_eq_of_lt (show take + i < 2^64 by omega),
        Nat.mod_eq_of_lt (show link + j < 2^64 by omega)] at same
    omega
  simp only [_root_.Mem.storeInt, _root_.Mem.storeBytes, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union_of_not_mem_right outside]

section

open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype
open NautyVerified.Word

private theorem alloc_slot (m : mem) (size offset : Nat)
    (within : offset + 8 ≤ size) (aligned : offset % 8 = 0) :
    let mm := Mem.alloc m .Z0 (zOfInt size)
    Mem.valid_access mm.1 Mptr mm.2 (zOfInt offset) Writable := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro atByte bounds
    apply Mem.perm_implies _ _ _ _ Freeable Writable _ (perm_F_any Writable)
    apply Mem.perm_alloc_2 m .Z0 (zOfInt size) _ _ rfl atByte Cur
    change (0 : _root_.Int) ≤ intOfZ atByte ∧ intOfZ atByte < intOfZ (zOfInt size)
    change intOfZ (zOfInt offset) ≤ intOfZ atByte ∧
      intOfZ atByte < intOfZ (ZArith.BinInt.Z.add (zOfInt offset) (zOfInt 8)) at bounds
    simp only [intOfZ_zOfInt, intOfZ_add] at bounds ⊢
    omega
  · refine ⟨zOfInt (offset / 8 : Nat), ?_⟩
    apply intOfZ_injective
    rw [show Common.Memdata.align_chunk Mptr = zOfInt 8 by rfl]
    simp only [ZArith.BinInt.Z.mul, intOfZ_zOfInt]
    omega

private theorem target_storev (offset : Nat) (small : offset < 2^64)
    (m : mem) (b : block) (v : val) :
    Mem.storev Mptr m (Val.offset_ptr (.Vptr b Ptrofs.zero) (siteOffset offset)) v =
      Mem.store Mptr m b (zOfInt offset) v := by
  simp only [Val.offset_ptr, Mem.storev]
  congr 1
  apply intOfZ_injective
  rw [intOfZ_Ptrofs_unsigned, intOfZ_zOfInt, Ptrofs.add_zero_l_proof]
  change ((bvp (Ptrofs.repr (zOfInt offset))).toNat : _root_.Int) = _
  rw [bvp_repr, intOfZ_zOfInt, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small]

def Entry.TargetProgress (e : Entry) : Prop :=
  ∀ (rs : X86.Asm.regset) (m : mem)
    (_pc : rs .PC = Genv.symbol_address targetEnv (posOfNatDirect e.caller) Ptrofs.zero)
    (xi : Common.ExternalCalls.ExternalCalls),
    let mm := Mem.alloc m .Z0 (zOfInt e.size)
    let sp := val.Vptr mm.2 Ptrofs.zero
    ∃ m2 m3,
      Mem.storev Mptr mm.1 (Val.offset_ptr sp (siteOffset e.link)) (rs (.IR .RSP)) = some m2 ∧
      Mem.storev Mptr m2 (Val.offset_ptr sp (siteOffset e.ra)) (rs .RA) = some m3 ∧
      X86.Asm.step Build.config xi targetEnv (.State rs m) E0
        (.State (X86.Asm.nextinstr
          (X86.Asm.Pregmap.set (.IR .RAX) (rs (.IR .RSP))
            (X86.Asm.Pregmap.set (.IR .RSP) sp rs))) m3)

/-- Allocation makes both abstract pointer slots writable and the target can
    step from the checked entry in any input memory. -/
theorem Entry.target_progress {e : Entry} (checked : e.checked = true)
    (bounded : e.size < 2^64)
    (linkWithin : e.link + 8 ≤ e.size) (returnWithin : e.ra + 8 ≤ e.size)
    (linkAligned : e.link % 8 = 0) (returnAligned : e.ra % 8 = 0) :
    e.TargetProgress := by
  intro rs m pc xi
  dsimp only
  let mm := Mem.alloc m .Z0 (zOfInt e.size)
  have linkOK := alloc_slot m e.size e.link linkWithin linkAligned
  have returnOK := alloc_slot m e.size e.ra returnWithin returnAligned
  obtain ⟨m2, storedLink⟩ := Mem.valid_access_store mm.1 Mptr mm.2 (zOfInt e.link)
    (rs (.IR .RSP)) linkOK
  obtain ⟨m3, storedReturn⟩ := Mem.valid_access_store m2 Mptr mm.2 (zOfInt e.ra) (rs .RA)
    (Mem.store_valid_access_1 _ _ _ _ _ _ storedLink _ _ _ _ returnOK)
  have linkSmall : e.link < 2^64 := by omega
  have returnSmall : e.ra < 2^64 := by omega
  refine ⟨m2, m3, ?_, ?_, ?_⟩
  · rw [target_storev _ linkSmall, storedLink]
  · rw [target_storev _ returnSmall, storedReturn]
  · exact e.target_step checked rs m pc xi m2 m3
      (by dsimp only; rw [target_storev _ linkSmall, storedLink])
      (by dsimp only; rw [target_storev _ returnSmall, storedReturn])

end

end NautyVerified.Hybrid.NativeFrame
