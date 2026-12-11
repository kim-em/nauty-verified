import PcScalarTargetExit
import LinkedDataImage

namespace NautyVerified.Hybrid.PcScalar.Dispatch

open CompCert4Lean Common.Values Common.Memory Common.Memtype Common.Memdata
open Common.Globalenvs Common.Events Common.Smallstep Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false

theorem linked_stats_address : NativeGlobals.address statsIdent = some 0x40f9a8 := by decide +kernel

/-- Disjointness is required only for offsets that were readable in this object
    on entry. Requiring disjointness at every modular offset would exclude
    ordinary disjoint objects. The updated field has eight physical bytes. -/
def FramedWords (m : mem) (flat : DataMem) (μ : mem) (flat' : DataMem)
    (place : block → BitVec 64) (written : block) (address : BitVec 64) :=
  ∀ (other : block) (base : BitVec 64), other ≠ written →
    (∀ o : ptrofs, ∀ v, Common.Memory.Mem.load .Mint64 m other (Ptrofs.unsigned o) = some v →
      Apart (base + bvp o) address) →
    WordSlots m other base place flat → WordSlots μ other base place flat'

private theorem frame_store {m μ : mem} {flat : DataMem} {place : block → BitVec 64}
    {b : block} {o : ptrofs} {v : Lib.Floats.float}
    (store : Common.Memory.Mem.store .Mfloat64 m b (Ptrofs.unsigned o) (.Vfloat v) = some μ) :
    FramedWords m flat μ (writeField flat (place b + bvp o) v.bits) place b (place b + bvp o) := by
  intro other base diff disjoint image off val read
  have old := Common.Memory.Mem.load_store_other _ _ _ _ _ _ store .Mint64 other (Ptrofs.unsigned off) (.inl diff)
  rw [old] at read
  obtain ⟨bits,load,repr⟩ := image off val read
  exact ⟨bits, (load_other v.bits (disjoint off val read)).trans load, repr⟩

/-- Both register files keep their incoming values except R8 and, on the
    scaling path, R11. Those destinations contain the represented stats pointer. -/
def ExitRegisters (rs r : X86.Asm.regset) (s t : Reg64s) (ptr : val) (addr : BitVec 64) (small : Bool) :=
  (∀ i, r (.IR i) = outputIregs rs ptr small i) ∧ t = outputGprs s addr small

private theorem exit_integer_registers {place : block → BitVec 64} {rs r : X86.Asm.regset}
    {s t : Reg64s} {ptr : val} {addr : BitVec 64} {small : Bool}
    (entryRegs : IntegerRegisters place rs s) (repr : wordIn place ptr addr)
    (exitRegs : ExitRegisters rs r s t ptr addr small) : IntegerRegisters place r t := by
  obtain ⟨abstract,rfl⟩ := exitRegs
  intro i
  rw [abstract i]
  cases small <;> cases i <;> first | exact repr | exact entryRegs _

private theorem abstract_reaches (xi : Common.ExternalCalls.ExternalCalls) (code) (rs : X86.Asm.regset)
    (m μ : mem) (pc : val) (finalRegs : X86.Asm.ireg → val) (cov : ∀ x ∈ code, x ∈ firstOps ++ scaleOps)
    (ok : targetWithRegs code rs m = some (pc,μ,finalRegs)) :
    ∃ r, star (X86.Asm.step Build.config xi) targetEnv (.State rs m) E0 (.State r μ) ∧
      r .PC = pc ∧ (∀ i, r (.IR i) = finalRegs i) := by
  cases e : asmRun code rs m with
  | none => simp [targetWithRegs,e] at ok
  | some pair =>
    obtain ⟨r,μ'⟩ := pair
    simp [targetWithRegs,e] at ok
    obtain ⟨pcR,rfl,gprs⟩ := ok
    exact ⟨r, asmRun_sound xi code cov rs r m μ' e, pcR, congrFun gprs⟩

private theorem native_reaches (base : Executable) (c n) (s : MachineData) (pc : Int64) (flat : DataMem) (regs : Reg64s)
    (ok : nativeWithRegs c n s = some (pc,flat,regs)) :
    ∃ t : MachineState, Eventually (step linkedRows c base) (fun last => last = t) ⟨s,entry⟩ ∧
      t.pc = pc ∧ t.data.dmem = flat ∧ t.data.regs = regs := by
  cases e : run c n ⟨s,entry⟩ with
  | none => simp [nativeWithRegs,e] at ok
  | some t =>
    simp [nativeWithRegs,e] at ok
    exact ⟨t, run_steps c base n _ t e, ok⟩

/-- Both exits of the linked group-size block preserve the writable field's entire
    WordSlots relation and commit the same binary64 result. The block reads the
    ELF literal from live memory. Its two exit PCs depend only on the rounded product. -/
theorem linked_block_framed (base : Executable) (c : UInt32) (mode : supportedControl c = true)
    (xi : Common.ExternalCalls.ExternalCalls) (rs : X86.Asm.regset) (m : mem) (s : MachineData)
    (place : block → BitVec 64) (b : block) (o : ptrofs) (v : Lib.Floats.float) (k : Lib.Integers.int)
    (pc : rs .PC = .Vptr caller (siteOffset 387)) (regs : IntegerRegisters place rs s.regs)
    (r10 : rs (.IR .R10) = .Vptr b o) (r14 : rs (.IR .R14) = .Vint k)
    (placed : NativeGlobals.address statsIdent = some (place statsBlock).toNat)
    (ptrImage : WordSlots m statsBlock (place statsBlock) place s.dmem)
    (fieldImage : WordSlots m b (place b) place s.dmem)
    (global : Common.Memory.Mem.load .Mint64 m statsBlock (Ptrofs.unsigned Ptrofs.zero) = some (.Vptr b o))
    (field : Common.Memory.Mem.load .Mfloat64 m b (Ptrofs.unsigned o) = some (.Vfloat v))
    (writable : Common.Memory.Mem.valid_access m .Mfloat64 b (Ptrofs.unsigned o) Writable)
    (aligned : ZArith.BinInt.Z.divide (align_chunk .Mint64) (Ptrofs.unsigned o))
    (sep : b ≠ statsBlock) (apartPtr : Apart 0x40f9a8 (place b + bvp o))
    (apartLit : Apart 0x40c018 (place b + bvp o)) (literal : slotRead s.dmem 0x40c018 threshold)
    (hv : nanBits v.bits = false) (hk : nanBits (Lib.Floats.Float.of_int k).bits = false)
    (hp : nanBits (packed .mul v.bits (Lib.Floats.Float.of_int k).bits) = false)
    (hq : nanBits (packed .div (packed .mul v.bits (Lib.Floats.Float.of_int k).bits) threshold) = false) :
    let prod := sourceProduct v k
    let small := (flags prod.bits threshold).cf
    let value := if small then prod else sourceScaled prod
    ∃ r μ t, star (X86.Asm.step Build.config xi) targetEnv (.State rs m) E0 (.State r μ) ∧
      Eventually (step linkedRows c base) (fun last => last = t) ⟨s,entry⟩ ∧
      r .PC = .Vptr caller (siteOffset (if small then 407 else 401)) ∧
      t.pc = (if small then exitSmall else exitScaled) ∧
      WordSlots μ b (place b) place t.data.dmem ∧
      Common.Memory.Mem.load .Mfloat64 μ b (Ptrofs.unsigned o) = some (.Vfloat value) ∧
      slotRead t.data.dmem (place b + bvp o) value.bits ∧
      FramedWords m s.dmem μ t.data.dmem place b (place b + bvp o) ∧
      IntegerRegisters place r t.data.regs ∧
      ExitRegisters rs r s.regs t.data.regs (.Vptr b o) (place b + bvp o) small := by
  dsimp only
  have rr := regs .R14
  rw [r14] at rr
  change (s.regs.get64 .r14).setWidth 32 = bv32 k at rr
  have eqk : Lib.Integers.Int.repr (zOfInt ((s.regs.get64 .r14).setWidth 32).toInt) = k := by
    apply bv32_inj.mp
    simpa only [bv32_repr, intOfZ_zOfInt, BitVec.ofInt_toInt] using rr
  have fac : signedFactor s = (Lib.Floats.Float.of_int k).bits :=
    congrArg (fun i => (Lib.Floats.Float.of_int i).bits) eqk
  have prod : (sourceProduct v k).bits = packed .mul v.bits (Lib.Floats.Float.of_int k).bits :=
    binary64_agrees .mul _ _ hv hk hp
  have thr : nanBits threshold = false := by decide +kernel
  have scaled : (sourceScaled (sourceProduct v k)).bits =
      packed .div (sourceProduct v k).bits threshold :=
    binary64_agrees .div _ _ (prod ▸ hp) thr (prod ▸ hq)
  have addr := regs .R10
  rewrite [r10] at addr
  change s.regs.get64 .r10 = place b + bvp o at addr
  have gl : place statsBlock = 0x40f9a8 :=
    BitVec.eq_of_toNat_eq (Option.some.inj (placed.symm.trans linked_stats_address))
  obtain ⟨w,pointer,repr⟩ := ptrImage _ _ global
  change w = place b + bvp o at repr
  simp only [repr, gl, bvp_zero] at pointer
  have native := native_exit_regs c mode s _ _ addr pointer (read_float_slot fieldImage aligned field)
    literal apartPtr apartLit hv (fac ▸ hk) (fac ▸ hp) (fac ▸ hq)
  dsimp only at native
  rewrite [fac, ← prod, ← scaled] at native
  obtain ⟨m1, s1⟩ := Common.Memory.Mem.valid_access_store m .Mfloat64 b (Ptrofs.unsigned o) (.Vfloat (sourceProduct v k)) writable
  obtain ⟨m2, s2⟩ := Common.Memory.Mem.valid_access_store m1 .Mfloat64 b (Ptrofs.unsigned o) (.Vfloat (sourceScaled (sourceProduct v k)))
    (Common.Memory.Mem.store_valid_access_1 _ _ _ _ _ _ s1 _ _ _ _ writable)
  have slots1 := store_float_slots fieldImage aligned s1
  have slots2 := store_float_slots slots1 aligned s2
  have f1 := Common.Memory.Mem.load_store_same _ _ _ _ _ _ s1
  have f2 := Common.Memory.Mem.load_store_same _ _ _ _ _ _ s2
  have frame1 := frame_store (flat := s.dmem) (place := place) s1
  have frame2 := frame_store (flat := writeField s.dmem (place b + bvp o) (sourceProduct v k).bits) (place := place) s2
  have frameBoth : FramedWords m s.dmem m2
      (writeField (writeField s.dmem (place b + bvp o) (sourceProduct v k).bits)
        (place b + bvp o) (sourceScaled (sourceProduct v k)).bits) place b (place b + bvp o) := by
    intro other base diff apart image
    apply frame2 other base diff _ (frame1 other base diff apart image)
    intro atOfs x read
    rw [Common.Memory.Mem.load_store_other _ _ _ _ _ _ s1 .Mint64 other _ (.inl diff)] at read
    exact apart atOfs x read
  have target := target_exit_regs rs m m1 m2 b o v k pc r10 r14 field global sep s1 s2
  dsimp only at target
  cases take : (flags (sourceProduct v k).bits threshold).cf <;>
    simp only [take, Bool.false_eq_true, ite_false, ite_true] at target native ⊢
  · obtain ⟨r, reachR, pcR,absRegs⟩ := abstract_reaches xi _ _ _ _ _ _ (fun _ h => h) target
    obtain ⟨t, reachT, pcT, flat, machineRegs⟩ := native_reaches base _ _ _ _ _ _ native
    have gprs : ExitRegisters rs r s.regs t.data.regs (.Vptr b o) (place b + bvp o) false := ⟨absRegs,machineRegs⟩
    refine ⟨r,m2,t,reachR,reachT,pcR,pcT,?_,f2,?_,?_,exit_integer_registers (ptr := .Vptr b o) (addr := place b + bvp o) regs rfl gprs,gprs⟩
    · exact flat ▸ slots2
    · exact flat ▸ read_float_slot slots2 aligned f2
    · exact flat ▸ frameBoth
  · obtain ⟨r, reachR, pcR,absRegs⟩ := abstract_reaches xi _ _ _ _ _ _ (fun _ h => List.mem_append_left _ h) target
    obtain ⟨t, reachT, pcT, flat, machineRegs⟩ := native_reaches base _ _ _ _ _ _ native
    have gprs : ExitRegisters rs r s.regs t.data.regs (.Vptr b o) (place b + bvp o) true := ⟨absRegs,machineRegs⟩
    refine ⟨r,m1,t,reachR,reachT,pcR,pcT,?_,f1,?_,?_,exit_integer_registers (ptr := .Vptr b o) (addr := place b + bvp o) regs rfl gprs,gprs⟩
    · exact flat ▸ slots1
    · exact flat ▸ read_float_slot slots1 aligned f1
    · exact flat ▸ frame1

end NautyVerified.Hybrid.PcScalar.Dispatch
