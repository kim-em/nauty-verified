import PcReturnAddress
import PcScalarMemory
import PcMainBytes
import MainFrame

namespace NautyVerified.Hybrid.MainInput

open CompCert4Lean NativeFrame PcReturnAddress PcScalar.Dispatch

structure Save where
  reg : Reg64
  off : Nat
  deriving DecidableEq

def saves : List Save := [⟨.rbx,32⟩,⟨.rbp,40⟩,⟨.r12,48⟩,⟨.r13,56⟩,⟨.r14,64⟩,⟨.r15,72⟩]

def saveOp (a : Save) : Directive := .instr (.regular .W64 .W64
  (.mov (.mem (stackAddr (.ofNat a.off))) (.reg (.low a.reg .W64))))

def nativeTail : Program := saves.map saveOp ++ [relativeCall 0x70e9]
def nativeCode := mainFrameEntry.code ++ nativeTail

/-- Decode the instruction forms in this prefix. Other encodings fail. -/
private def decodePrefix : List UInt8 → Option Directive
  | [0x48,0x81,0xec,a,b,c,d] =>
    some (.instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64))
      (.imm (.int64 (.ofInt ((BitVec.ofInt 32 (Int.ofBytes [a,b,c,d])).toInt)))))))
  | [0x48,0x8d,0x84,0x24,a,b,c,d] =>
    some (.instr (.regular .W64 .W64 (.lea (.low .rax .W64)
      (stackAddr (.ofInt ((BitVec.ofInt 32 (Int.ofBytes [a,b,c,d])).toInt))))))
  | [rex,0x89,modrm,0x24,off] => do
    let reg ← match rex,modrm with
      | 0x48,0x44 => some Reg64.rax | 0x48,0x5c => some .rbx | 0x48,0x6c => some .rbp
      | 0x4c,0x64 => some .r12 | 0x4c,0x6c => some .r13 | 0x4c,0x74 => some .r14
      | 0x4c,0x7c => some .r15 | _,_ => none
    return .instr (.regular .W64 .W64 (.mov (.mem (stackAddr (.ofInt off.toBitVec.toInt)))
      (.reg (.low reg .W64))))
  | [0xe8,a,b,c,d] => some (relativeCall (.ofInt ((BitVec.ofInt 32 (Int.ofBytes [a,b,c,d])).toInt)))
  | _ => none

/-- The exact ELF byte lists decode to the executable used by native_to_read. -/
theorem checked_bytes : bytes.mapM decodePrefix = some nativeCode := by decide +kernel

instance prefixLayout : Kraken.WellFormedLayout nativeCode where
  start := .ofNat imageBase
  instrSize i := max 1 (bytes[i]?.getD []).length
  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

def base (s : MachineData) := s.regs.rsp.toBitVec - 216#64
def pushed (s : MachineData) := base s - 8#64
def saved (s : MachineData) (k : Nat) : BitVec 64 := base s + .ofNat 64 k
def write (m : DataMem) (a v : BitVec 64) := Mem.storeInt m a 8 v.toInt
def firstMem (s : MachineData) := write s.dmem (saved s 24) (s.regs.rsp.toBitVec + 8)
def nextMem (s : MachineData) (m : DataMem) (a : Save) := write m (saved s a.off) (s.regs.get64 a.reg)
def finalMem (s : MachineData) := write (saves.foldl (nextMem s) (firstMem s)) (pushed s) 0x404117

def locations (s : MachineData) : List (BitVec 64) :=
  saved s 24 :: (saves.map fun a => saved s a.off) ++ [pushed s]

def Mapped (s : MachineData) :=
  ∀ a ∈ locations s, (Mem.loadInt s.dmem a 8).isSome

private theorem save_step {k : Nat} (a : Save) (hp : nativeCode[k]? = some (saveOp a))
    (s : MachineData) (mapped : (Mem.loadInt s.dmem (s.regs.rsp.toBitVec + .ofNat 64 a.off) 8).isSome) :
    let m := write s.dmem (s.regs.rsp.toBitVec + .ofNat 64 a.off) (s.regs.get64 a.reg)
    Eventually (step1 nativeCode.toExecutable) (fun t => t.pc = nativeCode.toExecutable.addrOf (k+1) ∧
      t.data.regs = s.regs ∧ t.data.dmem = m) ⟨s,nativeCode.toExecutable.addrOf k⟩ := by
  apply step_at hp
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp mapped
  change (Kraken.require_access .require_write_access _ 8 _).All _
  rw [Kraken.Effects.All_require_write_access]
  letI := nativeCode.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  have ea : BitVec.zeroExtend 64 ((stackAddr (Int64.ofNat a.off)).interp s.regs
      ⟨nativeCode.toExecutable.addrOf k,nativeCode.toExecutable.addrOf (k+1)⟩) =
      s.regs.rsp.toBitVec + BitVec.ofNat 64 a.off := by
    simp only [AddrExpr.interp, stackAddr, ConstExpr.interp!, Width.bits, BitVec.zeroExtend, BitVec.toAddressSize, BitVec.signed, Int64.toInt, Int64.ofNat, Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt]
    change BitVec.setWidth 64 ((s.regs.rsp.toBitVec.take 64) + BitVec.ofNat 64 a.off) = _
    simp [BitVec.take]
  rw [ea]
  rw [show Width.W64.bytes = 8 by rfl,h]
  apply Eventually.done
  refine ⟨rfl,rfl,?_⟩
  simp [write,Reg64s.get,Reg.base,Reg.offset,BitVec.drop,BitVec.take,Width.bits]


private theorem mapped_map (xs : List (Option UInt8)) :
    (xs.mapM id).isSome ↔ ∀ x ∈ xs, x.isSome := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x <;> cases e : xs.mapM id <;> simp_all [List.mapM_cons]

private theorem mapped_read (m : DataMem) (a : BitVec 64) :
    (Mem.loadInt m a 8).isSome ↔ ∀ j < 8, a + .ofNat 64 j ∈ m := by
  unfold Mem.loadInt Mem.loadBytes
  rw [Option.isSome_map, mapped_map]
  simp [Std.ExtHashMap.get?_eq_getElem?]

private theorem mapped_write (m : DataMem) (a b v) (ok : (Mem.loadInt m a 8).isSome) :
    (Mem.loadInt (write m b v) a 8).isSome := by
  apply (mapped_read ..).mpr
  intro j hj
  apply Std.ExtHashMap.mem_union_of_left
  exact (mapped_read ..).mp ok j hj

private theorem fold_mapped (s : MachineData) (xs : List Save) (m : DataMem) (a)
    (ok : (Mem.loadInt m a 8).isSome) : (Mem.loadInt (xs.foldl (nextMem s) m) a 8).isSome := by
  induction xs generalizing m with
  | nil => exact ok
  | cons x xs ih => exact ih _ (mapped_write _ _ _ _ ok)

private theorem run_saves (s : MachineData) (xs : List Save) (m : DataMem) (k : Nat) (regs : Reg64s)
    (sp : regs.rsp.toBitVec = base s)
    (values : ∀ x ∈ xs, regs.get64 x.reg = s.regs.get64 x.reg)
    (fetch : ∀ j x, xs[j]? = some x → nativeCode[k+j]? = some (saveOp x))
    (mapped : ∀ x ∈ xs, (Mem.loadInt m (saved s x.off) 8).isSome)
    (d : MachineData) (gr : d.regs = regs) (mem : d.dmem = m) :
    Eventually (step1 nativeCode.toExecutable)
      (fun t => t.pc = nativeCode.toExecutable.addrOf (k+xs.length) ∧ t.data.regs = regs ∧
        t.data.dmem = xs.foldl (nextMem s) m) ⟨d,nativeCode.toExecutable.addrOf k⟩ := by
  induction xs generalizing k m d with
  | nil => exact .done _ ⟨rfl,gr,mem⟩
  | cons x xs ih =>
    have head := save_step (k := k) x (fetch 0 x rfl) d (by
      rw [gr,sp,mem]
      exact mapped x List.mem_cons_self)
    refine eventually_trans _ _ _ _ head ?_
    rintro ⟨d',pc⟩ ⟨rfl,g',m'⟩
    have updated : d'.dmem = nextMem s m x := by
      change d'.dmem = write m (base s + BitVec.ofNat 64 x.off) (s.regs.get64 x.reg)
      simpa only [gr,sp,mem, values x List.mem_cons_self] using m'
    simpa only [List.length_cons, List.foldl_cons, Nat.add_right_comm, Nat.add_assoc,
      Nat.add_comm 1 xs.length] using ih (m := nextMem s m x) (k := k+1)
        (fun y hy => values y (List.mem_cons_of_mem x hy))
        (fun j y hy => by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using fetch (j+1) y hy)
        (fun y hy => mapped_write _ _ _ _ (mapped y (List.mem_cons_of_mem x hy)))
        d' (g'.trans gr) updated


private theorem native_prologue (s : MachineData) (map : Mapped s) :
    let regs := {s.regs with rsp := UInt64.ofBitVec (base s), rax := s.regs.rsp + 8}
    Eventually (step1 nativeCode.toExecutable) (fun t => t.pc = nativeCode.toExecutable.addrOf 3 ∧
      t.data.regs = regs ∧ t.data.dmem = firstMem s) ⟨s,nativeCode.toExecutable.addrOf 0⟩ := by
  dsimp only
  have region := map (saved s 24) List.mem_cons_self
  letI partialLayout := prefixLayout.take mainFrameEntry.code
  have start : mainFrameEntry.code.toExecutable.addrOf 0 = nativeCode.toExecutable.addrOf 0 := by decide +kernel
  have finish : mainFrameEntry.code.toExecutable.addrOf 3 = nativeCode.toExecutable.addrOf 3 := by decide +kernel
  apply @Eventually.append_left mainFrameEntry.code nativeTail prefixLayout (by decide +kernel)
  obtain ⟨v,slot⟩ := Option.isSome_iff_exists.mp region
  have run := @allocframe 216 24 partialLayout s ⟨v,slot⟩
  rw [← start]
  refine eventually_weaken _ _ _ _ ?_ run
  rintro t ⟨pc,regs,mem,_⟩
  exact ⟨pc.trans finish,regs,mem⟩

private theorem fetchSaves (j : Nat) (x : Save) (look : saves[j]? = some x) :
    nativeCode[3+j]? = some (saveOp x) := by
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp look
  have bound : j < 6 := hj
  have checks : ∀ i : Fin 6, nativeCode[3+i.val]? = some (saveOp (saves.get i)) := by decide +kernel
  subst x
  exact checks ⟨j,bound⟩

theorem native_to_read (s : MachineData) (map : Mapped s) :
    Eventually (step1 nativeCode.toExecutable) (fun t => t.pc = 0x40b200 ∧
      t.data.regs.rsp.toBitVec = pushed s ∧ t.data.dmem = finalMem s)
      ⟨s,0x4040e0⟩ := by
  refine eventually_trans _ _ _ _ (native_prologue s map) ?_
  rintro ⟨d,pc⟩ ⟨rfl,regs,mem⟩
  have more := run_saves s saves (firstMem s) 3 _ rfl (by
    intro x hx
    simp only [saves,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) fetchSaves (by
    intro x hx
    exact mapped_write _ _ _ _ (map _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩))))) d regs mem
  refine eventually_trans _ _ _ _ more ?_
  rintro ⟨d',pc'⟩ ⟨rfl,regs',mem'⟩
  have canPush : (Mem.loadInt d'.dmem (d'.regs.rsp.toBitVec - 8) 8).isSome := by
    rw [regs',mem']
    exact fold_mapped s saves (firstMem s) _ (mapped_write _ _ _ _ (map _ (by simp [locations,pushed])))
  have run := native_call (p := nativeCode) (k := 9) (disp := 0x70e9) (by rfl) d' canPush
  refine eventually_weaken _ _ _ _ ?_ run
  rintro t ⟨pc,data,_⟩
  rw [data]
  refine ⟨pc,?_,?_⟩
  · change d'.regs.rsp.toBitVec - 8#64 = pushed s
    rw [regs']
    rfl
  · change write d'.dmem (d'.regs.rsp.toBitVec - 8) 0x404117 = _
    rw [regs',mem']
    rfl

end NautyVerified.Hybrid.MainInput
