import PcMainNative
import PcMainSource

namespace NautyVerified.Hybrid.MainInput

open CompCert4Lean Common.Values Common.Globalenvs Common.Events Common.Smallstep
open Foundation.Numbers.Rocq.Coq Lib.Integers NativeFrame PcReturnAddress PcScalar.Dispatch PcAlignment

private theorem write_byte (m : DataMem) (a v q : BitVec 64)
    (apart : ∀ i < 8, q ≠ a + .ofNat 64 i) : (write m a v)[q]? = m[q]? := by
  have outside : q ∉ (Int.toBytes 8 v.toInt).At a := by
    rw [mem_At_iff]
    rintro ⟨i,hi,h⟩
    exact apart i (by simpa only [Int.toBytes_length] using hi) h
  simp only [write, Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union_of_not_mem_right outside]

private theorem fold_byte (s : MachineData) (m : DataMem) (xs : List Save) (q : BitVec 64)
    (apart : ∀ x ∈ xs, ∀ i < 8, q ≠ saved s x.off + .ofNat 64 i) :
    (xs.foldl (nextMem s) m)[q]? = m[q]? := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    exact (ih _ (fun y hy => apart y (List.mem_cons_of_mem x hy))).trans
      (write_byte _ _ _ _ (apart x List.mem_cons_self))

/-- Every native byte outside the eight stack writes equals its entry value. -/
theorem frame_byte (s : MachineData) (q : BitVec 64)
    (outside : ∀ a ∈ locations s, ∀ i < 8, q ≠ a + .ofNat 64 i) :
    (finalMem s)[q]? = s.dmem[q]? := by
  unfold finalMem
  rw [write_byte _ _ _ _ (outside (pushed s) (by simp [locations]))]
  rw [fold_byte _ _ _ _ (fun x hx => outside _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩))))]
  exact write_byte _ _ _ _ (outside _ List.mem_cons_self)

/-- An arbitrary-width disjoint native data read is preserved. -/
theorem frame_load (s : MachineData) (a : BitVec 64) (n : Nat)
    (disjoint : ∀ j < n, ∀ slot ∈ locations s, ∀ i < 8,
      a + .ofNat 64 j ≠ slot + .ofNat 64 i) : Mem.loadInt (finalMem s) a n = Mem.loadInt s.dmem a n := by
  unfold Mem.loadInt Mem.loadBytes
  congr 2
  apply List.map_congr_left
  intro j hj
  exact frame_byte s _ (disjoint j (List.mem_range.mp hj))

private def offsets : List Int := [24,32,40,48,56,64,72,-8]

private theorem loc_offset (s : MachineData) {a} (h : a ∈ locations s) :
    ∃ d ∈ offsets, a = base s + BitVec.ofInt 64 d := by
  simp only [locations,saves,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨24,by decide,rfl⟩
  · exact ⟨32,by decide,rfl⟩
  · exact ⟨40,by decide,rfl⟩
  · exact ⟨48,by decide,rfl⟩
  · exact ⟨56,by decide,rfl⟩
  · exact ⟨64,by decide,rfl⟩
  · exact ⟨72,by decide,rfl⟩
  · exact ⟨-8,by decide,by simp [pushed,BitVec.sub_eq_add_neg]⟩

private theorem apart_offset {b d e : BitVec 64} (small : ∀ i : Fin 8, ∀ j : Fin 8,
    d + .ofNat 64 i.val ≠ e + .ofNat 64 j.val) : Apart (b+d) (b+e) := by
  intro i hi j hj equal
  simp only [BitVec.add_assoc] at equal
  exact small ⟨i,hi⟩ ⟨j,hj⟩ ((BitVec.add_right_inj b).mp equal)

private theorem root_return (s : MachineData) :
    Mem.loadInt (finalMem s) s.regs.rsp.toBitVec 8 = Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 := by
  apply frame_load
  intro j hj slot mem i hi
  obtain ⟨d,hd,rfl⟩ := loc_offset s mem
  have bounds : ∀ e ∈ offsets, -8 ≤ e ∧ e ≤ 72 := by decide
  have ⟨lower,upper⟩ := bounds d hd
  have checked (a b : Fin 8) : (216#64 + .ofNat 64 a.val) ≠ BitVec.ofInt 64 d + .ofNat 64 b.val := by
    change BitVec.ofInt 64 (216 : Int) + BitVec.ofInt 64 (a.val : Int) ≠
      BitVec.ofInt 64 d + BitVec.ofInt 64 (b.val : Int)
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    intro eq
    have same := congrArg BitVec.toInt eq
    rw [BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega),
        BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)] at same
    omega
  have addr : s.regs.rsp.toBitVec = base s + 216 := (BitVec.sub_add_cancel ..).symm
  rw [addr]
  exact apart_offset checked j hj i hi

private theorem fold_read (s : MachineData) (m : DataMem) (xs : List Save) (q : BitVec 64)
    (apart : ∀ x ∈ xs, Apart q (saved s x.off)) :
    Mem.loadInt (xs.foldl (nextMem s) m) q 8 = Mem.loadInt m q 8 := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    exact (ih _ (fun y hy => apart y (List.mem_cons_of_mem x hy))).trans
      (load_other _ (apart x List.mem_cons_self))

private theorem root_link (s : MachineData) :
    Mem.loadInt (finalMem s) (saved s 24) 8 = some ((s.regs.rsp.toBitVec + 8#64).toNat : Int) := by
  have apartPush : Apart (saved s 24) (pushed s) := by
    change Apart (base s + 24) (base s - 8)
    rw [BitVec.sub_eq_add_neg]
    apply apart_offset
    intro i j
    have boundI := i.isLt
    have boundJ := j.isLt
    bv_omega
  have disjoint : ∀ x ∈ saves, Apart (saved s 24) (saved s x.off) := by
    intro x hx
    have ranges : ∀ v ∈ saves, 32 ≤ v.off ∧ v.off ≤ 72 := by decide
    have ⟨lo,hi⟩ := ranges x hx
    apply apart_offset
    intro i j eq
    rw [← BitVec.ofNat_add] at eq
    rw [← BitVec.ofNat_add] at eq
    have diff := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 24+i.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show x.off+j.val < 2^64 by omega)] at diff
    omega
  exact (load_other _ apartPush).trans ((fold_read s _ saves _ disjoint).trans
    (KrakenPilot.loadStoredReturn s.dmem (saved s 24) (.ofBitVec (s.regs.rsp.toBitVec + 8))))

private theorem main_codeword : CodeWord (Genv.symbol_address targetEnv (posOfNatDirect 156)
    (siteOffset 8)) 0x404117 := by
  let b := (Genv.find_symbol targetEnv (posOfNatDirect 156)).getD (posOfNatDirect 1)
  have h : Genv.find_symbol targetEnv (posOfNatDirect 156) = some b := by decide +kernel
  refine ⟨pc156,?_,b,8,0x404117,h,by simp [Genv.symbol_address,h],by decide +kernel,rfl⟩
  unfold linked
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

/-- Entry-to-input execution on both semantics. The callee is at its entry
    before its first external event. The caller's root sentinels remain intact,
    and the pushed continuation is represented using the linked PC map. -/
theorem entry_to_nv_read (xi : Common.ExternalCalls.ExternalCalls) (s : MachineData) (ret : BitVec 64)
    (stack : Mapped s) (oldRet : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ret.toNat : Int)) :
    ∃ m r μ fresh, X86.Asm.initial_state externalTarget (.State (X86.Asm.initial_regset externalTarget) m) ∧
      star (X86.Asm.step Build.config xi) targetEnv (.State (X86.Asm.initial_regset externalTarget) m) E0 (.State r μ) ∧
      r .PC = Genv.symbol_address targetEnv readId Ptrofs.zero ∧
      r .RA = Genv.symbol_address targetEnv (posOfNatDirect 156) (siteOffset 8) ∧ CodeWord (r .RA) 0x404117 ∧
      r (.IR .RSP) = .Vptr fresh Ptrofs.zero ∧
      Common.Memory.Mem.load Common.AST.Mptr μ fresh (zOfInt 24) = some Vnullptr ∧
      Common.Memory.Mem.load Common.AST.Mptr μ fresh (zOfInt 208) = some Vnullptr ∧
      (∀ b, Common.Memory.Mem.valid_block m b → ∀ ch o, Common.Memory.Mem.load ch μ b o = Common.Memory.Mem.load ch m b o) ∧
      Eventually (step1 nativeCode.toExecutable) (fun t => t.pc = 0x40b200 ∧ t.data.regs.rsp.toBitVec = pushed s ∧
        t.data.dmem = finalMem s ∧ Mem.loadInt t.data.dmem t.data.regs.rsp.toBitVec 8 = some 0x404117 ∧
        Mem.loadInt t.data.dmem s.regs.rsp.toBitVec 8 = some (ret.toNat : Int) ∧
        Mem.loadInt t.data.dmem (saved s 24) 8 = some ((s.regs.rsp.toBitVec+8#64).toNat : Int) ∧
        (∀ a n, (∀ j < n, ∀ slot ∈ locations s, ∀ i < 8, a + .ofNat 64 j ≠ slot + .ofNat 64 i) →
          Mem.loadInt t.data.dmem a n = Mem.loadInt s.dmem a n))
        ⟨s,0x4040e0⟩ := by
  obtain ⟨m,r,μ,fresh,init,star,pc,ra,sp,parent,old,prior⟩ := source_to_read xi
  refine ⟨m,r,μ,fresh,init,star,pc,ra,ra ▸ main_codeword,sp,parent,old,prior,
    eventually_weaken _ _ _ _ ?_ (native_to_read s stack)⟩
  rintro t ⟨done,rsp,mem⟩
  refine ⟨done,rsp,mem,?_,?_,?_,?_⟩
  · rw [mem,rsp]
    exact KrakenPilot.loadStoredReturn _ _ 0x404117
  · exact mem ▸ (root_return s).trans oldRet
  · exact mem ▸ root_link s
  · exact mem ▸ frame_load s

end NautyVerified.Hybrid.MainInput
