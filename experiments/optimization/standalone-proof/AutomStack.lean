import AutomCorrect

namespace NautyVerified.Standalone.Autom
open Std

/-- The caller's return slot is zero. Save slots one through four descend
    from the entry SP, with address arithmetic modulo 2^64. -/
def slot (sp : Word) (k : Nat) := sp - BitVec.ofNat 64 (8*k)

def apart (a : Word) (n : Nat) (b : Word) :=
  ∀ j < n, ∀ l < 8, a + BitVec.ofNat 64 j ≠ b + BitVec.ofNat 64 l

private theorem apart_load (μ : DataMem) (a : Word) (n : Nat) (b : Word) (v : Int) (h : apart a n b) :
    Mem.loadInt (Mem.storeInt μ b 8 v) a n = Mem.loadInt μ a n := by
  unfold Mem.loadInt Mem.loadBytes
  congr 2
  apply List.map_congr_left
  intro i hi
  have ni : a + BitVec.ofNat 64 i ∉ (Int.toBytes 8 v).At b := by
    rw [mem_At_iff]
    rintro ⟨j,hj,eq⟩
    exact h i (List.mem_range.mp hi) j (by simpa [Int.toBytes_length] using hj) eq
  simp only [Mem.storeInt,Mem.storeBytes,ExtHashMap.union_eq,ExtHashMap.get?_eq_getElem?,
    ExtHashMap.getElem?_union_of_not_mem_right ni]

private theorem saved_load (μ : DataMem) (a v : Word) :
    Mem.loadInt (Mem.storeInt μ a 8 v.toInt) a 8 = some (v.toNat : Int) := by
  unfold Mem.loadInt Mem.loadBytes
  have hm : (List.range 8).map (fun i => (Mem.storeInt μ a 8 v.toInt).get? (a + BitVec.ofNat 64 i)) =
      (Int.toBytes 8 v.toInt).map some := by
    apply List.ext_getElem
    · simp [Int.toBytes_length]
    · intro i hi hj
      have ilt : i < 8 := by simpa using hi
      simp only [List.getElem_map,List.getElem_range,Mem.storeInt,Mem.storeBytes,ExtHashMap.union_eq]
      rw [ExtHashMap.get?_eq_getElem?,ExtHashMap.getElem?_union]
      have h := get?_At_idx (Int.toBytes 8 v.toInt) a i (by omega) (by simpa [Int.toBytes_length])
      rw [ExtHashMap.get?_eq_getElem?, List.getElem?_eq_getElem (by simpa [Int.toBytes_length] using ilt)] at h
      rw [h]
      rfl
  rw [hm]
  have hsome (xs : List UInt8) : (xs.map some).mapM (m := Option) id = some xs := by
    induction xs <;> simp_all
  simp only [hsome,Option.map_some,ofBytes_toBytes,Option.some.injEq]
  change v.toInt % (2^64 : Int) = v.toNat
  rw [BitVec.toInt_eq_toNat_bmod,Int.bmod_eq_emod]
  have bound := v.isLt
  split <;> omega

private theorem slot_apart (sp : Word) (i j : Nat) (ib : i ≤ 4) (jb : j ≤ 4) (ne : i ≠ j) :
    apart (slot sp i) 8 (slot sp j) := by
  intro u ub v vb eq
  unfold slot at eq
  have cancel : BitVec.ofNat 64 u + BitVec.ofNat 64 (8*j) = BitVec.ofNat 64 v + BitVec.ofNat 64 (8*i) := by
    bv_omega
  have h := congrArg BitVec.toNat cancel
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at h
  omega

private def val (s : MachineData) : Nat → Word
  | 0 => s.regs.rbx.toBitVec
  | 1 => s.regs.r12.toBitVec
  | 2 => s.regs.r13.toBitVec
  | _ => s.regs.r14.toBitVec

private def writes (s : MachineData) : Nat → DataMem
  | 0 => s.dmem
  | k+1 => Mem.storeInt (writes s k) (slot s.regs.rsp.toBitVec (k+1)) 8 (val s k).toInt

private theorem after_away (s : MachineData) (k : Nat) (a : Word) (n : Nat)
    (h : ∀ j, 0 < j → j ≤ k → apart a n (slot s.regs.rsp.toBitVec j)) :
    Mem.loadInt (writes s k) a n = Mem.loadInt s.dmem a n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply Eq.trans (apart_load _ _ _ _ _ (h (k+1) (by omega) (by omega)))
    exact ih (fun j lo hi => h j lo (by omega))

private theorem after_saved (s : MachineData) (k j : Nat) (pos : j > 0) (le : j ≤ k) (bound : k ≤ 4) :
    Mem.loadInt (writes s k) (slot s.regs.rsp.toBitVec j) 8 = some ((val s (j-1)).toNat : Int) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases last : j = k+1
    · subst j
      exact saved_load ..
    · apply Eq.trans (apart_load _ _ _ _ _ (slot_apart _ _ _ (by omega) bound last))
      exact ih (by omega) (by omega)

private theorem down (sp : Word) (i : Nat) : slot sp i - 8 = slot sp (i+1) := by
  simp only [slot,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add, BitVec.sub_sub]
  rfl

private theorem up (sp : Word) (i : Nat) : slot sp (i+1) + 8 = slot sp i := by
  rw [← down,BitVec.sub_add_cancel]

private theorem slots_zero (sp : Word) : slot sp 0 = sp := by simp [slot]

private theorem saved_image (s : MachineData) :
    (savedState s).dmem = writes s 4 ∧ (savedState s).regs.rsp.toBitVec = slot s.regs.rsp.toBitVec 4 := by
  have first : s.regs.rsp.toBitVec - 8 = slot s.regs.rsp.toBitVec 1 := rfl
  simp only [savedState,List.foldl_cons,List.foldl_nil,pushed,writes,val,Reg64s.get64,
    UInt64.toBitVec_ofBitVec,first,down]
  simp

/-- Pre-call memory premises refer only to the graph, permutation, return
    address, and four allocated eight-byte slots below the original SP. -/
structure InitialMemory (g : AutomGraph) (s : MachineData) (ra : Int64) : Prop where
  image : AutomImage g s.dmem
  ret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)
  room : ∀ k, 0 < k → k ≤ 4 → (Mem.loadInt s.dmem (slot s.regs.rsp.toBitVec k) 8).isSome
  graphApart : ∀ i < g.n, ∀ w < g.m, ∀ k, 0 < k → k ≤ 4 →
    apart (graphRow g i + BitVec.ofNat 64 w * 8#64) 8 (slot s.regs.rsp.toBitVec k)
  permApart : ∀ i < g.n, ∀ k, 0 < k → k ≤ 4 →
    apart (g.permBase + BitVec.ofNat 64 i * 4#64) 4 (slot s.regs.rsp.toBitVec k)

theorem from_initial_memory (g : AutomGraph) (s : MachineData) (ra : Int64) (h : InitialMemory g s ra) :
    stackRoom s ∧ restoreSlots (savedState s).dmem (savedState s).regs.rsp s.regs ra ∧
      AutomImage g (savedState s).dmem := by
  obtain ⟨mem,sp⟩ := saved_image s
  have first : s.regs.rsp.toBitVec - 8 = slot s.regs.rsp.toBitVec 1 := rfl
  have next (k : Nat) (b : k < 4) : (Mem.loadInt (writes s k) (slot s.regs.rsp.toBitVec (k+1)) 8).isSome := by
    rw [after_away]
    · exact h.room _ (by omega) (by omega)
    · intro j _ hi
      exact slot_apart _ _ _ (by omega) (by omega) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · unfold stackRoom canPush
    simp only [pushed,Reg64s.get64,UInt64.toBitVec_ofBitVec,first,down]
    exact ⟨next 0 (by decide),next 1 (by decide),next 2 (by decide),next 3 (by decide)⟩
  · unfold restoreSlots
    simp only [popSlots,loadSaved,UInt64.toBitVec_add,mem,sp]
    simp only [show (8 : UInt64).toBitVec = 8#64 from rfl]
    have u (i : Nat) : slot s.regs.rsp.toBitVec (i+1) + 8#64 = slot s.regs.rsp.toBitVec i := up ..
    rw [u 3,u 2,u 1,u 0]
    refine ⟨after_saved s 4 4 (by decide) (by decide) (by decide),
      after_saved s 4 3 (by decide) (by decide) (by decide),after_saved s 4 2 (by decide) (by decide) (by decide),
      after_saved s 4 1 (by decide) (by decide) (by decide),?_,trivial⟩
    rw [after_away]
    · rw [slots_zero]; exact h.ret
    · intro k lo hi
      exact slot_apart _ 0 k (by decide) hi (by omega)
  · intro i hi w hw
    rw [mem,after_away _ _ _ _ (h.graphApart i hi w hw)]
    exact h.image.graph i hi w hw
  · intro i hi
    rw [mem,after_away _ _ _ _ (h.permApart i hi)]
    exact h.image.perm i hi


/-- All premises of this call contract describe the machine state at entry. -/
structure PhysicalInput (g : AutomGraph) (ra : Int64) (s : MachineData) : Prop where
  memory : InitialMemory g s ra
  counts : low32 s.regs.r8 = .ofNat g.n
  words : low32 s.regs.rcx = .ofNat g.m
  graph : s.regs.rdi.toBitVec = g.base
  perm : s.regs.rsi.toBitVec = g.permBase
  flag : (low32 s.regs.rdx).toBitVec.setWidth 32 = 0 ↔ g.directed = false

theorem physical_input {g : AutomGraph} {ra : Int64} {s : MachineData} (h : PhysicalInput g ra s) :
    AutomInput g ra s := by
  obtain ⟨room,slots,image⟩ := from_initial_memory g s ra h.memory
  exact ⟨room,slots,image,h.counts,h.words,h.graph,h.perm,h.flag⟩

local instance : Kraken.WellFormedLayout automProgram := automLayout

open Hex.GraphIso.Nauty

/-- On the linked executable, the entire SysV call returns the HexGraphIso
    Boolean and restores the caller's stack and callee-preserved registers. -/
theorem linked_isautom_from_memory (g : AutomGraph) (ra : Int64) (rows : Array (VSet g.n)) (perm : Array Nat)
    (repr : ∀ i < g.n, ∀ j, rows[i]!.mem j = true ↔ edge g.rows i j = true)
    (lookup : ∀ i < g.n, (g.perm i).toNat = perm[i]!)
    (symm : ∀ i < g.n, ∀ j < g.n, edge g.rows i j = edge g.rows j i)
    (loopless : ∀ i < g.n, edge g.rows i i = false) :
    CallSpec automProgram "isautom" ra (PhysicalInput g ra)
      (fun s t => AutomReturn s t (Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm)) :=
  fun s h => linked_isautom_hex g ra rows perm repr lookup symm loopless s (physical_input h)

end NautyVerified.Standalone.Autom
