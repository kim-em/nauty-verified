import PolicyCorrect

namespace NautyVerified.Standalone

open Std
open Hex.GraphIso.Nauty

private theorem read_after_write (m : DataMem) (a : BitVec 64) (v : BitVec 32) :
    policyRead (policyWrite m a v) a 4 v := by
  unfold policyRead policyWrite Mem.loadInt Mem.loadBytes
  have bytes : (List.range 4).map (fun i => (Mem.storeInt m a 4 v.toInt).get?
      (a + BitVec.ofNat 64 i)) = (Int.toBytes 4 v.toInt).map some := by
    apply List.ext_getElem
    · simp [Int.toBytes_length]
    · intro i hi hj
      have ilt : i < 4 := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, Mem.storeInt, Mem.storeBytes, ExtHashMap.union_eq]
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_union]
      have h := get?_At_idx (Int.toBytes 4 v.toInt) a i (by omega) (by simpa [Int.toBytes_length])
      rw [ExtHashMap.get?_eq_getElem?, List.getElem?_eq_getElem (by simpa [Int.toBytes_length] using ilt)] at h
      rw [h]
      rfl
  rw [bytes]
  have mapSome (xs : List UInt8) : (xs.map some).mapM (m := Option) id = some xs := by
    induction xs <;> simp_all
  rw [mapSome]
  have bound := v.isLt
  simp only [Option.map_some, Option.some.injEq, ofBytes_toBytes, Int.take, BitVec.toInt_eq_toNat_bmod]
  change (Int.ofNat v.toNat).bmod (4294967296 : Nat) % ((4294967296 : Nat) : Int) = ↑v.toNat
  rw [Int.bmod_emod]
  change (v.toNat : Int) % 4294967296 = ↑v.toNat
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem read_write_other (m : DataMem) (a b : BitVec 64) (w : Nat) (v : BitVec (8*w))
    (written : BitVec 32) (sep : ByteDisjoint a w b 4) :
    policyRead (policyWrite m b written) a w v ↔ policyRead m a w v := by
  unfold policyRead policyWrite
  rw [load_store_other _ _ _ _ _ _ sep]

namespace PolicyOther

inductive Writable | eqFirst | eqCanon | comp | ownCode
  deriving DecidableEq

def writeAddress (p : PolicyOther) : Writable → BitVec 64
  | .eqFirst => p.base + 96#64
  | .eqCanon => p.base + 100#64
  | .comp => p.base + 124#64
  | .ownCode => policySlot p.canoncode p.level

def OutsideWrites (p : PolicyOther) (a : BitVec 64) (w : Nat) : Prop :=
  ∀ i, ByteDisjoint a w (p.writeAddress i) 4

theorem load_output_other (p : PolicyOther) (m : DataMem) (a : BitVec 64) (w : Nat)
    (outside : p.OutsideWrites a w) :
    Mem.loadInt (p.outputMemory m) a w = Mem.loadInt m a w := by
  have first : ByteDisjoint a w (p.base + 96#64) 4 := outside .eqFirst
  have canon : ByteDisjoint a w (p.base + 100#64) 4 := outside .eqCanon
  have comp : ByteDisjoint a w (p.base + 124#64) 4 := outside .comp
  have code : ByteDisjoint a w (policySlot p.canoncode p.level) 4 := outside .ownCode
  simp only [outputMemory, comparedMemory, updateFirst, updateCanon, saveCanon, policyWrite]
  by_cases hcode : (p.comparedComp.msb || p.comparedComp == 0#32) = true <;>
    by_cases hfirst : p.matchesFirst <;> by_cases hcanon : p.matchesCanon <;>
    by_cases lt : p.code.toNat < p.canonValue.toNat <;> by_cases gt : p.canonValue.toNat < p.code.toNat <;>
    simp only [Bool.false_eq_true, hcode, hfirst, hcanon, lt, gt, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      load_store_other _ _ _ _ _ _ first, load_store_other _ _ _ _ _ _ canon,
      load_store_other _ _ _ _ _ _ comp, load_store_other _ _ _ _ _ _ code]

/-- The input representation required at the callback boundary. The four
possibly written fields are disjoint from each other and from the later
pointer, hint, and return-address reads. -/
structure EntryReadable (p : PolicyOther) (s : MachineData) : Prop where
  policy : policyRead s.dmem (s.regs.rdi.toBitVec + 56#64) 8 p.base
  nodeLevel : policyRead s.dmem (s.regs.rsi.toBitVec + 8#64) 4 p.level
  nodeCode : policyRead s.dmem (s.regs.rsi.toBitVec + 20#64) 4 p.code
  nodeFirst : policyRead s.dmem (s.regs.rsi.toBitVec + 16#64) 4 0#32
  firstcodePtr : policyRead s.dmem (p.base + 16#64) 8 p.firstcode
  firstLevel : policyRead s.dmem (p.base + 96#64) 4 p.firstLevel
  firstValue : policyRead s.dmem (policySlot p.firstcode p.level) 4 p.firstValue
  canoncodePtr : policyRead s.dmem (p.base + 24#64) 8 p.canoncode
  canonLevel : policyRead s.dmem (p.base + 100#64) 4 p.canonLevel
  canonValue : policyRead s.dmem (policySlot p.canoncode p.level) 4 p.canonValue
  comp : policyRead s.dmem (p.base + 124#64) 4 p.comp
  firsttcPtr : policyRead s.dmem (p.base + 32#64) 8 p.firsttc
  hint : policyRead s.dmem (policySlot p.firsttc p.level) 4 p.hint
  stack : policyRead s.dmem s.regs.rsp.toBitVec 8 p.returnAddress.toBitVec
  separate : ∀ i j : Writable, i ≠ j → ByteDisjoint (p.writeAddress i) 4 (p.writeAddress j) 4
  canoncodePtrApart : ByteDisjoint (p.base + 24#64) 8 (p.base + 96#64) 4
  firsttcApart : p.OutsideWrites (p.base + 32#64) 8
  hintApart : p.OutsideWrites (policySlot p.firsttc p.level) 4
  stackApart : p.OutsideWrites s.regs.rsp.toBitVec 8

private theorem first_other (p : PolicyOther) (m : DataMem) (a : BitVec 64) (w : Nat)
    (v : BitVec (8*w)) (apart : ByteDisjoint a w (p.base + 96#64) 4)
    (h : policyRead m a w v) : policyRead (p.updateFirst m) a w v := by
  unfold updateFirst
  split
  · rwa [read_write_other _ _ _ _ _ _ apart]
  · exact h

private theorem canon_other (p : PolicyOther) (m : DataMem) (a : BitVec 64) (w : Nat)
    (v : BitVec (8*w)) (canon : ByteDisjoint a w (p.base + 100#64) 4)
    (comp : ByteDisjoint a w (p.base + 124#64) 4) (h : policyRead m a w v) :
    policyRead (p.updateCanon m) a w v := by
  unfold updateCanon
  by_cases hcanon : p.matchesCanon <;>
    by_cases lt : p.code.toNat < p.canonValue.toNat <;> by_cases gt : p.canonValue.toNat < p.code.toNat <;>
    simpa only [hcanon, lt, gt, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      read_write_other _ _ _ _ _ _ canon, read_write_other _ _ _ _ _ _ comp]

private theorem save_other (p : PolicyOther) (m : DataMem) (a : BitVec 64) (w : Nat)
    (v : BitVec (8*w)) (code : ByteDisjoint a w (policySlot p.canoncode p.level) 4)
    (h : policyRead m a w v) : policyRead (p.saveCanon m) a w v := by
  unfold saveCanon
  split <;> simpa only [read_write_other _ _ _ _ _ _ code]

theorem entry_accessible {p : PolicyOther} {s : MachineData} (h : p.EntryReadable s) :
    p.Accessible s := by
  have sep := h.separate
  have cmpCanon : ByteDisjoint (p.base + 124#64) 4 (p.base + 100#64) 4 :=
    sep .comp .eqCanon (by decide)
  have canonLevel : policyRead (p.updateFirst s.dmem) (p.base + 100#64) 4 p.canonLevel :=
    first_other _ _ _ _ _ (sep .eqCanon .eqFirst (by decide)) h.canonLevel
  have canonValue : policyRead (p.updateFirst s.dmem) (policySlot p.canoncode p.level) 4 p.canonValue :=
    first_other _ _ _ _ _ (sep .ownCode .eqFirst (by decide)) h.canonValue
  have comp : policyRead (p.updateFirst s.dmem) (p.base + 124#64) 4 p.comp :=
    first_other _ _ _ _ _ (sep .comp .eqFirst (by decide)) h.comp
  have comparedComp : policyRead (p.comparedMemory s.dmem) (p.base + 124#64) 4 p.comparedComp := by
    unfold comparedMemory updateCanon PolicyOther.comparedComp
    by_cases hcanon : p.matchesCanon <;>
      by_cases lt : p.code.toNat < p.canonValue.toNat <;> by_cases gt : p.canonValue.toNat < p.code.toNat <;>
      simp only [hcanon, lt, gt, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;>
      first | exact comp | apply read_after_write
  have comparedFirst : policyRead (p.comparedMemory s.dmem) (p.base + 96#64) 4 p.comparedFirst := by
    apply canon_other _ _ _ _ _ (sep .eqFirst .eqCanon (by decide)) (sep .eqFirst .comp (by decide))
    unfold updateFirst PolicyOther.comparedFirst
    split
    · apply read_after_write
    · exact h.firstLevel
  have postRead (a : BitVec 64) (w : Nat) (v : BitVec (8*w)) (apart : p.OutsideWrites a w)
      (read : policyRead s.dmem a w v) : policyRead (p.outputMemory s.dmem) a w v := by
    unfold policyRead
    rwa [load_output_other _ _ _ _ apart]
  exact ⟨h.policy, h.nodeLevel, h.nodeCode, h.nodeFirst, h.firstcodePtr, h.firstLevel, h.firstValue,
    first_other _ _ _ _ _ h.canoncodePtrApart h.canoncodePtr, canonLevel, canonValue, comp, cmpCanon,
    comparedComp, canon_other _ _ _ _ _ (sep .ownCode .eqCanon (by decide)) (sep .ownCode .comp (by decide)) canonValue,
    save_other _ _ _ _ _ (sep .comp .ownCode (by decide)) comparedComp,
    save_other _ _ _ _ _ (sep .eqFirst .ownCode (by decide)) comparedFirst,
    postRead _ _ _ h.firsttcApart h.firsttcPtr, postRead _ _ _ h.hintApart h.hint,
    postRead _ _ _ h.stackApart h.stack⟩

theorem entry_output_canon_level {p : PolicyOther} {s : MachineData} (h : p.EntryReadable s) :
    policyRead (p.outputMemory s.dmem) (p.base + 100#64) 4 p.comparedCanon := by
  apply save_other _ _ _ _ _ (h.separate .eqCanon .ownCode (by decide))
  have init := (entry_accessible h).canonLevel
  have apart : ByteDisjoint (p.base + 100#64) 4 (p.base + 124#64) 4 :=
    h.separate .eqCanon .comp (by decide)
  have eq : p.code = p.canonValue ↔
      ¬p.code.toNat < p.canonValue.toNat ∧ ¬p.canonValue.toNat < p.code.toNat := by
    rw [← BitVec.toNat_inj]
    omega
  change policyRead (p.comparedMemory s.dmem) (p.base + 100#64) 4 p.comparedCanon
  unfold comparedMemory updateCanon comparedCanon
  by_cases level : p.matchesCanon <;>
    by_cases lt : p.code.toNat < p.canonValue.toNat <;>
    by_cases gt : p.canonValue.toNat < p.code.toNat <;>
    simp [level, lt, gt, eq, read_write_other _ _ _ _ _ _ apart, read_after_write, init]

theorem entry_output_canon_code {p : PolicyOther} {s : MachineData} (h : p.EntryReadable s) :
    policyRead (p.outputMemory s.dmem) (policySlot p.canoncode p.level) 4 p.comparedCode := by
  unfold outputMemory saveCanon comparedCode savesCode
  cases hcomp : p.comparedComp.msb || p.comparedComp == 0#32
  · simp [read_after_write]
  · simp [(entry_accessible h).writableCode]

end PolicyOther


/-- The linked callback simulates off-path classification from entry memory
alone. The postcondition exposes all four updated fields and frames every
read disjoint from their byte ranges. -/
theorem policy_other_entry_matches (s : MachineData) (p : PolicyOther) (st : SearchState n κ)
    (entry : p.EntryReadable s) (input : p.Represents st)
    (numcells : Nat) (cells : numcells ≤ n) (hintRange : st.firsttc[p.level.toNat]! ≠ -2) :
    let level := p.level.toNat
    let next := compareCodes level p.code.toNat st
    PolicyAt 1 s fun t =>
      t.pc = p.returnAddress ∧
      t.data.regs.rsp = s.regs.rsp + 8 ∧
      t.data.regs.rax.toBitVec = (BitVec.ofInt 32 (policyHint false level next)).setWidth 64 ∧
      policyRead t.data.dmem (p.base + 96#64) 4 (BitVec.ofNat 32 next.eqlevFirst) ∧
      policyRead t.data.dmem (p.base + 100#64) 4 (BitVec.ofInt 32 next.eqlevCanon) ∧
      policyRead t.data.dmem (p.base + 124#64) 4 (BitVec.ofInt 32 next.compCanon) ∧
      policyRead t.data.dmem (policySlot p.canoncode p.level) 4 (BitVec.ofNat 32 next.canoncode[level]!) ∧
      ((t.data.regs.rax.toBitVec.setWidth 32 != 4294967294#32) && numcells != n) =
        (numcells < n && (next.eqlevFirst == level || next.compCanon >= 0)) ∧
      (∀ a w, p.OutsideWrites a w → Mem.loadInt t.data.dmem a w = Mem.loadInt s.dmem a w) := by
  dsimp only
  refine eventually_weaken _ _ _ _ ?_
    (policy_other_matches s p st (p.entry_accessible entry) input numcells cells hintRange)
  intro t ht
  obtain ⟨pc, sp, hint, mem, readFirst, readComp, eqFirst, eqCanon, comp, canon, guard⟩ := ht
  refine ⟨pc, sp, hint, ?_, ?_, ?_, ?_, guard, ?_⟩
  · simpa only [← eqFirst, BitVec.ofNat_toNat, BitVec.setWidth_eq] using readFirst
  · rw [mem, ← eqCanon, BitVec.ofInt_toInt]
    exact p.entry_output_canon_level entry
  · simpa only [← comp, BitVec.ofInt_toInt] using readComp
  · rw [mem, ← canon, BitVec.ofNat_toNat]
    exact p.entry_output_canon_code entry
  · intro a w outside
    rw [mem, p.load_output_other _ _ _ outside]

end NautyVerified.Standalone
