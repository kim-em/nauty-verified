import CountPass

namespace NautyVerified.Standalone.CountPass

open Hex.GraphIso.Nauty

/-- The physical histogram and its abstract bin values. -/
def BinsAt (c : Cell n) (st : Counters) := ∀ k ≤ n,
  Mem.loadInt st.mem (countSlot c.buckets (.ofNat k)) 4 = some ((st.frequency k).toNat : Int)

structure SeparateBins (c : Cell n) : Prop where
  counts : ∀ k ≤ n, ∀ i < n,
    ByteDisjoint (countSlot c.buckets (.ofNat k)) 4 (countSlot c.counts (.ofNat i)) 4
  low : ∀ k ≤ n, ByteDisjoint (countSlot c.buckets (.ofNat k)) 4 (slot c (-124)) 4
  high : ∀ k ≤ n, ByteDisjoint (countSlot c.buckets (.ofNat k)) 4 (slot c (-128)) 4

private theorem distinct_bins (base : UInt64) (k h : Nat) (bk : k < 2^31) (bh : h < 2^31)
    (neq : k ≠ h) : ByteDisjoint (countSlot base (.ofNat k)) 4 (countSlot base (.ofNat h)) 4 := by
  intro u hu v hv eq
  change base.toBitVec + BitVec.ofNat 64 k * 4#64 + BitVec.ofNat 64 u =
    base.toBitVec + BitVec.ofNat 64 h * 4#64 + BitVec.ofNat 64 v at eq
  have off : BitVec.ofNat 64 k * 4#64 + BitVec.ofNat 64 u =
      BitVec.ofNat 64 h * 4#64 + BitVec.ofNat 64 v := by bv_omega
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at off
  have val := congrArg BitVec.toNat off
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k*4+u < 2^64),
    Nat.mod_eq_of_lt (by omega : h*4+v < 2^64)] at val
  omega

private theorem stored_bin (mem : DataMem) (addr : BitVec 64) (bits : BitVec 32) :
    Mem.loadInt (Mem.storeInt mem addr 4 bits.toInt) addr 4 = some (bits.toNat : Int) := by
  have val : bits.toInt.take (8*4) = (bits.toNat : Int) := by
    change bits.toInt % (2^32 : Int) = bits.toNat
    rw [BitVec.toInt_eq_toNat_bmod,Int.bmod_eq_emod]
    have bound := bits.isLt
    split <;> omega
  have put : Mem.storeInt mem addr 4 bits.toInt = Mem.storeInt mem addr 4 (bits.toNat : Int) := by
    unfold Mem.storeInt
    rw [← Int.toBytes_emod 4 bits.toInt,val]
  rw [put,load_store_same _ _ _ _ (by decide) (by omega) (by have b := bits.isLt; omega)]

private theorem advance_bins (c : Cell n) (st : Counters) (fit : n < 2^31) (i : Nat)
    (inside : i < n) (sep : SeparateBins c) (image : BinsAt c st) : BinsAt c (advance c st i) := by
  intro k hk
  let d := degree c i
  have bound : d ≤ n := by dsimp only [d, degree]; rw [VSet.cardInter_eq]; exact VSet.card_le _
  have result : Mem.loadInt (record c st i) (countSlot c.buckets (.ofNat k)) 4 =
      some ((if k = d then st.frequency k + 1#32 else st.frequency k).toNat : Int) := by
    by_cases eq : k = d
    · subst k
      simp only [ite_true, record]
      exact stored_bin _ _ _
    · simp only [record,ite_eq_right eq,d] at *
      rw [load_store_other _ _ _ _ _ _ (distinct_bins _ k _ (by omega) (by omega) eq),
        load_store_other _ _ _ _ _ _ (sep.counts k hk i inside)]
      exact image k hk
  unfold advance
  dsimp only
  split <;> try rw [load_store_other _ _ _ _ _ _ (sep.high k hk)]
  all_goals split <;> try rw [load_store_other _ _ _ _ _ _ (sep.low k hk)]
  all_goals exact result

private theorem scan_bins (c : Cell n) (st : Counters) (i k : Nat) (fit : n < 2^31)
    (bound : i+k ≤ n) (sep : SeparateBins c) (image : BinsAt c st) : BinsAt c (scan c i k st) := by
  induction k generalizing st i with
  | zero => exact image
  | succ k ih => exact ih (advance c st i) (i+1) (by omega) (advance_bins _ _ fit i (by omega) sep image)

/-- Read every histogram bin after the linked inclusive cell loop, directly
    from the native memory in which partition redistribution will look it up. -/
theorem linked_histogram (s : MachineData) (c : Cell n) (st : Counters)
    (fit : n < 2^31) (cell : c.first ≤ c.last) (lastBound : c.last < n)
    (frame : s.regs.rbp = c.frame) (labels : s.regs.rbx = c.labels)
    (state : s.dmem = st.mem) (index : s.regs.r8 = .ofNat c.first)
    (room : mapped c c.first (c.last+1-c.first) st) (separate : SeparateBins c)
    (image : BinsAt c st) (zero : ∀ k ≤ n, st.frequency k = 0#32) :
    Eventually (step1 LinkedSearch.executable) (fun t => t.pc = nontrivialExe.addrOf 252 ∧
      (∀ k ≤ n, Mem.loadInt t.data.dmem (countSlot c.buckets (.ofNat k)) 4 =
        some (((countsOf c.ctx c.lab c.splitter c.first c.last).countP (· == k)) : Int)) ∧
      t.data.dmem = (scan c c.first (c.last+1-c.first) st).mem)
      ⟨s,nontrivialExe.addrOf 214⟩ := by
  apply eventually_weaken _ _ _ _ _ (linked_counts s c st fit cell lastBound frame labels state index room)
  rintro t ⟨pc,mem,_,_⟩
  refine ⟨pc,?_,mem⟩
  intro k hk
  rw [mem, scan_bins c st _ _ fit (by omega) separate image k hk, frequency_countsOf, zero k hk]
  have lb := List.countP_le_length (l := countsOf c.ctx c.lab c.splitter c.first c.last) (p := (· == k))
  have length : (countsOf c.ctx c.lab c.splitter c.first c.last).length = c.last+1-c.first := by simp [countsOf]
  rw [length] at lb
  simp only [BitVec.zero_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega :
    (countsOf c.ctx c.lab c.splitter c.first c.last).countP (· == k) < 2^32)]

/-- Count scratch is separate from the frame's mutable bounds. Counts and
    bins are already required to occupy disjoint slots by SeparateBins. -/
structure SeparateCounts (c : Cell n) extends SeparateBins c : Prop where
  countLow : ∀ i < n, ByteDisjoint (countSlot c.counts (.ofNat i)) 4 (slot c (-124)) 4
  countHigh : ∀ i < n, ByteDisjoint (countSlot c.counts (.ofNat i)) 4 (slot c (-128)) 4

private theorem advance_count (c : Cell n) (st : Counters) (i j : Nat)
    (fit : n < 2^31) (ib : i < n) (jb : j < n) (sep : SeparateCounts c) :
    Mem.loadInt (advance c st i).mem (countSlot c.counts (.ofNat j)) 4 =
      if j = i then some (degree c i : Int)
      else Mem.loadInt st.mem (countSlot c.counts (.ofNat j)) 4 := by
  have bound : degree c i ≤ n := by unfold degree; rw [VSet.cardInter_eq]; exact VSet.card_le _
  have after : Mem.loadInt (record c st i) (countSlot c.counts (.ofNat j)) 4 =
      (if j = i then some (degree c i : Int) else Mem.loadInt st.mem (countSlot c.counts (.ofNat j)) 4) := by
    unfold record
    rw [load_store_other _ _ _ _ _ _ (fun x hx y hy eq =>
      sep.counts _ bound j jb y hy x hx eq.symm)]
    by_cases eq : j = i
    · subst j
      rw [load_store_same _ _ _ _ (by decide) (by omega) (by omega)]
      exact (ite_eq_left rfl).symm
    · rw [load_store_other _ _ _ _ _ _ (distinct_bins _ j i (by omega) (by omega) eq)]
      exact (ite_eq_right eq).symm
  unfold advance
  dsimp only
  split <;> try rw [load_store_other _ _ _ _ _ _ (sep.countHigh j jb)]
  all_goals split <;> try rw [load_store_other _ _ _ _ _ _ (sep.countLow j jb)]
  all_goals exact after

private theorem scan_count (c : Cell n) (st : Counters) (i len j : Nat)
    (fit : n < 2^31) (endAt : i+len ≤ n) (jb : j < n) (sep : SeparateCounts c) :
    Mem.loadInt (scan c i len st).mem (countSlot c.counts (.ofNat j)) 4 =
      if i ≤ j ∧ j < i+len then some (degree c j : Int)
      else Mem.loadInt st.mem (countSlot c.counts (.ofNat j)) 4 := by
  induction len generalizing st i with
  | zero => rw [scan,ite_eq_right (by omega)]
  | succ k ih =>
    rw [scan,ih (advance c st i) (i+1) (by omega),advance_count _ _ _ _ fit (by omega) jb sep]
    by_cases eq : j = i
    · subst j
      simp [show i < i+(k+1) by omega]
    · simp only [ite_eq_right eq]
      by_cases incl : i ≤ j ∧ j < i+(k+1)
      · simp [incl,show i+1 ≤ j ∧ j < i+1+k by omega]
      · simp [incl,show ¬(i+1 ≤ j ∧ j < i+1+k) by omega]

/-- Both native arrays passed on to redistribution, the per-position counts
    and their full histogram, agree with HexGraphIso after the counting loop. -/
theorem linked_count_arrays (s : MachineData) (c : Cell n) (st : Counters)
    (fit : n < 2^31) (cell : c.first ≤ c.last) (lastBound : c.last < n)
    (frame : s.regs.rbp = c.frame) (labels : s.regs.rbx = c.labels)
    (state : s.dmem = st.mem) (index : s.regs.r8 = .ofNat c.first)
    (room : mapped c c.first (c.last+1-c.first) st) (separate : SeparateCounts c)
    (image : BinsAt c st) (zero : ∀ k ≤ n, st.frequency k = 0#32) :
    let counts := countsOf c.ctx c.lab c.splitter c.first c.last
    Eventually (step1 LinkedSearch.executable) (fun t => t.pc = nontrivialExe.addrOf 252 ∧
      (∀ k ≤ n, Mem.loadInt t.data.dmem (countSlot c.buckets (.ofNat k)) 4 =
        some ((counts.countP (· == k)) : Int)) ∧
      (∀ (off v : Nat), counts[off]? = some v →
        Mem.loadInt t.data.dmem (countSlot c.counts (.ofNat (c.first+off))) 4 = some (v : Int)) ∧
      t.data.dmem = (scan c c.first (c.last+1-c.first) st).mem)
      ⟨s,nontrivialExe.addrOf 214⟩ := by
  dsimp only
  apply eventually_weaken _ _ _ _ _ (linked_histogram s c st fit cell lastBound frame labels state index
    room separate.toSeparateBins image zero)
  rintro t ⟨pc,hist,written⟩
  refine ⟨pc,hist,?_,written⟩
  intro off v entry
  have inRange : off < c.last+1-c.first := by
    apply Nat.lt_of_not_ge
    intro bad
    rw [List.getElem?_eq_none (by simpa only [countsOf,List.length_map,List.length_range] using bad)] at entry
    contradiction
  have value : degree c (c.first+off) = v := by simpa [countsOf,inRange,degree] using entry
  rw [written,scan_count _ _ _ _ _ fit (by omega) (by omega) separate,ite_eq_left (by omega),value]

end NautyVerified.Standalone.CountPass
