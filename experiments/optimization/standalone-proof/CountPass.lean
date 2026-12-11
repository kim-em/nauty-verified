import NontrivialBounds
import DenseRows
import LinkedSearch

namespace NautyVerified.Standalone.CountPass

open Hex.GraphIso.Nauty Kraken.X64.Parser
local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout
set_option maxRecDepth 10000

structure Cell (n : Nat) where
  ctx : Ctx n
  lab : Array Nat
  splitter : VSet n
  first : Nat
  last : Nat
  graph : UInt64
  work : UInt64
  counts : UInt64
  buckets : UInt64
  frame : UInt64
  labels : UInt64

def slot (c : Cell n) (delta : Int) := c.frame.toBitVec + BitVec.ofInt 64 delta

def degree (c : Cell n) (i : Nat) := c.splitter.cardInter c.ctx.g[c.lab[i]!]!

structure Counters where
  mem : DataMem
  low : Nat
  high : Nat
  frequency : Nat → BitVec 32

def record (c : Cell n) (st : Counters) (i : Nat) :=
  let d := degree c i
  let m := Mem.storeInt st.mem (countSlot c.counts (.ofNat i)) 4 (d : Int)
  Mem.storeInt m (countSlot c.buckets (.ofNat d)) 4 (st.frequency d + 1#32).toInt

def advance (c : Cell n) (st : Counters) (i : Nat) : Counters :=
  let d := degree c i
  let m := record c st i
  let m := if d < st.low then Mem.storeInt m (slot c (-124)) 4 (d : Int) else m
  { mem := if st.high < d then Mem.storeInt m (slot c (-128)) 4 (d : Int) else m
    low := min d st.low, high := max d st.high
    frequency := fun k => if k = d then st.frequency k + 1#32 else st.frequency k }

/-- Reads required at successive stores during the cell pass. All addresses and
    memory versions are computed from the input cell and the reference counts. -/
structure Inputs (c : Cell n) (st : Counters) (i : Nat) : Prop where
  labelBound : c.lab[i]! < n
  labelAt : Mem.loadInt st.mem (countSlot c.labels (.ofNat i)) 4 = some (c.lab[i]! : Int)
  words : Mem.loadInt st.mem (slot c 32) 4 = some (((n+63)/64 : Nat) : Int)
  graph : Mem.loadInt st.mem (slot c (-48)) 8 = some (c.graph.toNat : Int)
  work : Mem.loadInt st.mem (slot c (-104)) 8 = some (c.work.toNat : Int)
  counts : Mem.loadInt st.mem (slot c (-64)) 8 = some (c.counts.toNat : Int)
  buckets : Mem.loadInt st.mem (slot c (-112)) 8 = some (c.buckets.toNat : Int)
  rowImage : DenseRowAt st.mem
    (rowAddress c.graph (BitVec.ofNat 32 c.lab[i]!) (BitVec.ofNat 32 ((n+63)/64)))
    ((n+63)/64) c.ctx.g[c.lab[i]!]!
  splitterImage : DenseRowAt st.mem c.work ((n+63)/64) c.splitter
  writable : ∃ old, Mem.loadInt st.mem (countSlot c.counts (.ofNat i)) 4 = some old
  bucketAt : Mem.loadInt st.mem (countSlot c.buckets (.ofNat (degree c i))) 4 =
    some ((st.frequency (degree c i)).toNat : Int)
  frameApart : ByteDisjoint (slot c (-112)) 8 (countSlot c.counts (.ofNat i)) 4
  bucketApart : ByteDisjoint (countSlot c.buckets (.ofNat (degree c i))) 4 (countSlot c.counts (.ofNat i)) 4
  minAt : Mem.loadInt (record c st i) (slot c (-124)) 4 = some (st.low : Int)
  maxAt : Mem.loadInt (record c st i) (slot c (-128)) 4 = some (st.high : Int)
  minFit : st.low < 2^32
  maxFit : st.high < 2^32
  boundsApart : ByteDisjoint (slot c (-128)) 4 (slot c (-124)) 4
  lastAt : Mem.loadInt (advance c st i).mem (slot c (-88)) 4 = some (c.last : Int)

def loopFrame (r : Reg64s) := countPreserved {r with r8 := 0}

private theorem iteration (s : MachineData) (c : Cell n) (st : Counters) (offset : Nat)
    (positive : 0 < n) (fit : n < 2^31) (inside : offset < c.last+1-c.first)
    (lastBound : c.last < n) (frame : s.regs.rbp = c.frame) (labels : s.regs.rbx = c.labels)
    (state : s.dmem = st.mem) (index : s.regs.r8 = UInt64.ofNat (c.first+offset))
    (reads : Inputs c st (c.first+offset)) :
    let i := c.first+offset
    NontrivialAt 214 s fun t =>
      t.pc = nontrivialExe.addrOf (if i < c.last then 214 else 252) ∧
      t.data.dmem = (advance c st i).mem ∧
      t.data.regs.r8 = .ofNat (i+1) ∧
      loopFrame t.data.regs = loopFrame s.regs := by
  dsimp only
  let i := c.first+offset
  let d := degree c i
  have dFit : d < 2^31 := by
    dsimp [d, degree]
    rw [VSet.cardInter_eq]
    exact Nat.lt_of_le_of_lt (VSet.card_le _) fit
  have body := linked_refine_count_cell_vertex s c.ctx c.lab c.splitter c.first c.last offset
    c.graph c.work c.counts c.buckets (st.frequency d) positive fit inside reads.labelBound index
    (by rw [state,labels,index]; exact reads.labelAt)
    (by rw [state,frame]; exact reads.words) (by rw [state,frame]; exact reads.graph)
    (by rw [state,frame]; exact reads.work)
    (by rw [state]; exact countWords_of_rows _ _ _ _ _ _ reads.rowImage reads.splitterImage)
    (by rw [state,frame]; exact reads.counts) (by rw [state,frame]; exact reads.buckets)
    (by rw [state,index]; exact reads.writable) (by rw [state]; exact reads.bucketAt)
    (by rw [frame,index]; exact reads.frameApart) (by rw [index]; exact reads.bucketApart)
  apply eventually_trans _ _ _ _ body
  rintro ⟨u,pc⟩ ⟨pc',val,has,r9,mem,keep⟩
  change pc = nontrivialExe.addrOf 241 at pc'
  subst pc
  have result : d = val := by simpa [countsOf,inside, d,degree,i] using has
  subst val
  have bp : u.regs.rbp = c.frame := (congrArg Reg64s.rbp keep).trans frame
  have idx : u.regs.r8 = s.regs.r8 := by have h := congrArg Reg64s.r8 keep; exact h
  have image : u.dmem = record c st i := mem.trans (by rw [state]; rfl)
  have small (v : Nat) (h : v < 2^32) :
      ((UInt64.ofNat v).toBitVec.setWidth 32).toNat = v := by
    change ((BitVec.ofNat 64 v).setWidth 32).toNat = v
    rw [BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  have cnt : (u.regs.r9.toBitVec.setWidth 32).toNat = d := by rw [r9]; exact small _ (by omega)
  have low : (BitVec.ofNat 32 st.low).toNat = st.low := Nat.mod_eq_of_lt reads.minFit
  have high : (BitVec.ofNat 32 st.high).toNat = st.high := Nat.mod_eq_of_lt reads.maxFit
  have minSlot : minCountAddress u = slot c (-124) := by simp only [minCountAddress, slot, bp]
  have maxSlot : maxCountAddress u = slot c (-128) := by simp only [maxCountAddress, slot, bp]
  have bounds := linked_refine_update_count_bounds u (BitVec.ofNat 32 st.low) (BitVec.ofNat 32 st.high)
    (by rw [image,minSlot,low]; exact reads.minAt) (by rw [image,maxSlot,high]; exact reads.maxAt)
    (by rw [maxSlot,minSlot]; exact reads.boundsApart) (by rwa [cnt])
  apply eventually_trans _ _ _ _ bounds
  rintro ⟨v,pc⟩ ⟨pc',regs,mem',_,_⟩
  change pc = nontrivialExe.addrOf 248 at pc'
  subst pc
  have updated : v.dmem = (advance c st i).mem := by
    simpa only [cnt,low,high,image,minSlot,maxSlot,advance,d] using mem'
  have lastFits : (BitVec.ofNat 32 c.last).toNat = c.last := Nat.mod_eq_of_lt (by omega)
  have turn := linked_refine_advance_count_cell v (BitVec.ofNat 32 c.last)
    (by change Mem.loadInt v.dmem (v.regs.rbp.toBitVec + _) _ = _
        rw [updated,regs,bp,lastFits]; exact reads.lastAt)
  apply eventually_weaken _ _ _ _ _ turn
  rintro t ⟨pc,regs',same⟩
  have next : (v.regs.r8.toBitVec.setWidth 32 + 1#32) = BitVec.ofNat 32 (i+1) := by
    rw [show v.regs.r8 = .ofNat i by rw [regs,idx,index]]
    change (BitVec.ofNat 64 i).setWidth 32 + 1#32 = _
    rw [BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
    exact (BitVec.ofNat_add (n := 32) i 1).symm
  have nextFits : i+1 < 2^32 := by dsimp only [i]; omega
  rw [next,BitVec.toNat_ofNat,Nat.mod_eq_of_lt nextFits,lastFits] at pc
  refine ⟨?_,same.trans updated,?_,?_⟩
  · change t.pc = nontrivialExe.addrOf (if i < c.last then 214 else 252)
    by_cases h : i < c.last
    · simp only [show i+1 ≤ c.last by omega, ite_true] at pc
      simpa only [h, ite_true, show nontrivialExe.addrOf 213 = nontrivialExe.addrOf 214 from rfl] using pc
    · simpa only [show ¬i+1 ≤ c.last by omega, h, ite_false] using pc
  · rw [regs',next]
    apply UInt64.toBitVec_inj.mp
    exact BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) nextFits
  · rw [regs', regs]
    have h := congrArg loopFrame keep
    exact h

/-- The physical stores performed in label order, driven by the same
    neighbour-count function as the reference. -/
def scan (c : Cell n) (i : Nat) (remaining : Nat) (st : Counters) : Counters :=
  match remaining with
  | 0 => st
  | k+1 => scan c (i+1) k (advance c st i)

def mapped (c : Cell n) (i : Nat) (remaining : Nat) (st : Counters) : Prop :=
  match remaining with
  | 0 => True
  | k+1 => Inputs c st i ∧ mapped c (i+1) k (advance c st i)

private theorem scan_exec (s : MachineData) (c : Cell n) (st : Counters) (offset k : Nat)
    (positive : 0 < n) (fit : n < 2^31) (lastBound : c.last < n)
    (finish : c.first+offset+k = c.last)
    (frame : s.regs.rbp = c.frame) (labels : s.regs.rbx = c.labels)
    (state : s.dmem = st.mem) (index : s.regs.r8 = .ofNat (c.first+offset))
    (room : mapped c (c.first+offset) (k+1) st) :
    NontrivialAt 214 s fun t =>
      t.pc = nontrivialExe.addrOf 252 ∧ t.data.dmem = (scan c (c.first+offset) (k+1) st).mem ∧
      t.data.regs.r8 = .ofNat (c.last+1) ∧ loopFrame t.data.regs = loopFrame s.regs := by
  induction k generalizing st s offset with
  | zero =>
    have one := iteration s c st offset positive fit (by omega) lastBound frame labels state index room.1
    apply eventually_weaken _ _ _ _ _ one
    intro t h
    have eq : c.first+offset = c.last := by omega
    simp only [eq, Nat.lt_irrefl, ite_false, scan] at h ⊢
    exact h
  | succ k ih =>
    have one := iteration s c st offset positive fit (by omega) lastBound frame labels state index room.1
    apply eventually_trans _ _ _ _ one
    rintro ⟨u,pc⟩ ⟨atPc,written,next,regs⟩
    change pc = nontrivialExe.addrOf (if c.first+offset < c.last then 214 else 252) at atPc
    rw [ite_eq_left (by omega)] at atPc
    subst pc
    have bp := congrArg Reg64s.rbp regs
    have bx := congrArg Reg64s.rbx regs
    have tailRun := ih u (advance c st (c.first+offset)) (offset+1) (by omega)
      (bp.trans frame) (bx.trans labels) written next room.2
    apply eventually_weaken _ _ _ _ _ tailRun
    rintro t ⟨pc,mem,idx,endRegs⟩
    exact ⟨pc,mem,idx,endRegs.trans regs⟩

private theorem scan_frequency (c : Cell n) (i k : Nat) (st : Counters) (key : Nat) :
    (scan c i k st).frequency key = st.frequency key +
      BitVec.ofNat 32 ((List.range' i k).countP fun j => degree c j == key) := by
  induction k generalizing i st with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, ih, List.range'_succ, List.countP_cons]
    by_cases eq : degree c i = key
    · simp [advance, eq, BitVec.ofNat_add]
      bv_omega
    · simp [advance, eq, Ne.symm eq]

/-- The bins after the pass contain the old bins plus the reference
    multiplicity of each neighbour count, modulo the physical bin width. -/
theorem frequency_countsOf (c : Cell n) (st : Counters) (key : Nat) :
    (scan c c.first (c.last+1-c.first) st).frequency key =
      st.frequency key + BitVec.ofNat 32
        ((countsOf c.ctx c.lab c.splitter c.first c.last).countP (· == key)) := by
  rw [scan_frequency, List.range'_eq_map_range]
  simp only [countsOf, List.countP_map, Function.comp_def, degree]

/-- The complete non-singleton counting pass over one cell in the linked search. -/
theorem linked_counts (s : MachineData) (c : Cell n) (st : Counters)
    (fit : n < 2^31) (cell : c.first ≤ c.last) (lastBound : c.last < n)
    (frame : s.regs.rbp = c.frame) (labels : s.regs.rbx = c.labels)
    (state : s.dmem = st.mem) (index : s.regs.r8 = .ofNat c.first)
    (room : mapped c c.first (c.last+1-c.first) st) :
    Eventually (step1 LinkedSearch.executable) (fun t =>
      t.pc = nontrivialExe.addrOf 252 ∧ t.data.dmem = (scan c c.first (c.last+1-c.first) st).mem ∧
      t.data.regs.r8 = .ofNat (c.last+1) ∧ loopFrame t.data.regs = loopFrame s.regs)
      ⟨s,nontrivialExe.addrOf 214⟩ := by
  apply LinkedSearch.refine_execution
  have len : c.last-c.first+1 = c.last+1-c.first := by omega
  have run := scan_exec s c st 0 (c.last-c.first) (by omega)
    fit lastBound (by omega) frame labels state index (by simpa only [Nat.add_zero,len] using room)
  rw [Nat.add_zero,len] at run
  exact run

end NautyVerified.Standalone.CountPass
