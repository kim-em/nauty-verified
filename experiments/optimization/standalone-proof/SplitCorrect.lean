import SplitMemory
import SplitReference

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty

def wordSlot (base : BitVec 64) (i : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 i * 8#64

structure SplitImage (s : MachineData) (lab : Array Nat) (g : VSet n)
    (words : Nat → BitVec 64) (ra : Int64) : Prop where
  values : ∀ i < lab.size, lab[i]! < n
  labels : LabelsAt s.dmem s.regs.rsi.toBitVec lab
  row : ∀ i < (n+63)/64, Mem.loadInt s.dmem (wordSlot s.regs.rdi.toBitVec i) 8 =
    some ((words i).toNat : Int)
  adjacency : ∀ v < n,
    member (words (v >>> 6)) (BitVec.ofNat 32 v) = g.mem v
  ret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)
  labelsApart : ∀ i < lab.size, ∀ j < lab.size, i ≠ j →
    ByteDisjoint (labelSlot s.regs.rsi.toBitVec i) 4 (labelSlot s.regs.rsi.toBitVec j) 4
  rowApart : ∀ i < (n+63)/64, OutsideLabels s.regs.rsi.toBitVec lab.size
    (wordSlot s.regs.rdi.toBitVec i) 8
  retApart : OutsideLabels s.regs.rsi.toBitVec lab.size s.regs.rsp.toBitVec 8

/-- Register equalities required by System V across the split call. -/
def PreservesCalleeSaved (r t : Reg64s) : Prop :=
  t.rbx = r.rbx ∧ t.rbp = r.rbp ∧ t.r12 = r.r12 ∧ t.r13 = r.r13 ∧
    t.r14 = r.r14 ∧ t.r15 = r.r15

private theorem at_split_pc {pc : Nat} {s : MachineState} {P : MachineState → Prop}
    (h : s.pc = splitExe.addrOf pc) (run : SplitAt pc s.data P) :
    Eventually (step1 splitExe) P s := by
  cases s
  simp only at h
  subst_vars
  exact run

private theorem slot_of_int (base : BitVec 64) (i : Int) (h : 0 ≤ i) :
    base + BitVec.ofInt 64 i * 4#64 = labelSlot base i.toNat := by
  unfold labelSlot
  have eq : BitVec.ofNat 64 i.toNat = BitVec.ofInt 64 i := by
    calc
      _ = BitVec.ofInt 64 (i.toNat : Int) := (BitVec.ofInt_natCast ..).symm
      _ = _ := congrArg (BitVec.ofInt 64) (Int.toNat_of_nonneg h)
  rw [eq]

private theorem to_nat32 (v : Nat) (h : v < 2^32) :
    (BitVec.ofNat 32 v).toNat = v := Nat.mod_eq_of_lt h

private theorem shifted (v : Nat) (h : v < 2^32) :
    (BitVec.ofNat 32 v >>> (6 : Nat)).toNat = v >>> 6 := by
  rw [BitVec.toNat_ushiftRight, to_nat32 _ h]

private theorem finish_value (s : MachineData) (i : Int) (hi : 0 ≤ i) (hfit : i < 2^32)
    (hd : s.regs.rdx.toBitVec = BitVec.ofInt 64 i) :
    (s.regs.rdx.toBitVec.setWidth 32 |>.setWidth 64).toNat = i.toNat := by
  rw [hd, ← Int.toNat_of_nonneg hi, BitVec.ofInt_natCast]
  have fit' : i.toNat < 2^32 := by omega
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt fit', Nat.mod_eq_of_lt (by omega : i.toNat < 2^64)]
  omega

private theorem add1 (x : UInt64) (i : Int)
    (h : x.toBitVec = BitVec.ofInt 64 i) : (x+1).toBitVec = BitVec.ofInt 64 (i+1) := by
  rw [UInt64.toBitVec_add, h, BitVec.ofInt_add]
  rfl

private theorem sub1 (x : UInt64) (i : Int)
    (h : x.toBitVec = BitVec.ofInt 64 i) : (x-1).toBitVec = BitVec.ofInt 64 (i-1) := by
  rw [UInt64.toBitVec_sub, h, Int.sub_eq_add_neg, BitVec.ofInt_add,
    BitVec.ofInt_neg, BitVec.add_neg_eq_sub]
  rfl

private theorem swap_values (lab : Array Nat) (i j : Nat) (hi : i < lab.size) (hj : j < lab.size)
    (values : ∀ k < lab.size, lab[k]! < n) :
    ∀ k < ((lab.set! i lab[j]!).set! j lab[i]!).size,
      ((lab.set! i lab[j]!).set! j lab[i]!)[k]! < n := by
  intro k hk
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hk
  by_cases eqj : j = k
  · subst k
    simpa [Array.set!_eq_setIfInBounds, hj] using values i hi
  · by_cases eqi : i = k
    · subst k
      simpa [Array.set!_eq_setIfInBounds, hi, Ne.symm eqj, eqj] using values j hj
    · simpa [Array.set!_eq_setIfInBounds, hi, hj, eqi, eqj, Ne.symm eqi, Ne.symm eqj, getElem!_def, hk] using values k hk

private theorem split_loop (fuel : Nat) (s : MachineData) (lab : Array Nat) (g : VSet n)
    (words : Nat → BitVec 64) (ra : Int64) (left right : Int)
    (hi : SplitImage s lab g words ra)
    (size : lab.size ≤ n) (fits : n < 2^32) (signed : n ≤ 2^31)
    (lb : 0 ≤ left) (lu : left ≤ lab.size) (rb : -1 ≤ right) (ru : right < lab.size)
    (rl : s.regs.rdx.toBitVec = BitVec.ofInt 64 left)
    (rr : s.regs.rcx.toBitVec = BitVec.ofInt 64 right)
    (fuelFits : remaining left right ≤ fuel) :
    let out := splitCellLoop g fuel lab left right
    SplitAt 4 s fun t =>
      t.pc = ra ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧ PreservesCalleeSaved s.regs t.data.regs ∧
      t.data.regs.rax.toNat = out.2.1.toNat ∧ LabelsAt t.data.dmem s.regs.rsi.toBitVec out.1 ∧
      ∀ addr w, OutsideLabels s.regs.rsi.toBitVec lab.size addr w →
        Mem.loadInt t.data.dmem addr w = Mem.loadInt s.dmem addr w := by
  induction fuel generalizing s lab left right with
  | zero =>
    dsimp only [splitCellLoop]
    have crossed : right < left := by simp [remaining] at fuelFits; omega
    apply eventually_trans _ _ _ _ (split_compare s left right rl rr lb (by omega) rb (by omega))
    intro p hp
    have pc : p.pc = splitExe.addrOf 23 := by
      change p.pc = splitExe.addrOf 22
      simpa [crossed] using hp.1
    apply at_split_pc pc
    have slot := hi.ret
    rw [← hp.2.1, ← hp.2.2] at slot
    apply eventually_weaken _ _ _ _ _ (split_return p.data ra slot)
    intro q hq
    rcases hp with ⟨_, pr, pm⟩
    rcases hq with ⟨qpc, qm, qr⟩
    refine ⟨qpc, ?_, ?_, ?_, ?_, ?_⟩
    · simp [qr, pr]
    · simp [qr, pr, PreservesCalleeSaved]
    · rw [qr]
      exact finish_value p.data left lb (by omega) (by rw [pr, rl])
    · rw [qm, pm]
      exact hi.labels
    · intro addr w _
      rw [qm, pm]
  | succ fuel ih =>
    by_cases live : left ≤ right
    · rw [splitCellLoop, ite_eq_left live]
      have il : left.toNat < lab.size := by omega
      have ir : right.toNat < lab.size := by omega
      have rv : 0 ≤ right := by omega
      let v := lab[left.toNat]!
      let w := lab[right.toNat]!
      have vn : v < n := hi.values _ il
      have wn : w < n := hi.values _ ir
      have word : v >>> 6 < (n+63)/64 := by rw [Nat.shiftRight_eq_div_pow]; omega
      apply eventually_trans _ _ _ _ (split_compare s left right rl rr lb (by omega) rb (by omega))
      intro p hp
      have pc : p.pc = splitExe.addrOf 6 := by
        simpa [show ¬ right < left by omega] using hp.1
      rcases hp with ⟨_, pr, pm⟩
      have pl : Mem.loadInt p.data.dmem
          (p.data.regs.rsi.toBitVec + p.data.regs.rdx.toBitVec * 4#64) 4 =
            some ((BitVec.ofNat 32 v).toNat : Int) := by
        rw [pm, pr, rl, slot_of_int _ _ lb, to_nat32 _ (by omega)]
        exact hi.labels _ il
      have pw : Mem.loadInt p.data.dmem
          (p.data.regs.rdi.toBitVec + BitVec.ofNat 64 ((BitVec.ofNat 32 v) >>> (6 : Nat)).toNat * 8#64) 8 =
            some ((words (v >>> 6)).toNat : Int) := by
        rw [pm, pr, shifted _ (by omega)]
        exact hi.row _ word
      have step := at_split_pc pc (split_test p.data (BitVec.ofNat 32 v) (words (v >>> 6)) pl pw)
      apply eventually_trans _ _ _ _ step
      intro q hq
      rw [hi.adjacency v vn] at hq
      rcases hq with ⟨qpc, qm, qr⟩
      rw [pr] at qr
      rw [pm] at qm
      cases adj : g.mem v with
      | true =>
        have pc13 : q.pc = splitExe.addrOf 13 := by simpa [adj] using qpc
        simp only [ite_true]
        apply eventually_trans _ _ _ _ (at_split_pc pc13 (split_advance q.data))
        intro t ht
        rcases ht with ⟨tpc, tr, tm⟩
        rw [qr] at tr
        rw [qm] at tm
        have im : SplitImage t.data lab g words ra := by
          refine ⟨hi.values, ?_, ?_, hi.adjacency, ?_, ?_, ?_, ?_⟩
          · simpa [tr, tm] using hi.labels
          · simpa [tr, tm] using hi.row
          · simpa [tr, tm] using hi.ret
          · simpa [tr] using hi.labelsApart
          · simpa [tr] using hi.rowApart
          · simpa [tr] using hi.retApart
        have time : remaining (left+1) right ≤ fuel := by simp [remaining] at fuelFits ⊢; omega
        have next :=  ih t.data lab (left+1) right im size (by omega) (by omega) rb ru
          (by rw [tr]; exact add1 _ _ rl) (by rw [tr]; exact rr) time
        apply eventually_weaken _ _ _ _ _ (at_split_pc (pc := 4) (by change t.pc = splitExe.addrOf 3; exact tpc) next)
        intro u hu
        rcases hu with ⟨upc, sp, saved, answer, labs, frame⟩
        exact ⟨upc, by simpa [tr] using sp, by simpa [PreservesCalleeSaved, tr] using saved, answer,
          by simpa [tr] using labs, fun a w sep => by simpa [tr, tm] using frame a w (by simpa [tr] using sep)⟩
      | false =>
        have pc16 : q.pc = splitExe.addrOf 16 := by
          change q.pc = splitExe.addrOf 15
          simpa [adj] using qpc
        simp only [Bool.false_eq_true, ite_false]
        let newLab := (lab.set! left.toNat w).set! right.toNat v
        have hs : newLab.size = lab.size := by simp [newLab, Array.set!_eq_setIfInBounds]
        obtain ⟨writable, loads, frame⟩ := swapLabels s.dmem s.regs.rsi.toBitVec lab
          left.toNat right.toNat hi.labels il ir (by omega) (by omega) hi.labelsApart
        have al : q.data.regs.rsi.toBitVec + q.data.regs.rdx.toBitVec * 4#64 =
            labelSlot s.regs.rsi.toBitVec left.toNat := by rw [qr]; exact rl ▸ slot_of_int _ _ lb
        have ar : q.data.regs.rsi.toBitVec + q.data.regs.rcx.toBitVec * 4#64 =
            labelSlot s.regs.rsi.toBitVec right.toNat := by rw [qr]; exact rr ▸ slot_of_int _ _ rv
        have runSwap := split_swap q.data (BitVec.ofNat 32 v) (BitVec.ofNat 32 w)
          (by simp [qr, to_nat32 _ (by omega : v < 2^32)]) (by rw [qm, ar, to_nat32 _ (by omega)]; exact hi.labels _ ir)
          (by rw [qm, al]; exact ⟨_, hi.labels _ il⟩) (by rw [qm, al, ar]; exact writable)
        apply eventually_trans _ _ _ _ (at_split_pc pc16 runSwap)
        intro t ht
        rcases ht with ⟨tpc, tr, tm⟩
        rw [qr] at tr
        rw [qm, al, ar] at tm
        have im : SplitImage t.data newLab g words ra := by
          refine ⟨swap_values lab _ _ il ir hi.values, ?_, ?_, hi.adjacency, ?_, ?_, ?_, ?_⟩
          · rw [tm, tr]; exact loads
          · intro j hj
            rw [tm, tr, frame _ _ (hi.rowApart j hj)]
            exact hi.row j hj
          · rw [tr, tm, frame _ _ hi.retApart]; exact hi.ret
          · simpa [tr, hs] using hi.labelsApart
          · simpa [tr, hs] using hi.rowApart
          · simpa [tr, hs] using hi.retApart
        have time : remaining left (right-1) ≤ fuel := by simp [remaining] at fuelFits ⊢; omega
        have next :=  ih t.data newLab left (right-1) im (by omega) lb (by omega) (by omega) (by omega)
          (by simpa [tr] using rl) (by rw [tr]; exact sub1 _ _ rr) time
        apply eventually_weaken _ _ _ _ _ (at_split_pc (pc := 4) (by change t.pc = splitExe.addrOf 3; exact tpc) next)
        intro u hu
        rcases hu with ⟨upc, sp, saved, answer, labs, afterward⟩
        refine ⟨upc, by simpa [tr] using sp, by simpa [PreservesCalleeSaved, tr] using saved, answer,
          by simpa [tr, newLab, v, w] using labs, ?_⟩
        intro a w sep
        rw [afterward a w (by simpa [tr, hs] using sep), tm, frame a w sep]
    · rw [splitCellLoop, ite_eq_right live]
      have crossed : right < left := by omega
      apply eventually_trans _ _ _ _ (split_compare s left right rl rr lb (by omega) rb (by omega))
      intro p hp
      have pc : p.pc = splitExe.addrOf 23 := by
        change p.pc = splitExe.addrOf 22
        simpa [crossed] using hp.1
      apply at_split_pc pc
      have slot := hi.ret
      rw [← hp.2.1, ← hp.2.2] at slot
      apply eventually_weaken _ _ _ _ _ (split_return p.data ra slot)
      intro q hq
      rcases hp with ⟨_, pr, pm⟩
      rcases hq with ⟨qpc, qm, qr⟩
      refine ⟨qpc, ?_, ?_, ?_, ?_, ?_⟩
      · simp [qr, pr]
      · simp [qr, pr, PreservesCalleeSaved]
      · rw [qr]
        exact finish_value p.data left lb (by omega) (by rw [pr, rl])
      · rw [qm, pm]
        exact hi.labels
      · intro addr w _
        rw [qm, pm]

/-- Linked `nv_split_cell` implements HexGraphIso's exact ordered split,
including repeated swaps at the same left position and single-slot cells.
The returned integer is the first non-neighbour position. The routine
preserves the System V callee-saved registers and all disjoint memory reads. -/
theorem linked_split_cell_correct (s : MachineData) (lab : Array Nat) (g : VSet n)
    (words : Nat → BitVec 64) (ra : Int64) (lo hi fuel : Nat)
    (image : SplitImage s lab g words ra) (size : lab.size ≤ n) (signed : n ≤ 2^31)
    (bounds : lo ≤ hi ∧ hi < lab.size)
    (rl : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (rr : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (fuelFits : hi + 1 - lo ≤ fuel) :
    let out := splitCellLoop g fuel lab (lo : Int) (hi : Int)
    SplitAt 1 s fun t =>
      t.pc = ra ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧ PreservesCalleeSaved s.regs t.data.regs ∧
      t.data.regs.rax.toNat = out.2.1.toNat ∧ LabelsAt t.data.dmem s.regs.rsi.toBitVec out.1 ∧
      ∀ addr w, OutsideLabels s.regs.rsi.toBitVec lab.size addr w →
        Mem.loadInt t.data.dmem addr w = Mem.loadInt s.dmem addr w := by
  apply eventually_trans _ _ _ _ (split_entry s)
  intro t ht
  rcases ht with ⟨pc, mem, regs⟩
  have im : SplitImage t.data lab g words ra := by
    refine ⟨image.values, ?_, ?_, image.adjacency, ?_, ?_, ?_, ?_⟩
    · simpa [regs, mem] using image.labels
    · simpa [regs, mem] using image.row
    · simpa [regs, mem] using image.ret
    · simpa [regs] using image.labelsApart
    · simpa [regs] using image.rowApart
    · simpa [regs] using image.retApart
  have extend (i : Nat) (h : i < 2^32) :
      (BitVec.ofNat 32 i).setWidth 64 = BitVec.ofInt 64 (i : Int) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, to_nat32 i h, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have run := split_loop fuel t.data lab g words ra (lo : Int) (hi : Int) im size
    (by omega) signed (by omega) (by omega) (by omega) (by omega)
    (by rw [regs]; exact rl ▸ extend _ (by omega))
    (by rw [regs]; exact rr ▸ extend _ (by omega))
    (by simp only [remaining]; omega)
  apply eventually_weaken _ _ _ _ _ (at_split_pc (pc := 4) (by change t.pc = splitExe.addrOf 3; exact pc) run)
  intro u hu
  rcases hu with ⟨upc, sp, saved, answer, labs, afterward⟩
  refine ⟨upc, by simpa [regs] using sp, by simpa [PreservesCalleeSaved, regs] using saved, answer,
    by simpa [regs] using labs, ?_⟩
  intro addr width sep
  simpa [regs, mem] using afterward addr width (by simpa [regs] using sep)

end NautyVerified.Standalone
