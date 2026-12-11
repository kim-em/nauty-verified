import NontrivialBounds
import DenseRows
import SplitMemory
import RefineEnd
import HexGraphIso.Nauty.Spec.CellPermLoop

namespace NautyVerified.Standalone.Picker
open Hex.GraphIso.Nauty Std Kraken.X64.Parser
local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout
set_option maxRecDepth 12000

/-- Circular scan, first examining the hint and then wrapping at n. -/
def circular (active : VSet n) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, i =>
    if active.mem i then some i
    else circular active fuel (if i+1 < n then i+1 else 0)

private theorem span (active : VSet n) (i len : Nat) (endAt : i+len ≤ n) :
    circular active len i = (List.range' i len).find? active.mem := by
  induction len generalizing i with
  | zero => simp [circular]
  | succ k ih =>
    rw [circular, List.range'_succ]
    cases h : active.mem i with
    | true => simp [h]
    | false =>
      cases k with
      | zero => simp [h,circular]
      | succ j => simp [h, show i+1 < n by omega, ih (i+1) (by omega)]

private theorem wrap (active : VSet n) (i len rest : Nat) (finish : i+(len+1) = n) :
    circular active ((len+1)+rest) i = ((List.range' i (len+1)).find? active.mem).or
        (circular active rest 0) := by
  induction len generalizing i with
  | zero =>
    rw [Nat.succ_add, circular, List.range'_succ]
    cases hit : active.mem i <;> simp [hit, show ¬i+1<n by omega]
  | succ k ih =>
    rw [Nat.succ_add,circular,List.range'_succ]
    cases hit : active.mem i
    · simp [hit, show i+1<n by omega, ih (i+1) (by omega)]
    · simp [hit]

/-- The range search finds the first member, including its starting position. -/
private theorem find_interval (a : VSet n) (lo len v : Nat)
    (hit : a.mem v = true) (start : lo ≤ v) (stop : v < lo+len)
    (earlier : ∀ j, lo ≤ j → j < v → a.mem j = false) :
    (List.range' lo len).find? a.mem = some v := by
  simpa using And.intro hit (And.intro (And.intro start stop) earlier)

theorem circular_pickSplit (active : VSet n) (hint : Nat) (bound : hint < n) :
    circular active n hint = pickSplit active hint := by
  obtain ⟨last,h⟩ : ∃ k, n = (k+1)+hint := ⟨n-hint-1,by omega⟩
  have unfoldScan : circular active n hint = ((List.range' hint (last+1)).find? active.mem).or
      ((List.range' 0 hint).find? active.mem) := by
    calc
      _ = circular active ((last+1)+hint) hint := congrArg (fun k => circular active k hint) h
      _ = _ := by rw [wrap active hint last hint (by omega), span active 0 hint (by omega)]
  rw [unfoldScan, pickSplit]
  by_cases hit : active.mem hint
  · simp [hit, List.range'_succ]
  · simp only [hit, ↓reduceIte]
    cases hx : active.nextElem (some hint) with
    | some v =>
      obtain ⟨hv,lower,least⟩ := VSet.nextElem_some hx
      change hint+1 ≤ v at lower
      have vb := VSet.mem_lt hv
      rw [find_interval _ _ _ v hv (by omega) (by omega)]
      · rfl
      · intro j lo lt
        by_cases eq : j = hint
        · simpa [eq] using hit
        · exact least j (by change hint+1 ≤ j; omega) lt
    | none =>
      have high : ∀ j, hint ≤ j → active.mem j = false := by
        intro j hj
        by_cases eq : j = hint
        · simpa [eq] using hit
        · exact VSet.nextElem_none hx j (by change hint+1 ≤ j; omega)
      have noHigh : (List.range' hint (last+1)).find? active.mem = none := by
        apply List.find?_eq_none.mpr
        intro j hj
        have := List.mem_range'.mp hj
        simp [high j (by omega)]
      rw [noHigh]
      cases hy : active.nextElem none with
      | some v =>
        obtain ⟨hv,_,least⟩ := VSet.nextElem_some hy
        have lt : v < hint := by
          apply Nat.lt_of_not_ge; intro neg; simp [high v neg] at hv
        exact find_interval _ _ _ v hv (by omega) (by omega) (fun j _ hj => least j (Nat.zero_le _) hj)
      | none =>
        apply List.find?_eq_none.mpr
        intro j _
        simp [VSet.nextElem_none hy j (Nat.zero_le _)]

private def mask (i : Nat) := 1#64 <<< (63-i%64)
private def setupRegs (s : MachineData) (i : Nat) :=
  {s.regs with rax := 1, rcx := .ofBitVec (((BitVec.ofNat 32 i) ^^^ 63#32).setWidth 64), rdx := .ofNat (i/64)}

private theorem setup (s : MachineData) (i : Nat) (fit : i < 2^32)
    (index : s.regs.r8 = .ofNat i) :
    NontrivialAt 62 s fun t => t.pc = nontrivialExe.addrOf 67 ∧ t.data.regs = setupRegs s i ∧
      t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 3; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    repeat' apply And.intro
    all_goals sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      intros
      sym => kstep 1; tactic =>
        apply Eventually.done
        refine ⟨rfl,?_,rfl⟩
        simp (config := {zetaDelta := true}) [index, setupRegs, Nat.mod_eq_of_lt fit,
          Nat.mod_eq_of_lt (show i < 2^64 by omega)]
        rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide) fit]
        apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_toNat_eq
        change (i%2^64) >>> 6 = (i/64)%2^64
        rw [Nat.shiftRight_eq_div_pow]
        omega


private def count6 (r : UInt64) : Nat := r.toNat % 256 &&& 63

private theorem count6_eq (v : BitVec 32) :
    count6 (.ofBitVec ((v ^^^ 63).setWidth 64)) = 63-v.toNat%64 := by
  unfold count6
  rw [show (63 : Nat) = 2^6-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [UInt64.toNat, BitVec.toNat_setWidth]
  change ((v ^^^ 63#32).toNat % 2^64 % 256) % 64 = 63-v.toNat%64
  have red (x : Nat) : (x%2^64%256)%64 = x%64 := by omega
  rw [red, BitVec.toNat_xor]
  rw [show (v.toNat ^^^ (63#32).toNat)%64 = v.toNat%64 ^^^ 63 from Nat.xor_mod_two_pow (n := 6)]
  exact (show ∀ k : Fin 64, k.val ^^^ 63 = 63-k.val by decide +kernel) ⟨_,Nat.mod_lt _ (by decide)⟩


private theorem shifted (s : MachineData) (i : Nat) (fit : i < 2^32)
    (a : s.regs.rax = 1) (c : s.regs.rcx = (setupRegs s i).rcx) :
    NontrivialAt 67 s fun t => t.pc = nontrivialExe.addrOf 68 ∧
      t.data.regs = {s.regs with rax := .ofBitVec (mask i)} ∧ t.data.dmem = s.dmem := by
  have cnt : count6 s.regs.rcx = 63-i%64 := by
    rw [c]; change count6 (.ofBitVec (((BitVec.ofNat 32 i) ^^^ 63).setWidth 64)) = _
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] using count6_eq (BitVec.ofNat 32 i)
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    have lt : count6 s.regs.rcx < 64 := Nat.lt_succ_of_le (Nat.and_le_right ..)
    by_cases hz : count6 s.regs.rcx = 0 <;> by_cases ho : count6 s.regs.rcx = 1 <;>
      simp only [← count6.eq_def, lt, hz, ho, ite_true, ite_false, Kraken.Effects.All,
        BitVec.shiftLeft_zero, Nat.reduceEqDiff, Nat.reduceLT]
    all_goals intros; apply Eventually.done; refine ⟨rfl,?_,rfl⟩
    all_goals simp (config := {zetaDelta := true}) [mask, ← cnt, hz, ho, a, count6] <;>
      first | (rw [show s.regs.rcx.toNat % 256 &&& 63 = 0 from hz]; rfl) | (rw [show s.regs.rcx.toNat % 256 &&& 63 = 1 from ho]; rfl)

private theorem bit_mask (word : BitVec 64) (i : Nat) :
    word &&& mask i = 0#64 ↔ word.getMsbD (i%64) = false := by
  have inRange : i%64 < 64 := Nat.mod_lt _ (by decide)
  have small : 63 - i%64 < 64 := by omega
  rw [BitVec.getMsbD_eq_getLsbD]
  simp only [inRange,decide_true,Bool.true_and]
  change _ ↔ word.getLsbD (63-i%64) = false
  constructor
  · intro eq
    have same := congrArg (fun x : BitVec 64 => x.getLsbD (63-i%64)) eq
    simpa [mask, ← BitVec.twoPow_eq, BitVec.getLsbD_twoPow, small] using same
  · intro absent
    unfold mask
    rw [← BitVec.twoPow_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    by_cases eq : 63-i%64 = j
    · subst j; simp [BitVec.getLsbD_twoPow,absent]
    · simp [BitVec.getLsbD_twoPow,eq]

private theorem pick_bit (s : MachineData) (a : VSet n) (i : Nat) (ib : i < 2^32)
    (ar : s.regs.rax = .ofBitVec (mask i)) (dx : s.regs.rdx = .ofNat (i/64))
    (read : Mem.loadInt s.dmem (s.regs.r13.toBitVec + BitVec.ofNat 64 (i/64) * 8#64) 8 =
      some ((denseRowWord a.toNat (i/64)).toNat : Int)) :
    NontrivialAt 68 s fun t => t.pc = nontrivialExe.addrOf (if a.mem i then 78 else 70) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, Int64.toInt_zero, BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 0 = 0#64 by rfl, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 by rfl,
      BitVec.add_zero, MachineData.load, Width.bytes, Width.bits, dx, show (UInt64.ofNat (i/64)).toBitVec = BitVec.ofNat 64 (i/64) by rfl,
      Kraken.Effects.All_require_read_access, read, Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
    intro _
    apply nontrivialBranch (k := 69) (cc := .ne) (label := "Le8") _ rfl (dest := 78) rfl
    apply Eventually.done
    refine ⟨?_, rfl,rfl⟩
    have guard := bit_mask (denseRowWord a.toNat (i/64)) i
    rw [denseRowWord_mem] at guard
    simp (config := {zetaDelta := true}) [CondCode.interp, ar, BitVec.and_comm]
    rw [BitVec.and_comm (mask i)]
    cases h : a.mem i
    · simp [guard.mpr h]
    · simp [show denseRowWord a.toNat (i/64) &&& mask i ≠ 0#64 by intro z; simp [h] at guard; exact guard z]

private theorem subBorrow (x y : BitVec 32) :
    ((x-y).unsigned != x.unsigned - y.unsigned) = decide (x.toNat < y.toNat) := by
  by_cases h : x.toNat < y.toNat
  · have ne : (x-y).unsigned ≠ x.unsigned - y.unsigned := by
      unfold BitVec.unsigned
      omega
    simp [h, ne]
  · have le : y ≤ x := by rw [BitVec.le_def]; omega
    have eq : (x-y).unsigned = x.unsigned - y.unsigned := by
      unfold BitVec.unsigned
      rw [BitVec.toNat_sub_of_le le]
      omega
    simp [h, eq]

private theorem doneJump (s : MachineData) {P : MachineState → Prop}
    (go : NontrivialAt 350 s P) : NontrivialAt 77 s P := by
  apply step_at (p := splitProgram ++ refineProgram) (k := 77) (d := ⸨dir| jmp L47c ⸩) rfl
  letI := nontrivialExe.labels
  have target : Kraken.label! "L47c" = nontrivialExe.addrOf 350 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (p := splitProgram ++ refineProgram) (k := 350) (lbl := "L47c") rfl)
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, Kraken.Effects.All, Int64.ofBitVec_toBitVec]
  rw [Int64.add_comm, Int64.sub_add_cancel, target]
  exact go

private theorem pick_advance (s : MachineData) (i n : Nat) (index : s.regs.r8 = .ofNat i)
    (nreg : s.regs.r15 = .ofNat n) (bound : i < n) (fit : n < 2^32) :
    NontrivialAt 70 s fun t => t.pc = nontrivialExe.addrOf 74 ∧
      t.data.regs = {s.regs with r8 := .ofNat (if i+1<n then i+1 else 0)} ∧ t.data.dmem = s.dmem := by
  have inc : (BitVec.ofNat 32 i + 1#32) = BitVec.ofNat 32 (i+1) := (BitVec.ofNat_add ..).symm
  have nextFit : i+1 < 2^32 := by omega
  unfold NontrivialAt
  sym => kstep 2; tactic =>
    apply nontrivialBranch (k := 72) (cc := .b) (label := "Lde") _ rfl (dest := 74) rfl
    simp (config := {zetaDelta := true}) only [CondCode.interp, index,nreg,
      Nat.shiftRight_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq,
      show (UInt64.ofNat i).toBitVec = BitVec.ofNat 64 i by rfl,
      show (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n by rfl,
      BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),inc,subBorrow,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : n < 2^64),
      Nat.mod_eq_of_lt nextFit,Nat.mod_eq_of_lt fit,decide_eq_true_eq]
    have add : BitVec.ofNat 32 i + (1 : BitVec 32) = BitVec.ofNat 32 (i+1) := inc
    simp only [add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nextFit,
      BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) nextFit]
    by_cases h : i+1<n
    · simp only [h,ite_true]
      apply Eventually.done
      refine ⟨rfl,?_,rfl⟩
      rfl
    · simp only [h,ite_false]
      sym => kstep 1; tactic =>
        simp (config := {zetaDelta := true}) [Kraken.Effects.All]
        intros
        apply Eventually.done
        simp (config := {zetaDelta := true})

private theorem countdown (s : MachineData) (remaining : Nat)
    (index : s.regs.r9 = .ofNat (remaining+1)) (fit : remaining+1 < 2^32) :
    NontrivialAt 74 s fun t => t.pc = nontrivialExe.addrOf (if remaining=0 then 350 else 61) ∧
      t.data.regs = {s.regs with r9 := .ofNat remaining} ∧ t.data.dmem = s.dmem := by
  apply step_at (p := splitProgram ++ refineProgram) (k := 74) (d := .label "Lde") rfl
  change NontrivialAt 75 s _
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    apply nontrivialBranch (k := 76) (cc := .ne) (label := "Lb7") _ rfl (dest := 61) rfl
    have narrow : BitVec.ofNat 32 (remaining+1) - 1#32 = BitVec.ofNat 32 remaining := by
      rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
    simp (config := {zetaDelta := true}) only [CondCode.interp, index,
      show (UInt64.ofNat (remaining+1)).toBitVec = BitVec.ofNat 64 (remaining+1) by rfl,
      Nat.shiftRight_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq,
      BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),narrow,
      BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega : remaining < 2^32)]
    have sub : BitVec.ofNat 32 (remaining+1) - (1 : BitVec 32) = BitVec.ofNat 32 remaining := narrow
    simp only [sub, BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega : remaining < 2^32)]
    cases remaining with
    | zero =>
      apply doneJump
      apply Eventually.done
      exact ⟨rfl,rfl,rfl⟩
    | succ k =>
      have ne : BitVec.ofNat 32 (k+1) ≠ 0#32 := by
        intro z
        have x := congrArg BitVec.toNat z
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k+1<2^32)] at x
      simp only [show BitVec.zero 32 = 0#32 by rfl, beq_eq_false_iff_ne.mpr ne, Bool.not_false, ite_true, Nat.succ_ne_zero, ite_false]
      apply Eventually.done
      exact ⟨rfl,rfl,rfl⟩


private theorem probe (s : MachineData) (a : VSet n) (i : Nat) (bound : i < n) (fit : n < 2^32)
    (ix : s.regs.r8 = .ofNat i) (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a) :
    NontrivialAt 61 s fun t => t.pc = nontrivialExe.addrOf (if a.mem i then 78 else 70) ∧
      t.data.regs = {(setupRegs s i) with rax := .ofBitVec (mask i)} ∧ t.data.dmem = s.dmem := by
  apply step_at (p := splitProgram ++ refineProgram) (k := 61) (d := .label "Lb7") rfl
  apply eventually_trans _ _ _ _ (setup s i (by omega) ix)
  rintro ⟨b,pc⟩ ⟨loc,regs,mem⟩
  dsimp only at loc regs mem
  subst pc
  apply eventually_trans _ _ _ _ (shifted b i (by omega) (by rw [regs]; rfl) (by rw [regs]; rfl))
  rintro ⟨c,pc⟩ ⟨loc,regsC,memC⟩
  dsimp only at loc regsC memC
  subst pc
  have addr : c.regs.r13.toBitVec + BitVec.ofNat 64 (i/64) * 8#64 =
      (s.regs.r13 + UInt64.ofNat (8*(i/64))).toBitVec := by
    rw [regsC,regs]
    change _ + BitVec.ofNat 64 (i/64) * 8#64 = _ + BitVec.ofNat 64 (8*(i/64))
    rw [Nat.mul_comm 8, BitVec.ofNat_mul]
    rfl
  apply eventually_weaken _ _ _ _ _ (pick_bit c a i (by omega) (by rw [regsC]) (by rw [regsC,regs];rfl)
    (by rw [addr,memC,mem]; exact image _ (by omega)))
  rintro t ⟨atPC,regT,memT⟩
  exact ⟨atPC, by rw [regT,regsC,regs],memT.trans (memC.trans mem)⟩


/-- General registers outside of the splitter search's scratch space. -/
def preserved (r : Reg64s) : Reg64s :=
  {r with rax := 0, rcx := 0, rdx := 0, r8 := 0, r9 := 0}

/-- At a hit r8, rdx and rax describe the exact active bit the caller will erase. -/
def selected (t : MachineState) : Option Nat → Prop
  | none => t.pc = nontrivialExe.addrOf 350
  | some j => t.pc = nontrivialExe.addrOf 78 ∧ t.data.regs.r8 = .ofNat j ∧
      t.data.regs.rdx = .ofNat (j/64) ∧ t.data.regs.rax = .ofBitVec (mask j)

theorem linked_scan (s : MachineData) (a : VSet n) (remaining i : Nat)
    (ix : s.regs.r8 = .ofNat i) (count : s.regs.r9 = .ofNat (remaining+1))
    (size : s.regs.r15 = .ofNat n) (bound : i < n) (fit : n < 2^32)
    (fuelFit : remaining+1 < 2^32)
    (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a) :
    NontrivialAt 61 s fun t => selected t (circular a (remaining+1) i) ∧
      preserved t.data.regs = preserved s.regs ∧ t.data.dmem = s.dmem := by
  induction remaining generalizing s i with
  | _ =>
    apply eventually_trans _ _ _ _ (probe s a i bound fit ix image)
    rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
    dsimp only at loc br bm
    cases hit : a.mem i with
    | true =>
      simp only [hit, ite_true] at loc
      subst pc
      apply Eventually.done
      simp only [circular, hit, ite_true, selected]
      exact ⟨⟨trivial,by rw [br]; exact ix,by rw [br];rfl,by rw [br]⟩,by rw [br];rfl,bm⟩
    | false =>
      simp only [hit, Bool.false_eq_true, ite_false] at loc
      subst pc
      apply eventually_trans _ _ _ _ (pick_advance b i n (by rw [br];exact ix) (by rw [br];exact size) bound fit)
      rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
      dsimp only at loc cr cm
      subst pc
      apply eventually_trans _ _ _ _ (countdown c _ (by rw [cr,br];exact count) fuelFit)
      rintro ⟨d,pc⟩ ⟨loc,dr,dm⟩
      dsimp only at loc dr dm
      rw [circular]
      simp only [hit, Bool.false_eq_true, ite_false]
      first
      | guard_hyp loc :ₛ pc = nontrivialExe.addrOf (if 0 = 0 then 350 else 61)
        change pc = nontrivialExe.addrOf 350 at loc
        subst pc
        apply Eventually.done
        exact ⟨rfl,by rw [dr,cr,br];rfl,dm.trans (cm.trans bm)⟩
      | rename_i k ih
        simp only [Nat.succ_ne_zero, ite_false] at loc
        subst pc
        let next := if i+1<n then i+1 else 0
        have nextBound : next < n := by dsimp [next];split <;> omega
        apply eventually_weaken _ _ _ _ _ (ih d next (by rw [dr,cr]) (by rw [dr]) (by rw [dr,cr,br];exact size)
          nextBound (by omega) (by rw [dm,cm,bm,dr,cr,br]; exact image))
        rintro t ⟨result,frame,mem⟩
        exact ⟨result, by rw [frame,dr,cr,br];rfl,mem.trans (dm.trans (cm.trans bm))⟩

theorem linked_pickSplit (s : MachineData) (a : VSet n) (hint : Nat)
    (ix : s.regs.r8 = .ofNat hint) (count : s.regs.r9 = .ofNat n)
    (size : s.regs.r15 = .ofNat n) (bound : hint < n) (fit : n < 2^32)
    (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a) :
    NontrivialAt 61 s fun t => selected t (pickSplit a hint) ∧
      preserved t.data.regs = preserved s.regs ∧ t.data.dmem = s.dmem := by
  have pos : n-1+1 = n := by omega
  have scan := linked_scan s a (n-1) hint ix (by rwa [pos]) size bound fit (by omega) image
  rwa [pos,circular_pickSplit a hint bound] at scan


private theorem cells_guard (s : MachineData) (n cells : Nat) (ptr : BitVec 64)
    (num : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-56)) 8 = some (ptr.toNat : Int))
    (read : Mem.loadInt s.dmem ptr 4 = some (cells : Int)) (sz : s.regs.r15 = .ofNat n)
    (cb : cells < 2^32) (nb : n < 2^32) :
    NontrivialAt 55 s fun t => t.pc = nontrivialExe.addrOf (if cells < n then 59 else 350) ∧
      t.data.regs = {s.regs with rax := .ofBitVec ptr} ∧ t.data.dmem = s.dmem := by
  apply step_at (p := splitProgram ++ refineProgram) (k := 55) (d := .label "La3") rfl
  change NontrivialAt 56 s _
  unfold NontrivialAt
  have disp : (-56 : Int64).toInt = -56 := Int64.toInt_neg_ofNat_of_le (n := 56) (by decide)
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
      show BitVec.ofInt 64 0 = 0#64 by rfl, disp, MachineData.load, Kraken.Effects.All_require_read_access, num,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All, Nat.shiftRight_zero]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
        show BitVec.ofInt 64 0 = 0#64 by rfl, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 by rfl, BitVec.add_zero,
        MachineData.load, Kraken.Effects.All_require_read_access, read,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All, Nat.shiftRight_zero]
      apply nontrivialBranch (k := 58) (cc := .ae) (label := "L47c") _ rfl (dest := 350) rfl
      apply Eventually.done
      refine ⟨?_,rfl,rfl⟩
      simp (config := {zetaDelta := true}) [CondCode.interp,sz,subBorrow,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n < 2^64),Nat.mod_eq_of_lt nb,Nat.mod_eq_of_lt cb]
      by_cases h : cells<n <;> simp [h,show (n ≤ cells) ↔ ¬cells<n by omega]

private theorem setup_scan (s : MachineData) (n hint : Nat)
    (read : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-72)) 4 = some (hint : Int))
    (sz : s.regs.r15 = .ofNat n) (hb : hint < 2^32) (nb : n < 2^32) :
    NontrivialAt 59 s fun t => t.pc = nontrivialExe.addrOf 61 ∧
      t.data.regs = {s.regs with r8 := .ofNat hint,r9 := .ofNat n} ∧ t.data.dmem = s.dmem := by
  have disp : (-72 : Int64).toInt = -72 := Int64.toInt_neg_ofNat_of_le (n := 72) (by decide)
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
      show BitVec.ofInt 64 0 = 0#64 by rfl, disp, MachineData.load, Kraken.Effects.All_require_read_access, read,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All, Nat.shiftRight_zero]
    sym => kstep 1; tactic =>
      apply Eventually.done
      refine ⟨rfl,?_,rfl⟩
      simp (config := {zetaDelta := true}) [sz, Nat.mod_eq_of_lt (by omega : n < 2^64),
        BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) hb,
        BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) nb]
      exact ⟨rfl,rfl⟩



/-- The exact two guard tests of refineLoop, entered with the native stack frame. -/
theorem linked_outer_pick (s : MachineData) (a : VSet n) (cells hint : Nat) (ptr : BitVec 64)
    (num : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-56)) 8 = some (ptr.toNat : Int))
    (read : Mem.loadInt s.dmem ptr 4 = some (cells : Int))
    (hintAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-72)) 4 = some (hint : Int))
    (size : s.regs.r15 = .ofNat n) (bound : hint < n) (nb : n < 2^32) (cb : cells < 2^32)
    (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a) :
    NontrivialAt 55 s fun t =>
      selected t (if cells < n then pickSplit a hint else none) ∧
      preserved t.data.regs = preserved s.regs ∧ t.data.dmem = s.dmem := by
  apply eventually_trans _ _ _ _ (cells_guard s n cells ptr num read size cb nb)
  rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
  dsimp only at loc br bm
  by_cases more : cells < n
  · simp only [more,ite_true] at loc ⊢
    subst pc
    apply eventually_trans _ _ _ _ (setup_scan b n hint (by rw [bm,br];exact hintAt)
      (by rw [br];exact size) (by omega) nb)
    rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
    dsimp only at loc cr cm
    subst pc
    apply eventually_weaken _ _ _ _ _ (linked_pickSplit c a hint (by rw [cr]) (by rw [cr])
      (by rw [cr,br];exact size) bound nb (by rw [cm,bm,cr,br];exact image))
    rintro t ⟨ok,frame,mem⟩
    exact ⟨ok,by rw [frame,cr,br];rfl,mem.trans (cm.trans bm)⟩
  · simp only [more,ite_false] at loc ⊢
    subst pc
    apply Eventually.done
    exact ⟨rfl,by rw [br];rfl,bm⟩


private theorem dense_msb (a : VSet n) (j v : Nat) (h : v < 64) :
    (denseRowWord a.toNat j).getMsbD v = a.mem (64*j+v) := by
  have eq := denseRowWord_mem a (64*j+v)
  simpa only [show (64*j+v)/64 = j by omega,show (64*j+v)%64 = v by omega] using eq

theorem erase_word (a : VSet n) (i j : Nat) (hit : a.mem i = true) :
    denseRowWord (a.erase i).toNat j =
    if j=i/64 then denseRowWord a.toNat j ^^^ mask i else denseRowWord a.toNat j := by
  apply BitVec.eq_of_getMsbD_eq
  intro v vb
  rw [dense_msb _ _ v vb,VSet.mem_erase]
  by_cases same : j=i/64
  · rw [ite_eq_left same,BitVec.getMsbD_xor,dense_msb _ _ v vb]
    have bit : (mask i).getMsbD v = decide (v=i%64) := by
      rw [mask,← BitVec.twoPow_eq, BitVec.getMsbD_eq_getLsbD,BitVec.getLsbD_twoPow]
      simp [vb,show 63-i%64<64 by omega,show (63-i%64 = 64-1-v) ↔ v=i%64 by omega]
    rw [bit]
    by_cases atI : v=i%64
    · simp [atI,show 64*j+i%64=i by omega,hit]
    · simp [atI,show i≠64*j+v by omega]
  · rw [ite_eq_right same,dense_msb _ _ v vb]
    simp [show i≠64*j+v by omega]

private def wordAddress (base : UInt64) (j : Nat) := (base + UInt64.ofNat (8*j)).toBitVec

private theorem apart_words (base : UInt64) (i j : Nat) (ib : i < 2^32) (jb : j < 2^32) (ne : i ≠ j) :
    ByteDisjoint (wordAddress base i) 8 (wordAddress base j) 8 := by
  intro u ub v vb eq
  change base.toBitVec + BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 u =
    base.toBitVec + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 v at eq
  have off : BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 u = BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 v := by bv_omega
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add] at off
  have val := congrArg BitVec.toNat off
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*i+u < 2^64),
    Nat.mod_eq_of_lt (by omega : 8*j+v < 2^64)] at val
  omega



private theorem store_unsigned (mem : DataMem) (addr word : BitVec 64) :
    Mem.storeInt mem addr 8 word.toInt = Mem.storeInt mem addr 8 (word.toNat : Int) := by
  have val : word.toInt.take (8*8) = (word.toNat : Int) := by
    change word.toInt % (2^64 : Int) = word.toNat
    rw [BitVec.toInt_eq_toNat_bmod,Int.bmod_eq_emod]
    have bound := word.isLt
    split <;> omega
  unfold Mem.storeInt
  rw [← Int.toBytes_emod 8 word.toInt,val]

def eraseMemory (mem : DataMem) (base : UInt64) (a : VSet n) (i : Nat) :=
  Mem.storeInt mem (wordAddress base (i/64)) 8 (denseRowWord (a.erase i).toNat (i/64)).toInt

theorem eraseMemory_represents (mem : DataMem) (base : UInt64) (a : VSet n) (i : Nat)
    (image : DenseRowAt mem base ((n+63)/64) a) (fit : n < 2^32) (hit : a.mem i = true) :
    DenseRowAt (eraseMemory mem base a i) base ((n+63)/64) (a.erase i) := by
  intro j jb
  have ib := VSet.mem_lt hit
  by_cases same : j=i/64
  · subst j
    unfold eraseMemory
    rw [store_unsigned]
    apply load_store_same _ _ _ _ (by decide) (by omega)
    have hb := (denseRowWord (a.erase i).toNat (i/64)).isLt
    omega
  · change Mem.loadInt (eraseMemory mem base a i) (wordAddress base j) 8 = _
    unfold eraseMemory
    rw [load_store_other _ _ _ _ _ _ (apart_words base j (i/64) (by omega) (by omega) same),
      erase_word a i j hit,ite_eq_right same]
    exact image j jb

theorem linked_erase (s : MachineData) (a : VSet n) (i : Nat) (hit : a.mem i = true)
    (size : n < 2^32) (ar : s.regs.rax = .ofBitVec (mask i)) (dx : s.regs.rdx = .ofNat (i/64))
    (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a) :
    NontrivialAt 78 s fun t => t.pc = nontrivialExe.addrOf 80 ∧ t.data.regs = s.regs ∧
      t.data.dmem = eraseMemory s.dmem s.regs.r13 a i ∧
      DenseRowAt t.data.dmem s.regs.r13 ((n+63)/64) (a.erase i) := by
  have ib := VSet.mem_lt hit
  have pos : s.regs.r13.toBitVec + BitVec.ofNat 64 (i/64) * 8#64 = wordAddress s.regs.r13 (i/64) := by
    change _ + BitVec.ofNat 64 (i/64) * 8#64 = _ + BitVec.ofNat 64 (8*(i/64))
    rw [Nat.mul_comm 8, BitVec.ofNat_mul]
  apply step_at (p := splitProgram ++ refineProgram) (k := 78) (d := .label "Le8") rfl
  change NontrivialAt 79 s _
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    have rd := image (i/64) (by omega)
    change Mem.loadInt s.dmem (wordAddress s.regs.r13 (i/64)) 8 = _ at rd
    simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, Int64.toInt_zero, BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 0 = 0#64 by rfl, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 by rfl,
      BitVec.add_zero, MachineData.load, Width.bytes, Width.bits, dx, show (UInt64.ofNat (i/64)).toBitVec = BitVec.ofNat 64 (i/64) by rfl,
      pos, Kraken.Effects.All_require_read_access, rd, Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      ar, MachineData.store, Kraken.Effects.All_require_write_access]
    intros
    apply Eventually.done
    refine ⟨rfl,?_,?_,?_⟩
    · rfl
    · simp (config := {zetaDelta := true}) [eraseMemory,erase_word a i (i/64) hit,BitVec.xor_comm]
    · have rep := eraseMemory_represents s.dmem s.regs.r13 a i image size hit
      simpa (config := {zetaDelta := true}) [eraseMemory,erase_word a i (i/64) hit,BitVec.xor_comm] using rep


private def frameSlot (s : MachineData) (k : Int) := s.regs.rbp.toBitVec + BitVec.ofInt 64 k

private theorem save_split (s : MachineData) (i level : Nat)
    (ix : s.regs.r8 = .ofNat i) (ib : i < 2^31) (lev : level < 2^31)
    (old : Int) (writable : Mem.loadInt s.dmem (frameSlot s (-76)) 4 = some old)
    (read : Mem.loadInt s.dmem (frameSlot s (-68)) 4 = some (level : Int)) :
    let mem := Mem.storeInt s.dmem (frameSlot s (-76)) 4 (i : Int)
    NontrivialAt 80 s fun t => t.pc = nontrivialExe.addrOf 83 ∧
      t.data.regs = {s.regs with rcx := .ofNat level,r9 := .ofNat i} ∧ t.data.dmem = mem := by
  dsimp only
  have sep : ByteDisjoint (frameSlot s (-68)) 4 (frameSlot s (-76)) 4 := by
    intro u ub v vb eq
    unfold frameSlot at eq
    have off : BitVec.ofInt 64 (-68) + BitVec.ofNat 64 u = BitVec.ofInt 64 (-76) + BitVec.ofNat 64 v := by bv_omega
    have eq := congrArg BitVec.toNat off
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at eq
    change (18446744073709551548 + u%2^64)%2^64 = (18446744073709551540 + v%2^64)%2^64 at eq
    omega
  have signed : (BitVec.ofNat 32 i).toInt = (i : Int) := by
    rw [← BitVec.ofInt_natCast]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have disp₁ : (-76 : Int64).toInt = -76 := Int64.toInt_neg_ofNat_of_le (n := 76) (by decide)
  have disp₂ : (-68 : Int64).toInt = -68 := Int64.toInt_neg_ofNat_of_le (n := 68) (by decide)
  have after := (load_store_other s.dmem _ _ 4 4 (i : Int) sep).trans read
  unfold frameSlot at writable after ⊢
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
      show BitVec.ofInt 64 0 = 0#64 by rfl, disp₁,MachineData.store,Kraken.Effects.All_require_write_access,
      Kraken.Effects.All,ix, Nat.shiftRight_zero,BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      writable,UInt64.toNat_ofNat',signed,show (UInt64.ofNat i).toBitVec = BitVec.ofNat 64 i by rfl,BitVec.ofNat_toNat]
    change (Mem.storeInt s.dmem (s.regs.rbp.toBitVec + 18446744073709551540#64) 4 (i:Int)).loadInt (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-68)) 4 = some (level:Int) at after
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,BitVec.setWidth_eq,
        BitVec.ofInt_toInt,BitVec.ofNat_uInt64ToNat, BitVec.add_zero,show BitVec.ofInt 64 0 = 0#64 by rfl,
        disp₂, MachineData.load, Kraken.Effects.All_require_read_access, after, Kraken.Effects.All,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, Nat.shiftRight_zero]
      sym => kstep 1; tactic =>
        apply Eventually.done
        refine ⟨rfl,?_,rfl⟩
        simp (config := {zetaDelta := true}) [ix, Nat.mod_eq_of_lt (by omega : i < 2^64),
          BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega : level < 2^32),
          BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega : i < 2^32)]
        exact ⟨rfl,rfl⟩


private theorem split_mash (s : MachineData) (i last code : Nat)
    (ix : s.regs.r8 = .ofNat i) (endReg : s.regs.r9 = .ofNat last)
    (codeReg : s.regs.r14 = .ofNat code) (ib : i < 2^31) (lb : last < 2^31)
    (codeFit : code < 2^31) (old : Int) (writable : Mem.loadInt s.dmem (frameSlot s (-80)) 4 = some old) :
    NontrivialAt 88 s fun t => t.pc = nontrivialExe.addrOf (if i=last then 96 else 103) ∧
      t.data.regs = {s.regs with rax := .ofNat (i+last), r14 := .ofNat (mash code (i+last))} ∧
      t.data.dmem = Mem.storeInt s.dmem (frameSlot s (-80)) 4 (last : Int) := by
  have diff0 : (BitVec.ofNat 32 last - BitVec.ofNat 32 i = 0#32) ↔ i=last := by
    rw [show (BitVec.ofNat 32 last - BitVec.ofNat 32 i = 0#32) ↔ BitVec.ofNat 32 last = BitVec.ofNat 32 i by bv_omega]
    constructor
    · intro e
      have e := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : last<2^32),
        Nat.mod_eq_of_lt (by omega : i<2^32)] at e
      omega
    · rintro rfl; rfl
  have signed : (BitVec.ofNat 32 last).toInt = (last : Int) := by
    rw [← BitVec.ofInt_natCast]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have disp : (-80 : Int64).toInt = -80 := Int64.toInt_neg_ofNat_of_le (n := 80) (by decide)
  unfold frameSlot at writable ⊢
  apply step_at (p := splitProgram ++ refineProgram) (k := 88) (d := .label "L102") rfl
  change NontrivialAt 89 s _
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
      show BitVec.ofInt 64 0 = 0#64 by rfl, disp, MachineData.store,Kraken.Effects.All_require_write_access,
      Kraken.Effects.All,endReg, Nat.shiftRight_zero,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : last < 2^64),
      writable,UInt64.toNat_ofNat',signed,BitVec.ofNat_toNat]
    sym => kstep 2; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      intros
      sym => kstep 2; tactic =>
        simp (config := {zetaDelta := true}) [Kraken.Effects.All]
        intros
        sym => kstep 1; tactic =>
          apply nontrivialBranch (k := 95) (cc := .ne) (label := "L139") _ rfl (dest := 103) rfl
          apply Eventually.done
          refine ⟨?_,?_,rfl⟩
          · simp (config := {zetaDelta := true}) [CondCode.interp,ix,endReg,
              Nat.mod_eq_of_lt (by omega : i<2^64),Nat.mod_eq_of_lt (by omega : last<2^64),diff0]
          · simp (config := {zetaDelta := true}) [ix,endReg,codeReg,Nat.mod_eq_of_lt (by omega : i<2^64),Nat.mod_eq_of_lt (by omega : last<2^64),Nat.mod_eq_of_lt (by omega : code<2^64), Nat.mod_eq_of_lt (by omega : code<2^32),mash]
            constructor
            · change UInt64.ofBitVec (((BitVec.ofNat 64 i + BitVec.ofNat 64 last).setWidth 32).setWidth 64) = _
              rw [← BitVec.ofNat_add,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),
                BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega : i+last<2^32)]
              exact UInt64.ofNat_add i last
            · apply UInt64.toBitVec_inj.mp
              apply BitVec.eq_of_toNat_eq
              change ((_ &&& _ : BitVec 64).toNat) =
                (((BitVec.ofNat 64 code ^^^ 27421#64) + (BitVec.ofNat 64 i + BitVec.ofNat 64 last)) &&& 32767#64).toNat
              simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_add,BitVec.toNat_xor,
                Nat.mod_eq_of_lt (by omega : i<2^64),Nat.mod_eq_of_lt (by omega : last<2^64),
                Nat.mod_eq_of_lt (by omega : code<2^64),Nat.mod_eq_of_lt (by omega : i+last<2^64)]
              change (i+last+(code ^^^ 27421))%2^32%2^64%2^32%2^64 &&& 32767 =
                (((code ^^^ 27421)+(i+last))%2^64 &&& 32767)
              rw [show (32767 : Nat) = 2^15-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
                Nat.and_two_pow_sub_one_eq_mod]
              omega


/-- State of the native splitter dispatch after storing both ends of the selected cell. -/
def dispatchMem (s : MachineData) (a : VSet n) (i last : Nat) :=
  Mem.storeInt (Mem.storeInt (eraseMemory s.dmem s.regs.r13 a i) (frameSlot s (-76)) 4 (i : Int))
    (frameSlot s (-80)) 4 (last : Int)

/-- Select and erase the active splitter, scan its partition boundary and branch on its size. -/
theorem linked_dispatch (s : MachineData) (a : VSet n) (cells hint i level code : Nat)
    (ptn : Array Nat) (ptr : BitVec 64) (nb : n < 2^31)
    (more : cells < n) (bound : hint < n) (picked : pickSplit a hint = some i)
    (sz : s.regs.r15 = .ofNat n) (codeReg : s.regs.r14 = .ofNat code)
    (codeFit : code < 2^31) (lev : level < 2^31) (psize : ptn.size = n)
    (valid : ∀ j < ptn.size, ptn[j]! < 2^31)
    (closes : ∃ j, i ≤ j ∧ j < ptn.size ∧ ptn[j]! ≤ level)
    (num : Mem.loadInt s.dmem (frameSlot s (-56)) 8 = some (ptr.toNat : Int))
    (read : Mem.loadInt s.dmem ptr 4 = some (cells : Int))
    (hintAt : Mem.loadInt s.dmem (frameSlot s (-72)) 4 = some (hint : Int))
    (active : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a)
    (levelAt : Mem.loadInt s.dmem (frameSlot s (-68)) 4 = some (level : Int))
    (oldFirst oldLast : Int)
    (firstAt : Mem.loadInt s.dmem (frameSlot s (-76)) 4 = some oldFirst)
    (lastAt : Mem.loadInt s.dmem (frameSlot s (-80)) 4 = some oldLast)
    (ptnAt : LabelsAt s.dmem s.regs.r12.toBitVec ptn)
    (frameActive : ∀ off ∈ [(-68 : Int),-76,-80],
      ByteDisjoint (frameSlot s off) 4 (wordAddress s.regs.r13 (i/64)) 8)
    (ptnActive : ∀ j < ptn.size, ByteDisjoint (labelSlot s.regs.r12.toBitVec j) 4 (wordAddress s.regs.r13 (i/64)) 8)
    (ptnFirst : ∀ j < ptn.size, ByteDisjoint (labelSlot s.regs.r12.toBitVec j) 4 (frameSlot s (-76)) 4) :
    let last := cellEnd ptn level i
    NontrivialAt 55 s fun t => t.pc = nontrivialExe.addrOf (if i=last then 96 else 103) ∧
      t.data.regs.r8 = .ofNat i ∧ t.data.regs.r9 = .ofNat last ∧
      t.data.regs.r14 = .ofNat (mash code (i+last)) ∧ t.data.dmem = dispatchMem s a i last := by
  dsimp only
  have hit := pickSplit_mem picked
  have ib := VSet.mem_lt hit
  have lb : cellEnd ptn level i < n := by
    obtain ⟨j,ij,jb,closed⟩ := closes
    apply Nat.lt_of_not_ge
    intro neg
    have := cellEnd_go_interior (ptn := ptn) (level := level) (ptn.size-i) i j ij (show j<cellEnd ptn level i by omega)
    omega
  apply eventually_trans _ _ _ _ (linked_outer_pick s a cells hint ptr num read hintAt sz bound (by omega) (by omega) active)
  rintro ⟨b,pc⟩ ⟨sel,frame,bm⟩
  simp only [more,ite_true,picked,selected] at sel
  obtain ⟨loc,ix,dx,ar⟩ := sel
  dsimp only at loc ix dx ar frame bm
  subst pc
  have r13 := congrArg Reg64s.r13 frame
  have rbp := congrArg Reg64s.rbp frame
  have r12 := congrArg Reg64s.r12 frame
  have r14 := congrArg Reg64s.r14 frame
  change b.regs.r13 = s.regs.r13 at r13
  change b.regs.rbp = s.regs.rbp at rbp
  change b.regs.r12 = s.regs.r12 at r12
  change b.regs.r14 = s.regs.r14 at r14
  apply eventually_trans _ _ _ _ (linked_erase b a i hit (by omega) ar dx (by rw [bm,r13];exact active))
  rintro ⟨c,pc⟩ ⟨loc,cr,cm,_⟩
  dsimp only at loc cr cm
  subst pc
  rw [bm,r13] at cm
  have slotC (off : Int) : frameSlot c off = frameSlot s off := by simp [frameSlot,cr,rbp]
  have frameRead (off : Int) (ho : off ∈ [(-68 : Int),-76,-80]) :
      Mem.loadInt c.dmem (frameSlot c off) 4 = Mem.loadInt s.dmem (frameSlot s off) 4 := by
    rw [slotC,cm,eraseMemory,load_store_other _ _ _ _ _ _ (frameActive off ho)]
  apply eventually_trans _ _ _ _ (save_split c i level (by rw [cr,ix]) (by omega) lev oldFirst
    ((frameRead _ (by decide)).trans firstAt) ((frameRead _ (by decide)).trans levelAt))
  rintro ⟨d,pc⟩ ⟨loc,dr,dm⟩
  dsimp only at loc dr dm
  subst pc
  rw [slotC,cm] at dm
  have dp : LabelsAt d.dmem d.regs.r12.toBitVec ptn := by
    intro j hj
    change Mem.loadInt d.dmem (labelSlot d.regs.r12.toBitVec j) 4 = _
    rw [dr,cr]; dsimp only; rw [r12,dm,load_store_other _ _ _ _ _ _ (ptnFirst j hj),
      eraseMemory,load_store_other _ _ _ _ _ _ (ptnActive j hj)]
    exact ptnAt j hj
  apply eventually_trans _ _ _ _ (RefineEnd.linked_splitter_end d ptn level i (by omega) lev valid closes
    (by rw [dr]) (by rw [dr];simp [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : level < 2^64)]) dp)
  rintro ⟨e,pc⟩ ⟨loc,er,em⟩
  dsimp only at loc er em
  subst pc
  have slotE (off : Int) : frameSlot e off = frameSlot s off := by simp [frameSlot,er,dr,cr,rbp]
  have sep : ByteDisjoint (frameSlot s (-80)) 4 (frameSlot s (-76)) 4 := by
    intro u ub v vb eq
    unfold frameSlot at eq
    have eq' : BitVec.ofInt 64 (-80) + BitVec.ofNat 64 u = BitVec.ofInt 64 (-76) + BitVec.ofNat 64 v := by bv_omega
    have eq := congrArg BitVec.toNat eq'
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at eq
    change (18446744073709551536 + u%2^64)%2^64 = (18446744073709551540 + v%2^64)%2^64 at eq
    omega
  have lastRead : Mem.loadInt e.dmem (frameSlot e (-80)) 4 = some oldLast := by
    rw [slotE,em,dm,load_store_other _ _ _ _ _ _ sep,eraseMemory,load_store_other _ _ _ _ _ _ (frameActive _ (by decide))]
    exact lastAt
  apply eventually_weaken _ _ _ _ _ (split_mash e i (cellEnd ptn level i) code
    (by rw [er,dr,cr];exact ix) (by rw [er]) (by rw [er,dr,cr];exact r14.trans codeReg)
    (by omega) (by omega) codeFit oldLast lastRead)
  rintro t ⟨atPC,reg,mem⟩
  exact ⟨atPC, by rw [reg,er,dr,cr];exact ix, by rw [reg,er],by rw [reg],
    by rw [mem,slotE,em,dm];rfl⟩

end NautyVerified.Standalone.Picker
