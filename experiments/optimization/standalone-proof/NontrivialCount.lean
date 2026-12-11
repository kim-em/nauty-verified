import Kraken.Tactics
import SplitProgram
import HexGraphIso.Nauty.Search.Bits

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty Std Kraken.X64.Parser

set_option maxRecDepth 4000

local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout

abbrev nontrivialExe := (splitProgram ++ refineProgram).toExecutable
abbrev NontrivialAt (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 nontrivialExe) P ⟨s, nontrivialExe.addrOf pc⟩

private theorem and_div_two (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  simpa only [Nat.shiftRight_eq_div_pow, Nat.pow_one] using
    (Nat.shiftRight_and_distrib (a := a) (b := b) (i := 1))

private theorem and_mod_two (a b : Nat) : (a &&& b) % 2 = (a % 2) * (b % 2) := by
  have h := Nat.and_mod_two_eq_one (a := a) (b := b)
  by_cases ha : a % 2 = 1
  · rw [ha, Nat.one_mul]
    by_cases hb : b % 2 = 1
    · rw [hb]
      exact h.mpr ⟨ha, hb⟩
    · have hc : (a &&& b) % 2 ≠ 1 := fun hc => hb (h.mp hc).2
      omega
  · have ha0 : a % 2 = 0 := by omega
    have hc : (a &&& b) % 2 ≠ 1 := fun hc => ha (h.mp hc).1
    rw [ha0, Nat.zero_mul]
    omega

/-- Kernighan's iteration removes exactly one bit in the reference count. -/
theorem popCount_clear_low (x : Nat) (positive : 0 < x) :
    popCount x = popCount (x &&& (x - 1)) + 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [popCount_eq x, popCount_eq (x &&& (x - 1)), and_mod_two, and_div_two]
    by_cases even : x % 2 = 0
    · have half : (x - 1) / 2 = x / 2 - 1 := by omega
      rw [even, half, ih (x / 2) (by omega) (by omega)]
      simp
    · have half : (x - 1) / 2 = x / 2 := by omega
      have odd : x % 2 = 1 := by omega
      have predEven : (x - 1) % 2 = 0 := by omega
      rw [half, odd, predEven, Nat.and_self]
      omega

private theorem pred_word_toNat (x : BitVec 64) (hpos : 0 < x.toNat) :
    (x + (-1#64)).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_add]
  have hn : (-1#64).toNat = 18446744073709551615 := by decide
  rw [hn]
  change (x.toNat + 18446744073709551615) % 18446744073709551616 = x.toNat - 1
  have hb : x.toNat < 18446744073709551616 := x.isLt
  have he : x.toNat + 18446744073709551615 =
      (x.toNat - 1) + 18446744073709551616 := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem popCount_word_step (x : BitVec 64) (hx : x ≠ 0) :
    popCount x.toNat = popCount (x &&& (x + (-1#64))).toNat + 1 := by
  have hpos : 0 < x.toNat := by
    apply Nat.pos_of_ne_zero
    intro h
    apply hx
    apply BitVec.eq_of_toNat_eq
    change x.toNat = 0
    exact h
  have hx' := BitVec.toNat_and x (x + (-1#64))
  rw [pred_word_toNat x hpos] at hx'
  exact (popCount_clear_low x.toNat hpos).trans
    (congrArg (fun i => popCount i + 1) hx'.symm)

theorem nontrivialBranch {k dest : Nat} {label : String} {cc : CondCode}
    (s : MachineData) {P : MachineState → Prop}
    (op : (splitProgram ++ refineProgram)[k]? = some (.instr (.regular .W64 .W64 (.jcc cc label))))
    (atLabel : (splitProgram ++ refineProgram).findIdx? (·.isLabel label) = some dest)
    (go : NontrivialAt (if cc.interp s.status then dest else k+1) s P) : NontrivialAt k s P := by
  unfold NontrivialAt
  apply step_at op
  letI := nontrivialExe.labels
  change Kraken.Effects.All _ (if cc.interp s.status then
    .done ⟨s, Kraken.label! label⟩ else .done ⟨s, nontrivialExe.addrOf (k+1)⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf atLabel)]
  cases h : cc.interp s.status <;>
    simpa only [h, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, NontrivialAt] using go

private theorem jumpCountBit (s : MachineData) {P : MachineState → Prop}
    (go : NontrivialAt 225 s P) : NontrivialAt 231 s P := by
  apply step_at (p := splitProgram ++ refineProgram) (k := 231) (d := ⸨dir| jmp L2d2 ⸩) rfl
  letI := nontrivialExe.labels
  have target : Kraken.label! "L2d2" = nontrivialExe.addrOf 225 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (p := splitProgram ++ refineProgram) (k := 225) (lbl := "L2d2") rfl)
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, Kraken.Effects.All, Int64.ofBitVec_toBitVec]
  rw [Int64.add_comm, Int64.sub_add_cancel, target]
  exact go

private theorem clearAndIncrement (s : MachineData) :
    NontrivialAt 229 s fun t =>
      t.pc = nontrivialExe.addrOf 225 ∧ t.data.dmem = s.dmem ∧
      t.data.regs = {s.regs with
        rax := .ofBitVec (s.regs.rax.toBitVec &&& s.regs.rdx.toBitVec)
        r9 := .ofBitVec (((s.regs.r9.toBitVec.setWidth 32) + 1#32).setWidth 64)} := by
  unfold NontrivialAt
  sym => kstep 2; tactic =>
    apply jumpCountBit
    apply Eventually.done
    refine ⟨rfl, rfl, ?_⟩
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl

private def predecessorAddress (x : UInt64) : BitVec 64 :=
  (BitVec.ofInt 64 ((BitVec.ofNat 64 x.toNat).signed + 0 +
    Int64.toInt (-1))).zeroExtend 64

private theorem predecessorAddress_eq (x : UInt64) :
    predecessorAddress x = x.toBitVec + 18446744073709551615#64 := by
  have intNegOne : Int64.toInt (-1) = -1 :=
    Int64.toInt_neg_ofNat_of_le (n := 1) (by decide)
  simp only [predecessorAddress, BitVec.zeroExtend, BitVec.setWidth_eq, Int.add_zero,
    BitVec.signed, BitVec.ofInt_add, BitVec.ofInt_toInt,
    BitVec.ofNat_uInt64ToNat, intNegOne, BitVec.ofInt_neg, BitVec.ofInt_ofNat]
  exact congrArg (x.toBitVec + ·) (show -1#64 = 18446744073709551615#64 from by decide)

private theorem countLea (s : MachineData) :
    NontrivialAt 228 s fun t =>
      t.pc = nontrivialExe.addrOf 229 ∧ t.data.dmem = s.dmem ∧
      t.data.regs = {s.regs with rdx := .ofBitVec (predecessorAddress s.regs.rax)} := by
  apply eventually_of_interp (p := splitProgram ++ refineProgram) (k := 228)
    (d := ⸨dir| leaq -1(%rax), %rdx ⸩) rfl
  simp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.interp, ConstExpr.interp!,
    Kraken.Effects.All, address_size, predecessorAddress]
  exact ⟨True.intro, rfl, rfl⟩

private theorem countBitStep (s : MachineData) :
    NontrivialAt 225 s fun t =>
      t.data.dmem = s.dmem ∧
      if s.regs.rax.toBitVec = 0 then
        t.pc = nontrivialExe.addrOf 232 ∧ t.data.regs = s.regs
      else
        t.pc = nontrivialExe.addrOf 225 ∧
        t.data.regs =
          {s.regs with
            rax := .ofBitVec (s.regs.rax.toBitVec &&& (s.regs.rax.toBitVec + 18446744073709551615#64))
            rdx := .ofBitVec (s.regs.rax.toBitVec + 18446744073709551615#64)
            r9 := .ofBitVec (((s.regs.r9.toBitVec.setWidth 32) + 1#32).setWidth 64)} := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    apply nontrivialBranch (k := 227) (cc := .e) (label := "L2e3") _ rfl (dest := 232) rfl
    simp (config := {zetaDelta := true}) only [CondCode.interp, BitVec.and_self,
      BitVec.setWidth_eq, beq_iff_eq, Nat.shiftRight_zero, BitVec.ofNat_toNat]
    have zeroEq : BitVec.zero 64 = (0 : BitVec 64) := rfl
    rw [zeroEq]
    by_cases h : s.regs.rax.toBitVec = 0
    · simp only [ite_eq_left h]
      apply Eventually.done
      exact ⟨rfl, rfl, rfl⟩
    · simp only [ite_eq_right h]
      refine eventually_trans _ _ _ _ (countLea _) ?_
      rintro ⟨data, address⟩ ⟨pc, mem, regs⟩
      have run := clearAndIncrement data
      change address = nontrivialExe.addrOf 229 at pc
      subst address
      refine eventually_weaken _ _ _ _ ?_ run
      intro t ht
      obtain ⟨pc', mem', regs'⟩ := ht
      refine ⟨mem'.trans mem, pc', ?_⟩
      rw [regs', regs]
      simp only [predecessorAddress_eq]

private def countFrame (s : MachineData) :=
  {s.regs with rax := 0, rdx := 0, r9 := 0}

/-- The accumulator's high half is clear, as it is after the 32-bit XOR
that starts each row. An INC of the low half preserves this invariant. -/
def CountAccumulator (s : MachineData) : Prop :=
  s.regs.r9.toBitVec = (s.regs.r9.toBitVec.setWidth 32).setWidth 64

/-- The linked inner loop reaches the next-word code and adds the exact
reference population count to the low 32 bits of the accumulator. -/
theorem linked_refine_count_bits (s : MachineData) :
    NontrivialAt 225 s fun t =>
      t.pc = nontrivialExe.addrOf 232 ∧ t.data.dmem = s.dmem ∧
      countFrame t.data = countFrame s ∧ t.data.regs.rax.toBitVec = 0 ∧
      (t.data.regs.r9.toBitVec.setWidth 32 =
        s.regs.r9.toBitVec.setWidth 32 + BitVec.ofNat 32 (popCount s.regs.rax.toBitVec.toNat)) ∧
      (CountAccumulator s → CountAccumulator t.data) := by
  generalize hs : popCount s.regs.rax.toBitVec.toNat = fuel
  induction fuel using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine eventually_trans _ _ _ _ (countBitStep s) ?_
    intro t ht
    obtain ⟨hm, ht⟩ := ht
    by_cases hx : s.regs.rax.toBitVec = 0
    · rw [ite_eq_left hx] at ht
      obtain ⟨pc, regs⟩ := ht
      apply Eventually.done
      refine ⟨pc, hm, ?_, ?_, ?_, ?_⟩
      · unfold countFrame
        rw [regs]
      · rw [regs, hx]
      · rw [hx] at hs
        change popCount 0 = fuel at hs
        rw [regs, ← hs, popCount_zero, (show BitVec.ofNat 32 0 = 0#32 from rfl), BitVec.add_zero]
      · unfold CountAccumulator
        rw [regs]
        exact id
    · rw [ite_eq_right hx] at ht
      obtain ⟨pc, regs⟩ := ht
      have hpc := popCount_word_step s.regs.rax.toBitVec hx
      rw [show -1#64 = 18446744073709551615#64 from by decide] at hpc
      have hnext : popCount t.data.regs.rax.toBitVec.toNat + 1 = fuel := by
        rw [regs]
        exact hpc.symm.trans hs
      have hlt : popCount t.data.regs.rax.toBitVec.toNat < fuel := by omega
      have run := ih _ hlt t.data rfl
      cases t with
      | mk data address =>
        simp only at pc
        subst address
        refine eventually_weaken _ _ _ _ ?_ run
        intro u hu
        obtain ⟨pc', hm', fr, rax, r9, zero⟩ := hu
        refine ⟨pc', hm'.trans hm, fr.trans ?_, rax, ?_, ?_⟩
        · unfold countFrame
          rw [regs]
        · have addStep : data.regs.r9.toBitVec.setWidth 32 =
              s.regs.r9.toBitVec.setWidth 32 + 1#32 := by
            rw [regs]
            rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
          rw [r9, addStep, ← hnext, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#32]
        · intro _
          apply zero
          unfold CountAccumulator
          rw [regs]
          rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]


private theorem countWordLoad (s : MachineData) (row work : BitVec 64)
    (hr : Mem.loadInt s.dmem s.regs.rdi.toBitVec 8 = some (row.toNat : Int))
    (hw : Mem.loadInt s.dmem s.regs.rsi.toBitVec 8 = some (work.toNat : Int)) :
    NontrivialAt 222 s fun t =>
      t.pc = nontrivialExe.addrOf 225 ∧ t.data.dmem = s.dmem ∧
      t.data.regs = {s.regs with rax := .ofBitVec (row &&& work)} := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp only [address_size, BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      MachineData.load, Width.bytes, Width.bits, Kraken.Effects.All_require_read_access, hr,
      Int64.toInt_zero, BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
        show BitVec.ofInt 64 0 = 0#64 from rfl,
        MachineData.load, Width.bytes, Width.bits, Kraken.Effects.All_require_read_access, hw,
        Int64.toInt_zero, BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All]
      intro _
      apply Eventually.done
      exact ⟨congrArg nontrivialExe.addrOf (show 224 + 1 = 225 from rfl), rfl, rfl⟩

private theorem countWordAdvance (s : MachineData) :
    let left := s.regs.rcx.toBitVec.setWidth 32 - 1#32
    NontrivialAt 232 s fun t =>
      t.pc = nontrivialExe.addrOf (if left = 0 then 237 else 222) ∧ t.data.dmem = s.dmem ∧
      t.data.regs = {s.regs with
        rcx := .ofBitVec (left.setWidth 64)
        rdi := s.regs.rdi + 8
        rsi := s.regs.rsi + 8} := by
  unfold NontrivialAt
  dsimp only
  sym => kstep 3; tactic =>
    apply nontrivialBranch (k := 236) (cc := .ne) (label := "L2cc") _ rfl (dest := 222) rfl
    have branchCond (x : BitVec 32) : ((! (x == BitVec.zero 32)) = true) = (x ≠ 0) := by
      simp
    have addEight (x : UInt64) : UInt64.ofBitVec (8#64 + x.toBitVec) = x + 8 := by
      apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_add, BitVec.add_comm]
      rfl
    simp (config := {zetaDelta := true}) only [CondCode.interp, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, branchCond]
    have branchIndex (x : BitVec 32) :
        (if x ≠ 0 then 222 else 236 + 1) = (if x = 0 then 237 else 222) := by
      by_cases h : x = 0 <;> simp [h]
    apply Eventually.done
    refine ⟨congrArg nontrivialExe.addrOf (branchIndex _), rfl, ?_⟩
    change {s.regs with
      rcx := .ofBitVec ((s.regs.rcx.toBitVec.setWidth 32 - 1#32).setWidth 64)
      rdi := .ofBitVec (8#64 + s.regs.rdi.toBitVec)
      rsi := .ofBitVec (8#64 + s.regs.rsi.toBitVec)} = _
    rw [addEight, addEight]


/-- Registers live across a complete per-vertex neighbour count. -/
def countPreserved (r : Reg64s) :=
  {r with rax := 0, rcx := 0, rdx := 0, rdi := 0, rsi := 0, r9 := 0}

private theorem countWordStep (s : MachineData) (row work : BitVec 64)
    (hr : Mem.loadInt s.dmem s.regs.rdi.toBitVec 8 = some (row.toNat : Int))
    (hw : Mem.loadInt s.dmem s.regs.rsi.toBitVec 8 = some (work.toNat : Int)) :
    let left := s.regs.rcx.toBitVec.setWidth 32 - 1#32
    NontrivialAt 222 s fun t =>
      t.pc = nontrivialExe.addrOf (if left = 0 then 237 else 222) ∧
      t.data.dmem = s.dmem ∧ t.data.regs.rdi = s.regs.rdi + 8 ∧
      t.data.regs.rsi = s.regs.rsi + 8 ∧ t.data.regs.rcx.toBitVec.setWidth 32 = left ∧
      (t.data.regs.r9.toBitVec.setWidth 32 = s.regs.r9.toBitVec.setWidth 32 +
        BitVec.ofNat 32 (popCount (row &&& work).toNat)) ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r8 = s.regs.r8 ∧
      countPreserved t.data.regs = countPreserved s.regs ∧
      (CountAccumulator s → CountAccumulator t.data) := by
  dsimp only
  refine eventually_trans _ _ _ _ (countWordLoad s row work hr hw) ?_
  rintro ⟨d, a⟩ ⟨pc, hm, regs⟩
  change a = nontrivialExe.addrOf 225 at pc
  subst a
  refine eventually_trans _ _ _ _ (linked_refine_count_bits d) ?_
  rintro ⟨u, a⟩ ⟨pc, hm', frame, _, acc, zero⟩
  change a = nontrivialExe.addrOf 232 at pc
  subst a
  have fdi : u.regs.rdi = s.regs.rdi := by
    have h₁ := congrArg Reg64s.rdi frame
    have h₂ := congrArg Reg64s.rdi regs
    exact h₁.trans h₂
  have fsi : u.regs.rsi = s.regs.rsi := by
    have h₁ := congrArg Reg64s.rsi frame
    have h₂ := congrArg Reg64s.rsi regs
    exact h₁.trans h₂
  have fcx : u.regs.rcx = s.regs.rcx := by
    have h₁ := congrArg Reg64s.rcx frame
    have h₂ := congrArg Reg64s.rcx regs
    exact h₁.trans h₂
  refine eventually_weaken _ _ _ _ ?_ (countWordAdvance u)
  intro t ht
  obtain ⟨pc, hm'', regs'⟩ := ht
  change t.pc = nontrivialExe.addrOf (if u.regs.rcx.toBitVec.setWidth 32 - 1#32 = 0 then 237 else 222) at pc
  rw [fcx] at pc
  refine ⟨pc, hm''.trans (hm'.trans hm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs', fdi]
  · rw [regs', fsi]
  · rw [regs', fcx]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  · rw [regs']
    change u.regs.r9.toBitVec.setWidth 32 = _
    rw [acc, regs]
  · rw [regs']
    have h₁ := congrArg Reg64s.rbp frame
    have h₂ := congrArg Reg64s.rbp regs
    exact h₁.trans h₂
  · rw [regs']
    have h₁ := congrArg Reg64s.r8 frame
    have h₂ := congrArg Reg64s.r8 regs
    exact h₁.trans h₂
  · have frozen := congrArg countPreserved frame
    rw [regs']
    change countPreserved u.regs = countPreserved s.regs
    have h : countPreserved u.regs = countPreserved d.regs := frozen
    have adjusted := congrArg countPreserved regs
    exact h.trans adjusted
  · intro hs
    have hd : CountAccumulator d := by
      unfold CountAccumulator at hs ⊢
      rw [regs]
      exact hs
    have hu := zero hd
    unfold CountAccumulator at hu ⊢
    rw [regs']
    exact hu

/-- The adjacent row and splitter words read by the native intersection loop. -/
def CountWordsAt (mem : DataMem) : UInt64 → UInt64 → List (BitVec 64 × BitVec 64) → Prop
  | _, _, [] => True
  | row, work, (a, b) :: words =>
      Mem.loadInt mem row.toBitVec 8 = some (a.toNat : Int) ∧
      Mem.loadInt mem work.toBitVec 8 = some (b.toNat : Int) ∧
      CountWordsAt mem (row + 8) (work + 8) words

/-- The sum of reference population counts across all intersected words. -/
def intersectionWordCount : List (BitVec 64 × BitVec 64) → Nat
  | [] => 0
  | (a, b) :: words => popCount (a &&& b).toNat + intersectionWordCount words

/-- Starting from a positive word count in ECX, run the linked intersection
loop up to the store of the count. The resulting low R9 is the sum of the
reference counts plus its initial value, modulo 2^32. -/
theorem linked_refine_count_words (s : MachineData) (words : List (BitVec 64 × BitVec 64))
    (positive : 0 < words.length) (fits : words.length < 2^32)
    (remaining : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 words.length)
    (memory : CountWordsAt s.dmem s.regs.rdi s.regs.rsi words) :
    NontrivialAt 222 s fun t =>
      t.pc = nontrivialExe.addrOf 237 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = 0 ∧
      (t.data.regs.r9.toBitVec.setWidth 32 = s.regs.r9.toBitVec.setWidth 32 +
        BitVec.ofNat 32 (intersectionWordCount words)) ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r8 = s.regs.r8 ∧
      countPreserved t.data.regs = countPreserved s.regs ∧
      (CountAccumulator s → CountAccumulator t.data) := by
  induction words generalizing s with
  | nil => simp at positive
  | cons word words ih =>
    obtain ⟨a, b⟩ := word
    obtain ⟨hr, hw, tail⟩ := memory
    refine eventually_trans _ _ _ _ (countWordStep s a b hr hw) ?_
    rintro ⟨data, address⟩ ⟨pc, hm, di, si, cx, acc, bp, r8, keep, zero⟩
    have left : s.regs.rcx.toBitVec.setWidth 32 - 1#32 = BitVec.ofNat 32 words.length := by
      rw [remaining]
      simpa only [List.length_cons, Nat.add_sub_cancel] using
        BitVec.ofNat_sub_ofNat_of_le (w := 32) (words.length + 1) 1 (by decide) (by omega)
    rw [left] at pc cx
    by_cases empty : words = []
    · subst words
      have endPc : address = nontrivialExe.addrOf 237 := pc
      apply Eventually.done
      exact ⟨endPc, hm, cx, by simpa [intersectionWordCount] using acc, bp, r8, keep, zero⟩
    · have pos : 0 < words.length := List.length_pos_iff.mpr empty
      have small : words.length < 2^32 := Nat.lt_of_succ_lt fits
      have nonzero : BitVec.ofNat 32 words.length ≠ 0 := by
        intro h
        have he := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at he
        change words.length = 0 at he
        omega
      rw [ite_eq_right nonzero] at pc
      change address = nontrivialExe.addrOf 222 at pc
      subst address
      have tailImage : CountWordsAt data.dmem data.regs.rdi data.regs.rsi words := by
        rw [hm, di, si]
        exact tail
      refine eventually_weaken _ _ _ _ ?_ (ih data pos small cx tailImage)
      intro t ht
      obtain ⟨pc, hm', cx', acc', bp', r8', keep', zero'⟩ := ht
      refine ⟨pc, hm'.trans hm, cx', ?_, bp'.trans bp, r8'.trans r8, keep'.trans keep, zero' ∘ zero⟩
      rw [acc', acc, intersectionWordCount, BitVec.ofNat_add, BitVec.add_assoc]

end NautyVerified.Standalone
