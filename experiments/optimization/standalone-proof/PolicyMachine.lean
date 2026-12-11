import Kraken.Tactics
import PolicyReference
import SplitMemory
import PolicyProgram

namespace NautyVerified.Standalone

local instance : Kraken.WellFormedLayout policyProgram := policyLayout

abbrev policyExe := policyProgram.toExecutable
abbrev PolicyAt (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 policyExe) P ⟨s, policyExe.addrOf pc⟩

private theorem branch {k dest : Nat} {label : String} {cc : CondCode}
    (s : MachineData) {P : MachineState → Prop}
    (op : policyProgram[k]? = some (.instr (.regular .W64 .W64 (.jcc cc label))))
    (atLabel : policyProgram.findIdx? (·.isLabel label) = some dest)
    (go : PolicyAt (if cc.interp s.status then dest else k+1) s P) : PolicyAt k s P := by
  unfold PolicyAt
  apply step_at op
  letI := policyExe.labels
  change Kraken.Effects.All _ (if cc.interp s.status then
    .done ⟨s, Kraken.label! label⟩ else .done ⟨s, policyExe.addrOf (k+1)⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf atLabel)]
  cases h : cc.interp s.status <;>
    simpa only [h, Bool.false_eq_true, ite_true, ite_false, Kraken.Effects.All, PolicyAt] using go

def policySlot (base : BitVec 64) (level : BitVec 32) :=
  base + level.setWidth 64 * 4#64

def policyRead (m : DataMem) (addr : BitVec 64) (w : Nat) (v : BitVec (8*w)) :=
  Mem.loadInt m addr w = some (v.toNat : Int)

def policyWrite (m : DataMem) (addr : BitVec 64) (v : BitVec 32) :=
  Mem.storeInt m addr 4 v.toInt

set_option linter.unusedSimpArgs false in
macro "access" : tactic => `(tactic|
  simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
    BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_uInt64ToNat, BitVec.ofInt_ofNat, Int64.toInt, BitVec.ofInt_toInt, UInt64.toBitVec_ofBitVec,
    show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero,
    show BitVec.ofInt 64 (4 : Int) = 4#64 from rfl, Width.bits,
    Nat.shiftRight_zero, BitVec.setWidth_setWidth_of_le,
    show (56 : Int64).toBitVec = 56#64 from rfl,
    show (0 : Int64).toBitVec = 0#64 from rfl,
    show (8 : Int64).toBitVec = 8#64 from rfl,
    show (20 : Int64).toBitVec = 20#64 from rfl,
    show (24 : Int64).toBitVec = 24#64 from rfl,
    show (16 : Int64).toBitVec = 16#64 from rfl,
    show (32 : Int64).toBitVec = 32#64 from rfl,
    show (96 : Int64).toBitVec = 96#64 from rfl,
    show (100 : Int64).toBitVec = 100#64 from rfl,
    show (124 : Int64).toBitVec = 124#64 from rfl,
    MachineData.load, MachineData.store, Width.bytes,
    Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access,
    Kraken.Effects.All, policyRead, policySlot, policyWrite])

theorem policy_first (s : MachineData) (base firstcode : BitVec 64)
    (level code flag old : BitVec 32) (ra : Int64)
    (baseRead : policyRead s.dmem (s.regs.rdi.toBitVec + 56#64) 8 base)
    (levelRead : policyRead s.dmem (s.regs.rsi.toBitVec + 8#64) 4 level)
    (codeRead : policyRead s.dmem (s.regs.rsi.toBitVec + 20#64) 4 code)
    (firstPtr : policyRead s.dmem (base + 16#64) 8 firstcode)
    (firstRead : policyRead s.dmem (s.regs.rsi.toBitVec + 16#64) 4 flag)
    (first : flag ≠ 0#32)
    (oldRead : policyRead s.dmem (policySlot firstcode level) 4 old)
    (ret : policyRead (policyWrite s.dmem (policySlot firstcode level) code) s.regs.rsp.toBitVec 8 ra.toBitVec) :
    PolicyAt 1 s fun t => t.pc = ra ∧ t.data.regs.rax.toBitVec = 4294967295#64 ∧
      t.data.regs.rsp = s.regs.rsp + 8 ∧
      t.data.dmem = policyWrite s.dmem (policySlot firstcode level) code := by
  unfold policyRead at baseRead levelRead codeRead firstPtr firstRead oldRead ret
  unfold policySlot at oldRead ret
  unfold policyWrite at ret
  have lower : (code.setWidth 64).setWidth 32 = code := by simp
  unfold PolicyAt
  sym => kstep 1; tactic =>
    access
    rw [baseRead]
    simp only [Kraken.Effects.All]
    sym => kstep 1; tactic =>
      access
      rw [levelRead]
      simp only [Kraken.Effects.All]
      sym => kstep 1; tactic =>
        access
        rw [codeRead]
        simp only [Kraken.Effects.All]
        sym => kstep 1; tactic =>
          access
          rw [firstPtr]
          simp only [Kraken.Effects.All]
          sym => kstep 1; tactic =>
            access
            rw [firstRead]
            simp only [Kraken.Effects.All]
            apply branch (cc := .e) (label := "P1e") _ rfl (dest := 10) rfl
            simp (config := {zetaDelta := true}) [CondCode.interp, first]

            sym => kstep 1; tactic =>
              access
              rw [oldRead]
              simp only [Kraken.Effects.All]
              sym => kstep 2; tactic =>
                access
                simp only [lower]
                rw [ret]
                simp only [Kraken.Effects.All]
                apply Eventually.done
                exact ⟨by simp, rfl, rfl, rfl⟩



open Hex.GraphIso.Nauty

/-- First-path classification records the level code, produces the source
hint, and preserves every byte outside the selected slot. -/
theorem policy_first_matches (s : MachineData) (base firstcode : BitVec 64)
    (level code : Nat) (flag : BitVec 32) (ra : Int64) (st : SearchState n κ)
    (levelFit : level < 2^32) (codeFit : code < 2^31)
    (baseRead : policyRead s.dmem (s.regs.rdi.toBitVec + 56#64) 8 base)
    (levelRead : policyRead s.dmem (s.regs.rsi.toBitVec + 8#64) 4 (BitVec.ofNat 32 level))
    (codeRead : policyRead s.dmem (s.regs.rsi.toBitVec + 20#64) 4 (BitVec.ofNat 32 code))
    (firstPtr : policyRead s.dmem (base + 16#64) 8 firstcode)
    (firstRead : policyRead s.dmem (s.regs.rsi.toBitVec + 16#64) 4 flag)
    (first : flag ≠ 0#32)
    (bounded : level < st.firstcode.size)
    (codes : LabelsAt s.dmem firstcode st.firstcode)
    (oldFit : st.firstcode[level]! < 2^32)
    (returnRead : policyRead s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec)
    (returnApart : ByteDisjoint s.regs.rsp.toBitVec 8 (labelSlot firstcode level) 4)
    (codeApart : ∀ j < st.firstcode.size, j ≠ level →
      ByteDisjoint (labelSlot firstcode j) 4 (labelSlot firstcode level) 4) :
    PolicyAt 1 s fun t =>
      t.pc = ra ∧
      t.data.regs.rax.toBitVec = (BitVec.ofInt 32 (policyHint true level (recordFirst level code st))).setWidth 64 ∧
      t.data.regs.rsp = s.regs.rsp + 8 ∧
      LabelsAt t.data.dmem firstcode (recordFirst level code st).firstcode ∧
      (∀ a w, ByteDisjoint a w (labelSlot firstcode level) 4 →
        Mem.loadInt t.data.dmem a w = Mem.loadInt s.dmem a w) := by
  have addr : policySlot firstcode (BitVec.ofNat 32 level) = labelSlot firstcode level := by
    rw [policySlot, labelSlot, BitVec.setWidth_ofNat_of_le_of_lt (by decide) levelFit]
  have value : (BitVec.ofNat 32 code).toInt = code := by
    rw [← BitVec.ofInt_natCast]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have oldRead : policyRead s.dmem (policySlot firstcode (BitVec.ofNat 32 level)) 4
      (BitVec.ofNat 32 st.firstcode[level]!) := by
    rw [addr]
    simpa [policyRead, BitVec.toNat_ofNat, Nat.mod_eq_of_lt oldFit] using codes level bounded
  have afterReturn : policyRead (policyWrite s.dmem (policySlot firstcode (BitVec.ofNat 32 level))
      (BitVec.ofNat 32 code)) s.regs.rsp.toBitVec 8 ra.toBitVec := by
    unfold policyRead policyWrite
    rwa [addr, load_store_other _ _ _ _ _ _ returnApart]
  apply eventually_weaken _ _ _ _ ?_ (policy_first s base firstcode _ _ flag _ ra baseRead levelRead codeRead
    firstPtr firstRead first oldRead afterReturn)
  intro t ht
  rcases ht with ⟨pc, hint, sp, mem⟩
  rw [policyWrite, addr, value] at mem
  refine ⟨pc, ?_, sp, ?_, ?_⟩
  · simpa [policyHint] using hint
  · intro j hj
    simp only [recordFirst, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hj
    rw [mem]
    by_cases eq : j = level
    · subst j
      rw [load_store_same _ _ _ _ (by decide) (by omega) (by omega)]
      simp [recordFirst, bounded, Array.set!_eq_setIfInBounds]
    · rw [load_store_other _ _ _ _ _ _ (codeApart j hj eq), codes j hj]
      simp [recordFirst, hj, Array.set!_eq_setIfInBounds, Ne.symm eq]
  · intro a w sep
    rw [mem, load_store_other _ _ _ _ _ _ sep]


private theorem policy_ret (pc : Nat) (same : policyExe.addrOf pc = policyExe.addrOf 46) (s : MachineData) (ra : Int64) (value : BitVec 32)
    (ret : policyRead s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec)
    (rv : s.regs.rax.toBitVec = value.setWidth 64) :
    PolicyAt pc s fun t =>
      t.pc = ra ∧ t.data.regs.rax.toBitVec = value.setWidth 64 ∧
      t.data.regs.rsp = s.regs.rsp + 8 ∧ t.data.dmem = s.dmem := by
  unfold policyRead at ret
  unfold PolicyAt
  rw [same]
  sym => kstep 1; tactic =>
    access
    rw [ret]
    simp only [Kraken.Effects.All]
    exact Eventually.done _ ⟨by simp, rv, rfl, rfl⟩

/-- Exact callback tail, after the optional canonical-code store. -/
theorem policy_select_hint (s : MachineData) (base firsttc : BitVec 64)
    (level firstLevel comp hint : BitVec 32) (ra : Int64)
    (baseReg : s.regs.r8.toBitVec = base)
    (levelReg : s.regs.rcx.toBitVec = level.setWidth 64)
    (compRead : policyRead s.dmem (base + 124#64) 4 comp)
    (levelRead : policyRead s.dmem (base + 96#64) 4 firstLevel)
    (hintPtr : policyRead s.dmem (base + 32#64) 8 firsttc)
    (hintRead : policyRead s.dmem (policySlot firsttc level) 4 hint)
    (ret : policyRead s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec) :
    let value := if !comp.msb then 4294967295#32 else
      if firstLevel = level then hint else 4294967294#32
    PolicyAt 37 s fun t =>
      t.pc = ra ∧ t.data.regs.rax.toBitVec = value.setWidth 64 ∧
      t.data.regs.rsp = s.regs.rsp + 8 ∧ t.data.dmem = s.dmem := by
  unfold policyRead at compRead levelRead hintPtr hintRead
  unfold policySlot at hintRead
  dsimp only
  unfold PolicyAt
  sym => kstep 2; tactic =>
    access
    rw [baseReg, compRead]
    simp only [Kraken.Effects.All]
    apply branch (cc := .ge) (label := "P8d") _ rfl (dest := 45) rfl
    simp (config := {zetaDelta := true}) [CondCode.interp]
    cases hs : comp.msb
    · simp
      refine policy_ret 45 rfl _ ra 4294967295#32 ?_ ?_
      · exact ret
      · rfl
    · simp only [Bool.true_eq_false, ite_false]
      sym => kstep 2; tactic =>
        access
        rw [baseReg, levelRead]
        simp only [Kraken.Effects.All]
        apply branch (cc := .ne) (label := "P8d") _ rfl (dest := 45) rfl
        have lower : BitVec.ofNat 32 s.regs.rcx.toNat = level := by
          rw [← UInt64.toNat_toBitVec, levelReg]
          simp [Nat.mod_eq_of_lt (show level.toNat < 18446744073709551616 by have := level.isLt; omega)]
        have zero : firstLevel - level = 0#32 ↔ firstLevel = level := by bv_decide
        simp (config := {zetaDelta := true}) [CondCode.interp, lower, zero]
        by_cases eq : firstLevel = level
        · simp only [eq, ite_true]
          sym => kstep 1; tactic =>
            access
            rw [baseReg, hintPtr]
            simp only [Kraken.Effects.All]
            sym => kstep 1; tactic =>
              access
              rw [levelReg, hintRead]
              simp only [Kraken.Effects.All]
              change PolicyAt 45 _ _
              refine policy_ret 45 rfl _ ra hint ?_ ?_
              · exact ret
              · simp
        · simp only [eq, ite_false]
          refine policy_ret 45 rfl _ ra 4294967294#32 ?_ ?_
          · exact ret
          · rfl

/-- Positive comparison overwrites only the canonical code for this level. -/
theorem policy_save_improved (s : MachineData) (base canoncode : BitVec 64)
    (level code comp old : BitVec 32)
    (baseReg : s.regs.r8.toBitVec = base)
    (canonReg : s.regs.r9.toBitVec = canoncode)
    (levelReg : s.regs.rcx.toBitVec = level.setWidth 64)
    (codeReg : s.regs.rdx.toBitVec = code.setWidth 64)
    (compRead : policyRead s.dmem (base + 124#64) 4 comp)
    (oldRead : policyRead s.dmem (policySlot canoncode level) 4 old)
    (P : MachineState → Prop)
    (next : ∀ q : MachineData, q.regs = s.regs →
      q.dmem = (if comp.msb || comp == 0#32 then s.dmem
        else policyWrite s.dmem (policySlot canoncode level) code) → PolicyAt 37 q P) :
    PolicyAt 33 s P := by
  unfold policyRead at compRead oldRead
  unfold policySlot at oldRead
  unfold PolicyAt
  sym => kstep 1; tactic =>
    access
    rw [baseReg, compRead]
    simp only [Kraken.Effects.All]
    apply branch (cc := .le) (label := "P6e") _ rfl (dest := 36) rfl
    simp (config := {zetaDelta := true}) [CondCode.interp]
    by_cases hx : comp.msb = true ∨ comp = 0#32
    · simp only [hx, ite_true]
      unfold PolicyAt
      rw [show policyExe.addrOf 36 = policyExe.addrOf 37 from rfl]
      refine next _ ?_ ?_
      · rfl
      · simp only [Bool.or_eq_true, beq_iff_eq, hx, ite_true]
    · simp only [hx, ite_false]
      sym => kstep 1; tactic =>
        access
        rw [canonReg, levelReg, oldRead]
        simp only [Kraken.Effects.All]
        change PolicyAt 37 _ _
        refine next _ ?_ ?_
        · rfl
        have code32 : BitVec.ofNat 32 s.regs.rdx.toNat = code := by
          rw [← UInt64.toNat_toBitVec, codeReg]
          simp [Nat.mod_eq_of_lt (show code.toNat < 18446744073709551616 by have := code.isLt; omega)]
        simp [policyWrite, policySlot, code32, hx, Bool.or_eq_true, beq_iff_eq]


private theorem low32 (r : UInt64) (x : BitVec 32) (h : r.toBitVec = x.setWidth 64) :
    BitVec.ofNat 32 r.toNat = x := by
  rw [← UInt64.toNat_toBitVec, h]
  simp [Nat.mod_eq_of_lt (show x.toNat < 18446744073709551616 by have := x.isLt; omega)]

private theorem cmp_equal (a b : BitVec 32) : a - b = 0#32 ↔ a = b := by bv_decide

private theorem cmp_ne_bool (a b : BitVec 32) :
    (!(a - b == BitVec.zero 32)) = decide (a ≠ b) := by
  change (!(a - b == 0#32)) = decide (a ≠ b)
  bv_decide

private theorem level_prev (level : BitVec 32) :
    (level.setWidth 64 + (-1 : Int64).toBitVec).setWidth 32 = level - 1#32 := by
  change (level.setWidth 64 + 18446744073709551615#64).setWidth 32 = _
  bv_decide

/-- Updates the first-path equality level exactly when its predecessor
and the current level code both match. -/
theorem policy_compare_first (s : MachineData) (base firstcode : BitVec 64)
    (level code firstLevel firstValue : BitVec 32)
    (baseReg : s.regs.r8.toBitVec = base)
    (firstReg : s.regs.r9.toBitVec = firstcode)
    (levelReg : s.regs.rcx.toBitVec = level.setWidth 64)
    (codeReg : s.regs.rdx.toBitVec = code.setWidth 64)
    (firstLevelRead : policyRead s.dmem (base + 96#64) 4 firstLevel)
    (firstValueRead : policyRead s.dmem (policySlot firstcode level) 4 firstValue)
    (P : MachineState → Prop)
    (next : ∀ q : MachineData, q.regs = {s.regs with rax := .ofBitVec ((level - 1#32).setWidth 64)} →
      q.dmem = (if firstLevel = level - 1#32 ∧ code = firstValue then
        policyWrite s.dmem (base + 96#64) level else s.dmem) → PolicyAt 18 q P) :
    PolicyAt 11 s P := by
  have level32 := low32 _ _ levelReg
  have code32 := low32 _ _ codeReg
  unfold policyRead at firstLevelRead firstValueRead
  unfold policySlot at firstValueRead
  unfold PolicyAt
  sym => kstep 2; tactic =>
    access
    rw [baseReg, firstLevelRead]
    simp only [Kraken.Effects.All]
    apply branch (cc := .ne) (label := "P31") _ rfl (dest := 17) rfl
    have lo := low32 (.ofBitVec ((level - 1#32).setWidth 64)) (level - 1#32) rfl
    simp (config := {zetaDelta := true}) only [CondCode.interp, levelReg, Nat.reduceAdd, level_prev,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, lo, BitVec.setWidth_eq, cmp_ne_bool, decide_eq_true_eq]
    by_cases hfirst : firstLevel = level - 1#32
    · simp only [Ne, hfirst, eq_self, not_true_eq_false, ite_false]
      sym => kstep 1; tactic =>
        access
        rw [firstReg, levelReg, firstValueRead]
        simp only [Kraken.Effects.All]
        apply branch (cc := .ne) (label := "P31") _ rfl (dest := 17) rfl
        simp (config := {zetaDelta := true}) only [CondCode.interp, code32, Nat.reduceAdd,
          BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, cmp_ne_bool, decide_eq_true_eq]
        by_cases hcode : code = firstValue
        · simp only [Ne, hcode, eq_self, not_true_eq_false, ite_false]
          sym => kstep 1; tactic =>
            access
            rw [baseReg, firstLevelRead]
            simp only [Kraken.Effects.All]
            change PolicyAt 17 _ _
            unfold PolicyAt
            rw [show policyExe.addrOf 17 = policyExe.addrOf 18 from rfl]
            refine next _ ?_ ?_
            · rfl
            · simp [hfirst, hcode, policyWrite, level32]
        · simp only [Ne, hcode, not_false_eq_true, ite_true]
          unfold PolicyAt
          rw [show policyExe.addrOf 17 = policyExe.addrOf 18 from rfl]
          refine next _ ?_ ?_
          · rfl
          · simp [hcode]
    · simp only [Ne, hfirst, not_false_eq_true, ite_true]
      unfold PolicyAt
      rw [show policyExe.addrOf 17 = policyExe.addrOf 18 from rfl]
      refine next _ ?_ ?_
      · rfl
      · simp [hfirst]

private theorem code_difference (a b : BitVec 32)
    (ha : a.toNat < 2^31) (hb : b.toNat < 2^31) :
    (a-b).toInt = a.toInt - b.toInt ∧ (a-b).msb = decide (a.toNat < b.toNat) := by
  have aa : a.toInt = a.toNat := by
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_eq_of_le] <;> omega
  have bb : b.toInt = b.toNat := by
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_eq_of_le] <;> omega
  have diff : (a-b).toInt = a.toInt - b.toInt := by
    rw [BitVec.toInt_sub, aa, bb, Int.bmod_eq_of_le] <;> omega
  refine ⟨diff, ?_⟩
  rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero, diff, aa, bb]
  have test : (a.toNat : Int) - b.toNat < 0 ↔ a.toNat < b.toNat := by omega
  simp [test]

private theorem policy_jump (k : Nat) (op : policyProgram[k]? = some (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label "P63") .after_current_instruction))))))
    (s : MachineData) (P : MachineState → Prop) (next : PolicyAt 33 s P) : PolicyAt k s P := by
  unfold PolicyAt
  apply step_at op
  letI := policyExe.labels
  change Kraken.Effects.All _ (.done ⟨s, Int64.ofBitVec
    ((policyExe.addrOf (k+1) + (Kraken.label! "P63" - policyExe.addrOf (k+1))).toBitVec)⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (show
    policyProgram.findIdx? (·.isLabel "P63") = some 32 from rfl))]
  have addr : policyExe.addrOf 32 = policyExe.addrOf 33 := rfl
  rw [Int64.add_comm (policyExe.addrOf (k+1)), Int64.sub_add_cancel, Int64.ofBitVec_toBitVec, addr]
  exact next

/-- Determines the new canonical comparison and equality level from the
stored predecessor match and signed-nonnegative refinement codes. -/
theorem policy_compare_canon (s : MachineData) (base canoncode : BitVec 64)
    (level code canonLevel canonValue comp : BitVec 32)
    (baseReg : s.regs.r8.toBitVec = base)
    (prevReg : s.regs.rax.toBitVec = (level - 1#32).setWidth 64)
    (codeReg : s.regs.rdx.toBitVec = code.setWidth 64)
    (levelReg : s.regs.rcx.toBitVec = level.setWidth 64)
    (canonPtr : policyRead s.dmem (base + 24#64) 8 canoncode)
    (canonLevelRead : policyRead s.dmem (base + 100#64) 4 canonLevel)
    (canonValueRead : policyRead s.dmem (policySlot canoncode level) 4 canonValue)
    (compRead : policyRead s.dmem (base + 124#64) 4 comp)
    (separate : ByteDisjoint (base + 124#64) 4 (base + 100#64) 4)
    (codeFit : code.toNat < 2^31) (canonFit : canonValue.toNat < 2^31)
    (P : MachineState → Prop)
    (next : ∀ q : MachineData, q.regs = {s.regs with r9 := .ofBitVec canoncode} →
      q.dmem = (if canonLevel ≠ level - 1#32 then s.dmem
        else if code.toNat < canonValue.toNat then policyWrite s.dmem (base + 124#64) 4294967295#32
        else if canonValue.toNat < code.toNat then policyWrite s.dmem (base + 124#64) 1#32
        else policyWrite (policyWrite s.dmem (base + 100#64) level) (base + 124#64) 0#32) →
      PolicyAt 33 q P) :
    PolicyAt 18 s P := by
  have prev32 := low32 _ _ prevReg
  have level32 := low32 _ _ levelReg
  have code32 := low32 _ _ codeReg
  have ⟨diff, sign⟩ := code_difference code canonValue codeFit canonFit
  unfold policyRead at canonPtr canonLevelRead canonValueRead compRead
  unfold policySlot at canonValueRead
  unfold PolicyAt
  sym => kstep 1; tactic =>
    access
    rw [baseReg, canonPtr]
    simp only [Kraken.Effects.All]
    sym => kstep 1; tactic =>
      access
      rw [baseReg, canonLevelRead]
      simp only [Kraken.Effects.All]
      apply branch (cc := .ne) (label := "P63") _ rfl (dest := 32) rfl
      simp (config := {zetaDelta := true}) only [CondCode.interp, Nat.reduceAdd, prev32,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, cmp_ne_bool, decide_eq_true_eq]
      by_cases hlevel : canonLevel = level - 1#32
      · simp only [Ne, hlevel, eq_self, not_true_eq_false, ite_false]
        sym => kstep 1; tactic =>
          access
          rw [levelReg, canonValueRead]
          simp only [Kraken.Effects.All]
          apply branch (cc := .l) (label := "P51") _ rfl (dest := 27) rfl
          simp (config := {zetaDelta := true}) only [CondCode.interp, Nat.reduceAdd, code32,
            BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, diff, sign,
            bne, beq_self_eq_true, Bool.not_true, show ∀ b : Bool, (!(b == false)) = b from by decide,
            decide_eq_true_eq]
          by_cases less : code.toNat < canonValue.toNat
          · simp only [less, ite_true]
            sym => kstep 1; tactic =>
              access
              rw [baseReg, compRead]
              simp only [Kraken.Effects.All]
              change PolicyAt 29 _ _
              apply policy_jump 29 rfl
              refine next _ ?_ ?_
              · simp
              · simp [hlevel, less, policyWrite]
          · simp only [less, ite_false]
            apply branch (cc := .g) (label := "P5b") _ rfl (dest := 30) rfl
            have test : code ≠ canonValue ↔ canonValue.toNat < code.toNat := by
              simp only [Ne, ← BitVec.toNat_inj]
              omega
            simp (config := {zetaDelta := true}) only [CondCode.interp, cmp_ne_bool, test,
              show decide False = false from rfl, show (false == false) = true from rfl,
              Bool.and_true, decide_eq_true_eq, Nat.reduceAdd]
            by_cases greater : canonValue.toNat < code.toNat
            · simp only [greater, ite_true]
              sym => kstep 1; tactic =>
                access
                rw [baseReg, compRead]
                simp only [Kraken.Effects.All]
                change PolicyAt 32 _ _
                unfold PolicyAt
                rw [show policyExe.addrOf 32 = policyExe.addrOf 33 from rfl]
                refine next _ ?_ ?_
                · simp
                · simp [hlevel, less, greater, policyWrite]
            · simp only [greater, ite_false]
              sym => kstep 1; tactic =>
                access
                rw [baseReg, canonLevelRead]
                simp only [Kraken.Effects.All]
                sym => kstep 1; tactic =>
                  access
                  rw [baseReg, load_store_other _ _ _ _ _ _ separate, compRead]
                  simp only [Kraken.Effects.All]
                  change PolicyAt 26 _ _
                  apply policy_jump 26 rfl
                  refine next _ ?_ ?_
                  · simp
                  · simp [hlevel, less, greater, level32, policyWrite]
      · simp only [Ne, hlevel, not_false_eq_true, ite_true]
        unfold PolicyAt
        rw [show policyExe.addrOf 32 = policyExe.addrOf 33 from rfl]
        refine next _ ?_ ?_
        · simp
        · simp [hlevel]


/-- Entry on the off-first-path branch. No memory has changed when the
first comparison begins. -/
theorem policy_other_entry (s : MachineData) (base firstcode : BitVec 64)
    (level code : BitVec 32)
    (baseRead : policyRead s.dmem (s.regs.rdi.toBitVec + 56#64) 8 base)
    (levelRead : policyRead s.dmem (s.regs.rsi.toBitVec + 8#64) 4 level)
    (codeRead : policyRead s.dmem (s.regs.rsi.toBitVec + 20#64) 4 code)
    (firstPtr : policyRead s.dmem (base + 16#64) 8 firstcode)
    (firstRead : policyRead s.dmem (s.regs.rsi.toBitVec + 16#64) 4 0#32)
    (P : MachineState → Prop)
    (next : ∀ q : MachineData, q.regs = {s.regs with
      r8 := .ofBitVec base, r9 := .ofBitVec firstcode,
      rcx := .ofBitVec (level.setWidth 64), rdx := .ofBitVec (code.setWidth 64)} →
      q.dmem = s.dmem → PolicyAt 11 q P) :
    PolicyAt 1 s P := by
  unfold policyRead at baseRead levelRead codeRead firstPtr firstRead
  unfold PolicyAt
  sym => kstep 1; tactic =>
    access
    rw [baseRead]
    simp only [Kraken.Effects.All]
    sym => kstep 1; tactic =>
      access
      rw [levelRead]
      simp only [Kraken.Effects.All]
      sym => kstep 1; tactic =>
        access
        rw [codeRead]
        simp only [Kraken.Effects.All]
        sym => kstep 1; tactic =>
          access
          rw [firstPtr]
          simp only [Kraken.Effects.All]
          sym => kstep 1; tactic =>
            access
            rw [firstRead]
            simp only [Kraken.Effects.All]
            apply branch (cc := .e) (label := "P1e") _ rfl (dest := 10) rfl
            simp (config := {zetaDelta := true}) [CondCode.interp]
            unfold PolicyAt
            rw [show policyExe.addrOf 10 = policyExe.addrOf 11 from rfl]
            refine next _ ?_ ?_
            · simp
            · rfl


structure PolicyOther where
  base : BitVec 64
  firstcode : BitVec 64
  canoncode : BitVec 64
  firsttc : BitVec 64
  level : BitVec 32
  code : BitVec 32
  firstLevel : BitVec 32
  canonLevel : BitVec 32
  firstValue : BitVec 32
  canonValue : BitVec 32
  comp : BitVec 32
  hint : BitVec 32
  returnAddress : Int64

namespace PolicyOther

def matchesFirst (p : PolicyOther) : Prop :=
  p.firstLevel = p.level - 1#32 ∧ p.code = p.firstValue
instance (p : PolicyOther) : Decidable p.matchesFirst := inferInstanceAs (Decidable (_ ∧ _))

def updateFirst (p : PolicyOther) (m : DataMem) : DataMem :=
  if p.matchesFirst then policyWrite m (p.base + 96#64) p.level else m

def comparedFirst (p : PolicyOther) : BitVec 32 :=
  if p.matchesFirst then p.level else p.firstLevel

def matchesCanon (p : PolicyOther) : Prop := p.canonLevel = p.level - 1#32
instance (p : PolicyOther) : Decidable p.matchesCanon := inferInstanceAs (Decidable (_ = _))

def updateCanon (p : PolicyOther) (m : DataMem) : DataMem :=
  if ¬p.matchesCanon then m
  else if p.code.toNat < p.canonValue.toNat then policyWrite m (p.base + 124#64) 4294967295#32
  else if p.canonValue.toNat < p.code.toNat then policyWrite m (p.base + 124#64) 1#32
  else policyWrite (policyWrite m (p.base + 100#64) p.level) (p.base + 124#64) 0#32

def comparedComp (p : PolicyOther) : BitVec 32 :=
  if ¬p.matchesCanon then p.comp
  else if p.code.toNat < p.canonValue.toNat then 4294967295#32
  else if p.canonValue.toNat < p.code.toNat then 1#32
  else 0#32

def savesCode (p : PolicyOther) : Bool := !(p.comparedComp.msb || p.comparedComp == 0#32)

def saveCanon (p : PolicyOther) (m : DataMem) : DataMem :=
  if p.comparedComp.msb || p.comparedComp == 0#32 then m
  else policyWrite m (policySlot p.canoncode p.level) p.code

def outputHint (p : PolicyOther) : BitVec 32 :=
  if !p.comparedComp.msb then 4294967295#32
  else if p.comparedFirst = p.level then p.hint else 4294967294#32

def comparedMemory (p : PolicyOther) (m : DataMem) := p.updateCanon (p.updateFirst m)
def outputMemory (p : PolicyOther) (m : DataMem) := p.saveCanon (p.comparedMemory m)

/-- Read and write permissions for each phase in the flat memory image. This
allows the machine theorem to use arbitrary addresses, including wraparound. -/
structure Accessible (p : PolicyOther) (s : MachineData) : Prop where
  policy : policyRead s.dmem (s.regs.rdi.toBitVec + 56#64) 8 p.base
  nodeLevel : policyRead s.dmem (s.regs.rsi.toBitVec + 8#64) 4 p.level
  nodeCode : policyRead s.dmem (s.regs.rsi.toBitVec + 20#64) 4 p.code
  nodeFirst : policyRead s.dmem (s.regs.rsi.toBitVec + 16#64) 4 0#32
  firstcodePtr : policyRead s.dmem (p.base + 16#64) 8 p.firstcode
  firstLevel : policyRead s.dmem (p.base + 96#64) 4 p.firstLevel
  firstValue : policyRead s.dmem (policySlot p.firstcode p.level) 4 p.firstValue
  canoncodePtr : policyRead (p.updateFirst s.dmem) (p.base + 24#64) 8 p.canoncode
  canonLevel : policyRead (p.updateFirst s.dmem) (p.base + 100#64) 4 p.canonLevel
  canonValue : policyRead (p.updateFirst s.dmem) (policySlot p.canoncode p.level) 4 p.canonValue
  comp : policyRead (p.updateFirst s.dmem) (p.base + 124#64) 4 p.comp
  separate : ByteDisjoint (p.base + 124#64) 4 (p.base + 100#64) 4
  comparedComp : policyRead (p.comparedMemory s.dmem) (p.base + 124#64) 4 p.comparedComp
  writableCode : policyRead (p.comparedMemory s.dmem) (policySlot p.canoncode p.level) 4 p.canonValue
  finalComp : policyRead (p.outputMemory s.dmem) (p.base + 124#64) 4 p.comparedComp
  finalFirst : policyRead (p.outputMemory s.dmem) (p.base + 96#64) 4 p.comparedFirst
  firsttcPtr : policyRead (p.outputMemory s.dmem) (p.base + 32#64) 8 p.firsttc
  hint : policyRead (p.outputMemory s.dmem) (policySlot p.firsttc p.level) 4 p.hint
  stack : policyRead (p.outputMemory s.dmem) s.regs.rsp.toBitVec 8 p.returnAddress.toBitVec

end PolicyOther

/-- Full execution of the off-path callback with the exact memory-store
sequence and return value. -/
theorem policy_other (s : MachineData) (p : PolicyOther) (h : p.Accessible s)
    (codeFit : p.code.toNat < 2^31) (canonFit : p.canonValue.toNat < 2^31) :
    PolicyAt 1 s fun t =>
      t.pc = p.returnAddress ∧ t.data.regs.rax.toBitVec = p.outputHint.setWidth 64 ∧
      t.data.regs.rsp = s.regs.rsp + 8 ∧ t.data.dmem = p.outputMemory s.dmem := by
  apply policy_other_entry s p.base p.firstcode p.level p.code
    h.policy h.nodeLevel h.nodeCode h.firstcodePtr h.nodeFirst
  intro q qr qm
  refine policy_compare_first q p.base p.firstcode p.level p.code p.firstLevel p.firstValue
    ?_ ?_ ?_ ?_ ?_ ?_ _ ?_
  · simp [qr]
  · simp [qr]
  · simp [qr]
  · simp [qr]
  · simpa only [qm] using h.firstLevel
  · simpa only [qm] using h.firstValue
  intro r rr rm
  have rm' : r.dmem = p.updateFirst s.dmem := by
    rw [qm] at rm
    exact rm
  refine policy_compare_canon r p.base p.canoncode p.level p.code p.canonLevel p.canonValue p.comp
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h.separate codeFit canonFit _ ?_
  · simp [rr, qr]
  · simp [rr]
  · simp [rr, qr]
  · simp [rr, qr]
  · simpa only [rm'] using h.canoncodePtr
  · simpa only [rm'] using h.canonLevel
  · simpa only [rm'] using h.canonValue
  · simpa only [rm'] using h.comp
  intro u ur um
  have um' : u.dmem = p.comparedMemory s.dmem := by
    rw [rm'] at um
    exact um
  refine policy_save_improved u p.base p.canoncode p.level p.code p.comparedComp p.canonValue
    ?_ ?_ ?_ ?_ ?_ ?_ _ ?_
  · simp [ur, rr, qr]
  · simp [ur]
  · simp [ur, rr, qr]
  · simp [ur, rr, qr]
  · simpa only [um'] using h.comparedComp
  · simpa only [um'] using h.writableCode
  intro v vr vm
  have vm' : v.dmem = p.outputMemory s.dmem := by
    simpa [um', PolicyOther.outputMemory, PolicyOther.saveCanon] using vm
  have sp : v.regs.rsp = s.regs.rsp := by simp [vr, ur, rr, qr]
  rw [← sp, ← vm']
  exact policy_select_hint v p.base p.firsttc p.level p.comparedFirst p.comparedComp p.hint p.returnAddress
    (by simp [vr, ur, rr, qr]) (by simp [vr, ur, rr, qr])
    (by simpa only [vm'] using h.finalComp)
    (by simpa only [vm'] using h.finalFirst)
    (by simpa only [vm'] using h.firsttcPtr)
    (by simpa only [vm'] using h.hint)
    (by simpa only [vm', sp] using h.stack)

end NautyVerified.Standalone
