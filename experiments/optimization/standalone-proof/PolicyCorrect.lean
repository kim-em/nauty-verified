import PolicyMachine

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty

namespace PolicyOther

def comparedCanon (p : PolicyOther) : BitVec 32 :=
  if p.matchesCanon ∧ p.code = p.canonValue then p.level else p.canonLevel

def comparedCode (p : PolicyOther) : BitVec 32 :=
  if p.savesCode then p.code else p.canonValue

structure Represents (p : PolicyOther) (st : SearchState n κ) : Prop where
  levelPositive : 0 < p.level.toNat
  levelFit : p.level.toNat < 2^31
  codeFit : p.code.toNat < 2^31
  canonFit : p.canonValue.toNat < 2^31
  firstLevel : p.firstLevel.toNat = st.eqlevFirst
  canonLevel : p.canonLevel.toInt = st.eqlevCanon
  firstValue : p.firstValue.toNat = st.firstcode[p.level.toNat]!
  canonValue : p.canonValue.toNat = st.canoncode[p.level.toNat]!
  comp : p.comp.toInt = st.compCanon
  hint : p.hint.toInt = st.firsttc[p.level.toNat]!
  canonBound : p.level.toNat < st.canoncode.size

private theorem int_of_small (x : BitVec 32) (h : x.toNat < 2^31) : x.toInt = x.toNat := by
  rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_eq_of_le] <;> omega

private theorem pos_of_word (x : BitVec 32) :
    (!(x.msb || x == 0#32)) = decide (0 < x.toInt) := by
  have msb : x.msb = decide (x.toInt < 0) := by
    rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero]
  have zer : (x == 0#32) = decide (x.toInt = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun eq => by rw [eq, BitVec.toInt_zero],
      fun eq => BitVec.toInt_inj.mp (eq.trans BitVec.toInt_zero.symm)⟩
  rw [msb, zer]
  by_cases lt : x.toInt < 0
  · simp [lt, show ¬0 < x.toInt by omega]
  · by_cases eq : x.toInt = 0
    · simp [lt, eq]
    · simp [lt, eq, show 0 < x.toInt by omega]

private theorem unfold_compareCodes (level code : Nat) (st : SearchState n κ) :
    compareCodes level code st =
      (let first := if st.eqlevFirst == level - 1 ∧ code == st.firstcode[level]! then
        { st with eqlevFirst := level } else st
       let canon := if first.eqlevCanon == Int.ofNat level - 1 then
         if code < first.canoncode[level]! then { first with compCanon := -1 }
         else if code > first.canoncode[level]! then { first with compCanon := 1 }
         else { first with compCanon := 0, eqlevCanon := Int.ofNat level }
       else first
       if canon.compCanon > 0 then { canon with canoncode := canon.canoncode.set! level code }
       else canon) := by
  unfold compareCodes
  dsimp (config := {proj := true, failIfUnchanged := false}) only [Id.run]
  by_cases f : (st.eqlevFirst == level - 1) = true ∧ (code == st.firstcode[level]!) = true <;>
    first | rw [ite_eq_left f, ite_eq_left f] | rw [ite_eq_right f, ite_eq_right f]
  all_goals
    dsimp (config := {proj := true, failIfUnchanged := false}) only
    by_cases c : (st.eqlevCanon == Int.ofNat level - 1) = true <;>
      simp (config := {proj := true, failIfUnchanged := false}) only [c, ite_true, ite_false]
    all_goals
      by_cases lt : code < st.canoncode[level]! <;>
        by_cases gt : st.canoncode[level]! < code <;>
        simp (config := {proj := true, failIfUnchanged := false}) only [lt, gt, ite_true, ite_false]
      all_goals
        by_cases pos : 0 < st.compCanon <;>
          first | rfl | simp (config := {proj := true, failIfUnchanged := false}) only [gt_iff_lt, pos, ite_true, ite_false] | rfl

theorem compareCodes_words (p : PolicyOther) (st : SearchState n κ) (h : p.Represents st) :
    let level := p.level.toNat
    let code := p.code.toNat
    let new := compareCodes level code st
    p.comparedFirst.toNat = new.eqlevFirst ∧
    p.comparedCanon.toInt = new.eqlevCanon ∧
    p.comparedComp.toInt = new.compCanon ∧
    p.comparedCode.toNat = new.canoncode[level]! := by
  have prevNat : (p.level - 1#32).toNat = p.level.toNat - 1 := by
    have nn := h.levelPositive
    have bound := p.level.isLt
    rw [BitVec.toNat_sub]
    change (2^32 - 1 + p.level.toNat) % 2^32 = _
    omega
  have prevInt : (p.level - 1#32).toInt = (p.level.toNat : Int) - 1 := by
    have fit := h.levelFit
    have pos := h.levelPositive
    rw [int_of_small _ (by rw [prevNat]; omega), prevNat]
    omega
  have levelInt := int_of_small p.level h.levelFit
  have firstMatch : p.matchesFirst ↔ st.eqlevFirst = p.level.toNat - 1 ∧
      p.code.toNat = st.firstcode[p.level.toNat]! := by
    simp [matchesFirst, ← BitVec.toNat_inj, prevNat, h.firstLevel, h.firstValue]
  have canonMatch : p.matchesCanon ↔ st.eqlevCanon = Int.ofNat p.level.toNat - 1 := by
    simp [matchesCanon, ← BitVec.toInt_inj, prevInt, h.canonLevel]
  have save : p.savesCode = decide (0 < p.comparedComp.toInt) := pos_of_word _
  have eqTest : p.code = p.canonValue ↔
      ¬p.code.toNat < p.canonValue.toNat ∧ ¬p.canonValue.toNat < p.code.toNat := by
    rw [← BitVec.toNat_inj]
    omega
  dsimp (config := {proj := true, failIfUnchanged := false}) only
  rw [unfold_compareCodes]
  simp (config := {proj := true, failIfUnchanged := false}) only [beq_iff_eq, ← firstMatch]
  by_cases firstEq : p.matchesFirst <;>
    first | rw [ite_eq_left firstEq] | rw [ite_eq_right firstEq]
  all_goals
    dsimp (config := {proj := true, failIfUnchanged := false}) only
    simp (config := {proj := true, failIfUnchanged := false}) only [beq_iff_eq, ← canonMatch, ← h.canonValue]
    by_cases canonEq : p.matchesCanon <;>
      by_cases lt : p.code.toNat < p.canonValue.toNat <;>
      by_cases gt : p.canonValue.toNat < p.code.toNat <;>
      simp (config := {proj := true, failIfUnchanged := false}) only [comparedFirst, comparedCanon, comparedComp, comparedCode, save, firstEq, canonEq, lt, gt,
        h.firstLevel, h.canonLevel, eqTest, and_true, and_false, not_true_eq_false, not_false_eq_true,
        ite_true, ite_false]
    all_goals
      by_cases pos : 0 < st.compCanon <;>
        simp [Array.set!_eq_setIfInBounds, h.canonBound, h.canonValue, h.comp, levelInt, pos]
    all_goals try omega

private theorem compareCodes_firsttc (p : PolicyOther) (st : SearchState n κ) :
    (compareCodes p.level.toNat p.code.toNat st).firsttc = st.firsttc := by
  rw [unfold_compareCodes]
  dsimp (config := {proj := true, failIfUnchanged := false}) only
  by_cases f : (st.eqlevFirst == p.level.toNat - 1) = true ∧
      (p.code.toNat == st.firstcode[p.level.toNat]!) = true <;>
    first | rw [ite_eq_left f] | rw [ite_eq_right f]
  all_goals
    dsimp (config := {proj := true, failIfUnchanged := false}) only
    by_cases c : (st.eqlevCanon == Int.ofNat p.level.toNat - 1) = true <;>
      simp (config := {proj := true, failIfUnchanged := false}) only [c, ite_true, ite_false]
    all_goals
      by_cases lt : p.code.toNat < st.canoncode[p.level.toNat]! <;>
        by_cases gt : st.canoncode[p.level.toNat]! < p.code.toNat <;>
        simp (config := {proj := true, failIfUnchanged := false}) only [lt, gt, ite_true, ite_false]
      all_goals
        by_cases pos : 0 < st.compCanon <;>
          simp [pos]

theorem outputHint_matches (p : PolicyOther) (st : SearchState n κ) (h : p.Represents st) :
    p.outputHint.toInt = policyHint false p.level.toNat (compareCodes p.level.toNat p.code.toNat st) := by
  obtain ⟨first, _, comp, _⟩ := compareCodes_words p st h
  have hint := compareCodes_firsttc p st
  have sign : p.comparedComp.msb = decide (p.comparedComp.toInt < 0) := by
    rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero]
  simp (config := {proj := true, failIfUnchanged := false}) only [outputHint, policyHint, Bool.false_or, beq_iff_eq, ← first, ← comp, sign,
    ← BitVec.toNat_inj, hint]
  by_cases neg : p.comparedComp.toInt < 0 <;> by_cases eq : p.comparedFirst.toNat = p.level.toNat <;>
    simp [neg, eq, h.hint, show (0 ≤ p.comparedComp.toInt) ↔ ¬p.comparedComp.toInt < 0 by omega]

end PolicyOther


/-- Source comparison, exact native return and byte updates, and the
source target-cell guard for an off-first-path node. The caller's cell
count is supplied independently, since the policy callback does not read it. -/
theorem policy_other_matches (s : MachineData) (p : PolicyOther) (st : SearchState n κ)
    (access : p.Accessible s) (input : p.Represents st)
    (numcells : Nat) (cells : numcells ≤ n) (hintRange : st.firsttc[p.level.toNat]! ≠ -2) :
    let level := p.level.toNat
    let next := compareCodes level p.code.toNat st
    PolicyAt 1 s fun t =>
      t.pc = p.returnAddress ∧
      t.data.regs.rsp = s.regs.rsp + 8 ∧
      t.data.regs.rax.toBitVec = (BitVec.ofInt 32 (policyHint false level next)).setWidth 64 ∧
      t.data.dmem = p.outputMemory s.dmem ∧
      policyRead t.data.dmem (p.base + 96#64) 4 p.comparedFirst ∧
      policyRead t.data.dmem (p.base + 124#64) 4 p.comparedComp ∧
      p.comparedFirst.toNat = next.eqlevFirst ∧ p.comparedCanon.toInt = next.eqlevCanon ∧
      p.comparedComp.toInt = next.compCanon ∧ p.comparedCode.toNat = next.canoncode[level]! ∧
      ((t.data.regs.rax.toBitVec.setWidth 32 != 4294967294#32) && numcells != n) =
        (numcells < n && (next.eqlevFirst == level || next.compCanon >= 0)) := by
  dsimp only
  have source := p.compareCodes_words st input
  have output := p.outputHint_matches st input
  have sameHint := PolicyOther.compareCodes_firsttc p st
  have chosen := policyHint_target_guard false p.level.toNat numcells
    (compareCodes p.level.toNat p.code.toNat st) cells (by simpa only [sameHint] using hintRange)
  refine eventually_weaken _ _ _ _ ?_ (policy_other s p access input.codeFit input.canonFit)
  intro t ht
  obtain ⟨pc, rax, sp, mem⟩ := ht
  obtain ⟨firstLevel, canonLevel, comp, canonCode⟩ := source
  have wordHint : p.outputHint = BitVec.ofInt 32
      (policyHint false p.level.toNat (compareCodes p.level.toNat p.code.toNat st)) := by
    rw [← output, BitVec.ofInt_toInt]
  refine ⟨pc, sp, by rw [rax, wordHint], mem, ?_, ?_, firstLevel, canonLevel, comp, canonCode, ?_⟩
  · rw [mem]
    exact access.finalFirst
  · rw [mem]
    exact access.finalComp
  · have lower : (p.outputHint.setWidth 64).setWidth 32 = p.outputHint := by simp
    have sentinel : p.outputHint = 4294967294#32 ↔
        policyHint false p.level.toNat (compareCodes p.level.toNat p.code.toNat st) = -2 := by
      rw [← output]
      exact BitVec.toInt_inj.symm
    have test : (p.outputHint == 4294967294#32) =
        (policyHint false p.level.toNat (compareCodes p.level.toNat p.code.toNat st) == -2) := by
      exact Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using sentinel)
    simp only [rax, lower, bne, test]
    simpa only [bne, beq_iff_eq, ite_false, Bool.false_eq_true] using chosen

end NautyVerified.Standalone
