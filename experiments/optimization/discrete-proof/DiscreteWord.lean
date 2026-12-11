import Init.Data.BitVec.Lemmas
import Lean.Elab.Tactic.Omega

namespace NautyVerified.Optimization.DiscreteWord

/-- The SHR, XOR and register-form BT at offsets 0x8e through 0x9c.
The callback supplies the word loaded at the address selected by SHR. -/
def extract (row : Nat → BitVec 64) (vertex : BitVec 32) : Bool :=
  (row (vertex >>> (6 : Nat)).toNat).getLsbD
    (((vertex ^^^ 63).setWidth 6).toNat)

private theorem xorComplement : ∀ x : BitVec 6, x ^^^ 63 = 63 - x := by decide +kernel

theorem extract_correct (row : Nat → BitVec 64) (vertex : BitVec 32) :
    extract row vertex = (row (vertex.toNat / 64)).getLsbD (63 - vertex.toNat % 64) := by
  unfold extract
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h : (vertex ^^^ 63).setWidth 6 = (vertex.setWidth 6) ^^^ 63 := by simp
  rw [h, xorComplement, BitVec.toNat_sub, BitVec.toNat_setWidth]
  congr 1
  change (64 - vertex.toNat % 64 + 63) % 64 = 63 - vertex.toNat % 64
  have := Nat.mod_lt vertex.toNat (by decide : 0 < 64)
  omega

/-- ADC uses the CF produced by BT. -/
def adc (acc : BitVec 64) (cf : Bool) : BitVec 64 := acc + acc + (BitVec.ofBool cf).setWidth 64

theorem adc_correct (acc : BitVec 64) (cf : Bool) :
    adc acc cf = acc.shiftConcat cf := by
  apply BitVec.eq_of_toNat_eq
  cases cf <;> simp [adc, BitVec.toNat_shiftConcat, BitVec.toNat_add, Nat.shiftLeft_eq] <;> omega

/-- RAX after executing the inner loop k times following XOR EAX,EAX. -/
def loop (bit : Nat → Bool) : Nat → BitVec 64
  | 0 => 0#64
  | k+1 => adc (loop bit k) (bit k)

theorem loop_correct (bit : Nat → Bool) (k i : Nat) (hi : i < 64) :
    (loop bit k).getLsbD i = if i < k then bit (k - 1 - i) else false := by
  induction k generalizing i with
  | zero => simp [loop]
  | succ k ih =>
    rw [loop, adc_correct, BitVec.getLsbD_shiftConcat]
    cases i with
    | zero => simp
    | succ i =>
      have h : i + 1 < k + 1 ↔ i < k := by omega
      have e : k - (i + 1) = k - 1 - i := by omega
      simp [hi, ih i (by omega), h, e]

/-- Shift count of NEG ECX followed by SHL r64,CL. The hardware uses
only the low six bits of CL. -/
def shiftCount (column : BitVec 32) : Nat := ((-column).setWidth 6).toNat

theorem shiftCount_correct (start k : Nat) (aligned : start % 64 = 0)
    (len : k ≤ 64) :
    shiftCount (BitVec.ofNat 32 (start + k)) = (64 - k) % 64 := by
  unfold shiftCount
  rw [BitVec.toNat_setWidth, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

/-- A boundary word jumps directly to STOSQ. A partial word executes SHL. -/
def pad (acc : BitVec 64) (finish : BitVec 32) : BitVec 64 :=
  if (finish &&& 63#32) == 0#32 then acc else acc <<< shiftCount finish

/-- Input label and graph memory may be arbitrary here. The finish column
is start+k with a word-aligned start and between one and 64 consumed bits. -/
def machineWord (row : Nat → BitVec 64) (lab : Nat → BitVec 32) (start k : Nat) :
    BitVec 64 :=
  let acc := loop (fun j => extract row (lab (start + j))) k
  let finish := BitVec.ofNat 32 (start + k)
  pad acc finish

private theorem boundary_test (col : Nat) :
    ((BitVec.ofNat 32 col) &&& 63#32) = 0#32 ↔ col % 64 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  change col % 2^32 &&& 63 = 0 ↔ _
  rw [show 63 = 2^6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Every bit of the word given to STOSQ matches nauty's MSB-first
representation of the relabelled adjacency row, with zero padding. -/
theorem machineWord_correct (row : Nat → BitVec 64) (lab : Nat → BitVec 32)
    (start k i : Nat) (aligned : start % 64 = 0) (len : 0 < k ∧ k ≤ 64)
    (hi : i < 64) :
    (machineWord row lab start k).getLsbD (63-i) =
      (if i < k then
        let v := (lab (start + i)).toNat
        (row (v / 64)).getLsbD (63 - v % 64)
       else false) := by
  unfold machineWord pad
  by_cases full : k = 64
  · subst k
    have test := (boundary_test (start + 64)).2 (by omega)
    simp only [beq_iff_eq, test, ite_true, hi, show 63 - i < 64 by omega,
      loop_correct _ _ _ (by omega : 63 - i < 64),
      show 64 - 1 - (63 - i) = i by omega, extract_correct]
  · have test : ((BitVec.ofNat 32 (start + k)) &&& 63#32) ≠ 0#32 := by
      exact fun h => (show (start+k) % 64 ≠ 0 by omega) ((boundary_test _).1 h)
    have shift : (64 - k) % 64 = 64 - k := by omega
    simp only [beq_iff_eq, test, ite_false, shiftCount_correct _ _ aligned len.2, shift,
      BitVec.getLsbD_shiftLeft]
    by_cases h : i < k
    · have a : ¬ 63 - i < 64 - k := by omega
      have b : 63 - i < 64 := by omega
      have c : 63 - i - (64 - k) < 64 := by omega
      have d : 63 - i - (64 - k) < k := by omega
      have e : k - 1 - (63 - i - (64 - k)) = i := by omega
      simp only [h, a, b, decide_true, decide_false, Bool.not_false, Bool.true_and,
        loop_correct _ _ _ c, d, e, ite_true, extract_correct]
    · have a : 63 - i < 64 - k := by omega
      simp [h, a]

/-- After INC EDX, JE goes to STOSQ on a word boundary. Otherwise JB
returns to the bit loop exactly when the updated column is below N. -/
def repeats (column n : BitVec 32) : Bool :=
  ((column &&& 63#32) != 0#32) && decide (column < n)

/-- The loop takes its back edge after each of the first k-1 iterations
and falls through to the store after iteration k. The increment is exact. -/
theorem control_correct (start n j : Nat) (aligned : start % 64 = 0)
    (before : start < n) (fits : n < 2^32)
    (step : 0 < j ∧ j ≤ min 64 (n-start)) :
    let col := BitVec.ofNat 32 (start + (j-1)) + 1#32
    col.toNat = start + j ∧
      repeats col (BitVec.ofNat 32 n) = decide (j < min 64 (n-start)) := by
  dsimp only
  have a : start + (j-1) < 2^32 := by omega
  have b : start + j < 2^32 := by omega
  have e : (BitVec.ofNat 32 (start + (j-1)) + 1#32) = BitVec.ofNat 32 (start+j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt a,
      Nat.mod_eq_of_lt b]
    change (start + (j-1) + 1) % 2^32 = start + j
    rw [show start + (j-1) + 1 = start+j by omega, Nat.mod_eq_of_lt b]
  rw [e]
  refine ⟨by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b], ?_⟩
  unfold repeats
  simp only [BitVec.lt_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt fits]
  by_cases h : j < min 64 (n-start)
  · have hc : (start+j) % 64 ≠ 0 := by omega
    have hn : start+j < n := by omega
    have clear : (BitVec.ofNat 32 (start+j) &&& 63#32) ≠ 0#32 :=
      fun z => hc ((boundary_test _).1 z)
    simp [h, hn, clear]
  · have hc : (start+j) % 64 = 0 ∨ n ≤ start+j := by omega
    rcases hc with hw | hn
    · simp [h, (boundary_test _).2 hw]
    · simp [h, show ¬ start+j < n by omega]

/-- Interpretation of the loop body from 0x88 to the operand at 0xb6.
The fuel bounds execution and returning none means the store was not reached. -/
def runBits (row : Nat → BitVec 64) (lab : Nat → BitVec 32) (n : BitVec 32) :
    Nat → BitVec 32 → BitVec 64 → Option (BitVec 32 × BitVec 64)
  | 0, _, _ => none
  | fuel+1, col, acc =>
    let nextAcc := adc acc (extract row (lab col.toNat))
    let nextCol := col + 1#32
    if repeats nextCol n then runBits row lab n fuel nextCol nextAcc
    else some (nextCol, pad nextAcc nextCol)

private theorem runBits_from (row : Nat → BitVec 64) (lab : Nat → BitVec 32)
    (start n fuel : Nat) (aligned : start % 64 = 0)
    (before : start < n) (fits : n < 2^32) (j : Nat)
    (left : j < min 64 (n-start)) (enough : min 64 (n-start) - j ≤ fuel) :
    runBits row lab (BitVec.ofNat 32 n) fuel (BitVec.ofNat 32 (start+j))
      (loop (fun i => extract row (lab (start+i))) j) =
      some (BitVec.ofNat 32 (start+min 64 (n-start)),
        machineWord row lab start (min 64 (n-start))) := by
  induction fuel generalizing j with
  | zero => omega
  | succ fuel ih =>
    have step : 0 < j+1 ∧ j+1 ≤ min 64 (n-start) := by omega
    have facts := control_correct start n (j+1) aligned before fits step
    dsimp only at facts
    rw [Nat.add_sub_cancel] at facts
    have bound : start+j < 2^32 := by omega
    have nextBound : start+(j+1) < 2^32 := by omega
    have next : (BitVec.ofNat 32 (start+j) + 1#32) = BitVec.ofNat 32 (start+(j+1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [facts.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nextBound]
    rw [runBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, facts.2, next, ← loop]
    by_cases h : j+1 < min 64 (n-start)
    · simpa only [h, decide_true, ite_true] using ih (j+1) h (by omega)
    · have eq : j+1 = min 64 (n-start) := by omega
      rw [show j.succ = min 64 (n-start) from eq]
      simp [machineWord, eq]

/-- The bounded instruction loop reaches the store at the next word boundary
or the end of the row, whichever comes first, and supplies the proved word. -/
theorem runWord_correct (row : Nat → BitVec 64) (lab : Nat → BitVec 32)
    (start n : Nat) (aligned : start % 64 = 0) (before : start < n)
    (fits : n < 2^32) :
    runBits row lab (BitVec.ofNat 32 n) 64 (BitVec.ofNat 32 start) 0#64 =
      some (BitVec.ofNat 32 (start+min 64 (n-start)),
        machineWord row lab start (min 64 (n-start))) := by
  simpa only [Nat.add_zero, Nat.sub_zero, loop] using
    runBits_from row lab start n 64 aligned before fits 0 (by omega) (by omega)

/-- Full contract of the reviewed block. Returning a pair records the
column and the RAX value immediately before STOSQ. -/
theorem storeOperand_correct (row : Nat → BitVec 64) (lab : Nat → BitVec 32)
    (start n : Nat) (aligned : start % 64 = 0) (before : start < n)
    (fits : n < 2^32) :
    ∃ word, runBits row lab (BitVec.ofNat 32 n) 64 (BitVec.ofNat 32 start) 0#64 =
      some (BitVec.ofNat 32 (start+min 64 (n-start)), word) ∧
      ∀ i < 64, word.getLsbD (63-i) =
        (if start+i < n then
          let v := (lab (start+i)).toNat
          (row (v / 64)).getLsbD (63 - v % 64)
         else false) := by
  refine ⟨_, runWord_correct row lab start n aligned before fits, ?_⟩
  intro i hi
  rw [machineWord_correct _ _ _ _ _ aligned (by omega) hi]
  simp only [show i < min 64 (n-start) ↔ start+i < n by omega]

end NautyVerified.Optimization.DiscreteWord
