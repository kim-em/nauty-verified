import Track4.Fn.T3Permset.Bit

/-!
# `t3_permset`: the loops and the whole routine (Tier A, any layout)

The bit loop by induction on `x` (each step clears a set bit, `xor_lt_any`), with gcc's invariant
`Permset.Inv` advanced by `inv_step_any` (any set bit: the lowest here); the word loop by
induction on the words left; then `EMPTYSET` before, and `inv_done` at the end.
-/

namespace Track3.Permset

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr words arrInt addW)
open Track4.Fn (ofNat_toNat_shr0' ofNat_toNat_bv)
open Track4.Fn.Permset (Inv inv_start inv_next inv_done xor_eq_zero_iff PDone Rest)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

section
variable [WellFormedLayout pmProg]

set_option maxHeartbeats 2000000 in
/-- `test %rax, %rax; jne .Lpm_bits`. -/
theorem tst_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n wi : Nat) (y : BitVec 64)
    (Q : MachineState → Prop) (s : MachineData) (hl : WL t R ra p1 p2 pp w1 w2 perm M n wi s)
    (hrax : s.regs.rax.toBitVec = y)
    (hne : y ≠ 0#64 → ∀ s', WL t R ra p1 p2 pp w1 w2 perm M n wi s' → s'.regs.rax.toBitVec = y →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 17⟩)
    (heq : y = 0#64 → ∀ s', WL t R ra p1 p2 pp w1 w2 perm M n wi s' →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 33⟩) :
    Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 31⟩ := by
  obtain ⟨hfx, hrdi, hr9, hr11⟩ := hl
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = y := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self, hrax]
  clear_value vt; subst hvt
  have hl : ∀ s', s'.regs.rdi = s.regs.rdi → s'.regs.r9 = s.regs.r9 →
      s'.regs.r11 = s.regs.r11 → Fx t R ra p1 p2 pp w1 (words w2) perm M n s' →
      WL t R ra p1 p2 pp w1 w2 perm M n wi s' :=
    fun s' e1 e2 e3 hf => ⟨hf, e1 ▸ hrdi, e2 ▸ hr9, e3 ▸ hr11⟩
  by_cases hw : vt = 0#64
  · have hc : (vt == BitVec.zero 64) = true := by simp [hw, BitVec.zero]
    simp only [hc]
    sym => kstep 1; tactic =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact heq hw _ (hl _ rfl rfl rfl (hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
  · have hc : (vt == BitVec.zero 64) = false := by simpa [BitVec.zero] using hw
    simp only [hc]
    sym => kstep 1; tactic =>
    simp only [Bool.not_false, ↓reduceIte]
    exact hne hw _ (hl _ rfl rfl rfl (hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
      hrax

/-- The bit loop `.Lpm_bits` over word `wi`, by induction on the bits left in `x`. -/
theorem bit_loop (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 : Nat → BitVec 64) (perm : Array Nat) (M n wi : Nat) (sv : VSet n)
    (Q : MachineState → Prop) (hs : SetRep w1 M sv) (hp : ∀ u < n, perm[u]! < n)
    (hwi : wi < M) (hM2 : M < 33554432)
    (hk : ∀ w2 s', WL t R ra p1 p2 pp w1 w2 perm M n wi s' → Inv w1 perm M wi 0#64 w2 →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 33⟩) :
    ∀ (d : Nat) (x : BitVec 64) (w2 : Nat → BitVec 64) (s : MachineData), x.toNat < d →
      WL t R ra p1 p2 pp w1 w2 perm M n wi s → s.regs.rax.toBitVec = x → x ≠ 0#64 →
      Inv w1 perm M wi x w2 →
      Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 17⟩ := by
  intro d
  induction d with
  | zero => intro x _ _ h; omega
  | succ d ih =>
  intro x w2 s hd hl hrax hx hinv
  obtain ⟨b, hb⟩ := lastBit_exists hx
  have hu := taken_lt hs hinv hwi hb.1 hb.2.1
  have hpu := hp _ hu
  have hnM : n ≤ 64 * M := hs.1
  refine lowbit_spec t R ra p1 p2 pp w1 w2 perm M n wi x b hb Q s hl hrax
    (fun s1 hl1 hrcx1 hrax1 => ?_)
  refine or_spec t R ra p1 p2 pp w1 w2 perm M n wi b hb.1 hu hpu hnM hM2 Q s1 hl1 hrcx1
    (fun s2 hl2 hrax2 => ?_)
  have hinv' := inv_step_any hinv hwi hb.1 hb.2.1
  refine tst_spec t R ra p1 p2 pp w1 _ perm M n wi (x ^^^ bitAt b) Q s2 hl2
    (by rw [hrax2]; exact hrax1) (fun hne s3 hl3 hrax3 => ?_) (fun heq s3 hl3 => ?_)
  · exact ih _ _ s3 (by have := xor_lt_any hb.1 hb.2.1; omega) hl3 hrax3 hne hinv'
  · rw [heq] at hinv'; exact hk _ s3 hl3 hinv'

/-- The word loop `.Lpm_word`, by induction on the words left; then the `ret`. -/
theorem word_loop (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (sv : VSet n)
    (hs : SetRep w1 M sv) (hp : ∀ u < n, perm[u]! < n) (hM2 : M < 33554432) :
    ∀ (d wi : Nat) (w2 : Nat → BitVec 64) (s : MachineData), M - wi = d → wi < M →
      WL t R ra p1 p2 pp w1 w2 perm M n wi s → Inv w1 perm M wi (w1 wi) w2 →
      Eventually (step1 pmProg.toExecutable) (PDone t R ra p1 p2 pp w1 sv perm M)
        ⟨s, pmProg.toExecutable.addrOf 13⟩ := by
  intro d
  induction d with
  | zero => intro wi _ _ h hwi; omega
  | succ d ih =>
  intro wi w2 s hd hwi hl hinv
  have h33 : ∀ w2' s', WL t R ra p1 p2 pp w1 w2' perm M n wi s' →
      Inv w1 perm M wi 0#64 w2' →
      Eventually (step1 pmProg.toExecutable) (PDone t R ra p1 p2 pp w1 sv perm M)
        ⟨s', pmProg.toExecutable.addrOf 33⟩ := by
    intro w2' s' hl' hinv'
    refine next_spec t R ra p1 p2 pp w1 w2' perm M n wi _ s' hl' hwi hM2
      (fun hm s'' hl'' => ih (wi + 1) w2' s'' (by omega) hm hl'' (inv_next hinv'))
      (fun he s'' hf => ?_)
    have hinvM := inv_next hinv'
    rw [he] at hinvM
    exact ret_spec t R ra p1 p2 pp w1 w2' sv perm M s'' hf (inv_done hs hp hinvM)
  refine word_spec t R ra p1 p2 pp w1 w2 perm M n wi _ s hl hwi hM2
    (fun hz s' hl' => h33 w2 s' hl' (hz ▸ hinv)) (fun hnz s' hl' hrax => ?_)
  exact bit_loop t R ra p1 p2 pp w1 perm M n wi sv _ hs hp hwi hM2 h33
    ((w1 wi).toNat + 1) (w1 wi) w2 s' (by omega) hl' hrax hnz hinv

/-- **`t3_permset`, any layout**: from the entry, returned with `set2` representing
`s.permset perm` (the `m <= 0` tail jump at index 39 is never reached). -/
theorem pm_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) {n : Nat} (sv : VSet n) (perm : Array Nat) (M : Nat)
    (hcall : SysV.Call 48 (Rest R p1 p2 pp w1 w2 perm M n) ra t)
    (hrdi : t.regs.rdi.toBitVec = p1) (hrsi : t.regs.rsi.toBitVec = p2)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (hrcx : t.regs.rcx.toBitVec = pp)
    (hs : SetRep w1 M sv) (hp : ∀ u < n, perm[u]! < n)
    (hM : 0 < M) (hM2 : M < 33554432) (hp2 : p2.toNat + 8 * M < 2 ^ 64) :
    Eventually (step1 pmProg.toExecutable) (PDone t R ra p1 p2 pp w1 sv perm M)
      ⟨t, pmProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  have hfx0 : Fx t R ra p1 p2 pp w1 (words w2) perm M n t :=
    ⟨rfl, hdf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrsi, hmem⟩
  refine entry_spec t R ra p1 p2 pp w1 _ perm M n _ hfx0 hrdx hM hM2
    (fun s hfx e1 e2 h9 h8 hdx => ?_)
  refine zero_loop t R ra p1 p2 pp w1 perm M n _ hp2 (fun vs2 s' hfx' hz e1' e2' h9' => ?_)
    M 0 _ s (by omega) hM hfx (fun _ h => absurd h (by omega)) (by simpa using hdx) h8 e1 e2 h9
  have hfz : Fx t R ra p1 p2 pp w1 (words fun _ => 0#64) perm M n s' :=
    hfx'.congr fun i hi => by rw [hz i hi]; simp [words]
  exact setup_spec t R ra p1 p2 pp w1 _ perm M n _ s' hfz (by rw [e1']; exact hrdi)
    (by rw [e2']; exact hrcx) h9' fun s'' hl =>
      word_loop t R ra p1 p2 pp w1 perm M n sv hs hp hM2 M 0 _ s'' (by omega) hM hl
        (inv_start w1 perm M)

end

end Track3.Permset
