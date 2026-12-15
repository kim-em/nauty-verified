import Track4.Fn.T3Refine.B2Place
import Track4.Fn.T3Refine.TrivDefs

/-!
# DN-B2 (`t3_rb2`): the dispatch, the sum and the two bucket stores

Directive indices of `t3rb2Prog`: 0 the entry (`bmax = bmin + 1`?; else `rax = bmin` and
`jmp .Ln_zero` at 4), 5 `.Lb2_go`, 8 `.Lb2_sum` (loop head, bottom-tested), 14 after the sum,
23 `.Lb2_groups`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- `movl %e?x, (mem)` of a small register value. -/
theorem b2_lo32 {x : Nat} (h : x < 2147483648) : (BitVec.setWidth 32 (BitVec.ofNat 64 x)).toInt = x := by
  rw [← BitVec.ofInt_natCast]; exact tv_lo32_val' (b2_i32 h)

theorem b2_lea1 (x : UInt64) :
    BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 1) = x.toBitVec + 1 := by
  rw [show x.toNat = x.toBitVec.toNat from rfl]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
  have h1 : BitVec.ofInt 64 0 = 0#64 := by decide
  have h2 : BitVec.ofInt 64 (Int64.toInt 1) = 1#64 := by decide
  rw [h1, h2, BitVec.add_zero]; rfl

theorem csum_nonneg (cnt : Nat → Int) (cell1 : Nat) :
    ∀ len, (∀ x < len, 0 ≤ cnt (cell1 + x)) → 0 ≤ csum cnt cell1 len
  | 0, _ => by simp [csum]
  | len + 1, h => by
    have := csum_nonneg cnt cell1 len (fun x hx => h x (by omega))
    have := h len (by omega)
    simp only [csum]; omega

variable [WellFormedLayout t3rb2Prog]

set_option maxHeartbeats 4000000 in
/-- **The entry** (0): `bmax = bmin + 1` goes on to `.Lb2_go` (5); otherwise `rax = bmin` and
the `jmp .Ln_zero` (4), as the old `.Ln_fill` (`t7_fill`). -/
theorem b2_disp (d : MachineData) (bmin bmax : Nat) (hb1 : bmin < 2 ^ 62) (hb2 : bmax < 2 ^ 62)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin) (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 bmax) :
    Eventually (step1 t3rb2Prog.toExecutable) (fun st =>
      (bmax ≠ bmin + 1 ∧ st.pc = bA 5 + -5225 ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 bmin ∧
        NcKeepB d st.data ∧ st.data.regs.r8 = d.regs.r8 ∧ st.data.dmem = d.dmem) ∨
      (bmax = bmin + 1 ∧ st.pc = bA 5 ∧ RegK [.rax] d st.data ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, bA 0⟩ := by
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  skip
  refine gen_status (q := t3rb2Prog) _ _ fun st hst => ?_
  have hz : st.zf = decide (bmax = bmin + 1) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, h11, Track4.Fn.ofNat_toNat_bv]
    rw [b2_lea1, h10, nc_succ]
    rw [cond_z64]
    simp only [decide_eq_decide]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro h; rw [h]
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases h : bmax = bmin + 1
  · simp only [decide_eq_true h, ↓reduceIte, Kraken.Effects.All]
    exact .done _ (Or.inr ⟨h, rfl, by regk, rfl, rfl, rfl⟩)
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    sym =>
    kstep 2
    tactic =>
    refine .done _ (Or.inl ⟨h, rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl⟩)
    simp only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h10]

set_option maxHeartbeats 4000000 in
/-- **The sum loop** `.Lb2_sum` (8) from `rcx = j` to 14: `rax = csum`. -/
theorem b2_sum_loop (P : TP) (s : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (hnlt : P.n < 1073741824) (hc2 : cell2 < P.n)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ s.count j ∧ s.count j ≤ P.n + 1) :
    ∀ (m j : Nat) (d : MachineData), cell2 + 1 - j = m → cell1 ≤ j → j ≤ cell2 →
      (d.dmem =⋆ Body P s fr) →
      d.regs.rcx.toBitVec = BitVec.ofNat 64 j →
      d.regs.rax.toBitVec = BitVec.ofNat 64 (csum s.count cell1 (j - cell1)).toNat →
      d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 → d.regs.r14.toBitVec = P.pcnt →
      Eventually (step1 t3rb2Prog.toExecutable) (fun st => st.pc = bA 14 ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧
        RegK [.rax, .rcx, .rdx] d st.data ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (csum s.count cell1 (cell2 + 1 - cell1)).toNat)
      ⟨d, bA 8⟩ := by
  intro m
  induction m with
  | zero => intro j d hm hj1 hj2; omega
  | succ m ih =>
    intro j d hmj hj1 hj2 hm hcx hax h9 h14
    have hjn : j < P.n := by omega
    obtain ⟨hk0, hk1⟩ := hcnt j hj1 hj2
    have hk : s.count j = (((s.count j).toNat : Nat) : Int) := by omega
    have hkI : I32 (s.count j) := ⟨by omega, by omega⟩
    generalize hkd : (s.count j).toNat = k at hk
    have hkl : k < 2147483648 := by omega
    obtain ⟨Fc, hFc⟩ := count_load hm hjn
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFc ?_
      tsimp
      rw [h14, hcx, idx_addrK 4 j (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.count j) hkI]
    simp only [hk, BitVec.ofInt_natCast]
    sym =>
    kstep 2
    tactic =>
    rename_i w1 f1 w2 f2
    have hsum : csum s.count cell1 (j + 1 - cell1) = csum s.count cell1 (j - cell1) + k := by
      rw [show j + 1 - cell1 = (j - cell1) + 1 by omega, csum, show cell1 + (j - cell1) = j by omega, hk]
    have hS0 := csum_nonneg s.count cell1 (j - cell1) (fun x hx => (hcnt (cell1 + x) (by omega) (by omega)).1)
    have hw1 : w1 = BitVec.ofNat 64 (csum s.count cell1 (j + 1 - cell1)).toNat := by
      simp (config := { zetaDelta := true }) only [w1, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, hax]
      rw [nc_add, hsum]; congr 1; omega
    have hw2 : w2 = BitVec.ofNat 64 (j + 1) := by
      simp (config := { zetaDelta := true }) only [w2, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hcx]
      exact nc_succ j
    clear_value w1 f1 w2 f2
    subst hw1 hw2
    have hi1 : j + 1 < 2 ^ 63 := by omega
    have hcx2 : cell2 < 2 ^ 63 := by omega
    sym =>
    kstep 1
    kstep 0
    tactic =>
    rename_i w st
    have hle : ((st.sf != st.of) || st.zf) = decide (((j + 1 : Nat) : Int) ≤ cell2) := by
      have := cond_le64 (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 cell2)
      rw [toInt_ofNat64 hi1, toInt_ofNat64 hcx2] at this
      rw [← this]
      simp (config := {zetaDelta := true}) only [st, w, h9, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 hi1, toInt_ofNat64 hcx2]
    clear_value st w
    sym =>
    kstep 1
    tactic =>
    by_cases hic : ((j + 1 : Nat) : Int) ≤ cell2
    · simp only [hle, decide_eq_true hic, ↓reduceIte]
      refine eventually_weaken _ _ _ _ ?_ (ih (j + 1) _ (by omega) (by omega) (by omega) hm rfl rfl h9 h14)
      rintro st ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, h4, (show RegK [.rax, .rcx, .rdx] d _ by regk).trans h5, h6⟩
    · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
      have hje : j + 1 = cell2 + 1 := by omega
      refine .done _ ⟨rfl, rfl, rfl, rfl, by regk, ?_⟩
      show BitVec.ofNat 64 (csum s.count cell1 (j + 1 - cell1)).toNat = _
      rw [hje]

end Track3.Refine.Nc
