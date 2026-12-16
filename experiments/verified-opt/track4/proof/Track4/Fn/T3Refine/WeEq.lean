import Track4.Fn.T3Refine.WeLoop
import Track4.Fn.T3Refine.NcLoopCell

/-!
# `t3_we` (D16-WE2): `.Lwe_eq`, the loop while the counts equal `b = count[cell1]`

`we_eq`, a copy of `pw_eq` (PwEq.lean) on `weProg` with the two-word block `we_blk`: from
`.Lwe_eq` (45) with `i = rsi` and the invariant `NcCI` at `i` with `bmin = bmax = b`, out at
`.Lwe_same` (62, all counts `b`) or at `.Lwe_diff` (84, member `i`'s count `c ≠ b` stored, `NcCI` at
`i + 1` with `min b c`, `max b c`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine.Nc (RegK)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable [WellFormedLayout weProg]

/-- The exits of `.Lwe_eq`. -/
def WeEqPost (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (b : Nat) (d : MachineData) (st : MachineState) :
    Prop :=
  RegK [.rax, .rcx, .rdx, .rsi] d st.data ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧
  ∃ cnt : Nat → Int, At t P { s0 with count := cnt } fr st.data ∧ cnt cell1 = b ∧
    ((st.pc = wA 62 ∧ NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (cell2 + 1) cnt b b) ∨
     (∃ i c : Nat, st.pc = wA 84 ∧ c ≠ b ∧ cell1 < i ∧ i ≤ cell2 ∧ c ≤ P.n + 1 ∧
        NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (i + 1) cnt (min (b : Int) c) (max (b : Int) c) ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 i ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 c))

set_option maxRecDepth 100000 in
theorem we_eq (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (b : Nat) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = false) (hw : 2 ≤ sp.wn) (hz : WeZero s0.ws sp.wlo sp.wn) (hc2 : cell2 < P.n)
    (hlab : ∀ i < P.n, 0 ≤ s0.lab i ∧ s0.lab i < P.n) (hb : b ≤ P.n + 1) :
    ∀ (m i : Nat) (cnt : Nat → Int) (d : MachineData), cell2 + 1 - i = m → cell1 < i → i ≤ cell2 →
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r i cnt b b → cnt cell1 = b →
      At t P { s0 with count := cnt } fr d → MapN P sp s0.ws fr d →
      d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 → d.regs.rsi.toBitVec = BitVec.ofNat 64 i →
      d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
      Eventually (step1 weProg.toExecutable) (WeEqPost t P sp s0 fr cell1 cell2 r b d) ⟨d, wA 45⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  intro m
  induction m with
  | zero => intro i _ _ hm _ hi; omega
  | succ m ih =>
    intro i cnt d hm hi1 hi hCI hcb ha hN h8 hsi h9
    rw [we_label 45 "L40bde3" (by decide)]
    have hin : i < P.n := by omega
    obtain ⟨hl0, hl1⟩ := hlab i hin
    have hlv : s0.lab i = ((s0.lab i).toNat : Int) := (Int.toNat_of_nonneg hl0).symm
    have hvn : (s0.lab i).toNat < P.n := by omega
    obtain ⟨hcle, hCI'⟩ := hCI.step hi hnl
    refine eventually_trans _ _ _ _ (we_blk 46 t P sp { s0 with count := cnt } fr d i (s0.lab i).toNat
      hF hS hp hw hz ha hN hin hvn hlv (Or.inr (Or.inr ⟨rfl, hsi⟩))) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc1, hax1, ha1, hk1, hro1, hdf1⟩
    simp only at hpc1 hax1 ha1 hk1 hro1 hdf1
    subst hpc1
    generalize hc : vcount P.par s0.ws sp (s0.lab i).toNat = c at hax1 ha1 hcle hCI'
    have hcb1 : (upd cnt i (c : Int)) cell1 = b := by simp only [upd]; rw [if_neg (by omega)]; exact hcb
    refine eventually_trans _ _ _ _ (we_eqtail t P { s0 with count := upd cnt i (c : Int) } fr d1 cell1 i c b
      cell2 ha1 hF (by omega) hcb1 (by omega) (by omega) hi (by omega) (hk1.v .r8 (by simp) h8)
      (hk1.v .rsi (by simp) hsi) (hk1.v .r9 (by simp) h9) (hk1.v .r14 (by simp) hN.r14) hax1) ?_
    rintro ⟨d2, pc2⟩ ⟨hor, ha2, hk2, hro2, hdf2⟩
    simp only at hor ha2 hk2 hro2 hdf2
    have hk12 : RegK [.rax, .rcx, .rdx, .rsi] d d2 :=
      (hk1.mono (by simp)).trans (hk2.mono (by simp))
    have hN2 : MapN P sp s0.ws fr d2 := Nc.RegK.mapN hk12 (by simp) hN
    rcases hor with ⟨hce, hsi2, hpc⟩ | ⟨hne, hpc, hsi2⟩
    · subst hce
      rw [Int.min_self, Int.max_self] at hCI'
      rcases hpc with ⟨hlt, hpc⟩ | ⟨hgt, hpc⟩
      · subst hpc
        refine eventually_weaken _ _ _ _ ?_ (ih (i + 1) _ d2 (by omega) (by omega) hlt hCI' hcb1 ha2 hN2
          (hk12.v .r8 (by simp) h8) hsi2 (hk12.v .r9 (by simp) h9))
        rintro st ⟨hk3, hro3, hdf3, rest⟩
        exact ⟨hk12.trans hk3, hro3.trans (hro2.trans hro1), hdf3.trans (hdf2.trans hdf1), rest⟩
      · subst hpc
        have hie : i + 1 = cell2 + 1 := by omega
        rw [hie] at hCI'
        exact .done _ ⟨hk12, hro2.trans hro1, hdf2.trans hdf1, _, ha2, hcb1, Or.inl ⟨rfl, hCI'⟩⟩
    · subst hpc
      exact .done _ ⟨hk12, hro2.trans hro1, hdf2.trans hdf1, _, ha2, hcb1,
        Or.inr ⟨i, c, rfl, hne, hi1, hi, hcle, hCI', by rw [hsi2]; exact hk1.v .rsi (by simp) hsi,
          by rw [show d2.regs.rax = d1.regs.rax from UInt64.toBitVec_inj.mp
            (by have := hk2 .rax (by simp); simpa [Reg64s.get64] using this)]; exact hax1⟩⟩

end Track3.Refine
