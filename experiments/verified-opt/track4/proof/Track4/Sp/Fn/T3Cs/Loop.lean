import Track4.Sp.Fn.T3Cs.Cell

/-!
# `t3s_cs`, part 5: the CELLSTART init composed (19 to `jmp 0x40ad0b`, any layout)

`s1_loop` (52) and `blk_loop` (29) by induction on `n - i`, to `.Lcs_nt` (69, a continuation)
or done (60, `ce_es`); `ph_loop` (72) by induction on `n - p`, to `.Lcs_pe` (105, a
continuation); `ce_loop` (25) by induction on `n - i` ties them together; `cs_cells` from 19.
-/

namespace Track4.Sp.Fn.T3Cs

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.Fn.RefineSg

section
variable [WellFormedLayout csProg]

/-- The goal of the CELLSTART init from a point `k` of `csProg`. -/
abbrev CsGoal (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q : Array Nat) (k : Nat) (s : MachineData) : Prop :=
  Eventually (step1 csProg.toExecutable)
    (CsT t P lab ptn active numcells q fun j => csProg.toExecutable.addrOf j)
    ⟨s, csProg.toExecutable.addrOf k⟩

theorem s1_loop (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q : Array Nat) (i0 : Nat)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (k69 : ∀ j, i0 ≤ j → ∀ starts V s, NT t P lab ptn active numcells V q starts j s →
      CsGoal t P lab ptn active numcells q 69 s) :
    ∀ (f i : Nat) (starts : Array Nat) (V : BV) (s : MachineData), P.n - i ≤ f → i0 ≤ i →
      i < P.n → CB t P lab ptn active numcells V q starts i 0 s →
      CsGoal t P lab ptn active numcells q 52 s := by
  intro f
  induction f with
  | zero => intro i _ _ _ hf _ hi _; omega
  | succ f ih =>
    intro i starts V s hf hi0 hi hH
    refine eventually_trans _ _ _ _ (ss1 t P lab ptn active numcells V q starts i s hF hR hH hi)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, V', hN⟩ | ⟨hpc, hi1, V', hH'⟩ | ⟨hpc, V', hS⟩
    · simp only at hpc; subst hpc
      exact k69 i hi0 starts V' d hN
    · simp only at hpc; subst hpc
      exact ih (i + 1) _ V' d (by omega) (by omega) hi1 hH'
    · simp only at hpc; subst hpc
      exact ce_es t P lab ptn active numcells V' q d hS

theorem blk_loop (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q : Array Nat) (i0 : Nat)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (k69 : ∀ j, i0 ≤ j → ∀ starts V s, NT t P lab ptn active numcells V q starts j s →
      CsGoal t P lab ptn active numcells q 69 s) :
    ∀ (f i : Nat) (starts : Array Nat) (V : BV) (s : MachineData), P.n - i ≤ f → i0 ≤ i →
      i + 4 ≤ P.n → CB t P lab ptn active numcells V q starts i 0 s →
      CsGoal t P lab ptn active numcells q 29 s := by
  intro f
  induction f with
  | zero => intro i _ _ _ hf _ hi _; omega
  | succ f ih =>
    intro i starts V s hf hi0 hb hH
    refine eventually_trans _ _ _ _ (sl0 t P lab ptn active numcells V q starts i s hF hR hH hb)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, V1, hN⟩ | ⟨hpc, V1, hH1⟩
    · simp only at hpc; subst hpc
      exact k69 _ (by omega) starts V1 d hN
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (sl1 t P lab ptn active numcells V1 q _ i d hF hR hH1 hb)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, V2, hN⟩ | ⟨hpc, V2, hH2⟩
    · simp only at hpc; subst hpc
      exact k69 _ (by omega) _ V2 d hN
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (sl2 t P lab ptn active numcells V2 q _ i d hF hR hH2 hb)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, V3, hN⟩ | ⟨hpc, V3, hH3⟩
    · simp only at hpc; subst hpc
      exact k69 _ (by omega) _ V3 d hN
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (sl3 t P lab ptn active numcells V3 q _ i d hF hR hH3 hb)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, V4, hN⟩ | ⟨hpc, V4, hH4⟩
    · simp only at hpc; subst hpc
      exact k69 _ (by omega) _ V4 d hN
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (sl_tail t P lab ptn active numcells V4 q _ i d hF hH4)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, h8, hH5⟩ | ⟨hpc, h4, hH5⟩ | ⟨hpc, hS⟩
    · simp only at hpc; subst hpc
      exact ih (i + 4) _ V4 d (by omega) (by omega) h8 hH5
    · simp only at hpc; subst hpc
      exact s1_loop t P lab ptn active numcells q i0 hF hR k69 P.n (i + 4) _ V4 d (by omega)
        (by omega) h4 hH5
    · simp only at hpc; subst hpc
      exact ce_es t P lab ptn active numcells V4 q d hS

theorem ph_loop (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q starts : Array Nat) (i : Nat)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (k105 : ∀ j, i < j → ∀ starts' V s, PE t P lab ptn active numcells V q starts' j s →
      CsGoal t P lab ptn active numcells q 105 s) :
    ∀ (g p : Nat) (V : BV) (s : MachineData), P.n - p ≤ g →
      PH t P lab ptn active numcells V q starts i p s →
      CsGoal t P lab ptn active numcells q 72 s := by
  intro g
  induction g with
  | zero => intro p V s hg hH; have := hH.pn; omega
  | succ g ih =>
    intro p V s hg hH
    have hip := hH.ip
    refine eventually_trans _ _ _ _ (sph t P lab ptn active numcells V q starts i p s hF hR hH)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, V1, hE⟩ | ⟨hpc, V1, hH1⟩ | ⟨hpc, V1, hG⟩
    · simp only at hpc; subst hpc
      exact k105 _ (by omega) _ V1 d hE
    · simp only at hpc; subst hpc
      exact ih (p + 1) V1 d (by have := hH1.pn; omega) hH1
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (pl0 t P lab ptn active numcells V1 q starts i p d hF hR hG)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, V2, hE⟩ | ⟨hpc, V2, hG2⟩
    · simp only at hpc; subst hpc
      exact k105 _ (by omega) _ V2 d hE
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (pl1 t P lab ptn active numcells V2 q starts i p d hF hR hG2)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, V3, hE⟩ | ⟨hpc, V3, hG3⟩
    · simp only at hpc; subst hpc
      exact k105 _ (by omega) _ V3 d hE
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (pl2 t P lab ptn active numcells V3 q starts i p d hF hR hG3)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, V4, hE⟩ | ⟨hpc, V4, hG4⟩
    · simp only at hpc; subst hpc
      exact k105 _ (by omega) _ V4 d hE
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (pl3 t P lab ptn active numcells V4 q starts i p d hF hR hG4)
      fun ⟨d, pc⟩ ⟨hpc, V5, hH5⟩ => ?_
    simp only at hpc; subst hpc
    exact ih (p + 4) V5 d (by have := hH5.pn; omega) hH5

theorem ce_loop (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q : Array Nat)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells) :
    ∀ (f i : Nat) (starts : Array Nat) (V : BV) (s : MachineData), P.n - i ≤ f → i < P.n →
      CB t P lab ptn active numcells V q starts i 0 s →
      CsGoal t P lab ptn active numcells q 25 s := by
  intro f
  induction f with
  | zero => intro i _ _ _ hf hi _; omega
  | succ f ih =>
    intro i starts V s hf hi hH
    have k69 : ∀ j, i ≤ j → ∀ starts V s, NT t P lab ptn active numcells V q starts j s →
        CsGoal t P lab ptn active numcells q 69 s := by
      intro j hj starts' V' s' hN
      refine eventually_trans _ _ _ _ (snt t P lab ptn active numcells V' q starts' j s' hF hR hN)
        fun ⟨d, pc⟩ ⟨hpc, V1, hH1⟩ => ?_
      simp only at hpc; subst hpc
      refine ph_loop t P lab ptn active numcells q starts' j hF hR ?_ P.n j V1 d (by omega) hH1
      intro j' hj' starts'' V2 s2 hE
      refine eventually_trans _ _ _ _ (spe t P lab ptn active numcells V2 q starts'' j' s2 hF hE)
        fun ⟨d, pc⟩ hO => ?_
      rcases hO with ⟨hpc, hj'n, hH2⟩ | hT
      · simp only at hpc; subst hpc
        exact ih j' starts'' V2 d (by omega) hj'n hH2
      · exact .done _ hT
    refine eventually_trans _ _ _ _ (ce_top t P lab ptn active numcells V q starts i s hF hH hi)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, hb, hH1⟩ | ⟨hpc, hH1⟩
    · simp only at hpc; subst hpc
      exact blk_loop t P lab ptn active numcells q i hF hR k69 P.n i starts V d (by omega)
        (Nat.le_refl _) hb hH1
    · simp only at hpc; subst hpc
      exact s1_loop t P lab ptn active numcells q i hF hR k69 P.n i starts V d (by omega)
        (Nat.le_refl _) hi hH1

/-- **The CELLSTART init, 19 to `jmp 0x40ad0b`** (62 or 110), with gcc's `S175`. -/
theorem cs_cells (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (s : MachineData) (hF : Fixed t P)
    (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hS : S145 t P lab ptn active numcells V q s) :
    CsGoal t P lab ptn active numcells q 19 s :=
  eventually_trans _ _ _ _ (ce_entry t P lab ptn active numcells V q s hF hS)
    fun ⟨d, pc⟩ ⟨hpc, hH⟩ => by
      simp only at hpc; subst hpc
      exact ce_loop t P lab ptn active numcells q hF hR P.n 0 _ V d (by omega) (by have := hF.nm.n0; omega) hH

end

end Track4.Sp.Fn.T3Cs
