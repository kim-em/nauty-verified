import Track4.Fn.T3Isautom.ExBit
import Track4.Fn.T3Isautom.Order
import Track4.Fn.T3Isautom.ExPure

/-!
# `t3_isautom`: the two loops, by induction on the model's fuel (Tier A)

* `bits_loop`: from `.Lia_bits` (index 25, `x ≠ 0`) or `.Lia_word` (index 41, `x = 0`) with
  Map B, following `bits P i w x fuel`; the loads of each bit step are in bounds by
  `Order.reads_in_bounds` (whichever bit is visited);
* `rows_loop`: from `.Lia_row` (index 7) with Map R, following `rows P i fuel`, to `Done`.
-/

namespace Track3.Isautom.Ex

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (CellsAt cell cellAddr)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

set_option maxRecDepth 100000

theorem bits_succ (P : Par) (i w : Nat) (x : BitVec 64) (fuel : Nat) :
    bits P i w x (fuel + 1) =
      if x = 0#64 then
        (if w + 1 = P.m then some true else bits P i (w + 1) (P.g (P.m * i + (w + 1))) fuel)
      else if maps P i (64 * w + lo x) then
        bits P i w (x &&& (x - 1#64)) fuel
      else some false := by
  rw [bits]

/-- The loop head of `bits`: `.Lex_word` (65) for `x = 0`, `.Lex_bits` (49) otherwise. -/
def hd (x : BitVec 64) : Nat := if x = 0#64 then 65 else 49

theorem maps_par (n M : Nat) (gw : Nat → BitVec 64) (perm : Array Nat) (i q : Nat) :
    maps (par n M gw perm) i q =
      (gw (M * perm[i]! + perm[q]! / 64) &&& bit perm[q]! != 0#64) := by
  simp only [maps, par, Int.toNat_natCast]
  rfl

section
variable [WellFormedLayout iaexProg]

theorem bits_loop (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat} (M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (rws : Array (VSet n))
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n)
    (hrep : ∀ v < n, SetRep (fun k => gw (M * v + k)) M rws[v]!)
    (i : Nat) (hin : i < n) (Q : MachineState → Prop) :
    ∀ fuel w x s, w < M → Sub (par n M gw perm) i w x →
      MapB t ra (IRest R n M g gw pp perm) n M g pp i perm[i]! w x s →
      bits (par n M gw perm) i w x fuel ≠ none →
      Hid (bits (par n M gw perm) i w x fuel = some true →
        ∀ s', MapR t ra (IRest R n M g gw pp perm) n M g pp (i + 1) s' →
          Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 29⟩) →
      Hid (bits (par n M gw perm) i w x fuel = some false →
        ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf (hd x)⟩ := by
  intro fuel
  induction fuel with
  | zero => intro w x s _ _ _ hne; exact absurd (by rw [bits]) hne
  | succ fuel ih =>
  intro w x s hw hsub hs hne hT hF
  have hpi : perm[i]! < n := hperm i hin
  rw [bits_succ] at hne hT hF
  by_cases hx : x = 0#64
  · simp only [hd, hx, ↓reduceIte] at hne hT hF ⊢
    refine word_spec t ra R n M g gw pp perm i perm[i]! w _ hin hw hb Q s (hx ▸ hs)
      ⟨fun hwm => ?_⟩ ⟨fun hwm hx' s'' hs'' => ?_⟩ ⟨fun hwm hx' s'' hs'' => ?_⟩
    · simp only [par, hwm, ↓reduceIte] at hT
      exact hT.out trivial
    · have hwm' : ¬ w + 1 = (par n M gw perm).m := hwm
      simp only [hwm', ↓reduceIte] at hne hT hF
      have := ih (w + 1) _ s'' (by omega) (sub_word _ _ _) hs'' hne hT hF
      have hx'' : (par n M gw perm).g ((par n M gw perm).m * i + (w + 1)) = 0#64 := hx'
      rwa [hd, if_pos hx''] at this
    · have hwm' : ¬ w + 1 = (par n M gw perm).m := hwm
      simp only [hwm', ↓reduceIte] at hne hT hF
      have := ih (w + 1) _ s'' (by omega) (sub_word _ _ _) hs'' hne hT hF
      have hx'' : ¬ (par n M gw perm).g ((par n M gw perm).m * i + (w + 1)) = 0#64 := hx'
      rwa [hd, if_neg hx''] at this
  · simp only [hd, hx, ↓reduceIte] at hne hT hF ⊢
    have hq : 64 * w + lo x < n :=
      (reads_in_bounds (par n M gw perm) (hrep i hin)
        (fun q hq => by simp only [par, Int.toNat_natCast]; exact hperm q hq)
        (by unfold Bnd at hb; exact hb.1) hin hw hsub (lo_lt hx) (getMsbD_lo hx)).1
    refine pc_spec t ra R n M g gw pp perm hb hperm i perm[i]! w x hpi hq Q s hs
      ⟨fun hc hx' s'' hs'' => ?_⟩ ⟨fun hc hx' s'' hs'' => ?_⟩ ⟨fun hc st hst => ?_⟩
    · rw [← maps_par n M gw perm] at hc
      simp only [hc, ↓reduceIte] at hne hT hF
      have := ih w _ s'' hw (sub_clear hsub hx) hs'' hne hT hF
      rwa [hd, if_pos hx'] at this
    · rw [← maps_par n M gw perm] at hc
      simp only [hc, ↓reduceIte] at hne hT hF
      have := ih w _ s'' hw (sub_clear hsub hx) hs'' hne hT hF
      rwa [hd, if_neg hx'] at this
    · rw [← maps_par n M gw perm] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hT hF
      exact hF.out trivial st hst

omit [WellFormedLayout iaexProg] in
theorem moved_par (n M : Nat) (gw : Nat → BitVec 64) (perm : Array Nat) (i : Nat) :
    moved (par n M gw perm) i = !decide (perm[i]! = i) := by
  unfold moved par
  by_cases h : perm[i]! = i
  · simp [h]
  · simp only [h, decide_false, Bool.not_false]
    simp only [bne_iff_ne, ne_eq, Int.natCast_inj]; exact h

/-- Phase 1, by induction on `rows1`'s fuel: from `.Lex_row` (29) with Map R, to phase 2
(`.Lex_p2`, 77) on `some true`, to `Done false` on `some false`. -/
theorem rows1_loop (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat} (M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (rws : Array (VSet n))
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n)
    (hrep : ∀ v < n, SetRep (fun k => gw (M * v + k)) M rws[v]!) (Q : MachineState → Prop) :
    ∀ fuel i s, i ≤ n → rows1 (par n M gw perm) i fuel ≠ none →
      Hid (rows1 (par n M gw perm) i fuel = some true → ∀ s', Fix t ra (IRest R n M g gw pp perm) s' →
        s'.regs.rdi.toBitVec = g → s'.regs.rsi.toBitVec = pp →
        s'.regs.r8.toBitVec = BitVec.ofNat 64 n → s'.regs.r9.toBitVec = BitVec.ofNat 64 M →
        Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 77⟩) →
      Hid (rows1 (par n M gw perm) i fuel = some false →
        ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) →
      MapR t ra (IRest R n M g gw pp perm) n M g pp i s →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 29⟩ := by
  intro fuel
  induction fuel with
  | zero => intro i s _ hne; exact absurd (by rw [rows1]) hne
  | succ fuel ih =>
  intro i s hi hne hT hF hs
  rw [rows1] at hne hT hF
  have K : ∀ s', i < n → perm[i]! ≠ i → MapB t ra (IRest R n M g gw pp perm) n M g pp i perm[i]!
      (i / 64) (first (par n M gw perm) i) s' →
      Eventually (step1 iaexProg.toExecutable) Q
        ⟨s', iaexProg.toExecutable.addrOf (hd (first (par n M gw perm) i))⟩ := by
    intro s' hin hfix hs'
    have hni' : ¬ (par n M gw perm).n ≤ i := by show ¬ n ≤ i; omega
    have hmv : moved (par n M gw perm) i = true := by rw [moved_par]; simp [hfix]
    simp only [hni', hmv, ↓reduceIte, Bool.true_eq_false] at hne hT hF
    have hw : i / 64 < M := by unfold Bnd at hb; omega
    have hfirst := sub_first (par n M gw perm) i
    split at hne
    · simp at hne
    · rename_i hbv
      rw [hbv] at hF
      exact bits_loop t ra R M g gw pp perm rws hb hperm hrep i hin _ _ _ _ s' hw hfirst hs'
        (by rw [hbv]; simp) ⟨fun h => by rw [hbv] at h; simp at h⟩
        ⟨fun _ st hst => hF.out rfl st hst⟩
    · rename_i hbv
      rw [hbv] at hT hF
      exact bits_loop t ra R M g gw pp perm rws hb hperm hrep i hin _ _ _ _ s' hw hfirst hs'
        (by rw [hbv]; simp) ⟨fun _ s'' hs'' => ih (i + 1) s'' (by omega) hne hT hF hs''⟩
        ⟨fun h => by rw [hbv] at h; simp at h⟩
  refine row_spec t ra R n M g gw pp perm hb hperm _ i hi s hs (fun hni s' h1 h2 h3 h4 h5 => ?_)
    (fun hin hfix s' hs' => ?_) (fun hin hfix hx s' hs' => ?_) (fun hin hfix hx s' hs' => ?_)
  · have hni' : (par n M gw perm).n ≤ i := hni
    simp only [hni', ↓reduceIte] at hT
    exact hT.out trivial s' h1 h2 h3 h4 h5
  · have hni' : ¬ (par n M gw perm).n ≤ i := by show ¬ n ≤ i; omega
    have hmv : moved (par n M gw perm) i = false := by rw [moved_par]; simp [hfix]
    simp only [hni', hmv, ↓reduceIte] at hne hT hF
    obtain ⟨hfx, hrdi, hrsi, hr8, hr9, hr12, hrbp⟩ := hs'
    exact next_spec t ra _ n M g pp i s' Q hfx hrdi hrsi hr8 hr9 hr12 hrbp
      ⟨fun s'' hs'' => ih (i + 1) s'' (by omega) hne hT hF hs''⟩
  · have := K s' hin hfix hs'; rwa [hd, if_pos hx] at this
  · have := K s' hin hfix hs'; rwa [hd, if_neg hx] at this
end

end Track3.Isautom.Ex
