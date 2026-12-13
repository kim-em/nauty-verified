import Track4.Fn.T3Isautom.Bit

/-!
# `t3_isautom`: the two loops, by induction on the model's fuel (Tier A)

* `bits_loop`: from `.Lia_bits` (index 19) with Map B, following `bits P i w x fuel`;
* `rows_loop`: from `.Lia_row` (index 7) with Map R, following `rows P i fuel`, to `Done`.
-/

namespace Track3.Isautom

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
      else if maps P i (64 * w + x.clz.toNat) then
        bits P i w (x ^^^ (1#64 <<< (63 - x.clz.toNat))) fuel
      else some false := by
  rw [bits]

theorem maps_par (n M : Nat) (gw : Nat → BitVec 64) (perm : Array Nat) (i q : Nat) :
    maps (par n M gw perm) i q =
      (gw (M * perm[i]! + perm[q]! / 64) &&& bit perm[q]! != 0#64) := by
  simp only [maps, par, Int.toNat_natCast]
  rfl

section
variable [WellFormedLayout iaProg]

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
          Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 7⟩) →
      Hid (bits (par n M gw perm) i w x fuel = some false →
        ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) →
      Eventually (step1 iaProg.toExecutable) Q ⟨s, iaProg.toExecutable.addrOf 19⟩ := by
  intro fuel
  induction fuel with
  | zero => intro w x s _ _ _ hne; exact absurd (by rw [bits]) hne
  | succ fuel ih =>
  intro w x s hw hsub hs hne hT hF
  have hpi : perm[i]! < n := hperm i hin
  rw [bits_succ] at hne hT hF
  refine head_spec t ra _ n M g pp i perm[i]! w x Q s hs ⟨fun hx s' hs' => ?_⟩
    ⟨fun hx s' hs' => ?_⟩
  · simp only [hx, ↓reduceIte] at hne hT hF
    refine word_spec t ra R n M g gw pp perm i perm[i]! w x hin hw hb Q s' hs'
      ⟨fun hwm => ?_⟩ ⟨fun hwm s'' hs'' => ?_⟩
    · simp only [par, hwm, ↓reduceIte] at hT
      exact hT.out trivial
    · have hwm' : ¬ w + 1 = (par n M gw perm).m := hwm
      simp only [hwm', ↓reduceIte] at hne hT hF
      exact ih (w + 1) _ s'' (by omega) (sub_word _ _ _) hs'' hne hT hF
  · simp only [hx, ↓reduceIte] at hne hT hF
    have hq : 64 * w + x.clz.toNat < n := idx_lt (hrep i hin) hw hsub hx
    refine bsr_spec t ra R n M g gw pp perm hb hperm i perm[i]! w x hpi hw hx hq Q s' hs'
      ⟨fun hc s'' hs'' => ?_⟩ ⟨fun hc st hst => ?_⟩
    · rw [← maps_par n M gw perm] at hc
      simp only [hc, ↓reduceIte] at hne hT hF
      exact ih w _ s'' hw (sub_clear hsub hx) hs'' hne hT hF
    · rw [← maps_par n M gw perm] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hT hF
      exact hF.out trivial st hst

theorem rows_loop (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat} (M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (rws : Array (VSet n))
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n)
    (hrep : ∀ v < n, SetRep (fun k => gw (M * v + k)) M rws[v]!) :
    ∀ fuel i s (b : Bool), i ≤ n → rows (par n M gw perm) i fuel = some b →
      MapR t ra (IRest R n M g gw pp perm) n M g pp i s →
      Eventually (step1 iaProg.toExecutable) (Done t (IRest R n M g gw pp perm) ra b)
        ⟨s, iaProg.toExecutable.addrOf 7⟩ := by
  intro fuel
  induction fuel with
  | zero => intro i s b _ h; rw [Isautom.rows] at h; exact absurd h (by simp)
  | succ fuel ih =>
  intro i s b hi hr hs
  rw [Isautom.rows] at hr
  refine row_spec t ra R n M g gw pp perm hb hperm _ i hi s hs (fun hni st hst => ?_)
    (fun hin s' hs' => ?_)
  · have hni' : (par n M gw perm).n ≤ i := hni
    simp only [hni', ↓reduceIte, Option.some.injEq] at hr
    subst hr; exact hst
  · have hni' : ¬ (par n M gw perm).n ≤ i := by show ¬ n ≤ i; omega
    simp only [hni', ↓reduceIte] at hr
    have hw : i / 64 < M := by unfold Bnd at hb; omega
    have hfirst := sub_first (par n M gw perm) i
    split at hr
    · simp at hr
    · rename_i hbv
      simp only [Option.some.injEq] at hr
      subst hr
      exact bits_loop t ra R M g gw pp perm rws hb hperm hrep i hin _ _ _ _ s' hw hfirst hs'
        (by rw [hbv]; simp) ⟨fun h => by rw [hbv] at h; simp at h⟩ ⟨fun _ st hst => hst⟩
    · rename_i hbv
      exact bits_loop t ra R M g gw pp perm rws hb hperm hrep i hin _ _ _ _ s' hw hfirst hs'
        (by rw [hbv]; simp) ⟨fun _ s'' hs'' => ih (i + 1) s'' b (by omega) hr hs''⟩
        ⟨fun h => by rw [hbv] at h; simp at h⟩

end

end Track3.Isautom
