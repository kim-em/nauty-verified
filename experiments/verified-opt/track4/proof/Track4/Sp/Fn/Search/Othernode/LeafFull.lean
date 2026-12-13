import Track4.Sp.Fn.Search.Othernode.AutoProcH
import Track4.Sp.Fn.Search.Othernode.LeafEq
import Track4.Sp.Fn.Search.Othernode.BodyOther

/-!
# `othernode0`: the leaf side at 109 (`eqlev_first ≠ level`), `OLeafSecond`

* `oleafExit_emitted`: the bad and better leaves emit nothing.
* `oleaf_full2 : OLeafSecond`: `LeafEq.oleaf_full` with its `hka` (the `autoCanon` leaf at 740)
  discharged by `oauto_canon`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search Track4.Sp.IO
open Hex.GraphIso.Nauty (VSet Leaf)
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv)

variable {n : Nat}

theorem opruneReturn_emitted (level : Nat) (st : Search n) :
    (Hex.GraphIso.Nauty.pruneReturn level st).2.emitted = st.emitted := by
  unfold Hex.GraphIso.Nauty.pruneReturn
  simp only [Id.run]
  split
  · unfold Hex.GraphIso.Nauty.pushAuto; split <;> rfl
  · rfl

/-- The bad and better leaves do not emit. -/
theorem oleafExit_emitted (leaf : Leaf) (level : Nat) (st : Search n)
    (h1 : leaf ≠ .autoFirst) (h2 : leaf ≠ .autoCanon) :
    (Hex.GraphIso.Nauty.leafExit leaf level st).2.emitted = st.emitted := by
  rw [leafExit_eq]
  have hm : (if (leaf != .internal && level > st.maxlevel) = true then { st with maxlevel := level }
      else st).emitted = st.emitted := by split <;> rfl
  generalize (if (leaf != .internal && level > st.maxlevel) = true then { st with maxlevel := level }
      else st) = st0 at hm
  cases leaf with
  | internal => exact hm
  | autoFirst => exact absurd rfl h1
  | autoCanon => exact absurd rfl h2
  | better sr => simp only [lxBody]; rw [opruneReturn_emitted]; exact hm
  | bad => simp only [lxBody]; rw [opruneReturn_emitted]; exact hm

theorem oadded_nil' (leaf : Leaf) (level : Nat) (st : Search n)
    (h1 : leaf ≠ .autoFirst) (h2 : leaf ≠ .autoCanon) :
    gensWords (added st (Hex.GraphIso.Nauty.leafExit leaf level st).2) n = [] := by
  simp only [added, oleafExit_emitted leaf level st h1 h2]
  rw [List.drop_eq_nil_of_le (by simp)]
  rfl

theorem classify_o721_auto {ctx : Hex.SparseGraph n} {level nc : Nat} {st : Search n}
    (h : st.eqlevFirst ≠ level) (hn : nc = n) (h0 : st.compCanon = 0)
    (hq : st.canonlevel ≤ level) (hz : (o721St ctx st).compCanon = 0) :
    Track4.Sp.Hx.classify ctx level nc st =
      (.autoCanon, Hex.GraphIso.Nauty.scatter (o721St ctx st).canonlab (o721St ctx st)) := by
  rw [classify_o721 ctx level nc st h hn h0 hq, if_pos hz]

/-- Under `eqlev_first ≠ level`, `classify` is never `autoFirst`. -/
theorem classify_ne_first {ctx : Hex.SparseGraph n} {level nc : Nat} {st : Search n}
    (h : st.eqlevFirst ≠ level) : (Track4.Sp.Hx.classify ctx level nc st).1 ≠ .autoFirst := by
  rw [oclassify_eq]
  have hb : ¬ (st.eqlevFirst = level) := h
  split
  · simp
  · split
    · simp
    · try rw [if_neg hb]
      rcases oclassifyCanon_cases ctx level st with ⟨h1, -⟩ | ⟨_, h1, -⟩ | h1 <;>
        rw [h1] <;> simp

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **The leaf side at 109** (`eqlev_first ≠ level`): L15's `oleaf_full2`. -/
theorem oleaf_full2 {UA : Prop} {dR : Nat} : OLeafSecond UA dR := by
  intro hDB E n S ctx chain0 level nc code O R ct s os G hED hED' hal hl hl1 hln hnc hrdi hrsi hrdx
    hnc1 hncl hec hgf hgc hci hcl hcls hfit hne hA hT hkint hK
  refine oleaf_full hDB E S ctx chain0 level nc code (OutState os.out O ⋆ R) ct s os G hED hED'
    hal hl hl1 hln hnc hrdi hrsi hrdx hnc1 hncl hec hcl hcls hfit hne hA hT hkint ?_ ?_
  · intro hi ha chain nd hnd hco htk t hR hrax hTt
    have k := hK hi chain nd hnd hco htk os t rfl
    rw [oadded_nil' _ _ _ (classify_ne_first hne) ha] at k
    simp only [decimalLines, List.flatMap_nil, List.append_nil] at k
    exact k hR hrax hTt
  · intro hn h0 hq hz b chain nd s' hA' hT'
    have e := classify_o721_auto (ctx := ctx) (nc := nc) hne hn h0 hq hz
    have hK' := hK
    unfold OLeafK at hK'
    rw [e] at hK'
    refine oauto_canon E S ctx chain0 level O R (o721St ctx ct.2.2.2) b chain nd s' os G (by omega) hED'
      hal hl hln hrdi hrdx hgf hgc hci hcl hcls hA' hT' ?_
    intro os' t hst hR hrax hTt
    exact hK' (by simp) chain nd hA'.1 hA'.2.1 hA'.2.2.1 os' t hst hR hrax hTt

end C

end Track4.Sp.Search.Othernode
