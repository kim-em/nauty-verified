import NautyVerified.Proofs.RefineCore.C.Ghost
import NautyVerified.Proofs.RefineCore.C.Frame
import NautyVerified.Proofs.RefineCore.C.Nontrivial

/-!
# One iteration of the main loop on the model, and `refine_core`'s regions

The model side of the ghost loop: `step_eq` (the model's iteration is the trivial or the
nontrivial pass on the state after `DELELEMENT` and `MASH`), `loop_succ`, `loop_stopped` and
`loop_fuel_next` (the model's loop with its own fuel follows HexGraphIso's `refineLoop`),
`lowNZ_eq` / `highNZ_eq` (the window of a word array is unique). The C side: `rcLocs`,
`refine_core`'s regions, which cover every byte the main loop writes (`rcLocs_triv`,
`rcLocs_cells`, `rcLocs_ws`, `rcLocs_scr`), and `ghost_mid`, the ghost after `DELELEMENT`.
-/

namespace NautyVerified.RefineCore

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine
open NautyVerified.RefineCells (upd PospI cvOf delElt setRep_delElt mash_lt')
open NautyVerified.Proofs.Refine.CellList (ListOk isEnd_cellEnd)

/-- The model state after `DELELEMENT(active, split1)` and `MASH(longcode, split1 + e)`. -/
abbrev midSt (s : St) (split1 e : Nat) : St :=
  { s with active := delElt s.active split1, longcode := RefineCells.mash s.longcode (split1 + e) }

/-- The model's iteration for `split1`: the trivial or the nontrivial pass on the state after
`DELELEMENT(active, split1)` and `MASH(longcode, split1 + split2)`. -/
theorem step_eq {n : Nat} {ctx : Ctx n} {level split1 : Nat} {P : Par} (G : Glob ctx level P)
    {s : St} {st : RefineSt n} (hi : Inv P level s st) (h1n : split1 < n) :
    step P split1 s =
      if split1 = cellEnd st.ptn level split1 then
        RefineCore.trivial P split1 (midSt s split1 (cellEnd st.ptn level split1))
      else RefineCore.nontrivial P split1 (cellEnd st.ptn level split1)
        (midSt s split1 (cellEnd st.ptn level split1)) := by
  have hc := hi.corr
  have hs := hi.ok.ptnSize
  have hlast : st.ptn[n - 1]! ≤ level := by have := hi.ok.ptnEnd; rwa [hs] at this
  have hlab : LabOk P.n s.lab := fun i hi' => by
    rw [G.hn] at hi' ⊢
    rw [hc.lab i hi']
    have := hi.ok.labOk i (by rw [hi.ok.labSize]; exact hi')
    omega
  have hce := isEnd_cellEnd hs hlast h1n
  have hend : RefineCells.cellEnd s.ptn P.level (P.n - split1) split1 = cellEnd st.ptn level split1 := by
    have hfu : P.n - split1 = st.ptn.size - split1 := by rw [G.hn, hs]
    rw [G.hl, hfu]
    exact RefineCells.cellEnd_eq (n := n) s.ptn st.ptn level split1
      (fun j _ hj => hc.ptn j hj) _ split1 (Nat.le_refl _) (by omega)
  have h2n : cellEnd st.ptn level split1 < n := by have := hce.size; omega
  unfold step
  rw [ite_eq_right (Classical.not_not.mpr (by rw [G.hn]; exact h1n)),
    ite_eq_right (Classical.not_not.mpr hlab)]
  dsimp only
  rw [hend, ite_eq_right (Classical.not_not.mpr (by rw [G.hn]; exact h2n))]

/-- HexGraphIso's iteration, split as the model's. -/
theorem refineStep_eq {n : Nat} (ctx : Ctx n) (level split1 : Nat) (st : RefineSt n) :
    refineStep ctx level split1 st =
      if split1 = cellEnd st.ptn level split1 then
        refineTrivial ctx level split1
          { st with active := st.active.erase split1,
                    longcode := mash st.longcode (split1 + cellEnd st.ptn level split1) }
      else refineNontrivial ctx level split1 (cellEnd st.ptn level split1)
          { st with active := st.active.erase split1,
                    longcode := mash st.longcode (split1 + cellEnd st.ptn level split1) } := by
  unfold refineStep
  simp only [beq_iff_eq]

theorem loop_succ {n : Nat} {ctx : Ctx n} {level : Nat} {P : Par} (G : Glob ctx level P)
    {s s' : St} {st : RefineSt n} (hi : Inv P level s st) (hnc : st.numcells < n) {split1 : Nat}
    (hp : pickSplit st.active st.hint = some split1) (hs : step P split1 s = some s') (F : Nat) :
    loop P (F + 1) s = loop P F s' := by
  have hc := hi.corr
  have hnc' : s.numcells < P.n := by rw [hc.numcells, G.hn]; exact_mod_cast hnc
  have hh : 0 ≤ s.hint ∧ s.hint < P.n := by
    rw [hc.hint, G.hn]; have := hi.hint; omega
  have hpick : pick P.m s.active s.hint.toNat = pickSplit st.active st.hint := by
    rw [hc.hint, Int.toNat_natCast]; exact pick_eq hc.active hi.hint
  simp only [loop]
  rw [ite_eq_left hnc', ite_eq_right (Classical.not_not.mpr hh), hpick, hp]
  simp only [hs]

theorem loop_stopped {n : Nat} {ctx : Ctx n} {level : Nat} {P : Par} (G : Glob ctx level P)
    {s : St} {st : RefineSt n} (hi : Inv P level s st)
    (h : ¬ st.numcells < n ∨ pickSplit st.active st.hint = none) {F : Nat} (hF : 0 < F) :
    loop P F s = some s := by
  obtain ⟨F, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  have hc := hi.corr
  by_cases hnc : st.numcells < n
  · have hnc' : s.numcells < P.n := by rw [hc.numcells, G.hn]; exact_mod_cast hnc
    have hh : 0 ≤ s.hint ∧ s.hint < P.n := by
      rw [hc.hint, G.hn]; have := hi.hint; omega
    have hpick : pick P.m s.active s.hint.toNat = pickSplit st.active st.hint := by
      rw [hc.hint, Int.toNat_natCast]; exact pick_eq hc.active hi.hint
    simp only [loop]
    rw [ite_eq_left hnc', ite_eq_right (Classical.not_not.mpr hh), hpick,
      h.resolve_left (Classical.not_not.mpr hnc)]
  · have hnc' : ¬ s.numcells < P.n := by rw [hc.numcells, G.hn]; exact_mod_cast hnc
    simp only [loop]
    rw [ite_eq_right hnc']

/-- One iteration on the model's fuel, along HexGraphIso's. -/
theorem loop_fuel_next {n : Nat} {ctx : Ctx n} {level : Nat} {P : Par} (G : Glob ctx level P)
    {s s' : St} {st : RefineSt n} (hi : Inv P level s st) (hnc : st.numcells < n) {split1 F : Nat}
    (hp : pickSplit st.active st.hint = some split1) (hF : refineFuel st < F)
    (hs : step P split1 s = some s') :
    ∃ F', refineFuel (refineStep ctx level split1 st) < F' ∧ loop P F s = loop P F' s' := by
  obtain ⟨F', rfl, hG, -⟩ := refineLoop_next ctx level hF hnc hp
  exact ⟨F', hG, loop_succ G hi hnc hp hs F'⟩

/-- The first nonzero word. -/
theorem lowNZ_eq (ws : Nat → BitVec 64) {M lo : Nat} (hlo : lo < M) (hnz : ws lo ≠ 0)
    (hz : ∀ j < lo, ws j = 0) : lowNZ ws M 0 = lo := by
  obtain ⟨-, -, h3, h4⟩ := lowNZ_spec ws M 0 ⟨lo, Nat.zero_le _, by omega, hnz⟩
  rcases Nat.lt_trichotomy (lowNZ ws M 0) lo with h | h | h
  · exact absurd (hz _ h) h3
  · exact h
  · exact absurd (h4 lo (Nat.zero_le _) h) hnz

/-- One past the last nonzero word. -/
theorem highNZ_eq (ws : Nat → BitVec 64) {M hi : Nat} (hhi : 0 < hi) (hle : hi ≤ M)
    (hnz : ws (hi - 1) ≠ 0) (hz : ∀ j, hi ≤ j → j < M → ws j = 0) : highNZ ws M M = hi := by
  obtain ⟨u1, u2, u3, u4⟩ := highNZ_spec ws M M (Nat.le_refl _) ⟨hi - 1, by omega, hnz⟩
  rcases Nat.lt_trichotomy (highNZ ws M M) hi with h | h | h
  · exact absurd (u4 (hi - 1) (by omega) (by omega)) hnz
  · exact h
  · exact absurd (hz _ (by omega) (by omega)) u3

end NautyVerified.RefineCore

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty
open NautyVerified.Proofs.Set (longs)

set_option linter.unusedSimpArgs false

/-! ## `refine_core`'s regions -/

/-- `refine_core`'s regions, in `RefineCore.encode`'s order: the graph (read), `lab`, `ptn`,
`*numcells`, `count`, `active`, `workset`, `bucket`, `workperm`, `posp` and the scratch
`[88, 416)` of the struct. -/
def rcLocs (n : Nat) (L : Loc) (bR : block) : List Hybrid.Footprint.Loc :=
  [⟨L.bg, L.gofs, 8 * L.M * n, false, true⟩, ⟨L.bl, L.lofs, 4 * n, true, false⟩,
   ⟨L.bp, L.pofs, 4 * n, true, false⟩, ⟨L.bn, L.nofs, 4, true, false⟩,
   ⟨L.bc, L.cofs, 4 * n, true, false⟩, ⟨L.ba, L.aofs, 8 * L.M, true, true⟩,
   ⟨L.bS, Ptrofs.zero, 8 * L.M, true, true⟩, ⟨L.bB, Ptrofs.zero, 4 * (n + 2), true, false⟩,
   ⟨L.bW, Ptrofs.zero, 4 * n, true, false⟩, ⟨L.bB, pospOfs n, 4 * n, true, false⟩,
   ⟨bR, Ptrofs.repr (ZArith.BinInt.Z.of_nat 88), 328, true, false⟩]

theorem unsigned_88 : intOfZ (Ptrofs.unsigned (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88))) = 88 := by decide

section
variable {n : Nat} {L : Loc} {bR : block}
theorem rc_lab : (⟨L.bl, L.lofs, 4 * n, true, false⟩ : Hybrid.Footprint.Loc) ∈ rcLocs n L bR :=
  .tail _ (.head _)
theorem rc_ptn : (⟨L.bp, L.pofs, 4 * n, true, false⟩ : Hybrid.Footprint.Loc) ∈ rcLocs n L bR :=
  .tail _ (.tail _ (.head _))
theorem rc_nc : (⟨L.bn, L.nofs, 4, true, false⟩ : Hybrid.Footprint.Loc) ∈ rcLocs n L bR :=
  .tail _ (.tail _ (.tail _ (.head _)))
theorem rc_cnt : (⟨L.bc, L.cofs, 4 * n, true, false⟩ : Hybrid.Footprint.Loc) ∈ rcLocs n L bR :=
  .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem rc_act : (⟨L.ba, L.aofs, 8 * L.M, true, true⟩ : Hybrid.Footprint.Loc) ∈ rcLocs n L bR :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem rc_ws : (⟨L.bS, Ptrofs.zero, 8 * L.M, true, true⟩ : Hybrid.Footprint.Loc) ∈ rcLocs n L bR :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem rc_bkt : (⟨L.bB, Ptrofs.zero, 4 * (n + 2), true, false⟩ : Hybrid.Footprint.Loc) ∈ rcLocs n L bR :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem rc_wp : (⟨L.bW, Ptrofs.zero, 4 * n, true, false⟩ : Hybrid.Footprint.Loc) ∈ rcLocs n L bR :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem rc_posp : (⟨L.bB, pospOfs n, 4 * n, true, false⟩ : Hybrid.Footprint.Loc) ∈ rcLocs n L bR :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
theorem rc_scr : (⟨bR, Ptrofs.repr (ZArith.BinInt.Z.of_nat 88), 328, true, false⟩ : Hybrid.Footprint.Loc) ∈
    rcLocs n L bR :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
end

/-- The scratch covers `[88, 416)` of `bR`. -/
theorem rcLocs_scr {n : Nat} {L : Loc} {bR : block} {z : Z} (h1 : 88 ≤ intOfZ z)
    (h2 : intOfZ z < 416) : Hybrid.Footprint.InWritten (rcLocs n L bR) bR z :=
  ⟨_, rc_scr, rfl, rfl, by show _ ≤ intOfZ z; rw [unsigned_88]; exact h1,
    by show intOfZ z < intOfZ (Ptrofs.unsigned (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88))) + ((328 : Nat) : Int)
       rw [unsigned_88]; omega⟩

/-- A region inside the struct's scratch. -/
theorem rcLocs_single {n : Nat} {L : Loc} {bR : block} {o : ptrofs} {len : Nat} {w : Bool}
    (h1 : 88 ≤ intOfZ (Ptrofs.unsigned o)) (h2 : intOfZ (Ptrofs.unsigned o) + len ≤ 416) :
    ∀ b z, Hybrid.Footprint.InWritten [⟨bR, o, len, true, w⟩] b z →
      Hybrid.Footprint.InWritten (rcLocs n L bR) b z := by
  rintro b z ⟨l, hm, -, rfl, hlo, hhi⟩
  rw [List.mem_singleton] at hm
  subst hm
  exact rcLocs_scr (by dsimp only at hlo; omega) (by dsimp only at hhi; omega)

theorem rcLocs_act {n : Nat} {L : Loc} {bR : block} :
    ∀ b z, Hybrid.Footprint.InWritten [⟨L.ba, L.aofs, 8 * L.M, true, true⟩] b z →
      Hybrid.Footprint.InWritten (rcLocs n L bR) b z := by
  rintro b z ⟨l, hm, hw, hb, hlo, hhi⟩
  rw [List.mem_singleton] at hm
  subst hm
  exact ⟨_, rc_act, hw, hb, hlo, hhi⟩

/-- `workset`'s words. -/
theorem rcLocs_ws {n : Nat} {L : Loc} {bR : block} :
    NautyVerified.Proofs.Refine.Covers (rcLocs n L bR) L.bS 0 (8 * L.M) := fun z h1 h2 =>
  ⟨_, rc_ws, rfl, rfl, by show intOfZ (Ptrofs.unsigned Ptrofs.zero) ≤ _; rw [unsigned_zero_int]; exact h1,
    by show intOfZ z < intOfZ (Ptrofs.unsigned Ptrofs.zero) + ((8 * L.M : Nat) : Int)
       rw [unsigned_zero_int]; push_cast; omega⟩

/-- `refine_trivial`'s written regions are `refine_core`'s. -/
theorem rcLocs_triv {n : Nat} {L : Loc} {bR : block} :
    ∀ b z, Hybrid.Footprint.InWritten (trivLocsAt (hintLoc bR (oT Ptrofs.zero)) L n) b z →
      Hybrid.Footprint.InWritten (rcLocs n L bR) b z := by
  rintro b z ⟨l, hl, hw, hb, h1, h2⟩
  simp only [trivLocsAt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hw
  · exact ⟨_, rc_lab, hw, hb, h1, h2⟩
  · exact ⟨_, rc_ptn, hw, hb, h1, h2⟩
  · exact ⟨_, rc_nc, hw, hb, h1, h2⟩
  · exact ⟨_, rc_cnt, hw, hb, h1, h2⟩
  · exact ⟨_, rc_act, hw, hb, h1, h2⟩
  · subst hb
    have e : intOfZ (Ptrofs.unsigned (Ptrofs.add (oT Ptrofs.zero)
        (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72)))) = 400 := by decide
    simp only [hintLoc] at h1 h2
    rw [e] at h1 h2
    exact rcLocs_scr (by omega) (by push_cast at h2; omega)
  · exact ⟨_, rc_posp, hw, hb, h1, h2⟩

/-- `refine_cells`'s written regions are `refine_core`'s. -/
theorem rcLocs_cells {n : Nat} {L : Loc} {bR : block} :
    ∀ b z, Hybrid.Footprint.InWritten (cellsLocsAt (hmLoc bR (oC Ptrofs.zero)) L n) b z →
      Hybrid.Footprint.InWritten (rcLocs n L bR) b z := by
  rintro b z ⟨l, hl, hw, hb, h1, h2⟩
  simp only [cellsLocsAt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hw
  · exact ⟨_, rc_lab, hw, hb, h1, h2⟩
  · exact ⟨_, rc_ptn, hw, hb, h1, h2⟩
  · exact ⟨_, rc_nc, hw, hb, h1, h2⟩
  · exact ⟨_, rc_cnt, hw, hb, h1, h2⟩
  · exact ⟨_, rc_act, hw, hb, h1, h2⟩
  · cases hw
  · exact ⟨_, rc_bkt, hw, hb, h1, h2⟩
  · exact ⟨_, rc_wp, hw, hb, h1, h2⟩
  · subst hb
    have e : intOfZ (Ptrofs.unsigned (Ptrofs.add (oC Ptrofs.zero)
        (Ptrofs.repr (ZArith.BinInt.Z.of_nat 92)))) = 308 := by decide
    simp only [hmLoc] at h1 h2
    rw [e] at h1 h2
    exact rcLocs_scr (by omega) (by push_cast at h2; omega)
  · exact ⟨_, rc_posp, hw, hb, h1, h2⟩

/-! ## The ghost after `DELELEMENT` -/

/-- The ghost's arrays but `workset`. -/
structure GhostR (n : Nat) (L : Loc) (s : RefineCore.St) (m : mem) : Prop where
  act : ArrayAt m .Mint64 L.ba L.ab (fun k => .Vlong (Int64.repr (zOfInt (s.active k).toNat))) L.M
  cnt : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (ir (s.count i))) n
  bkt : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (ir (s.bucket i))) (n + 2)
  wp : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (ir (s.workperm i))) n
  posp : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (ir (s.posp i))) n

theorem Ghost.toR {n : Nat} {L : Loc} {s : RefineCore.St} {st : RefineSt n} {m : mem}
    (h : Ghost n L s st m) : GhostR n L s m := ⟨h.act, h.cnt, h.bkt, h.wp, h.posp⟩

theorem GhostR.unch {n : Nat} {L : Loc} {s : RefineCore.St} {m m' : mem} {S : block → Prop}
    (h : GhostR n L s m) (hu : Unch m m' S) (ha : ¬ S L.ba) (hc : ¬ S L.bc) (hb : ¬ S L.bB)
    (hw : ¬ S L.bW) : GhostR n L s m' :=
  ⟨h.act.unch hu ha, h.cnt.unch hu hc, h.bkt.unch hu hb, h.wp.unch hu hw, h.posp.unch hu hb⟩

theorem Ghost.unch {n : Nat} {L : Loc} {s : RefineCore.St} {st : RefineSt n} {m m' : mem}
    {S : block → Prop} (h : Ghost n L s st m) (hu : Unch m m' S) (ha : ¬ S L.ba) (hc : ¬ S L.bc)
    (hb : ¬ S L.bB) (hw : ¬ S L.bW) (hS : ¬ S L.bS) : Ghost n L s st m' :=
  ⟨h.corr, h.act.unch hu ha, h.cnt.unch hu hc, h.bkt.unch hu hb, h.wp.unch hu hw,
    h.posp.unch hu hb, h.ws.unch hu hS⟩

/-- A `long` array holding the words `a`. -/
theorem arr_words {m : mem} {b : block} {base : Int} {w : Nat → Lib.Integers.int64}
    {a : Nat → BitVec 64} {M : Nat} (h : ArrayAt m .Mint64 b base (longs w) M)
    (he : ∀ k < M, a k = bv64 (w k)) :
    ArrayAt m .Mint64 b base (fun k => .Vlong (Int64.repr (zOfInt (a k).toNat))) M :=
  h.congr fun k hk => by
    simp only [longs, he k hk]
    exact congrArg val.Vlong (bv64_inj.1 (NautyVerified.Proofs.RefineCells.bv64_toNat_repr (bv64 (w k)))).symm

/-- The ghost after `DELELEMENT(active, split1)` and `MASH`: the model's state `midSt`. -/
theorem ghost_mid {n : Nat} {L : Loc} {ctx : Ctx n} {s₀ : RefineCore.St} {st₀ st : RefineSt n}
    {m₀ m : mem} {aw : Nat → Lib.Integers.int64} {split1 : Nat} (hok : Ok n L)
    (hg : Ghost n L s₀ st₀ m₀) (hi : RefineCore.Inv (parOf n L) L.level s₀ st₀)
    (hst : st = { st₀ with
      active := st₀.active.erase split1
      longcode := Hex.GraphIso.Nauty.mash st₀.longcode (split1 + cellEnd st₀.ptn L.level split1) })
    (hu : Unch m₀ m (· = L.ba)) (hm : Mem m L ctx st aw) :
    Ghost n L (RefineCore.midSt s₀ split1 (cellEnd st₀.ptn L.level split1)) st m ∧
      RefineCore.Inv (parOf n L) L.level (RefineCore.midSt s₀ split1 (cellEnd st₀.ptn L.level split1)) st := by
  subst hst
  have d := hok.distinct
  have hc := hi.corr
  have hi2 : RefineCore.Inv (parOf n L) L.level
      (RefineCore.midSt s₀ split1 (cellEnd st₀.ptn L.level split1))
      { st₀ with
        active := st₀.active.erase split1
        longcode := Hex.GraphIso.Nauty.mash st₀.longcode (split1 + cellEnd st₀.ptn L.level split1) } :=
    { corr := { hc with active := NautyVerified.RefineCells.setRep_delElt hc.active split1,
                        longcode := by simp only; rw [hc.longcode]; rfl }
      list := hi.list, posp := hi.posp, ok := ⟨hi.ok.labSize, hi.ok.labOk, hi.ok.ptnSize, hi.ok.ptnEnd⟩
      small := hi.small, hint := hi.hint, maxpos := hi.maxpos }
  refine ⟨⟨hi2.corr, arr_words hm.act fun k hk => setRep_unique hi2.corr.active hm.actRep k hk,
    hg.cnt.unch hu (blk_ne hok 4 5 (by decide) (by decide)),
    hg.bkt.unch hu (Ne.symm (blk_ne hok 5 9 (by decide) (by decide))),
    hg.wp.unch hu (Ne.symm (blk_ne hok 5 7 (by decide) (by decide))),
    hg.posp.unch hu (Ne.symm (blk_ne hok 5 9 (by decide) (by decide))),
    hg.ws.unch hu (Ne.symm (blk_ne hok 5 8 (by decide) (by decide)))⟩, hi2⟩

/-! ## The nontrivial pass on the ghost -/

/-- `refine_cells` writes nothing of `workset`. -/
theorem cellsLocs_outS {n : Nat} {L : Loc} {bN : block} {oN : ptrofs} (hok : Ok n L) (hA : L.Apart bN)
    (z : Z) : ¬ Hybrid.Footprint.InWritten (cellsLocsAt (hmLoc bN oN) L n) L.bS z := by
  rintro ⟨l, hl, hw, hb, -, -⟩
  simp only [cellsLocsAt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blk_ne hok 0 8 (by decide) (by decide) hb
  · exact blk_ne hok 1 8 (by decide) (by decide) hb
  · exact blk_ne hok 2 8 (by decide) (by decide) hb
  · exact blk_ne hok 3 8 (by decide) (by decide) hb
  · exact blk_ne hok 4 8 (by decide) (by decide) hb
  · exact blk_ne hok 5 8 (by decide) (by decide) hb
  · cases hw
  · exact blk_ne hok 8 9 (by decide) (by decide) hb.symm
  · exact blk_ne hok 7 8 (by decide) (by decide) hb
  · exact hA 8 (by decide) hb.symm
  · exact blk_ne hok 8 9 (by decide) (by decide) hb.symm

/-- `nontrivial_eq` when the callee's model fails. -/
theorem nontrivial_none {n : Nat} {L : Loc} {st st1 : RefineSt n} {aw w2 : Nat → Lib.Integers.int64}
    {split1 split2 lo w : Nat} {s : RefineCore.St} (hc : RefineCore.Corr L.M s st)
    (hact : ∀ k < L.M, s.active k = bv64 (aw k))
    (hws : ∀ k < L.M, bv64 (w2 k) = wsOf (parOf n L) split1 split2 s k)
    (hlo : lo = RefineCore.lowNZ (wsOf (parOf n L) split1 split2 s) L.M 0)
    (hw : w = RefineCore.highNZ (wsOf (parOf n L) split1 split2 s) L.M L.M - lo)
    (hlc : st1.longcode = RefineCells.mash s.longcode (split2 + 1 - split1))
    (hrun : RefineCells.run (cellsPar n L lo w w2)
      (cellsSt L st aw (fun i => ir (s.count i)) (fun i => ir (s.bucket i))
        (fun i => ir (s.workperm i)) (fun i => ir (s.posp i)) st1.longcode) = none) :
    RefineCore.nontrivial (parOf n L) split1 split2 s = none := by
  have hS : cellsSt L st aw (fun i => ir (s.count i)) (fun i => ir (s.bucket i))
      (fun i => ir (s.workperm i)) (fun i => ir (s.posp i)) st1.longcode =
      ⟨RefineCore.cutI n s.lab, RefineCore.cutI n s.ptn, RefineCore.cutI n s.count,
       RefineCore.cutI (n + 2) s.bucket, RefineCore.cutI n s.workperm,
       RefineCore.cutW L.M s.active, RefineCore.wrap32 s.numcells, RefineCore.wrap32 s.hint,
       RefineCore.wrap32 s.maxpos, RefineCells.mash s.longcode (split2 + 1 - split1),
       RefineCore.cutI n s.posp⟩ := by
    simp only [cellsSt, intAt_ints_ir, intAt_ints1_ir, (intAt_hm _ _).1, (intAt_hm _ _).2]
    rw [show NautyVerified.RefineCells.wordAt (NautyVerified.RefineCells.words (fun i => bv64 (aw i)) L.M) =
      RefineCore.cutW L.M (fun i => bv64 (aw i)) from funext (RefineCore.wordAt_words _ _)]
    rw [RefineCells.St.mk.injEq]
    refine ⟨cutI_congr fun i hi => by rw [hc.lab i hi], cutI_congr fun i hi => by rw [hc.ptn i hi],
      rfl, rfl, rfl, cutW_congr fun k hk => (hact k hk).symm, by rw [hc.numcells], by rw [hc.hint],
      by rw [hc.maxpos], hlc, rfl⟩
  rw [cellsPar_eq n L lo w w2 _ hws, hS] at hrun
  subst hw
  subst hlo
  have e1 : (parOf n L).m = L.M := rfl
  have e2 : (parOf n L).n = n := rfl
  simp only [RefineCore.nontrivial, wsOf, e1, e2] at hrun ⊢
  rw [hrun]

/-- The nontrivial pass on the ghost: a certified call of `refine_cells` on memory holding
the model state `s` (but `workset`, which holds the C's splitter set `w2` and its window
`[lo, lo + w)`, with nonzero end words) leaves memory holding the model's next state
`RefineCore.nontrivial`, which holds HexGraphIso's `refineNontrivial`. -/
theorem ghost_nontrivial {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {split1 split2 lo w : Nat} {m m' : mem} {v : val}
    {sg : Senv.t} {bN : block} {oN : ptrofs} {s : RefineCore.St}
    (hfit : intOfZ (Ptrofs.unsigned oN) + 112 < 2 ^ 64) (hok : Ok n L) (hA : L.Apart bN)
    (hm : Mem m L ctx st aw) (h12 : split1 < split2) (h2n : split2 < n) (hnc : st.numcells < n)
    (hsym : GSymm ctx)
    (hC : StructOk bN oN 14 m)
    (hf : FieldsAtB bN oN m (cellsFields L
      { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } lo w))
    (hg : GhostR n L s m) (hi : RefineCore.Inv (parOf n L) L.level s st)
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M)
    (hwsR : SetRep (fun k => bv64 (w2 k)) L.M (worksetOf n st.lab split1 split2))
    (hwin : lo + w ≤ L.M) (hw0 : 0 < w)
    (hz : ∀ j < L.M, (j < lo ∨ lo + w ≤ j) → bv64 (w2 j) = 0)
    (hlo0 : bv64 (w2 lo) ≠ 0) (hhi0 : bv64 (w2 (lo + w - 1)) ≠ 0)
    (hcert : RefineCells.Cert sg [.Vptr bN oN] m v m')
    (hag : Hybrid.Footprint.Agrees m (cellsLocsAt (hmLoc bN oN) L n) m') :
    ∃ s', RefineCore.nontrivial (parOf n L) split1 split2 s = some s' ∧
      RefineCore.Inv (parOf n L) L.level s' (refineNontrivial ctx L.level split1 split2 st) ∧
      Ghost n L s' (refineNontrivial ctx L.level split1 split2 st) m' ∧
      Mem.load .Mint32 m' bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 92)) = some (.Vint (ir s'.hint)) ∧
      Mem.load .Mint32 m' bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 96)) = some (.Vint (ir s'.maxpos)) ∧
      v = .Vlong (lr s'.longcode) := by
  have G := glob_of hok hm
  obtain ⟨s', hs', hi'⟩ := RefineCore.nontrivial_sim G hsym hi hnc h12 h2n
  have hact : ∀ k < L.M, s.active k = bv64 (aw k) := fun k hk => by
    have e := hg.act.vals_eq hm.act k hk
    simp only [longs, val.Vlong.injEq] at e
    rw [← e, NautyVerified.Proofs.RefineCells.bv64_toNat_repr]
  have hlabn : ∀ i < n, st.lab[i]! < n := fun i hi' => hi.ok.labOk i (by rw [hi.ok.labSize]; exact hi')
  obtain ⟨hwsM, -, -, -⟩ := RefineCore.workset_sim (M := L.M) (w := s.workset) hok.nM hi.corr.lab
    hlabn (Nat.le_of_lt h12) h2n
  have hws : ∀ k < L.M, bv64 (w2 k) = wsOf (parOf n L) split1 split2 s k := fun k hk => by
    rw [setRep_unique hwsR hwsM k hk]; simp only [RefineCore.cutW, ite_eq_left hk]; rfl
  have hlo : lo = RefineCore.lowNZ (wsOf (parOf n L) split1 split2 s) L.M 0 :=
    (RefineCore.lowNZ_eq _ (by omega) (by rw [← hws lo (by omega)]; exact hlo0)
      fun j hj => by rw [← hws j (by omega)]; exact hz j (by omega) (.inl hj)).symm
  have hhi : RefineCore.highNZ (wsOf (parOf n L) split1 split2 s) L.M L.M = lo + w :=
    RefineCore.highNZ_eq _ (by omega) hwin (by rw [← hws _ (by omega)]; exact hhi0)
      fun j h1 h2 => by rw [← hws j h2]; exact hz j h2 (.inr h1)
  have hw : w = RefineCore.highNZ (wsOf (parOf n L) split1 split2 s) L.M L.M - lo := by omega
  let st1 : RefineSt n := { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) }
  have hlc : st1.longcode = NautyVerified.RefineCells.mash s.longcode (split2 + 1 - split1) := by
    show Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) = _
    rw [hi.corr.longcode, show split2 + 1 - split1 = split2 - split1 + 1 by omega]; rfl
  cases hrun : RefineCells.run (cellsPar n L lo w w2)
      (cellsSt L st aw (fun i => ir (s.count i)) (fun i => ir (s.bucket i))
        (fun i => ir (s.workperm i)) (fun i => ir (s.posp i)) st1.longcode) with
  | none =>
    rw [nontrivial_none (st1 := st1) hi.corr hact hws hlo hw hlc hrun] at hs'; cases hs'
  | some c =>
  have heq := nontrivial_eq (st1 := st1) hi.corr hact hws hlo hw hlc hrun
  rw [heq] at hs'
  obtain rfl := Option.some.inj hs'
  obtain ⟨hv, -, -, -, cnt', act', bkt', wp', posp', lh, lm⟩ :=
    cells_out (st1 := st1) hfit hok hm hwin (mash_lt _ _) hC hf rfl rfl hg.cnt hg.wp hg.bkt hS
      hg.posp hrun hcert
  refine ⟨_, heq, hi', ⟨hi'.corr, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [lh, ir_wrap32], by rw [lm, ir_wrap32], hv⟩
  · exact act'.congr fun k hk => by simp only [RefineCore.cutW, ite_eq_left hk]
  · exact cnt'.congr fun i hi => by simp only [RefineCore.cutI, ite_eq_left hi, ir_wrap32]
  · exact bkt'.congr fun i hi => by simp only [RefineCore.cutI, ite_eq_left hi, ir_wrap32]
  · exact wp'.congr fun i hi => by simp only [RefineCore.cutI, ite_eq_left hi, ir_wrap32]
  · exact posp'.congr fun i hi => by simp only [RefineCore.cutI, ite_eq_left hi, ir_wrap32]
  · exact arr_words (hS.agrees hag rfl fun z _ _ => cellsLocs_outS hok hA z) fun k hk => (hws k hk).symm

end NautyVerified.Proofs.Refine
