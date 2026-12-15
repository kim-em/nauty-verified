import NautyVerified.Proofs.Dispatch.Sparse.Canon
import NautyVerified.Proofs.Sparse.Refine.Final

/-!
# `refine_sg` as `dispatch_sparse`'s `refine` and `refine1`

`sparse_refine`: `refine_sg_satisfies` (`Sparse/Refine/Final.lean`) meets
`refineSpec` at `sparseRep`. The locations `Loc` of `refine_sg` are the
caller's blocks, the graph's arrays and the six scratch pairs of `sparseWork`;
`refineSgSpec`'s separation `SgSep` comes from `Sep` and `SlotsOk`, its
scratch `ScrAt` from `sparseWork` (with `HITS` as `HitsOk`). Afterwards
`SgOut` gives the outputs and `sparse_step` the `Step`.
-/

namespace NautyVerified.Proofs.Dispatch

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Alloc (DynAt Keep Slot InUse SlotsOk)
open NautyVerified.Proofs.Sparse (HitsOk MarksAt)
open NautyVerified.Proofs.Sparse.Refine (Loc refineSgSpec SgOut SgSep ScrAt scrGlobals tblGlobals
  proSet)
open Hex.GraphIso.Nauty

attribute [local instance] NautyEnv.sparse

local notation "VM1" => Sparse.Block.vmark1
local notation "VM1S" => Sparse.Block.vmark1Sz
local notation "VM2" => Sparse.Refine.Block.vmark2
local notation "VM2S" => Sparse.Refine.Block.vmark2Sz
local notation "W1" => Sparse.Block.work1
local notation "W1S" => Sparse.Block.work1Sz
local notation "W2" => Sparse.Refine.Block.work2
local notation "W2S" => Sparse.Refine.Block.work2Sz
local notation "W3" => Sparse.Refine.Block.work3
local notation "W3S" => Sparse.Refine.Block.work3Sz
local notation "W4" => Sparse.Refine.Block.work4
local notation "W4S" => Sparse.Refine.Block.work4Sz

/-- The scratch pairs in the order of `Loc.slots`. -/
def refSlots : List Slot :=
  [(W1, W1S, 4), (W2, W2S, 4), (W3, W3S, 4), (W4, W4S, 4), (VM1, VM1S, 2), (VM2, VM2S, 2)]

kernel_rfl refSlots_mem_dec :
  decide (∀ i : Fin 6, refSlots.getD i.val (W1, W1S, 4) ∈ sparseSlots) = true
kernel_rfl refSlots_ne_dec : decide (∀ i j : Fin 6, i ≠ j →
  refSlots.getD i.val (W1, W1S, 4) ≠ refSlots.getD j.val (W1, W1S, 4)) = true
kernel_rfl refGlobs_dec :
  decide (∀ y ∈ scrGlobals ++ tblGlobals, y ∈ sparseGlobs ∨ y = (NautyEnv.leftbit : block)) = true
kernel_rfl refL_dec : decide (∀ y ∈ scrGlobals ++ tblGlobals, y ∈ sparseL) = true
kernel_rfl refW_dec : decide (∀ y ∈ scrGlobals ++ [Sparse.Block.vmark1Val, Sparse.Refine.Block.vmark2Val],
  y ∈ sparseWGlobs) = true

/-- The `HITS` pair's `DynAt` agrees with `sparseWork`'s, so its contents are `HitsOk`. -/
theorem hits_at {m : mem} (hw : sparseWork m) {c : Nat} {b : block} (d : DynAt m W3 W3S 4 c b) :
    HitsOk m c b := by
  obtain ⟨c3, b3, d3, hH3⟩ := hw.2.2.2.2.1
  have e := d.same_cap d3
  by_cases hc : 0 < c
  · rw [← d.same_block d3 hc, ← e]; exact hH3
  · rw [show c = 0 by omega]; exact HitsOk.zero _ _

theorem nz {x y z : block} (h : x ≠ y) (h1 : z = x) (h2 : z = y) : False := h (h1.symm.trans h2)

theorem sparse_refine (xi : ExternalCalls) (M : Nat) :
    sparseRep.RefineFn xi M (.Vptr (sparseRep.refineAt M) Ptrofs.zero) := by
  have hat : sparseRep.refineAt M = Sparse.Refine.Block.refine := by
    unfold DispatchRep.refineAt; split <;> rfl
  refine ⟨_, by rw [hat]; simp [Genv.find_funct, Sparse.Refine.funct_refine], type_refineS,
    fun {n} G gl bg gofs bl lofs lab bp pofs ptn level bn nofs numcells bc cofs ba aofs active bk kofs =>
      ?_⟩
  refine Satisfies.of_pre fun args m ⟨hargs, hc, ⟨G', hG, hg, _⟩, _, hl, hp, hnc, ⟨cv, hcnt⟩, hact,
    hk, hok, hps, hncl, hlev, hsep, ⟨hact1, hcard⟩, hperm⟩ => ?_
  subst hG
  have hw := hc.work
  obtain ⟨c1, b1, d1⟩ := hw.1.dyn (W1, W1S, 4) (by simp [sparseSlots])
  obtain ⟨c2, b2, d2⟩ := hw.1.dyn (W2, W2S, 4) (by simp [sparseSlots])
  obtain ⟨c3, b3, d3⟩ := hw.1.dyn (W3, W3S, 4) (by simp [sparseSlots])
  obtain ⟨c4, b4, d4⟩ := hw.1.dyn (W4, W4S, 4) (by simp [sparseSlots])
  obtain ⟨mc1, mb1, s1, k1, hM1⟩ := hw.2.2.1
  obtain ⟨mc2, mb2, s2, k2, hM2⟩ := hw.2.2.2.1
  let L : Loc :=
    { bsg := bg, sofs := gofs, bv := gl.bv, vo := gl.vo, bd := gl.bd, dofs := gl.dofs, be := gl.be,
      eo := gl.eo, bl, lofs, bp, pofs, bn, nofs, bc, cofs, ba, aofs, bk, kofs, b1, c1, b2, c2, b3, c3,
      b4, c4, mb1, mc1, mb2, mc2, level, M }
  -- the caller's blocks
  have hsepL : sparseRep.Sep m ([bg, gl.bv, gl.bd, gl.be] ++ [bl, bp, bn, bc, ba, bk]) := hsep
  have hd := hsepL.distinct
  have hdA := pw_right hd
  have mA : ∀ z, z ∈ L.cblocks → z ∈ [bg, gl.bv, gl.bd, gl.be] ++ [bl, bp, bn, bc, ba, bk] :=
    fun z hz => by
      simp only [Loc.cblocks, L, List.mem_cons, List.mem_nil_iff, or_false] at hz
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
      rcases hz with h | h | h | h | h <;> simp [h]
  have mG : ∀ z, z ∈ L.gblocks → z ∈ [bg, gl.bv, gl.bd, gl.be] ++ [bl, bp, bn, bc, ba, bk] :=
    fun z hz => List.mem_append_left _ hz
  have mCG : ∀ z, z ∈ L.cblocks ++ L.gblocks →
      z ∈ [bg, gl.bv, gl.bd, gl.be] ++ [bl, bp, bn, bc, ba, bk] := fun z hz =>
    (List.mem_append.1 hz).elim (mA z) (mG z)
  have hU : ∀ z, L.scrUsed z → InUse m sparseSlots z := by
    rintro z (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨(W1, W1S, 4), by simp [sparseSlots], _, h, d1⟩
    · exact ⟨(W2, W2S, 4), by simp [sparseSlots], _, h, d2⟩
    · exact ⟨(W3, W3S, 4), by simp [sparseSlots], _, h, d3⟩
    · exact ⟨(W4, W4S, 4), by simp [sparseSlots], _, h, d4⟩
    · exact ⟨(VM1, VM1S, 2), by simp [sparseSlots], _, h, hM1.dyn⟩
    · exact ⟨(VM2, VM2S, 2), by simp [sparseSlots], _, h, hM2.dyn⟩
  have hnotG : ∀ z, z ∈ [bg, gl.bv, gl.bd, gl.be] ++ [bl, bp, bn, bc, ba, bk] →
      z ∉ scrGlobals ++ tblGlobals := fun z hz hm =>
    (of_decide_eq_true refGlobs_dec z hm).elim (hsepL.notGlobs z hz) (hsepL.notTab z hz).2.2
  have hsl : ∀ i < 6, (refSlots.getD i (W1, W1S, 4)).At m (L.slots.getD i (0, L.b1)).1
      (L.slots.getD i (0, L.b1)).2 := fun i hi => by
    match i, hi with
    | 0, _ => exact d1
    | 1, _ => exact d2
    | 2, _ => exact d3
    | 3, _ => exact d4
    | 4, _ => exact hM1.dyn
    | 5, _ => exact hM2.dyn
  have hSep : SgSep _ m L :=
    { cdistinct := hdA.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ .slnil))))))
      cg := fun x hx y hy e => by
        have hx' : x ∈ [bl, bp, bn, bc, ba, bk] := by
          simp only [Loc.cblocks, L, List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with h | h | h | h | h <;> simp [h]
        exact pw_ab hd hy hx' e.symm
      gdistinct := (List.pairwise_append.1 hd).1.sublist (.cons _ (.refl _))
      valid := fun z hz => hsepL.valid z (mCG z hz)
      glob := fun z hz => hnotG z (mCG z hz)
      scrValid := fun z hz => ⟨fun hm => hsepL.notWork z (mCG z hm) (hU z hz),
        fun hm => hw.1.notin z (hU z hz) (of_decide_eq_true refL_dec z hm)⟩
      scrDistinct := fun i hi j hj hij hci hcj e =>
        of_decide_eq_true refSlots_ne_dec ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h))
          (hw.1.sep _ (of_decide_eq_true refSlots_mem_dec ⟨i, hi⟩) _
            (of_decide_eq_true refSlots_mem_dec ⟨j, hj⟩) _ _ _ hci hcj (hsl i hi) (e ▸ hsl j hj))
      n0 := hc.n0, nlt := hc.nlt, nM := hc.nM, M1 := hc.M1, Mlt := hc.Mlt, levlt := hlev }
  have hptnSz : ptn.size = n := hok.ptnSize
  have hend : ptn[n - 1]! ≤ level := by have := hok.ptnEnd; simp only [hptnSz] at this; exact this
  refine ⟨_, Satisfies.grow (Sparse.Refine.refine_sg_satisfies G' L lab ptn active numcells),
    ⟨hargs, hSep, hg, hl, hp, hnc, hact, hk, ⟨d1, d2, d3, d4, hits_at hw d3,
      hw.2.2.2.2.2.1.1.at d1, hw.2.2.2.2.2.1.2.1.at d2, hw.2.2.2.2.2.1.2.2.at d4, ⟨_, _, hM1⟩, ⟨_, _, hM2⟩⟩,
      hc.tables, hc.etables.left, hw.2.2.2.2.2.2.1, hperm, hptnSz, hend, hps, hncl, hact1, hcard⟩, ?_⟩
  rintro t v m' ⟨⟨rfl, hlab', hptn', hnc', hact', hk', ⟨c1', b1', c2', b2', c3', b3', c4', b4', mc1',
    mb1', mc2', mb2', hscr', hok', hn1, hn2, hn3, hn4, hn5, hn6, e1, e2, e3, e4, e5, e6⟩, hu, hkp,
    hv, hsg'⟩, -⟩
  have hbcW : ¬ (bc ∈ L.cblocks ∨ proSet L m bc) := by
    have hbc : bc ∈ [bg, gl.bv, gl.bd, gl.be] ++ [bl, bp, bn, bc, ba, bk] := by simp
    rintro (h | h | h | h | h | h)
    · have := hdA
      simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true] at this
      simp only [Loc.cblocks, L, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with h | h | h | h | h
      · exact this.1.2.2.1 h.symm
      · exact this.2.1.2.1 h.symm
      · exact this.2.2.1.1 h.symm
      · exact this.2.2.2.1.1 h
      · exact this.2.2.2.1.2 h
    · exact hnotG bc hbc (List.mem_append_left _ h)
    · exact hsepL.notGlobs bc hbc (h ▸ by decide)
    · exact hsepL.notGlobs bc hbc (h ▸ by decide)
    · exact hsepL.notWork bc hbc (hU bc h)
    · exact h (hsepL.valid bc hbc)
  obtain ⟨st1', mk1', hM1'⟩ := hscr'.k1
  obtain ⟨st2', mk2', hM2'⟩ := hscr'.k2
  have hout : ∀ z, z ∈ [bl, bp, bn, bc, ba, bk] → Mem.valid_block m z →
      z ∉ sparseWGlobs ∧ ¬ InUse m sparseSlots z := fun z hz _ =>
    sep_out hsepL (List.mem_append_right _ hz)
  have hW : ∀ z, (z ∈ L.cblocks ∨ proSet L m z) → z ∈ sparseWGlobs ∨ InUse m sparseSlots z ∨
      ¬ Mem.valid_block m z ∨ z ∈ [bl, bp, bn, bc, ba, bk] := by
    rintro z (h | h | h | h | h | h)
    · refine .inr (.inr (.inr ?_))
      simp only [Loc.cblocks, L, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with h | h | h | h | h <;> simp [h]
    · exact .inl (of_decide_eq_true refW_dec z (List.mem_append_left _ h))
    · exact .inl (h ▸ by decide)
    · exact .inl (h ▸ by decide)
    · exact .inr (.inl (hU z h))
    · exact .inr (.inr (.inl h))
  have hnbW : ¬ (Sparse.Refine.Block.nvBcsgArg ∈ L.cblocks ∨ proSet L m Sparse.Refine.Block.nvBcsgArg) := by
    have hL := wglobs_L (z := Sparse.Refine.Block.nvBcsgArg) (by decide)
    rintro (h | h | h | h | h | h)
    · simp only [Loc.cblocks, L, List.mem_cons, List.mem_nil_iff, or_false] at h
      have hz : Sparse.Refine.Block.nvBcsgArg ∈ [bl, bp, bn, bc, ba, bk] := by
        rcases h with h | h | h | h | h <;> simp [h]
      exact (hout _ hz (hw.2.1 _ hL)).1 (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hw.1.notin _ (hU _ h) hL
    · exact h (hw.2.1 _ hL)
  have hniW : ¬ (Sparse.Isautom.Block.nvIasgArg ∈ L.cblocks ∨ proSet L m Sparse.Isautom.Block.nvIasgArg) := by
    have hL := wglobs_L (z := Sparse.Isautom.Block.nvIasgArg) (by decide)
    rintro (h | h | h | h | h | h)
    · simp only [Loc.cblocks, L, List.mem_cons, List.mem_nil_iff, or_false] at h
      have hz : Sparse.Isautom.Block.nvIasgArg ∈ [bl, bp, bn, bc, ba, bk] := by
        rcases h with h | h | h | h | h <;> simp [h]
      exact (hout _ hz (hw.2.1 _ hL)).1 (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hw.1.notin _ (hU _ h) hL
    · exact h (hw.2.1 _ hL)
  have cp : ∀ {c : Nat}, n ≤ c → 0 < c := fun h => by have := hc.n0; omega
  refine ⟨rfl, hlab', hptn', hnc', ⟨cv, hcnt.unch hu hbcW⟩, hact', hk', sparse_step hw hv hu
    sparseWGlobs sparseSlots (fun _ h => h) (fun _ h => h) (fun q hq hn => absurd hq hn) hW hout
    ?_ ?_ ⟨_, _, _, _, hM1'⟩ ⟨_, _, _, _, hM2'⟩ ⟨c3', b3', hscr'.d3, hscr'.w3⟩
    ⟨⟨c1', b1', hscr'.d1, hscr'.i1⟩, ⟨c2', b2', hscr'.d2, hscr'.i2⟩, ⟨c4', b4', hscr'.d4, hscr'.i4⟩⟩
    ?_ (.inr hsg') (.inr fun o ho => (Keep.unch hu hnbW).perm o _ (hw.2.2.2.2.2.2.2.1 o ho))
    (.inr fun o ho => (Keep.unch hu hniW).perm o _ (hw.2.2.2.2.2.2.2.2 o ho))⟩
  · intro p hp
    simp only [sparseSlots, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, _, _, _, hM1.dyn, hM1'.dyn, e5⟩
    · exact ⟨_, _, _, _, hM2.dyn, hM2'.dyn, e6⟩
    · exact ⟨_, _, _, _, d1, hscr'.d1, e1⟩
    · exact ⟨_, _, _, _, d2, hscr'.d2, e2⟩
    · exact ⟨_, _, _, _, d3, hscr'.d3, e3⟩
    · exact ⟨_, _, _, _, d4, hscr'.d4, e4⟩
  · intro p hp q hq c c' z hc0 hc0' dp dq _
    have hwd := hok'.wdistinct
    simp only [sparseSlots, List.mem_cons, List.mem_nil_iff, or_false] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (exfalso
         first
           | have ep := hM1'.dyn.same_block dp (cp hn5) | have ep := hM2'.dyn.same_block dp (cp hn6)
           | have ep := hscr'.d1.same_block dp (cp hn1) | have ep := hscr'.d2.same_block dp (cp hn2)
           | have ep := hscr'.d3.same_block dp (cp hn3) | have ep := hscr'.d4.same_block dp (cp hn4)
         first
           | have eq := hM1'.dyn.same_block dq (cp hn5) | have eq := hM2'.dyn.same_block dq (cp hn6)
           | have eq := hscr'.d1.same_block dq (cp hn1) | have eq := hscr'.d2.same_block dq (cp hn2)
           | have eq := hscr'.d3.same_block dq (cp hn3) | have eq := hscr'.d4.same_block dq (cp hn4)
         rw [ep] at eq
         simp only [Loc.withScr] at eq
         simp [Loc.wblocks, Loc.withScr, eq] at hwd)
  · intro z hz hzv
    by_cases hzc : z = bc
    · subst hzc; exact Keep.unch hu hbcW
    · refine hkp z ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      simp only [Loc.cblocks, L, List.mem_cons, List.mem_nil_iff, or_false]
      rcases hz with h | h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact absurd h hzc
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))

end NautyVerified.Proofs.Dispatch
