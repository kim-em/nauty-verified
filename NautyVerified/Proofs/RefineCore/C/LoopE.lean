import NautyVerified.Proofs.RefineCore.C.Loop

/-!
# The main loop with the iteration's pass choice and the exit condition

`TrivialPassKE` is `TrivialPassK` that also knows the splitter is trivial
(`split1 = cellEnd …`); `wp_iterKE`, `wp_mainLoopKE` are `wp_iterK`, `wp_mainLoopK` over it,
and `wp_mainLoopKE`'s continuation also knows the loop stopped: `*numcells = n` or no
splitter is left. This is what the model's loop needs (`RefineCore.step` chooses its pass by
`split1 = split2`, and stops where `refineLoop` stops).
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (longs BitTable)
open NautyVerified.Proofs.Alloc (DynAt Keep)
open Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false


/-- The trivial-splitter pass, knowing that `split1` is a singleton cell. -/
def TrivialPassKE (xi : ExternalCalls) (f : function) (tr : statement) {n : Nat} (L : Loc)
    (ctx : Ctx n) (X : mem → RefineSt n → Prop) (K : temp_env → Prop) (W : block → Prop) : Prop :=
  ∀ {Q : Post} {le : temp_env} {m : mem} {st : RefineSt n} {aw : Nat → Lib.Integers.int64}
    {split1 : Nat}
    {m₀ : mem} {st₀ : RefineSt n},
    Mem m L ctx st aw → TmpC le L st → K le → StInv n L st → st.longcode < 32768 →
    st.numcells < n → PTree.get dense.id.split1 le = some (.Vint (ir split1)) → split1 < n →
    split1 = cellEnd st.ptn L.level split1 →
    IterStart L X m₀ st₀ split1 m st →
    (∀ le' m', DoneK K le' m' L ctx (refineTrivial ctx L.level split1 st) →
      X m' (refineTrivial ctx L.level split1 st) → Unch m m' W → Alloc.KeepA m m' →
      Q.normal E0 empty_env le' m') →
    Wp xi ge f tr Q empty_env le m

theorem TrivialPassK.toE {xi : ExternalCalls} {f : function} {tr : statement} {n : Nat} {L : Loc}
    {ctx : Ctx n} {X : mem → RefineSt n → Prop} {K : temp_env → Prop} {W : block → Prop}
    (h : TrivialPassK xi f tr L ctx X K W) : TrivialPassKE xi f tr L ctx X K W :=
  fun hm ht hk hi hc hnc hs1 hsn _ hx hQ => h hm ht hk hi hc hnc hs1 hsn hx hQ

/-- One iteration in dialect `D`, without `code`: HexGraphIso's `refineStep` for `split1`. -/
theorem wp_iterKE {D : Dialect} (hDP : D.DelP) {f : function} {tr ntr : statement} {n : Nat}
    {Q : Post} {le : temp_env} {m : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {s : Nat} {X : mem → RefineSt n → Prop}
    {K : temp_env → Prop} {W : block → Prop} (hMok : D.okM L.M)
    (hok : Ok n L) (hK : KStab K [dense.id.split2, dense.id.longcode])
    (hWa : W L.ba)
    (hT : TrivialPassKE xi f tr L ctx X K W) (hN : NontrivialPassK xi f ntr L ctx X K W)
    (hm : Mem m L ctx st aw)
    (ht : TmpC le L st) (hk : K le) (hi : StInv n L st) (hnc : st.numcells < n) (hx : X m st)
    (hps : pickSplit st.active st.hint = some s)
    (hs1 : PTree.get dense.id.split1 le = some (.Vint (ir s)))
    (hQ : ∀ le' m', DoneK K le' m' L ctx (refineStep ctx L.level s st) →
      X m' (refineStep ctx L.level s st) → Unch m m' W → Alloc.KeepA m m' →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f (stepG D tr ntr) Q empty_env le m := by
  have hsn : s < n := VSet.mem_lt (pickSplit_mem hps)
  have hnl := hok.nlt
  have hnM := hok.nM
  have hMl := hok.Mlt
  simp only [stepG]
  wp_step
  refine hDP hMok hMl hm.act ht.active (c := s) (show Exec.evalExpr ge empty_env le m
    (tv dense.id.split1) = _ from hs1) rfl (by omega) hm.bit rfl ?_
  intro m1 harr1 hu1 hk1 hp1 hg1
  have hm1 := hm.setAct hok hu1 harr1 (Set.setRep_del hm.actRep (by omega))
  have hps' := hi.ok.ptnSize
  have hlast : st.ptn[n - 1]! ≤ L.level := by have := hi.ok.ptnEnd; rwa [hps'] at this
  obtain ⟨hce1, hce2, hce3, hce4⟩ := Spec.cellEnd_spec hps' hsn hlast
  show Wp _ _ _ (.Ssequence _ _) _ _ _ _
  wp_step
  refine wp_scanEnd (by decide) (by decide) hm1.ptn (by omega) ht.ptn ht.level hok.levlt
    hi.ptnSmall hs1 hce1 hce2 hce3 hce4 ?_
  intro le2 hs2 ho2
  have ht2 : TmpC le2 L st := ht.temps fun x hx => ho2 x (by
    rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
  have hs1' : PTree.get dense.id.split1 le2 = some (.Vint (ir s)) := by
    rw [ho2 _ (by decide)]; exact hs1
  have hadd : Exec.evalExpr ge empty_env le2 m1
      (.Ebinop .Oadd (tv dense.id.split1) (tv dense.id.split2) tint) =
      some (.Vint (ir ((s + cellEnd st.ptn L.level s : Nat) : Int))) := by
    simp only [Exec.evalExpr, hs1', hs2, typeof, cop, ir_add]
    push_cast; rfl
  dsimp only
  wp_step; wp_step; wp_step
  refine wp_mash ht2.longcode hi.code hadd rfl (by omega) ?_
  let en := cellEnd st.ptn L.level s
  let st2 : RefineSt n :=
    { st with
      active := st.active.erase s
      longcode := Hex.GraphIso.Nauty.mash st.longcode (s + en) }
  have hm2 : Mem m1 L ctx st2 (Set.delW aw s) := hm1.congr rfl rfl rfl rfl
  have ht3 : TmpC (PTree.set dense.id.longcode (.Vlong (lr (Hex.GraphIso.Nauty.mash st.longcode (s + en)))) le2) L st2 :=
    (ht2.setCode _).congr rfl rfl rfl
  have hk3 : K (PTree.set dense.id.longcode (.Vlong (lr (Hex.GraphIso.Nauty.mash st.longcode (s + en)))) le2) :=
    hK _ _ hk fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      rw [temps_gso _ _ hz.2, ho2 _ hz.1]
  have hi2 : StInv n L st2 :=
    { ok := ⟨hi.ok.labSize, hi.ok.labOk, hi.ok.ptnSize, hi.ok.ptnEnd⟩
      ptnSmall := hi.ptnSmall, ncSmall := hi.ncSmall, hint := hi.hint, maxpos := hi.maxpos
      code := Nat.lt_trans (mash_lt _ _) (by decide) }
  have hs1'' : PTree.get dense.id.split1 (PTree.set dense.id.longcode
      (.Vlong (lr (Hex.GraphIso.Nauty.mash st.longcode (s + en)))) le2) = some (.Vint (ir s)) := by
    rw [temps_gso _ _ (by decide)]; exact hs1'
  have hs2'' : PTree.get dense.id.split2 (PTree.set dense.id.longcode
      (.Vlong (lr (Hex.GraphIso.Nauty.mash st.longcode (s + en)))) le2) = some (.Vint (ir en)) := by
    rw [temps_gso _ _ (by decide)]; exact hs2
  have hx2 : IterStart L X m st s m1 st2 :=
    ⟨hx, hnc, hps, rfl, hu1, hk1, hp1, hg1⟩
  have hQ' : ∀ le' m', DoneK K le' m' L ctx (refineStep ctx L.level s st) →
      X m' (refineStep ctx L.level s st) → Unch m1 m' W →
      Alloc.KeepA m1 m' → Q.normal E0 empty_env le' m' := fun le' m' hd hx' hu hk =>
    hQ le' m' hd hx' ((hu1.mono fun z hz => hz ▸ hWa).trans hu) (hk1.trans hk)
  dsimp only
  wp_step; wp_step
  apply wp_if_eval
  simp (config := {zetaDelta := true}) only [] at hs1'' hs2''
  simp only [Exec.evalExpr, hs1'', hs2'', typeof, cop]
  rw [ir_eq (a := (s : Int)) (b := (en : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases hse : s = en
  · rw [ite_eq_left (by simp [hse])]
    have : refineStep ctx L.level s st = refineTrivial ctx L.level s st2 := by
      simp only [refineStep]; rw [ite_eq_left (by simp [en, ← hse])]
    refine hT hm2 ht3 hk3 hi2 (mash_lt _ _) hnc hs1'' hsn hse hx2 fun le' m' hd hx' hu hk =>
      hQ' le' m' (by rw [this]; exact hd) (by rw [this]; exact hx') hu hk
  · rw [ite_eq_right (by simp; omega)]
    have : refineStep ctx L.level s st = refineNontrivial ctx L.level s en st2 := by
      simp only [refineStep]; rw [ite_eq_right (by simpa [en] using hse)]
    refine hN hm2 ht3 hk3 hi2 hnc hs1'' hs2'' (by omega) rfl hce2 hx2 fun le' m' hd hx' hu hk =>
      hQ' le' m' (by rw [this]; exact hd) (by rw [this]; exact hx') hu hk


/-- `wp_mainLoopK` over `TrivialPassKE`, whose continuation also knows the loop stopped. -/
theorem wp_mainLoopKE {D : Dialect} (hD : D.Sem) (hDP : D.DelP) {u0 u1 u2 u3 u4 u5 : ident}
    (hU : GuardOk [u0, u1, u2, u3, u4, u5]) {f : function} {tr ntr : statement} {n : Nat}
    {Q : Post} {le : temp_env} {m : mem} {L : Loc} {ctx : Ctx n} {st₀ : RefineSt n}
    {X : mem → RefineSt n → Prop} {K : temp_env → Prop} {W : block → Prop}
    (hMok : D.okM L.M) (hok : Ok n L)
    (hK : KStab K [u0, u1, u2, u3, u4, u5, dense.id.split1, dense.id.split2, dense.id.longcode])
    (hWa : W L.ba) (hT : TrivialPassKE xi f tr L ctx X K W)
    (hN : NontrivialPassK xi f ntr L ctx X K W) (hd : DoneK K le m L ctx st₀) (hx : X m st₀)
    (hQ : ∀ le' m', DoneK K le' m' L ctx (refineLoop ctx L.level (4 * n + 8) st₀) →
      X m' (refineLoop ctx L.level (4 * n + 8) st₀) →
      (¬ (refineLoop ctx L.level (4 * n + 8) st₀).numcells < n ∨
        pickSplit (refineLoop ctx L.level (4 * n + 8) st₀).active
          (refineLoop ctx L.level (4 * n + 8) st₀).hint = none) →
      Unch m m' W → Alloc.KeepA m m' → Q.normal E0 empty_env le' m') :
    Wp xi ge f (mainLoopG D u0 u1 u2 u3 u4 u5 tr ntr) Q empty_env le m := by
  have hKg : KStab K [u0, u1, u2, u3, u4, u5, dense.id.split1] := hK.mono fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h | h | h | h | h <;> simp [h]
  have hKi : KStab K [dense.id.split2, dense.id.longcode] := hK.mono fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h <;> simp [h]
  simp only [mainLoopG]
  refine wp_loop (I := fun F t e le' m' => t = E0 ∧ e = empty_env ∧ LoopAtK L ctx X K W st₀ m F le' m')
    (J := fun F t e le' m' => t = E0 ∧ e = empty_env ∧ ∃ G, G < F ∧ LoopAtK L ctx X K W st₀ m G le' m')
    ?_ ?_ (n := 4 * n + 8)
    ⟨rfl, rfl, st₀, hd, hx, refineFuel_lt_init st₀, rfl, Unch.refl _ _, Alloc.KeepA.refl _⟩
  · rintro F t e le' m' ⟨rfl, rfl, st, ⟨aw, hm, ht, hk, hi⟩, hxs, hF, hloop, hu, hkA⟩
    wp_step
    refine wp_guardC hD hU hMok hok hm ht hi ?_ ?_
    · intro le'' hstop ht'' ho
      simp only [E0_append]
      refine hQ le'' m' ?_ ?_ ?_ hu hkA
      · rw [hloop, refineLoop_stop ctx L.level st hstop]
        exact ⟨aw, hm, ht'', hKg _ _ hk ho, hi⟩
      · rw [hloop, refineLoop_stop ctx L.level st hstop]
        exact hxs
      · rw [hloop, refineLoop_stop ctx L.level st hstop]
        exact hstop
    · intro le'' s hnc hps ht'' hs1 ho
      simp only [E0_append]
      obtain ⟨G, rfl, hG, hloop'⟩ := refineLoop_next ctx L.level hF hnc hps
      refine wp_iterKE hDP hMok hok hKi hWa hT hN hm ht'' (hKg _ _ hk ho) hi hnc hxs hps hs1
        fun le3 m3 hd3 hx3 hu3 hk3 => ?_
      simp only [E0_append]
      exact ⟨True.intro, True.intro, G, by omega, _, hd3, hx3, hG, hloop.trans hloop', hu.trans hu3,
        hkA.trans hk3⟩
  · rintro F t e le' m' ⟨rfl, rfl, G, hG, hl⟩
    apply wp_skip
    exact ⟨G, hG, by simp, rfl, hl⟩

end NautyVerified.Proofs.Refine
