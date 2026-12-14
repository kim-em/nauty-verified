import NautyVerified.Proofs.Refine.Step
import NautyVerified.Proofs.Refine.TrivFoot

/-!
# `refine`'s loop machinery without the `code` temporary

`refine_core` has no `code` temporary (it returns the code), so `Tmp` (whose `code` field
holds `refine`'s argument `code`) cannot hold in it. `TmpC` is `Tmp` without `code`
(`Tmp.toC`, `TmpC.toTmp`). The generic guard, iteration and main loop are restated here
over `TmpC` and a predicate `K` on the other temporaries that each step keeps (`KStab`:
`K` survives any change to the listed temporaries only), and over a frame `W` of written
blocks: `wp_guardC`, `wp_iterK`, `wp_mainLoopK`, with the passes `TrivialPassK`,
`NontrivialPassK` and the loop invariant `X` kept by `XOkP` (which also sees that
`DELELEMENT` keeps `active`'s bytes plain, `Dialect.DelP`). `refine`'s versions
(`wp_guardG`, `wp_iterG`, `wp_mainLoopG`) are unchanged.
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

variable {xi : ExternalCalls}

/-- `Tmp` without `code`: the temporaries hold `refine`'s other arguments and `st`'s scalars. -/
structure TmpC {n : Nat} (le : temp_env) (L : Loc) (st : RefineSt n) : Prop where
  g : PTree.get dense.id.g le = some (.Vptr L.bg L.gofs)
  lab : PTree.get dense.id.lab le = some (.Vptr L.bl L.lofs)
  ptn : PTree.get dense.id.ptn le = some (.Vptr L.bp L.pofs)
  level : PTree.get dense.id.level le = some (.Vint (ir L.level))
  numcells : PTree.get dense.id.numcells le = some (.Vptr L.bn L.nofs)
  count : PTree.get dense.id.count le = some (.Vptr L.bc L.cofs)
  active : PTree.get dense.id.active le = some (.Vptr L.ba L.aofs)
  m : PTree.get dense.id.m le = some (.Vint (ir L.M))
  n : PTree.get dense.id.n le = some (.Vint (ir n))
  longcode : PTree.get dense.id.longcode le = some (.Vlong (lr st.longcode))
  hint : PTree.get dense.id.hint le = some (.Vint (ir st.hint))
  maxpos : PTree.get dense.id.maxpos le = some (.Vint (ir st.maxpos))

section
variable {n : Nat} {le le' : temp_env} {L : Loc} {st st' : RefineSt n}

theorem Tmp.toC (h : Tmp le L st) : TmpC le L st :=
  ⟨h.g, h.lab, h.ptn, h.level, h.numcells, h.count, h.active, h.m, h.n, h.longcode, h.hint, h.maxpos⟩

theorem TmpC.toTmp (h : TmpC le L st)
    (hc : PTree.get dense.id.code le = some (.Vptr L.bk L.kofs)) : Tmp le L st :=
  ⟨h.g, h.lab, h.ptn, h.level, h.numcells, h.count, h.active, hc, h.m, h.n, h.longcode, h.hint,
    h.maxpos⟩

theorem TmpC.temps (h : TmpC le L st)
    (hle : ∀ x, x ∈ args ∨ x = dense.id.longcode ∨ x = dense.id.hint ∨ x = dense.id.maxpos →
      PTree.get x le' = PTree.get x le) : TmpC le' L st where
  g := by rw [hle _ (.inl (by simp [args]))]; exact h.g
  lab := by rw [hle _ (.inl (by simp [args]))]; exact h.lab
  ptn := by rw [hle _ (.inl (by simp [args]))]; exact h.ptn
  level := by rw [hle _ (.inl (by simp [args]))]; exact h.level
  numcells := by rw [hle _ (.inl (by simp [args]))]; exact h.numcells
  count := by rw [hle _ (.inl (by simp [args]))]; exact h.count
  active := by rw [hle _ (.inl (by simp [args]))]; exact h.active
  m := by rw [hle _ (.inl (by simp [args]))]; exact h.m
  n := by rw [hle _ (.inl (by simp [args]))]; exact h.n
  longcode := by rw [hle _ (.inr (.inl rfl))]; exact h.longcode
  hint := by rw [hle _ (.inr (.inr (.inl rfl)))]; exact h.hint
  maxpos := by rw [hle _ (.inr (.inr (.inr rfl)))]; exact h.maxpos

theorem TmpC.set (h : TmpC le L st) {x : Common.AST.ident} (v : val)
    (hx : x ∉ args ∧ x ≠ dense.id.longcode ∧ x ≠ dense.id.hint ∧ x ≠ dense.id.maxpos) :
    TmpC (PTree.set x v le) L st :=
  h.temps fun y hy => by
    apply temps_gso
    rintro rfl
    rcases hy with hy | hy | hy | hy
    · exact hx.1 hy
    · exact hx.2.1 hy
    · exact hx.2.2.1 hy
    · exact hx.2.2.2 hy

theorem TmpC.away (h : TmpC le L st) (T : List Common.AST.ident)
    (hT : ∀ x ∈ args ++ [dense.id.longcode, dense.id.hint, dense.id.maxpos], x ∉ T)
    (hle : ∀ z, z ∉ T → PTree.get z le' = PTree.get z le) : TmpC le' L st :=
  h.temps fun x hx => hle x (hT x (by
    rcases hx with hx | hx | hx | hx
    · exact List.mem_append_left _ hx
    · subst hx; simp
    · subst hx; simp
    · subst hx; simp))

theorem TmpC.congr (h : TmpC le L st)
    (hc : st'.longcode = st.longcode) (hh : st'.hint = st.hint) (hm : st'.maxpos = st.maxpos) :
    TmpC le L st' :=
  { h with
    longcode := by rw [hc]; exact h.longcode
    hint := by rw [hh]; exact h.hint
    maxpos := by rw [hm]; exact h.maxpos }

theorem TmpC.update (h : TmpC le L st) (hle : ∀ x ∈ args, PTree.get x le' = PTree.get x le)
    (hl : PTree.get dense.id.longcode le' = some (.Vlong (lr st'.longcode)))
    (hh : PTree.get dense.id.hint le' = some (.Vint (ir st'.hint)))
    (hm : PTree.get dense.id.maxpos le' = some (.Vint (ir st'.maxpos))) : TmpC le' L st' where
  g := by rw [hle _ (by simp [args])]; exact h.g
  lab := by rw [hle _ (by simp [args])]; exact h.lab
  ptn := by rw [hle _ (by simp [args])]; exact h.ptn
  level := by rw [hle _ (by simp [args])]; exact h.level
  numcells := by rw [hle _ (by simp [args])]; exact h.numcells
  count := by rw [hle _ (by simp [args])]; exact h.count
  active := by rw [hle _ (by simp [args])]; exact h.active
  m := by rw [hle _ (by simp [args])]; exact h.m
  n := by rw [hle _ (by simp [args])]; exact h.n
  longcode := hl
  hint := hh
  maxpos := hm

/-- `longcode = c`. -/
theorem TmpC.setCode (h : TmpC le L st) (c : Nat) :
    TmpC (PTree.set dense.id.longcode (.Vlong (lr c)) le) L { st with longcode := c } where
  g := by rw [temps_gso _ _ (by decide)]; exact h.g
  lab := by rw [temps_gso _ _ (by decide)]; exact h.lab
  ptn := by rw [temps_gso _ _ (by decide)]; exact h.ptn
  level := by rw [temps_gso _ _ (by decide)]; exact h.level
  numcells := by rw [temps_gso _ _ (by decide)]; exact h.numcells
  count := by rw [temps_gso _ _ (by decide)]; exact h.count
  active := by rw [temps_gso _ _ (by decide)]; exact h.active
  m := by rw [temps_gso _ _ (by decide)]; exact h.m
  n := by rw [temps_gso _ _ (by decide)]; exact h.n
  longcode := temps_gss _ _ _
  hint := by rw [temps_gso _ _ (by decide)]; exact h.hint
  maxpos := by rw [temps_gso _ _ (by decide)]; exact h.maxpos

end

/-- `K` survives any change to the temporaries `xs` only. -/
def KStab (K : temp_env → Prop) (xs : List Common.AST.ident) : Prop :=
  ∀ le le', K le → (∀ z, z ∉ xs → PTree.get z le' = PTree.get z le) → K le'

theorem KStab.mono {K : temp_env → Prop} {xs ys : List Common.AST.ident} (h : KStab K ys)
    (hs : ∀ x ∈ xs, x ∈ ys) : KStab K xs :=
  fun le le' hk ho => h le le' hk fun z hz => ho z fun hx => hz (hs z hx)

/-- After a step, in a function without `code`: memory, `TmpC`, `K` and the invariants. -/
def DoneK (K : temp_env → Prop) {n : Nat} (le : temp_env) (m : mem) (L : Loc) (ctx : Ctx n)
    (st : RefineSt n) : Prop :=
  ∃ aw, Mem m L ctx st aw ∧ TmpC le L st ∧ K le ∧ StInv n L st

/-- `*numcells`. -/
theorem eval_numcellsC {n : Nat} {e : env} {le : temp_env} {m : mem} {L : Loc} {ctx : Ctx n}
    {st : RefineSt n} {aw : Nat → Lib.Integers.int64} (hm : Mem m L ctx st aw) (ht : TmpC le L st) :
    Exec.evalExpr ge e le m (.Ederef (.Etempvar dense.id.numcells (tptr tint)) tint) =
      some (.Vint (ir st.numcells)) := by
  simp only [Exec.evalExpr, ht.numcells, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  apply load_array hm.nc (show 0 < 1 by decide)
  unfold elemOfs
  rw [show csize .Mint32 * ((0 : Nat) : Int) = 0 by simp, Int.add_zero, zOfInt_intOfZ]

/-- `t = nextelement(active, M, pos)` for `pos` holding `posOf q`, in dialect `D`. -/
theorem wp_nextC {D : Dialect} (hD : D.Sem) {n : Nat} {f : function} {Q : Post} {le : temp_env} {m : mem} {L : Loc}
    {ctx : Ctx n} {st : RefineSt n} {aw : Nat → Lib.Integers.int64} (hMok : D.okM L.M) (hok : Ok n L)
    (hm : Mem m L ctx st aw) (ht : TmpC le L st) {t : ident} {pe : expr} {q : Option Nat}
    (hpe : Exec.evalExpr ge empty_env le m pe = some (.Vint (ir (posOf q))))
    (hty : typeof pe = tint) (hq : posOf q < 64 * L.M)
    (hQ : ∀ r : Int, ((st.active.nextElem q = none ∧ r = -1) ∨
        ∃ v : Nat, st.active.nextElem q = some v ∧ r = v) →
      Q.normal E0 empty_env (PTree.set t (.Vint (ir r)) le) m) :
    Wp xi ge f (.Scall (some t) (.Evar dense.id.nextelement (tfun [tptr tulong, tint, tint] tint))
      [.Etempvar dense.id.active (tptr tulong), D.mE, pe]) Q empty_env le m := by
  obtain ⟨hmE, hmT⟩ := hD.mE (e := empty_env) (le := le) (m := m) hMok ht.m
  have hM1 := hok.M1
  have hM2 := hok.Mlt
  refine wp_call (vf := .Vptr Block.nextelement Ptrofs.zero) (targs := [tptr tulong, tint, tint])
    (tres := tint) (cc := Common.AST.cc_default) _ (Nextelement.nextSpec L.ba L.aofs L.M (posOf q) aw)
    (Nextelement.nextelement_satisfies _ _ _ _ _) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get Source.dense.id.nextelement (empty_env : env) = none from rfl,
      find_nextelement, Exec.derefLoc, Cfrontend.Ctypes.access_mode])
    (by simp only [Exec.evalExprlist, hpe, hty, hmE, hmT]
        simp only [Exec.evalExpr, ht.active, typeof, cop])
    (by simp [Common.Globalenvs.Genv.find_funct, funct_nextelement]) Isautom.type_nextelement
    ⟨rfl, by cases q <;> simp [posOf], hq, hM1, by omega, Graph.wordsAt_of hm.act, hm.left⟩ ?_
  rintro t' v m' ⟨rfl, rfl, r, rfl, hspec⟩
  exact hQ r (next_eq hm.actRep hspec)

theorem wp_guardC {D : Dialect} (hD : D.Sem) {u0 u1 u2 u3 u4 u5 : ident}
    (hT : GuardOk [u0, u1, u2, u3, u4, u5]) {f : function} {n : Nat} {Q : Post} {le : temp_env}
    {m : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n} {aw : Nat → Lib.Integers.int64}
    (hMok : D.okM L.M) (hok : Ok n L) (hm : Mem m L ctx st aw)
    (ht : TmpC le L st) (hi : StInv n L st)
    (hQb : ∀ le', (¬ st.numcells < n ∨ pickSplit st.active st.hint = none) → TmpC le' L st →
      (∀ z, z ∉ [u0, u1, u2, u3, u4, u5, dense.id.split1] → PTree.get z le' = PTree.get z le) →
      Q.brk E0 empty_env le' m)
    (hQn : ∀ le' s, st.numcells < n → pickSplit st.active st.hint = some s → TmpC le' L st →
      PTree.get dense.id.split1 le' = some (.Vint (ir s)) →
      (∀ z, z ∉ [u0, u1, u2, u3, u4, u5, dense.id.split1] → PTree.get z le' = PTree.get z le) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (guardG D u0 u1 u2 u3 u4 u5) Q empty_env le m := by
  have hn0 := hok.n0
  have hnM := hok.nM
  have hnc2 := hi.ncSmall
  have hh := hi.hint
  have hMl := hok.Mlt
  have hnl := hok.nlt
  simp only [guardG, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_if_eval
  rw [Exec.evalExpr, eval_numcellsC hm ht, show Exec.evalExpr ge empty_env le m (tv dense.id.n) = _
    from ht.n]
  simp only [typeof, cop]
  rw [ir_lt (a := (st.numcells : Int)) (b := n) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases hlt : st.numcells < n
  · rw [ite_eq_left (by simpa using hlt)]
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, ht.hint]
    have ht1 : TmpC (PTree.set dense.id.split1 (.Vint (ir st.hint)) le) L st :=
      ht.set _ (by gscr)
    have hel := hD.isE (e := empty_env) (le := PTree.set dense.id.split1
      (.Vint (ir st.hint)) le) (s := dense.id.active)
      (a := tv dense.id.split1) hMok hMl hm.act ht1.active (by simp [Exec.evalExpr, temps_gss])
      rfl (c := st.hint) (by omega) hm.bit rfl
    rw [hm.actRep.2 _ (by omega)] at hel
    simp only [seqPost, Post.after, E0_append]
    apply wp_if_eval
    rw [hel, hD.isTy]
    cases hmem : st.active.mem st.hint
    · simp only [typeof, cop, Bool.false_eq_true, ite_false]
      wp_step; wp_step; wp_step; wp_step; wp_step
      refine wp_nextC hD (q := some st.hint) (pe := tv dense.id.split1) hMok hok hm ht1 (by simp [Exec.evalExpr, temps_gss, posOf])
        rfl (by simp [posOf]; omega) ?_
      intro r hr
      simp only [set_opttemp, seqPost, Post.after, E0_append]
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss, typeof, cop]
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss]
      apply wp_set_eval
      simp (disch := gscr) only [Exec.evalExpr, temps_gss, temps_gso, typeof, cop]
      have hr1 : -1 ≤ r ∧ r < 2147483648 := by
        rcases hr with ⟨-, rfl⟩ | ⟨v, hv, rfl⟩
        · omega
        · have := VSet.mem_lt (VSet.nextElem_eq_some_iff.1 hv).1; omega
      rw [ir_lt (a := r) (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
      rcases hr with ⟨hnone, rfl⟩ | ⟨v, hv, rfl⟩
      · simp only [show decide ((-1 : Int) < 0) = true from rfl, Bool.not_true, Val.of_bool,
          Bool.false_eq_true, ite_false, cop]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, cop]
        rw [ite_eq_right (by gscr)]
        wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
        have ht2 : TmpC (PTree.set u1 (.Vint Lib.Integers.Int.zero) (PTree.set dense.id.split1
            (.Vint (ir (-1))) (PTree.set u3 (.Vint (ir (-1))) (PTree.set u2
            (.Vint (ir (-1))) (PTree.set dense.id.split1 (.Vint (ir st.hint)) le))))) L st :=
          (((ht1.set _ (by gscr)).set _ (by gscr)).set _ (by gscr)).set _ (by gscr)
        refine wp_nextC hD (q := none) (pe := .Eunop .Oneg (ci 1 tint) tint) hMok hok hm ht2 rfl rfl
          (by simp [posOf]; omega) ?_
        intro r2 hr2
        simp only [set_opttemp, seqPost, Post.after, E0_append]
        apply wp_set_eval
        simp only [Exec.evalExpr, temps_gss, typeof, cop]
        apply wp_set_eval
        simp only [Exec.evalExpr, temps_gss]
        apply wp_set_eval
        simp (disch := gscr) only [Exec.evalExpr, temps_gss, temps_gso, typeof, cop]
        have hr3 : -1 ≤ r2 ∧ r2 < 2147483648 := by
          rcases hr2 with ⟨-, rfl⟩ | ⟨v, hv, rfl⟩
          · omega
          · have := VSet.mem_lt (VSet.nextElem_eq_some_iff.1 hv).1; omega
        rw [ir_lt (a := r2) (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
        have ht3 := (((ht2.set (x := u4) (.Vint (ir r2)) (by gscr)).set (x := u5)
          (.Vint (ir r2)) (by gscr)).set (x := dense.id.split1) (.Vint (ir r2)) (by gscr))
        rcases hr2 with ⟨hnone2, rfl⟩ | ⟨v, hv, rfl⟩
        · simp only [show decide ((-1 : Int) < 0) = true from rfl, Bool.not_true, Val.of_bool,
            Bool.false_eq_true, ite_false, cop]
          apply wp_set_eval
          simp only [Exec.evalExpr, temps_gss, typeof, cop]
          refine wp_tail u0 false (by rw [temps_gss]; rfl) (fun h => absurd h (by gscr))
            (fun _ => ?_)
          exact hQb _ (.inr (by simp [pickSplit, hmem, hnone, hnone2])) ((ht3.set _ (by gscr)).set _
            (by gscr)) (fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
            obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hz
            simp only [temps_gso _ _ h0, temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3,
              temps_gso _ _ h4, temps_gso _ _ h5, temps_gso _ _ h6])
        · simp only [show decide ((v : Int) < 0) = false by simp, Bool.not_false, Val.of_bool,
            ite_true, cop]
          apply wp_set_eval
          simp only [Exec.evalExpr, temps_gss, typeof, cop]
          have hvn := VSet.mem_lt (VSet.nextElem_eq_some_iff.1 hv).1
          refine wp_tail u0 true (by rw [temps_gss]; rfl) (fun _ => ?_)
            (fun h => absurd h (by gscr))
          refine hQn _ v hlt (by simp [pickSplit, hmem, hnone, hv]) ((ht3.set _ (by gscr)).set _
            (by gscr)) ?_ (fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
            obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hz
            simp only [temps_gso _ _ h0, temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3,
              temps_gso _ _ h4, temps_gso _ _ h5, temps_gso _ _ h6])
          simp (disch := gscr) only [temps_gso, temps_gss]
      · simp only [show decide ((v : Int) < 0) = false by simp, Bool.not_false, Val.of_bool,
          ite_true, cop]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, cop]
        rw [ite_eq_left (by gscr)]
        wp_step; wp_step
        apply wp_set_eval
        simp only [Exec.evalExpr, typeof, cop]
        simp only [seqPost, Post.after, E0_append]
        have hvn := VSet.mem_lt (VSet.nextElem_eq_some_iff.1 hv).1
        refine wp_tail u0 true (by rw [temps_gss]; rfl) (fun _ => ?_) (fun h => absurd h (by gscr))
        refine hQn _ v hlt (by simp [pickSplit, hmem, hv])
          ((((ht1.set _ (by gscr)).set _ (by gscr)).set _ (by gscr)).set _ (by gscr) |>.set _
            (by gscr)) ?_ (fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
            obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hz
            simp only [temps_gso _ _ h0, temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3,
              temps_gso _ _ h4, temps_gso _ _ h5, temps_gso _ _ h6])
        simp (disch := gscr) only [temps_gso, temps_gss]
    · simp only [typeof, cop, ite_true]
      apply wp_set_eval
      simp only [Exec.evalExpr]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, cop]
      rw [ite_eq_left (by gscr)]
      wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, typeof, cop]
      simp only [seqPost, Post.after, E0_append]
      refine wp_tail u0 true (by rw [temps_gss]; rfl) (fun _ => ?_) (fun h => absurd h (by gscr))
      refine hQn _ st.hint hlt (by simp [pickSplit, hmem]) ((ht1.set _ (by gscr)).set _ (by gscr)) ?_ (fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
            obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hz
            simp only [temps_gso _ _ h0, temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3,
              temps_gso _ _ h4, temps_gso _ _ h5, temps_gso _ _ h6])
      rw [temps_gso _ _ (by gscr), temps_gso _ _ (by gscr), temps_gss]
  · rw [ite_eq_right (by simpa using hlt)]
    apply wp_set_eval
    simp only [Exec.evalExpr, seqPost, Post.after, E0_append]
    refine wp_tail u0 false (by rw [temps_gss]; rfl) (fun h => absurd h (by gscr))
      (fun _ => ?_)
    exact hQb _ (.inl hlt) (ht.set _ (by gscr)) (fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
            obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hz
            simp only [temps_gso _ _ h0, temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3,
              temps_gso _ _ h4, temps_gso _ _ h5, temps_gso _ _ h6])


/-- `D.delE` as `Dialect.Sem.delE`, and it also keeps plain bytes of the set's block plain and
writes plain bytes inside the set's words only (`Footprint.AgreesB`). -/
def Dialect.DelP (D : Dialect) : Prop :=
  ∀ {xi : ExternalCalls} {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}
    {s : Common.AST.ident} {a : expr} {ba : block} {ofs : ptrofs} {ws : Nat → Lib.Integers.int64}
    {M c : Nat}, D.okM M → M < 33554432 →
    ArrayAt m .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs ws) M →
    PTree.get s le = some (.Vptr ba ofs) →
    Exec.evalExpr ge e le m a = some (.Vint (ir c)) → typeof a = tint → c < 64 * M →
    BitTable m Block.naugraphBit → PTree.get dense.id.«naugraph:bit» e = none →
    (∀ m', ArrayAt m' .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs (Set.delW ws c)) M →
      Unch m m' (· = ba) → Alloc.KeepA m m' →
      (∀ o len, PlainAt m ba o len → PlainAt m' ba o len) →
      Hybrid.Footprint.AgreesB m [⟨ba, ofs, 8 * M, true, true⟩] m' → Q.normal E0 e le m') →
    Wp xi ge f (D.delE s a) Q e le m

section DelP
open NautyVerified.Proofs.Set in
theorem bit_factsP {c : Nat} (hc2 : c < 2147483648) :
    Lib.Integers.Int.ltu (ir 6) Lib.Integers.Int.iwordsize = true ∧
    Lib.Integers.Int.shr (ir c) (ir 6) = ir ((c / 64 : Nat) : Int) ∧
    Lib.Integers.Int.and (ir c) (ir 63) = ir ((c % 64 : Nat) : Int) ∧
    Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof ge.genv_cenv tulong)) (Ptrofs.of_ints (ir ((c % 64 : Nat) : Int))))) =
      elemOfs .Mint64 0 (c % 64) := by
  have hb : c % 64 < 64 := Nat.mod_lt _ (by decide)
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [ir_shr6 ⟨by omega, by omega⟩]; congr 1
  · rw [ir_and63 (by omega) (by omega)]; congr 1
  · apply addr_elem _ _ .Mint64 rfl (base := 0) (by decide) (by omega)
    have h8 : csize .Mint64 = 8 := rfl
    rw [h8]; omega

open NautyVerified.Proofs.Set in
/-- `wp_delElementB`, which also keeps plain bytes of the set's block plain. -/
theorem wp_delElementBP {s bitId : Common.AST.ident} {a : expr} {f : function} {Q : Post} {e : env}
    {le : temp_env} {m : mem} {ba bb : block} {ofs : ptrofs} {ws : Nat → Lib.Integers.int64}
    {M c : Nat}
    (harr : ArrayAt m .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs ws) M)
    (hM : M < 2147483648) (hact : PTree.get s le = some (.Vptr ba ofs))
    (htc : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hc : c < 64 * M) (hc2 : c < 2147483648)
    (hfind : Genv.find_symbol ge.genv_genv bitId = some bb)
    (hbit : BitTable m bb) (he : PTree.get bitId e = none)
    (hQ : ∀ m', ArrayAt m' .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs (delW ws c)) M →
      Unch m m' (· = ba) →
      Outside m m' ba (intOfZ (Ptrofs.unsigned ofs)) (intOfZ (Ptrofs.unsigned ofs) + 8 * M) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ o len, PlainAt m ba o len → PlainAt m' ba o len) →
      Hybrid.Footprint.AgreesB m [⟨ba, ofs, 8 * M, true, true⟩] m' → Q.normal E0 e le m') :
    Wp xi ge f (delElementB s bitId a) Q e le m := by
  have hw : c / 64 < M := by omega
  have hb : c % 64 < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨h6, hshr, hand, hbaddr⟩ := bit_factsP (c := c) hc2
  obtain ⟨m', hst, harr', -⟩ := store_array harr hw
    (.Vlong (Int64.and (ws (c / 64)) (Int64.not (lr ((2 ^ (63 - c % 64) : Nat) : Int))))) rfl
  simp only [delElementB, bitOf, setWord, sk]
  wp_step; wp_step
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, Exec.lvalOfVar, hact, htc, hty, he, hfind]
  simp only [typeof, cop, h6, hshr, hand, ite_true]
  simp only [Exec.derefLoc, Cfrontend.Ctypes.access_mode, Exec.assignLoc]
  simp only [cop]
  have hl1 := load_array harr hw (addr_word harr hw hM)
  have hl2 : Mem.loadv .Mint64 m (.Vptr bb (Ptrofs.add Ptrofs.zero (Ptrofs.mul
      (Ptrofs.repr (Cfrontend.Ctypes.sizeof ge.genv_cenv tulong))
      (Ptrofs.of_ints (ir ((c % 64 : Nat) : Int)))))) =
      some (.Vlong (lr ((2 ^ (63 - c % 64) : Nat) : Int))) := by
    show Mem.load _ _ _ _ = _
    rw [hbaddr]; exact hbit _ hb
  simp only [hl1, hl2, longs, cop, Mem.storev]
  rw [addr_word harr hw hM, hst]
  rw [longs_upd] at harr'
  exact hQ m' harr' (Unch.store hst rfl) (Outside.store harr hw hst (Int.le_refl _)
    (by rw [show csize .Mint64 = 8 from rfl]; exact Int.le_refl _))
    (fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ hz)
    (fun _ _ hp => hp.agreesB
      (Hybrid.Footprint.agreesB_storeArr harr hw hst true (Hybrid.Footprint.plainV_long _)))
    (Hybrid.Footprint.agreesB_storeArr harr hw hst true (Hybrid.Footprint.plainV_long _))

/-- `refine`'s dialect's `DELELEMENT` keeps plain bytes plain. -/
theorem D0_delP : D0.DelP := fun _ hM harr hs ha hty hc hbit he hQ =>
  wp_delElementBP harr (by omega) hs ha hty hc (by omega) find_naugraphBit hbit he
    fun m' h1 h2 h3 _ hp hg => hQ m' h1 h2 (Alloc.KeepA.of_outside h2 h3 harr.base_nonneg) hp hg
end DelP

/-- The loop invariant `X` survives `DELELEMENT(active, …)`: a change to `active`'s block that
keeps its plain bytes plain. -/
structure XOkP {n : Nat} (L : Loc) (X : mem → RefineSt n → Prop) : Prop where
  act : ∀ {m m' : mem} {st st' : RefineSt n}, X m st → Unch m m' (· = L.ba) →
    (∀ o len, PlainAt m L.ba o len → PlainAt m' L.ba o len) → st'.ptn = st.ptn → X m' st'

/-- The start of an iteration and its `DELELEMENT`: the loop state `st₀` in memory `m₀`
(with the loop invariant `X`), the splitter `split1` the guard chose, and the memory `m`
after `DELELEMENT(active, split1)`, holding `st`: `st₀` with `split1` out of `active` and
`MASH(longcode, split1 + split2)`. -/
structure IterStart {n : Nat} (L : Loc) (X : mem → RefineSt n → Prop) (m₀ : mem)
    (st₀ : RefineSt n) (split1 : Nat) (m : mem) (st : RefineSt n) : Prop where
  x : X m₀ st₀
  nc : st₀.numcells < n
  pick : pickSplit st₀.active st₀.hint = some split1
  st_eq : st = { st₀ with
    active := st₀.active.erase split1
    longcode := Hex.GraphIso.Nauty.mash st₀.longcode (split1 + cellEnd st₀.ptn L.level split1) }
  unch : Unch m₀ m (· = L.ba)
  keep : Alloc.KeepA m₀ m
  plain : ∀ o len, PlainAt m₀ L.ba o len → PlainAt m L.ba o len
  agrees : Hybrid.Footprint.AgreesB m₀ [⟨L.ba, L.aofs, 8 * L.M, true, true⟩] m

theorem IterStart.xok {n : Nat} {L : Loc} {X : mem → RefineSt n → Prop} {m₀ m : mem}
    {st₀ st : RefineSt n} {split1 : Nat} (h : IterStart L X m₀ st₀ split1 m st) (hX : XOkP L X) :
    X m st :=
  hX.act h.x h.unch h.plain (by rw [h.st_eq])

/-- The trivial-splitter pass `tr` of `f`, keeping `K` and writing only `W`. It starts from
the iteration's start (`IterStart`). -/
def TrivialPassK (xi : ExternalCalls) (f : function) (tr : statement) {n : Nat} (L : Loc)
    (ctx : Ctx n) (X : mem → RefineSt n → Prop) (K : temp_env → Prop) (W : block → Prop) : Prop :=
  ∀ {Q : Post} {le : temp_env} {m : mem} {st : RefineSt n} {aw : Nat → Lib.Integers.int64}
    {split1 : Nat}
    {m₀ : mem} {st₀ : RefineSt n},
    Mem m L ctx st aw → TmpC le L st → K le → StInv n L st → st.longcode < 32768 →
    st.numcells < n → PTree.get dense.id.split1 le = some (.Vint (ir split1)) → split1 < n →
    IterStart L X m₀ st₀ split1 m st →
    (∀ le' m', DoneK K le' m' L ctx (refineTrivial ctx L.level split1 st) →
      X m' (refineTrivial ctx L.level split1 st) → Unch m m' W → Alloc.KeepA m m' →
      Q.normal E0 empty_env le' m') →
    Wp xi ge f tr Q empty_env le m

/-- The nontrivial-splitter pass `ntr` of `f`, keeping `K` and writing only `W`. It starts
from the iteration's start (`IterStart`). -/
def NontrivialPassK (xi : ExternalCalls) (f : function) (ntr : statement) {n : Nat} (L : Loc)
    (ctx : Ctx n) (X : mem → RefineSt n → Prop) (K : temp_env → Prop) (W : block → Prop) : Prop :=
  ∀ {Q : Post} {le : temp_env} {m : mem} {st : RefineSt n} {aw : Nat → Lib.Integers.int64}
    {split1 split2 : Nat} {m₀ : mem} {st₀ : RefineSt n},
    Mem m L ctx st aw → TmpC le L st → K le → StInv n L st → st.numcells < n →
    PTree.get dense.id.split1 le = some (.Vint (ir split1)) →
    PTree.get dense.id.split2 le = some (.Vint (ir split2)) →
    split1 < split2 → split2 = cellEnd st.ptn L.level split1 → split2 < n →
    IterStart L X m₀ st₀ split1 m st →
    (∀ le' m', DoneK K le' m' L ctx (refineNontrivial ctx L.level split1 split2 st) →
      X m' (refineNontrivial ctx L.level split1 split2 st) →
      Unch m m' W → Alloc.KeepA m m' → Q.normal E0 empty_env le' m') →
    Wp xi ge f ntr Q empty_env le m

/-- One iteration in dialect `D`, without `code`: HexGraphIso's `refineStep` for `split1`. -/
theorem wp_iterK {D : Dialect} (hDP : D.DelP) {f : function} {tr ntr : statement} {n : Nat}
    {Q : Post} {le : temp_env} {m : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {s : Nat} {X : mem → RefineSt n → Prop}
    {K : temp_env → Prop} {W : block → Prop} (hMok : D.okM L.M)
    (hok : Ok n L) (hK : KStab K [dense.id.split2, dense.id.longcode])
    (hWa : W L.ba)
    (hT : TrivialPassK xi f tr L ctx X K W) (hN : NontrivialPassK xi f ntr L ctx X K W)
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
    refine hT hm2 ht3 hk3 hi2 (mash_lt _ _) hnc hs1'' hsn hx2 fun le' m' hd hx' hu hk =>
      hQ' le' m' (by rw [this]; exact hd) (by rw [this]; exact hx') hu hk
  · rw [ite_eq_right (by simp; omega)]
    have : refineStep ctx L.level s st = refineNontrivial ctx L.level s en st2 := by
      simp only [refineStep]; rw [ite_eq_right (by simpa [en] using hse)]
    refine hN hm2 ht3 hk3 hi2 hnc hs1'' hs2'' (by omega) rfl hce2 hx2 fun le' m' hd hx' hu hk =>
      hQ' le' m' (by rw [this]; exact hd) (by rw [this]; exact hx') hu hk

/-- The loop state with fuel `F`, without `code`. -/
def LoopAtK {n : Nat} (L : Loc) (ctx : Ctx n) (X : mem → RefineSt n → Prop) (K : temp_env → Prop)
    (W : block → Prop) (st₀ : RefineSt n) (m₀ : mem) (F : Nat) (le : temp_env) (m : mem) : Prop :=
  ∃ st, DoneK K le m L ctx st ∧ X m st ∧ refineFuel st < F ∧
    refineLoop ctx L.level (4 * n + 8) st₀ = refineLoop ctx L.level F st ∧ Unch m₀ m W ∧
      Alloc.KeepA m₀ m

/-- The main loop in dialect `D`, without `code`, is HexGraphIso's `refineLoop` with fuel
`4n + 8`. -/
theorem wp_mainLoopK {D : Dialect} (hD : D.Sem) (hDP : D.DelP) {u0 u1 u2 u3 u4 u5 : ident}
    (hU : GuardOk [u0, u1, u2, u3, u4, u5]) {f : function} {tr ntr : statement} {n : Nat}
    {Q : Post} {le : temp_env} {m : mem} {L : Loc} {ctx : Ctx n} {st₀ : RefineSt n}
    {X : mem → RefineSt n → Prop} {K : temp_env → Prop} {W : block → Prop}
    (hMok : D.okM L.M) (hok : Ok n L)
    (hK : KStab K [u0, u1, u2, u3, u4, u5, dense.id.split1, dense.id.split2, dense.id.longcode])
    (hWa : W L.ba) (hT : TrivialPassK xi f tr L ctx X K W)
    (hN : NontrivialPassK xi f ntr L ctx X K W) (hd : DoneK K le m L ctx st₀) (hx : X m st₀)
    (hQ : ∀ le' m', DoneK K le' m' L ctx (refineLoop ctx L.level (4 * n + 8) st₀) →
      X m' (refineLoop ctx L.level (4 * n + 8) st₀) →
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
      refine hQ le'' m' ?_ ?_ hu hkA
      · rw [hloop, refineLoop_stop ctx L.level st hstop]
        exact ⟨aw, hm, ht'', hKg _ _ hk ho, hi⟩
      · rw [hloop, refineLoop_stop ctx L.level st hstop]
        exact hxs
    · intro le'' s hnc hps ht'' hs1 ho
      simp only [E0_append]
      obtain ⟨G, rfl, hG, hloop'⟩ := refineLoop_next ctx L.level hF hnc hps
      refine wp_iterK hDP hMok hok hKi hWa hT hN hm ht'' (hKg _ _ hk ho) hi hnc hxs hps hs1
        fun le3 m3 hd3 hx3 hu3 hk3 => ?_
      simp only [E0_append]
      exact ⟨True.intro, True.intro, G, by omega, _, hd3, hx3, hG, hloop.trans hloop', hu.trans hu3,
        hkA.trans hk3⟩
  · rintro F t e le' m' ⟨rfl, rfl, G, hG, hl⟩
    apply wp_skip
    exact ⟨G, hG, by simp, rfl, hl⟩

end NautyVerified.Proofs.Refine
