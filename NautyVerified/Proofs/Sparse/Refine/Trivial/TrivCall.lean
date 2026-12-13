import NautyVerified.Proofs.Sparse.Refine.Trivial.Edge
import NautyVerified.Proofs.Sparse.Refine.Nontrivial.Call
import NautyVerified.Proofs.Nextelement.Satisfies

/-!
# `refine_sg_trivhits`, the outlined singleton scan

`refine_sg` calls the static `refine_sg_trivhits` for a singleton splitter.
Its body loads the work and mark arrays and the mark values into locals, reads
the splitting vertex's row and runs the neighbour scan `wp_edgeLoop`, returning
the number of touched cells. `trivhits_satisfies`: `refine_sg_trivhits`
satisfies `trivhitsSpec`. `wp_trivCall`: the call in `refine_sg` and the
assignment of its result to `hitcells` compute the scan `scan`.
-/

namespace NautyVerified.Proofs.Sparse.Refine.Trivial

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs.Sparse NautyVerified.Proofs.Sparse.Refine
open NautyVerified.Proofs.Set (sk pv)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls}

/-- The neighbour scan of the splitting vertex at position `split`. -/
abbrev scan {n : Nat} (G : Hex.SparseGraph n) (s : RefineSt n) (split : Nat) :
    Array Nat × Array Nat × Array Nat :=
  markScan (.ofGraph G) s.cellstart s.marks s.vmarks (s.stamp + 1) s.lab[split]!

/-- The arguments of `refine_sg_trivhits`. -/
def trivArgs (L : Loc) (n split : Nat) : List val :=
  [.Vptr L.bl L.lofs, .Vint (ir n), .Vptr L.bv L.vo, .Vptr L.bd L.dofs, .Vptr L.be L.eo,
   .Vint (ir split)]

/-- `refine_sg_trivhits`'s specification: from marks agreeing with `s`'s, the
scan `scan G s split`, returning the number of touched cells. -/
def trivhitsSpec {n : Nat} (L : Loc) (G : Hex.SparseGraph n) (s : RefineSt n) (S : Scr)
    (split : Nat) : FunSpec where
  pre args m := args = trivArgs L n split ∧ Ok n L ∧ Mem m L G s S ∧ Rep L s S ∧
    s.Valid L.level ∧ split < n ∧
    (∀ k < n, (S.mk1 k = S.st1 ↔ s.marks[k]! = s.stamp + 1)) ∧
    (∀ v < n, (S.mk2 v = S.st2 ↔ s.vmarks[v]! = s.stamp + 1)) ∧
    MarkInv n (s.stamp + 1) (s.marks, #[], s.vmarks)
  post _ m t v m' := t = E0 ∧ v = .Vint (ir (scan G s split).2.1.size) ∧
    ∃ S', Mem m' L G s S' ∧ Rep L s S' ∧
      (∀ k < n, (S'.mk1 k = S'.st1 ↔ (scan G s split).1[k]! = s.stamp + 1)) ∧
      (∀ v < n, (S'.mk2 v = S'.st2 ↔ (scan G s split).2.2[v]! = s.stamp + 1)) ∧
      (∀ i < (scan G s split).2.1.size, S'.w4 i = .Vint (ir (scan G s split).2.1[i]!)) ∧
      MarkInv n (s.stamp + 1) (scan G s split) ∧ Frame L m m'

/-- `refine_sg_trivhits`'s temporaries on entry. -/
def trivEntry (L : Loc) (n split : Nat) : temp_env :=
  PTree.set id.isplit (.Vint (ir split)) (PTree.set id.e (.Vptr L.be L.eo)
    (PTree.set id.d (.Vptr L.bd L.dofs) (PTree.set id.v (.Vptr L.bv L.vo)
      (PTree.set id.n (.Vint (ir n)) (PTree.set id.lab (.Vptr L.bl L.lofs)
        (create_undef_temps sparse.fn.«nausparse:refine_sg_trivhits».fn_temps))))))

theorem trivhits_satisfies {n : Nat} (L : Loc) (G : Hex.SparseGraph n) (s : RefineSt n) (S : Scr)
    (split : Nat) :
    Satisfies xi sge (.Internal sparse.fn.«nausparse:refine_sg_trivhits»)
      (trivhitsSpec L G s S split) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = trivEntry L n split ∧ m = m₀) ?_ ?_
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, trivEntry L n split, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hok, hm, hr, hv, hsp, h1, h2, hinv⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [sparse.fn.«nausparse:refine_sg_trivhits».fn_body_eq, trivhits_body_eq]
    have hnl := hok.nlt
    have hlq := Hex.GraphIso.Nauty.Sparse.perm_bound hv.lab hsp
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_w1 hok hm]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_w4 hok hm]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_vmark1 (hm.k1.dyn.ptr (mc1_pos hok))]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Callee.eval_mvInit hm]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Marks2.eval_vmark2 (hm.k2.dyn.ptr (mc2_pos hok))]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Callee.eval_mv2Init hm]
    let le1 := PTree.set id.«mv2» (.Vint (ir S.st2)) (PTree.set id.«vm2» (.Vptr L.mb2 Ptrofs.zero)
      (PTree.set id.«mv1» (.Vint (ir S.st1)) (PTree.set id.«vm1» (.Vptr L.mb1 Ptrofs.zero)
        (PTree.set id.«hcl» (.Vptr L.b4 Ptrofs.zero) (PTree.set id.«cst» (.Vptr L.b1 Ptrofs.zero)
          (PTree.set id.«hitcells» (.Vint (ir 0)) (trivEntry L n split)))))))
    have tt1 : Callee.TT le1 L n S.st1 S.st2 := by constructor <;> rfl
    -- splitv = lab[isplit]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Callee.eval_labP hok hm tt1.lab (show Exec.evalExpr sge empty_env le1 m (tv id.«isplit») = _
      from rfl) rfl hsp]
    let v := s.lab[split]!
    let le2 := PTree.set id.«splitv» (.Vint (ir v)) le1
    have tt2 : Callee.TT le2 L n S.st1 S.st2 := tt1.set _ (by decide)
    have hsv : Exec.evalExpr sge empty_env le2 m (tv id.«splitv») = some (.Vint (ir v)) :=
      temps_gss _ _ _
    -- ep = e + v[splitv]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Callee.eval_setEp tt2.e (eval_idx (pe := .Etempvar id.«v» (tptr tulong)) hm.graph.varr
      (by omega) tt2.v rfl rfl rfl _ _ hlq hsv rfl)]
    let le3 := PTree.set id.«ep» (.Vptr L.be (Callee.epOf L (Graph.ofGraph G).offsets[v]!)) le2
    have tt3 : Callee.TT le3 L n S.st1 S.st2 := tt2.set _ (by decide)
    -- di = d[splitv]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_idx (pe := .Etempvar id.«d» (tptr tint)) hm.graph.darr (by omega) tt3.d rfl rfl rfl
      _ _ hlq (show Exec.evalExpr sge empty_env le3 m (tv id.«splitv») = _ by
        simp only [Exec.evalExpr, le3]; rw [temps_gso _ _ (by decide)]; exact hsv) rfl]
    let le4 := PTree.set id.«di» (dVals G v) le3
    have tt4 : Callee.TT le4 L n S.st1 S.st2 := tt3.set _ (by decide)
    have hlo := G.offset_mono (i := v) (j := v + 1) (by omega) (by omega)
    have hhi := G.offset_le (i := v + 1) (by omega)
    have hdeg : (Graph.ofGraph G).degree v ≤ n := degree_lt G hlq
    wp_step
    refine wp_edgeLoop (s := s) (S := S) (stamp := s.stamp + 1) (VI := (Graph.ofGraph G).offsets[v]!)
      (D := (Graph.ofGraph G).degree v) (marks := s.marks) (vmarks := s.vmarks) hok hm hr tt4 hinv
      h1 h2 (fun w hw => hv.index.vertex_le hv.size hv.closed hv.lab hw)
      (by simp only [Graph.degree, Graph.ofGraph] at hdeg ⊢; omega) (by omega)
      (by rw [temps_gso _ _ (by decide)]; exact temps_gss _ _ _) (temps_gss _ _ _)
      rfl ?_
    intro le5 m5 S5 hm5 hr5 _ _ _ _ _ r1 r2 r4 hmi hhc5 hf5 _
    wp_step; wp_step
    apply wp_return_some_eval
    simp only [Exec.evalExpr, hhc5, typeof, cop,
      sparse.fn.«nausparse:refine_sg_trivhits».fn_return_eq, Isautom.free_empty]
    exact ⟨by simp, rfl, S5, hm5, hr5, r1, r2, r4, hmi, hf5⟩

/-! ## The call in `refine_sg` -/

theorem type_trivhits :
    type_of_fundef (.Internal sparse.fn.«nausparse:refine_sg_trivhits») =
      .Tfunction [tptr tint, tint, tptr tulong, tptr tint, tptr tint, tint] tint
        Common.AST.cc_default := rfl

/-- The call `hitcells = refine_sg_trivhits(lab, n, v, d, e, isplit);`. -/
theorem wp_trivCall {n : Nat} {L : Loc} {G : Hex.SparseGraph n} {S : Scr} {Q : Post}
    {le : temp_env} {m : mem} {s : RefineSt n} {split : Nat}
    (hok : Ok n L) (hm : Mem m L G s S) (hr : Rep L s S) (ht : Tmp le L s) (hv : s.Valid L.level)
    (hsp : split < n)
    (h1 : ∀ k < n, (S.mk1 k = S.st1 ↔ s.marks[k]! = s.stamp + 1))
    (h2 : ∀ v < n, (S.mk2 v = S.st2 ↔ s.vmarks[v]! = s.stamp + 1))
    (hinv : MarkInv n (s.stamp + 1) (s.marks, #[], s.vmarks))
    (hi : PTree.get id.«isplit» le = some (.Vint (ir split)))
    (hQ : ∀ le' m' S', Mem m' L G s S' → Rep L s S' →
      (∀ k < n, (S'.mk1 k = S'.st1 ↔ (scan G s split).1[k]! = s.stamp + 1)) →
      (∀ v < n, (S'.mk2 v = S'.st2 ↔ (scan G s split).2.2[v]! = s.stamp + 1)) →
      (∀ i < (scan G s split).2.1.size, S'.w4 i = .Vint (ir (scan G s split).2.1[i]!)) →
      MarkInv n (s.stamp + 1) (scan G s split) →
      PTree.get id.«hitcells» le' = some (.Vint (ir (scan G s split).2.1.size)) →
      Frame L m m' →
      (∀ x, x ∉ [id.«hitcells», idOf 736] → PTree.get x le' = PTree.get x le) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge F trivCall Q empty_env le m := by
  wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.trivhits Ptrofs.zero)
    (targs := [tptr tint, tint, tptr tulong, tptr tint, tptr tint, tint])
    (tres := tint) (cc := Common.AST.cc_default) _ (trivhitsSpec L G s S split)
    (trivhits_satisfies L G s S split) rfl ?_ ?_ ?_ type_trivhits
    ⟨rfl, hok, hm, hr, hv, hsp, h1, h2, hinv⟩ ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get id.«nausparse:refine_sg_trivhits» (empty_env : env) = none from rfl,
      find_trivhits, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, ht.lab, ht.n, ht.v, ht.d, ht.e,
      hi, typeof, cop, trivArgs]
  · simp [Genv.find_funct, funct_trivhits]
  rintro t v m' ⟨rfl, rfl, S', hm', hr', r1, r2, r4, hmi, hf'⟩
  simp only [set_opttemp, E0_append]
  wp_step
  simp only [temps_gss, cop]
  refine hQ _ m' S' hm' hr' r1 r2 r4 hmi (temps_gss _ _ _) hf' fun x hx => ?_
  rw [temps_gso _ _ (fun h => hx (by simp [h])), temps_gso _ _ (fun h => hx (by simp [h]))]

end NautyVerified.Proofs.Sparse.Refine.Trivial
