import NautyVerified.Proofs.Isautom.CoreFoot
import HexGraphIso.Nauty.Cert.Translator

/-!
# `isautom_core` and `isautom` meet their specifications

`coreSpec`: called for an undirected graph (`digraph = FALSE`) on `n > 0`
vertices with `M` words per row and an array `perm` of vertices in another block,
`isautom_core` returns HexGraphIso's `isautom ⟨rows⟩ perm` (as the `long` 1 or 0), without
changing memory or emitting events, and certifies the call (`IsautomCore.Cert`, the
certificate `Logic.recordedFunctions` records for `isautom_core`).

`isautomSpec`: nauty's `isautom`, the wrapper `return (boolean)isautom_core(...)`, returns
the same as an `int` (`wp_coreCall`, the one use of `coreSpec`).
-/

namespace NautyVerified.Proofs.Isautom

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Proofs.Set (longs BitTable)
open NautyVerified.Proofs.Graph (GraphAt)
open Hex.GraphIso.Nauty (VSet)

theorem isautom_iff_rows {n : Nat} (rows : Array (VSet n)) (perm : Array Nat) :
    Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm = true ↔ ∀ i < n, RowOK rows perm i := by
  rw [Hex.GraphIso.Nauty.isautom_iff]
  constructor
  · intro h i hi pos hm hlt
    exact h i hi pos (VSet.mem_toList.2 hm) hlt
  · intro h i hi pos hm hlt
    exact h i hi pos (VSet.mem_toList.1 hm) hlt

/-- What `isautom_core` and `isautom` need. -/
def CorePre {n : Nat} (m : mem) (bg : block) (gofs : ptrofs) (gw : Nat → Lib.Integers.int64)
    (rows : Array (VSet n)) (bpm : block) (pofs : ptrofs) (perm : Array Nat) (M : Nat) : Prop :=
  GraphAt m bg gofs gw rows M ∧
    ArrayAt m .Mint32 bpm (intOfZ (Ptrofs.unsigned pofs)) (ints perm) n ∧
    (∀ x, x < n → perm[x]! < n) ∧ 1 ≤ M ∧ 64 * M < 2147483648 ∧ n ≤ 64 * M ∧ 0 < n ∧ bg ≠ bpm

/-- `isautom_core`'s result. -/
abbrev coreRes {n : Nat} (rows : Array (VSet n)) (perm : Array Nat) : val :=
  .Vlong (lr (if Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm then 1 else 0))

def coreSpec {n : Nat} (bg : block) (gofs : ptrofs) (gw : Nat → Lib.Integers.int64)
    (rows : Array (VSet n)) (bpm : block) (pofs : ptrofs) (perm : Array Nat) (M : Nat) : FunSpec where
  pre args m := args = coreArgs bg gofs bpm pofs n M ∧ CorePre m bg gofs gw rows bpm pofs perm M
  post args m t v m' := t = E0 ∧ m' = m ∧ v = coreRes rows perm ∧
    IsautomCore.Cert (Genv.to_senv ge.genv_genv) args m v m'

def isautomSpec {n : Nat} (bg : block) (gofs : ptrofs) (gw : Nat → Lib.Integers.int64)
    (rows : Array (VSet n)) (bpm : block) (pofs : ptrofs) (perm : Array Nat) (M : Nat) : FunSpec where
  pre args m := args = [.Vptr bg gofs, .Vptr bpm pofs, .Vint (ir 0), .Vint (ir M), .Vint (ir n)] ∧
    CorePre m bg gofs gw rows bpm pofs perm M
  post _ m t v m' := t = E0 ∧ m' = m ∧
    v = .Vint (ir (if Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm then 1 else 0))

def entryTemps (bg : block) (gofs : ptrofs) (bpm : block) (pofs : ptrofs) (n M : Nat) : temp_env :=
  PTree.set id.n (.Vint (ir n)) (PTree.set id.m (.Vint (ir M))
    (PTree.set id.digraph (.Vint (ir 0)) (PTree.set id.perm (.Vptr bpm pofs)
      (PTree.set id.g (.Vptr bg gofs) (create_undef_temps Source.dense.fn.isautom_core.fn_temps)))))

theorem isautomCore_satisfies {xi : ExternalCalls} {n : Nat} (bg : block) (gofs : ptrofs)
    (gw : Nat → Lib.Integers.int64) (rows : Array (VSet n)) (bpm : block) (pofs : ptrofs)
    (perm : Array Nat) (M : Nat) :
    Satisfies xi ge (.Internal Source.dense.fn.isautom_core) (coreSpec bg gofs gw rows bpm pofs perm M) := by
  -- `isautom_core` is recorded: its post carries the certificate
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = entryTemps bg gofs bpm pofs n M ∧ m = m₀) ?_ ?_ (record := by
      intro R hR eq
      simp only [recordedFunctions, List.mem_cons, List.mem_nil_iff, or_false] at hR
      rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · intro args m t v m' _ hpost
        exact ⟨hpost.1, hpost.2.2.2⟩
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, entryTemps bg gofs bpm pofs n M, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hg, hparr, hps, hM1, hM64, hnM, hn0, hd⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [Source.dense.fn.isautom_core.fn_body_eq, body_eq]
    have hcert := cert_core (sg := Genv.to_senv ge.genv_genv) hg hparr hps hn0 hM1 hM64 hnM hd
    have hn : n < 2147483648 := by omega
    have hf : Frame m (entryTemps bg gofs bpm pofs n M) bg gofs gw rows bpm pofs perm M :=
      { hg := by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
        hperm := by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
        hm := by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
        hn := by simp (config := {decide := true}) only [entryTemps, temps_gss]
        hdig := by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
        graph := hg, parr := hparr, psmall := hps, M1 := hM1, M64 := hM64,
        nM := hnM }
    let base := intOfZ (Ptrofs.unsigned gofs)
    let le0 := entryTemps bg gofs bpm pofs n M
    let Oth := fun le' : temp_env => Keep isTemps le0 le'
    let I := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
      e' = empty_env ∧ m' = m ∧ ∃ c, c ≤ n ∧ k = n - c ∧ PTree.get id.i le' = some (.Vint (ir c)) ∧
        PTree.get id.pg le' = some (.Vptr bg (ptrTo base 8 (M * c))) ∧
        (∀ v < c, RowOK rows perm v) ∧ Oth le'
    let J := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
      e' = empty_env ∧ m' = m ∧ ∃ c, c < n ∧ k = n - c ∧ PTree.get id.i le' = some (.Vint (ir c)) ∧
        PTree.get id.pg le' = some (.Vptr bg (ptrTo base 8 (M * c))) ∧
        (∀ v < c + 1, RowOK rows perm v) ∧ Oth le'
    simp only [body]
    wp_step; wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hf.hg]
    apply wp_set_eval
    simp only [Exec.evalExpr]
    refine wp_loop (I := I) (J := J) ?_ ?_ (n := n - 0)
      ⟨rfl, rfl, rfl, 0, Nat.zero_le _, rfl, temps_gss _ _ _, by
        rw [temps_gso _ _ (by decide), temps_gss, Nat.mul_zero, Graph.ptrTo_zero],
        fun v hv => absurd hv (by omega), Keep.set (by decide) (Keep.set (by decide) (Keep.refl _ _))⟩
    · rintro k t e' le' m' ⟨rfl, rfl, rfl, c, hc, rfl, hi, hpg, hrows, ho⟩
      have hf' := hf.temps ho
      wp_step; wp_step; wp_step
      apply wp_if_eval
      rw [Exec.evalExpr, show Exec.evalExpr ge empty_env le' _ (tv id.i) = _ from hi,
        show Exec.evalExpr ge empty_env le' _ (tv id.n) = _ from hf'.hn]
      simp only [typeof, cop]
      rw [ir_lt (a := (c : Int)) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases hcn : c < n
      · rw [ite_eq_left (by simpa using hcn)]
        apply wp_skip
        have hpc := hps c hcn
        have hpe := eval_at (ge := ge) (e := empty_env) hparr hn id.perm hf'.hperm (tv id.i) c hcn hi rfl
        wp_step; wp_step; wp_step
        apply wp_set_eval
        have e1 : Exec.evalExpr ge empty_env le' m' (.Ecast (Set.pv id.g) (tptr tulong)) =
            some (.Vptr bg gofs) := by simp only [Exec.evalExpr, hf'.hg, typeof, cop]
        have e3 : Exec.evalExpr ge empty_env le' m' (.Ecast (permAt (tv id.i)) tulong) =
            some (.Vlong (lr (perm[c]! : Int))) := by
          rw [Exec.evalExpr, hpe]
          simp only [ints, typeof, cop, cast_int_long_ir (a := (perm[c]! : Int)) ⟨by omega, by omega⟩]
        rw [Exec.evalExpr, e1, Exec.evalExpr, show Exec.evalExpr ge empty_env le' m' (tv id.m) = _ from hf'.hm, e3]
        simp only [typeof, cop, Graph.mul_lr (show M < 2147483648 by omega)]
        have hpgpv : Ptrofs.add gofs (Ptrofs.mul (Ptrofs.repr (Cfrontend.Ctypes.sizeof ge.genv_cenv tulong))
            (Ptrofs.of_int64 (lr ((M : Int) * (perm[c]! : Int))))) = ptrTo base 8 (M * perm[c]!) := by
          rw [show ((M : Int) * (perm[c]! : Int)) = ((M * perm[c]! : Nat) : Int) by push_cast; rfl]
          exact Graph.add_ptrTo_long _ _ _
        rw [hpgpv]
        let le2 := PTree.set id.pgp (.Vptr bg (ptrTo base 8 (M * perm[c]!))) le'
        have ho2 : ∀ x, x ≠ id.pgp → PTree.get x le2 = PTree.get x le' := fun x hx => temps_gso _ _ hx
        wp_step; wp_step; wp_step; wp_step
        apply wp_if_eval
        simp only [Exec.evalExpr]
        rw [ho2 _ (by decide), hf'.hdig]
        simp only [typeof, cop]
        rw [ite_eq_right (by decide)]
        wp_step; wp_step
        apply wp_set_eval
        simp only [Exec.evalExpr]
        rw [ho2 _ (by decide), hi]
        simp only [typeof, cop]
        apply wp_set_eval
        simp only [Exec.evalExpr, temps_gss]
        have hk3 : Keep isTemps le' (PTree.set id.pos (.Vint (ir (c : Int)))
            (PTree.set id.t1 (.Vint (ir (c : Int))) le2)) :=
          Keep.set (by decide) (Keep.set (by decide) (Keep.set (by decide) (Keep.refl _ _)))
        refine wp_scan (v := c) (hf'.temps hk3) hcn ?_ ?_ (temps_gss _ _ _) ?_ ?_
        · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), ho2 _ (by decide)]; exact hpg
        · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]
        · intro hrow le5 ho5
          refine ⟨by simp, rfl, rfl, c, hcn, rfl, ?_, ?_, fun v hv => ?_,
            ho.trans (hk3.trans (ho5.mono scan_sub))⟩
          · rw [ho5 _ (by decide), temps_gso _ _ (by decide),
              temps_gso _ _ (by decide), ho2 _ (by decide)]; exact hi
          · rw [ho5 _ (by decide), temps_gso _ _ (by decide),
              temps_gso _ _ (by decide), ho2 _ (by decide)]; exact hpg
          · rcases Nat.lt_or_ge v c with h | h
            · exact hrows v h
            · rw [show v = c by omega]; exact hrow
        · intro hbad
          have : Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm = false := by
            cases hh : Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm with
            | false => rfl
            | true => exact absurd ((isautom_iff_rows rows perm).1 hh c hcn) hbad
          have hv : (.Vlong (lr 0) : val) = coreRes rows perm := by rw [coreRes, this]; rfl
          exact ⟨by simp, rfl, hv, hv ▸ hcert⟩
      · rw [ite_eq_right (by simpa using hcn)]
        apply wp_break
        have hall : ∀ v < n, RowOK rows perm v := fun v hv => hrows v (by omega)
        wp_step; wp_step
        apply wp_return_some_eval
        simp only [Exec.evalExpr, typeof, cop, Source.dense.fn.isautom_core.fn_return_eq,
          Nextelement.free_empty]
        have hv : (.Vlong (lr 1) : val) = coreRes rows perm := by
          rw [coreRes, (isautom_iff_rows rows perm).2 hall]; rfl
        exact ⟨by simp, rfl, hv, hv ▸ hcert⟩
    · rintro k t e' le' m' ⟨rfl, rfl, rfl, c, hcn, rfl, hi, hpg, hrows, ho⟩
      have hf' := hf.temps ho
      wp_step; wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, hpg, hf'.hm, typeof, cop]
      rw [Prune.Long.add_ptrTo8 _ _ _ _ (by omega)]
      apply wp_set_eval
      simp only [Exec.evalExpr]
      rw [temps_gso _ _ (by decide), hi]
      simp only [typeof, cop, ir_add]
      refine ⟨n - (c + 1), by omega, by simp, rfl, rfl, c + 1, by omega, rfl, by rw [temps_gss]; rfl,
        ?_, hrows, Keep.set (by decide) (Keep.set (by decide) ho)⟩
      rw [temps_gso _ _ (by decide), temps_gss, Nat.mul_succ]

/-- `isautom`'s temporaries on entry. -/
def wrapTemps (bg : block) (gofs : ptrofs) (bpm : block) (pofs : ptrofs) (n M : Nat) : temp_env :=
  PTree.set id.n (.Vint (ir n)) (PTree.set id.m (.Vint (ir M))
    (PTree.set id.digraph (.Vint (ir 0)) (PTree.set id.perm (.Vptr bpm pofs)
      (PTree.set id.g (.Vptr bg gofs) (create_undef_temps Source.dense.fn.isautom.fn_temps)))))

theorem isautom_satisfies {xi : ExternalCalls} {n : Nat} (bg : block) (gofs : ptrofs)
    (gw : Nat → Lib.Integers.int64) (rows : Array (VSet n)) (bpm : block) (pofs : ptrofs)
    (perm : Array Nat) (M : Nat) :
    Satisfies xi ge (.Internal Source.dense.fn.isautom) (isautomSpec bg gofs gw rows bpm pofs perm M) := by
  -- `isautom` has `isautom_core`'s parameters, but not its temporaries
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = wrapTemps bg gofs bpm pofs n M ∧ m = m₀) ?_ ?_ (record := by
      intro R hR eq
      simp only [recordedFunctions, List.mem_cons, List.mem_nil_iff, or_false] at hR
      rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, wrapTemps bg gofs bpm pofs n M, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hpre⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [Source.dense.fn.isautom.fn_body_eq, wrapper_eq]
    simp only [wrapper]
    wp_step; wp_step; wp_step
    refine wp_call (vf := .Vptr Block.isautomCore Ptrofs.zero)
      (targs := [tptr tulong, tptr tint, tint, tint, tint]) (tres := tlong) (cc := cc_default) _
      (coreSpec bg gofs gw rows bpm pofs perm M) (isautomCore_satisfies bg gofs gw rows bpm pofs perm M)
      rfl ?_ ?_ ?_ rfl ⟨rfl, hpre⟩ ?_
    · simp only [Exec.evalExpr, Exec.lvalOfVar,
        show PTree.get id.core (empty_env : env) = none from rfl,
        find_isautomCore, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
    · simp (config := {decide := true}) only [Exec.evalExprlist, Exec.evalExpr, wrapTemps, temps_gso,
        temps_gss, typeof]
      rfl
    · simp [Genv.find_funct, funct_isautomCore]
    rintro t v m' ⟨rfl, rfl, rfl, -⟩
    simp only [set_opttemp, E0_append]
    apply wp_return_some_eval
    simp only [Exec.evalExpr, temps_gss, typeof, Source.dense.fn.isautom.fn_return_eq,
      Nextelement.free_empty, coreRes]
    by_cases h : Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm = true
    · simp only [h, ite_true]; exact ⟨rfl, rfl, by rw [h]; rfl⟩
    · simp only [h, ite_false, Bool.false_eq_true]; exact ⟨rfl, rfl, by rw [eq_false_of_ne_true h]; rfl⟩

end NautyVerified.Proofs.Isautom
