import NautyVerified.Proofs.Harness.IOEnv
import NautyVerified.Proofs.Harness.Spec
import NautyVerified.Proofs.Search.Spec
import NautyVerified.Proofs.Nextelement.Satisfies

/-!
# The harness's automorphism callback

`emit_generator(count, perm, orbits, numorbits, stabvertex, n)` runs
`op = nv_put(0, 1); op = nv_put_ints(op, perm, n); nv_flush(op);`, writing
`1` and then `perm[0..n)` as one flushed segment. The dense and the sparse
harness have this Clight up to the identifiers of `op` and of the three
functions (`emitFnOf`). `automCb_emitAt` is `AutomCb` for its block in any
`NautyEnv` environment with a `PutEnv` whose output buffer is the
`NautyEnv`'s; `automCb_emit` is the dense instance.
-/

namespace NautyVerified.Proofs.Search

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Harness (PutEnv putDense wp_putG wp_putIntsG wp_flushG)

set_option linter.unusedSimpArgs false

/-- `emit_generator`'s body, for the identifiers of `op` and of `nv_put`,
`nv_put_ints` and `nv_flush`. -/
def emitBodyOf (op idPut idPutInts idFlush : ident) : statement :=
  .Ssequence
    (.Ssequence (.Ssequence .Sskip
        (.Scall (some (idOf 703)) (.Evar idPut (tfun [tint, tlong] tint)) [ci 0 tint, ci 1 tint]))
      (.Sset op (.Etempvar (idOf 703) tint)))
    (.Ssequence
      (.Ssequence (.Ssequence .Sskip
          (.Scall (some (idOf 704)) (.Evar idPutInts (tfun [tint, tptr tint, tlong] tint))
            [.Etempvar op tint, .Etempvar dense.id.perm (tptr tint), .Etempvar dense.id.n tint]))
        (.Sset op (.Etempvar (idOf 704) tint)))
      (.Ssequence .Sskip (.Scall none (.Evar idFlush (tfun [tint] .Tvoid)) [.Etempvar op tint])))

/-- `emit_generator`'s parameters. -/
abbrev emitParams : List (ident × Cfrontend.Ctypes.type) :=
  [(dense.id.count, tint), (dense.id.perm, tptr tint), (dense.id.orbits, tptr tint),
    (dense.id.numorbits, tint), (dense.id.stabvertex, tint), (dense.id.n, tint)]

/-- `emit_generator`, for the identifiers of `op` and of `nv_put`,
`nv_put_ints` and `nv_flush`. -/
def emitFnOf (op idPut idPutInts idFlush : ident) : function where
  fn_return := .Tvoid
  fn_callconv := cc_default
  fn_params := emitParams
  fn_vars := []
  fn_temps := [(op, tint), (idOf 704, tint), (idOf 703, tint)]
  fn_body := emitBodyOf op idPut idPutInts idFlush

kernel_rfl emit_fn_eq : dense.fn.«dense_main:emit_generator» =
  emitFnOf (idOf 66243) dense.id.nv_put dense.id.nv_put_ints dense.id.nv_flush

kernel_rfl funct_emitGenerator : Genv.find_funct_ptr ge.genv_genv Harness.Block.emitGenerator =
  some (.Internal dense.fn.«dense_main:emit_generator»)

/-- The parameters' identifiers and the two call temporaries. -/
abbrev emitIds : List ident := [dense.id.count, dense.id.perm, dense.id.orbits, dense.id.numorbits,
  dense.id.stabvertex, dense.id.n, idOf 703, idOf 704]

/-- The temporaries on entry. -/
def emitTemps (op : ident) (count : Lib.Integers.int) (bp : block) (pofs : ptrofs) (bo : block)
    (oofs : ptrofs) (no sv : Lib.Integers.int) (n : Nat) : temp_env :=
  PTree.set dense.id.n (.Vint (ir n)) (PTree.set dense.id.stabvertex (.Vint sv)
    (PTree.set dense.id.numorbits (.Vint no) (PTree.set dense.id.orbits (.Vptr bo oofs)
      (PTree.set dense.id.perm (.Vptr bp pofs) (PTree.set dense.id.count (.Vint count)
        (create_undef_temps [(op, tint), (idOf 704, tint), (idOf 703, tint)]))))))

/-- The values written for a generator: `perm[0..n)`. -/
def permVals (p : Array Nat) (n : Nat) : List Int := (List.range n).map fun i => ((p[i]! : Nat) : Int)

theorem permVals_get {p : Array Nat} {n i : Nat} (hi : i < n) : (permVals p n)[i]! = (p[i]! : Int) := by
  simp [permVals, List.getElem!_eq_getElem?_getD, hi]

theorem length_permVals (p : Array Nat) (n : Nat) : (permVals p n).length = n := by
  simp [permVals]

section
variable {ge : genv} [E : NautyEnv ge] (io : PutEnv ge)

include io in
theorem automCb_emitAt (hob : io.ob = E.outbuf) (hpis : io.bPis = E.pis) {op : ident} (hop : op ∉ emitIds) {bE : block}
    (hfE : Genv.find_funct_ptr ge.genv_genv bE =
      some (.Internal (emitFnOf op io.idPut io.idPutInts io.idFlush))) :
    AutomCb Statement.xi bE := by
  refine ⟨.Internal (emitFnOf op io.idPut io.idPutInts io.idFlush), by simp [Genv.find_funct, hfE],
    rfl, ?_⟩
  intro count bp pofs p n bo oofs no sv
  simp only [emitIds, List.mem_cons, List.not_mem_nil, or_false, not_or] at hop
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hop
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = emitTemps op count bp pofs bo oofs no sv n ∧ m = m₀) ?_ ?_
    (fun eq => absurd (congrArg (fun g : function => g.fn_params.map Prod.fst) eq)
      (by show ¬ emitParams.map Prod.fst = _; decide +kernel))
    (record := fun R mem eq => absurd eq (Logic.unrecorded_of_params (by
      show (Logic.recordedFunctions.all fun R => R.fn.fn_params.map Prod.fst !=
        emitParams.map Prod.fst) = true
      decide +kernel) R mem))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, emitTemps op count bp pofs bo oofs no sv n, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩,
      rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (show (var_names emitParams).Nodup by decide)
    · refine Nextelement.disjoint_of fun x hx y hy => ?_
      simp only [emitFnOf, var_names, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hy with rfl | rfl | rfl <;>
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | (intro h; simp_all)
  · rintro args m₀ ⟨rfl, harr, hn, hps, hpi, hne⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    show Wp _ _ _ (emitBodyOf op io.idPut io.idPutInts io.idFlush) _ _ _ _
    have hpv : PTree.get dense.id.perm (emitTemps op count bp pofs bo oofs no sv n) =
        some (.Vptr bp pofs) := by
      simp (config := {decide := true}) only [emitTemps, temps_gso, temps_gss]
    have hnv : PTree.get dense.id.n (emitTemps op count bp pofs bo oofs no sv n) =
        some (.Vint (ir n)) := by
      simp (config := {decide := true}) only [emitTemps, temps_gss]
    simp only [emitBodyOf]
    wp_step; wp_step; wp_step; wp_step
    refine wp_putG io (idOf 703) (P := []) (x := 1) rfl
      (by simp only [Exec.evalExprlist, Exec.evalExpr, typeof, cop, List.length_nil,
        cast_int_long_ir (a := 1) ⟨by decide, by decide⟩]; rfl)
      (by simp [IO.putMax, Statement.nvCap]) (by decide) (by decide) (by simp) ?_
    intro t1 P1 hP1 ha1
    simp only [seqPost, Post.after]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    try simp only [seqPost, Post.after]
    have hb1 : ∀ c ∈ P1, c < 256 :=
      ha1.emits.bytes (by simp) (by simp) (IO.lineD_lt 1)
    wp_step; wp_step; wp_step; wp_step
    have hpv1 : PTree.get dense.id.perm (PTree.set op (.Vint (ir P1.length))
        (PTree.set (idOf 703) (.Vint (ir P1.length)) (emitTemps op count bp pofs bo oofs no sv n))) =
        some (.Vptr bp pofs) := by
      rw [temps_gso _ _ (Ne.symm h2), temps_gso _ _ (by decide)]; exact hpv
    have hnv1 : PTree.get dense.id.n (PTree.set op (.Vint (ir P1.length))
        (PTree.set (idOf 703) (.Vint (ir P1.length)) (emitTemps op count bp pofs bo oofs no sv n))) =
        some (.Vint (ir n)) := by
      rw [temps_gso _ _ (Ne.symm h6), temps_gso _ _ (by decide)]; exact hnv
    have hxs : (permVals p n).length = n := length_permVals p n
    refine wp_putIntsG io (idOf 704) (P := P1) (b := bp) (ofs := pofs) (xs := permVals p n) rfl
      (by simp only [Exec.evalExprlist, Exec.evalExpr, typeof, cop, temps_gss, hpv1, hnv1, hxs,
        cast_int_long_ir (a := n) ⟨by omega, by omega⟩])
      hP1 (by omega) hb1
      (by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have := hps i (List.mem_range.1 hi)
        omega)
      (by
        rw [hxs]
        refine harr.congr fun i hi => ?_
        simp only [ints, permVals_get hi]) (hpis ▸ hpi) (hpis ▸ hne) ?_
    intro t2 P2 m2 hP2 ha2 hu2 hv2 hp2 hpi2
    simp only [seqPost, Post.after]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    try simp only [seqPost, Post.after]
    have hb2 : ∀ c ∈ P2, c < 256 :=
      ha2.emits.bytes (by unfold IO.putMax at hP1; omega) hb1 (IO.flatMap_lineD_lt _)
    wp_step; wp_step
    refine wp_flushG io (P := P2) rfl
      (by simp only [Exec.evalExprlist, Exec.evalExpr, typeof, cop, temps_gss]) hP2 hb2 ?_
    intro t3 ha3
    refine ⟨_, Nextelement.free_empty _, ?_, hpis ▸ hu2, hv2, hp2, hpis ▸ hpi2⟩
    have hall := (ha1.append ha2).append ha3
    rw [hob] at hall
    show Writes (E := E) _ _
    have e : genWords p n = 1 :: permVals p n := rfl
    rw [e]
    simp only [E0, List.append_nil, List.nil_append, List.append_assoc] at hall ⊢
    simp only [Writes, List.flatMap_cons]
    rw [← IO.tapp_assoc]
    simpa using hall

end

/-- The dense program's callback. -/
theorem automCb_emit : AutomCb Statement.xi Harness.Block.emitGenerator :=
  automCb_emitAt putDense rfl rfl (op := idOf 66243) (by decide)
    (by rw [funct_emitGenerator, emit_fn_eq]; rfl)

end NautyVerified.Proofs.Search
