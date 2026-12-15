import NautyVerified.Proofs.PutCore.C.Entry
import NautyVerified.Proofs.PermsetCore.C.Satisfies

/-!
# `nv_put_core` satisfies its specification

`denseCore_satisfies`, `sparseCore_satisfies`: the C function `nv_put_core` of each link
satisfies `PutCore.funSpec`. From `pre_start`'s `Start`, the body sets `k = len = 0`, runs the
loop (`wp_coreLoop`, following the model's `loop` to its final state `sF`) and returns
`(k << 32) | len`. The exit memory differs from the entry memory only inside `buf`, which holds
plain bytes, `sF.buf`. So the footprint call's semantics yields the same result
(`sem_of_agrees`), certifying the call (`PutCore.Cert`).
-/

namespace NautyVerified.Proofs.PutCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Hybrid.Footprint
open NautyVerified.PutCore (Par Dom Small cap limit St)
open NautyVerified.Proofs.RefineCells (base)
open NautyVerified.RefineCells (natByte)
open NautyVerified.Proofs.PermsetCore (norepet_of_nodup disjoint_of)
open CompCert4Lean.Cfrontend.Cop (cast_int_long sem_cast)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls} {ge : genv}

theorem length_text_le (x : Nat) : (PutCore.text x).length ≤ 5 := by
  unfold PutCore.text; repeat' split
  all_goals simp

/-- The final state's counts fit the result's fields. -/
theorem loop_bound (P : Par) : ∀ (F : Nat) (s : St), P.j + s.k < P.n → P.pos + s.len ≤ limit →
    (PutCore.loop P F s).k ≤ P.n ∧ (PutCore.loop P F s).len ≤ limit + 5
  | 0, s, h1, h2 => by simp only [PutCore.loop]; omega
  | F + 1, s, h1, h2 => by
    simp only [PutCore.loop]
    have ht := length_text_le (P.a (P.j + s.k)).toNat
    split
    · omega
    · split
      · simp only; omega
      · rename_i hc
        exact loop_bound P F _ (by simp only; omega) (by simp only; omega)

/-- `buf`'s region is the written one. -/
theorem pc_written (ba : block) (oa : ptrofs) (bb : block) (ob : ptrofs) (N : Nat) :
    ∀ z : Z, base ob ≤ intOfZ z → intOfZ z < base ob + cap →
      InWritten (pcLocs ba oa bb ob N) bb z :=
  fun _ h1 h2 => ⟨⟨bb, ob, cap, true, false⟩, by simp [pcLocs], rfl, rfl, h1, h2⟩

/-- The certificate from the exit memory: it agrees with the entry memory outside `buf`, and
`buf` holds plain bytes, `sF.buf`. -/
theorem Start.cert {args : List val} {m : mem} (S : Start args m) (g : Senv.t) {m' : mem}
    (hag : Agrees m (pcLocs S.ba S.oa S.bb S.ob S.P.n) m') (hB : BufAt m' S.bb S.ob S.sF.buf) :
    PutCore.Cert g args m (.Vlong (ln (PutCore.result S.sF))) m' := by
  have hargs := S.args_eq
  refine sem_of_agrees (S := PutCore.spec) (ptrs := []) ?_ ?_ S.located ?_ S.read S.ran rfl ?_
    hag ?_
  · intro a ha
    rw [hargs] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> trivial
  · rfl
  · simp only [PutCore.spec, fieldLocs, List.nil_append, Disjoint, pcLocs, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true, Apart]
    exact ⟨.inl S.distinct, fun _ h => h.elim⟩
  · intro p hp hw
    simp only [pcLocs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · cases hw
    · exact ⟨by simp [hB.len], S.wrb⟩
  · intro p hp hw
    simp only [pcLocs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · cases hw
    · show Mem.loadbytes m' S.bb (Ptrofs.unsigned S.ob) (ZArith.BinInt.Z.of_nat cap) = _
      rw [zofNat', show Ptrofs.unsigned S.ob = zOfInt (base S.ob) from (zOfInt_intOfZ _).symm, hB.load]
      simp [bytesOf, List.map_map, Function.comp_def]

theorem cast_ss (x : Lib.Integers.int64) (m : mem) : sem_cast (.Vlong x) tlong tlong m = some (.Vlong x) := rfl

set_option maxHeartbeats 1000000 in
/-- The body, from temporaries holding the arguments. -/
theorem core_wp (I : Ids) (hI : I = denseIds ∨ I = sparseIds) {f : function}
    (hret : f.fn_return = tlong) {args : List val} {m : mem} (S : Start args m) {le : temp_env}
    (T : Tmp I le S.P S.ba S.oa S.bb S.ob) {Q : Post}
    (hQ : ∀ m', (∀ g, PutCore.Cert g args m (.Vlong (ln (PutCore.result S.sF))) m') →
      BufAt m' S.bb S.ob S.sF.buf → Stores m m' S.bb (pcLocs S.ba S.oa S.bb S.ob S.P.n) →
      Q.ret E0 (.Vlong (ln (PutCore.result S.sF))) m') :
    Wp xi ge f (coreBody I) Q empty_env le m := by
  have hD := S.dom
  have hr := S.run
  simp only [PutCore.run, if_pos hD, Option.some.injEq] at hr
  have C : LoopCtx S.P m S.ba S.oa S.bb S.ob (pcLocs S.ba S.oa S.bb S.ob S.P.n) :=
    ⟨hD, S.load, S.afit, S.distinct, pc_written _ _ _ _ _⟩
  have hjn := hD.j_lt
  have hn31 := hD.n_lt
  have hpl := hD.pos_le
  refine wp_sset (v := .Vlong (ln 0)) (by simp only [Exec.evalExpr, typeof, cast_is, k0]) ?_
  refine wp_sset (v := .Vlong (ln 0)) (by simp only [Exec.evalExpr, typeof, cast_is, k0]) ?_
  generalize hle0 : PTree.set id.len (.Vlong (ln 0)) (PTree.set id.k (.Vlong (ln 0)) le) = le0
  have T0 : Tmp I le0 S.P S.ba S.oa S.bb S.ob := T.of fun x hx => by
    rw [← hle0]
    rcases hI with rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [temps_gso]
  apply wp_seq
  refine wp_coreLoop I hI C (R := S.sF) (w := S.P.n - (S.P.j + 0)) (le := le0) (m := m)
    ⟨⟨0, 0, S.P.buf⟩, rfl, by simp only; omega, by simp only; omega, by rw [Nat.add_zero]; exact hr, T0,
      by rw [← hle0]; simp (config := {decide := true}) only [temps_gso, temps_gss],
      by rw [← hle0]; simp only [temps_gss], S.buf, Stores.refl _ _ _⟩ ?_
  rintro le' m' ⟨T', hk, hlen, hB, hs⟩
  simp only [seqPost, after_E0']
  have hb := loop_bound S.P (S.P.n - (S.P.j + 0)) ⟨0, 0, S.P.buf⟩ (by simp only; omega)
    (by simp only; omega)
  rw [show (⟨0, 0, S.P.buf⟩ : St) = ⟨0, 0, S.P.buf⟩ from rfl, Nat.add_zero] at hb
  have hsF : PutCore.loop S.P (S.P.n - S.P.j) ⟨0, 0, S.P.buf⟩ = S.sF := hr
  rw [hsF] at hb
  have hl0 : limit = 32744 := rfl
  apply wp_sk
  apply wp_return_some_eval
  simp only [Exec.evalExpr, hk, hlen, typeof, shl_si, sh32.1, sh32.2, ite_true,
    shlN _ 32 (by decide), or_ss, orN (k := S.sF.k) (l := S.sF.len) (by omega) (by omega), hret,
    cast_ss, show blocks_of_env ge empty_env = [] from rfl, Mem.free_list]
  have hB' : BufAt m' S.bb S.ob S.sF.buf := by simpa only [hsF] using hB
  exact hQ m' (fun g => S.cert g hs.agrees hB') hB' hs

theorem bind_dense {args : List val} {m : mem} (S : Start args m) :
    bind_parameter_temps dense.fn.nv_put_core.fn_params args
      (create_undef_temps dense.fn.nv_put_core.fn_temps) =
    some (PTree.set denseIds.buf (.Vptr S.bb S.ob) (PTree.set id.pos (.Vlong S.pl)
      (PTree.set id.j (.Vlong S.jl) (PTree.set id.n (.Vlong S.nl) (PTree.set id.a (.Vptr S.ba S.oa)
        (create_undef_temps dense.fn.nv_put_core.fn_temps)))))) := by
  cases S; subst_vars; rfl

theorem bind_sparse {args : List val} {m : mem} (S : Start args m) :
    bind_parameter_temps sparse.fn.nv_put_core.fn_params args
      (create_undef_temps sparse.fn.nv_put_core.fn_temps) =
    some (PTree.set sparseIds.buf (.Vptr S.bb S.ob) (PTree.set id.pos (.Vlong S.pl)
      (PTree.set id.j (.Vlong S.jl) (PTree.set id.n (.Vlong S.nl) (PTree.set id.a (.Vptr S.ba S.oa)
        (create_undef_temps sparse.fn.nv_put_core.fn_temps)))))) := by
  cases S; subst_vars; rfl

/-- The temporaries on entry. -/
def entryTemps (I : Ids) (f : function) {args : List val} {m : mem} (S : Start args m) : temp_env :=
  PTree.set I.buf (.Vptr S.bb S.ob) (PTree.set id.pos (.Vlong S.pl)
    (PTree.set id.j (.Vlong S.jl) (PTree.set id.n (.Vlong S.nl) (PTree.set id.a (.Vptr S.ba S.oa)
      (create_undef_temps f.fn_temps)))))

theorem entry_tmp (I : Ids) (hI : I = denseIds ∨ I = sparseIds) (f : function) {args : List val}
    {m : mem} (S : Start args m) : Tmp I (entryTemps I f S) S.P S.ba S.oa S.bb S.ob := by
  rcases hI with rfl | rfl <;>
  exact ⟨by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss],
    by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, S.n_eq],
    by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, S.j_eq],
    by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, S.pos_eq],
    by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]⟩

/-- The dense link's `nv_put_core` satisfies its specification. -/
theorem denseCore_satisfies :
    Satisfies xi ge (.Internal dense.fn.nv_put_core) (PutCore.funSpec ge) := by
  refine satisfies_internal (Entry := fun args m₀ e le m =>
    ∃ S : Start args m₀, e = empty_env ∧ le = entryTemps denseIds dense.fn.nv_put_core S ∧ m = m₀)
    ?_ ?_ (record := ?_)
  · rintro args m hp
    obtain ⟨S⟩ := pre_start hp
    refine ⟨empty_env, entryTemps denseIds dense.fn.nv_put_core S, m, ⟨?_, ?_, ?_, .nil _ _, ?_⟩, S,
      rfl, rfl, rfl⟩
    · exact .nil _
    · exact norepet_of_nodup (by decide)
    · exact disjoint_of (by decide)
    · exact bind_dense S
  · rintro args m₀ -
    rw [triple_iff_wp]
    rintro e le m ⟨S, rfl, rfl, rfl⟩
    rw [dense.fn.nv_put_core.fn_body_eq, dense_core_body]
    exact core_wp denseIds (.inl rfl) rfl S (entry_tmp denseIds (.inl rfl) _ S)
      fun m' hc _ _ => ⟨rfl, hc _⟩
  · intro R hR heq args m t v m' _ hpost
    simp only [recordedFunctions, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact hpost
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)

/-- The sparse link's `nv_put_core` satisfies its specification. -/
theorem sparseCore_satisfies :
    Satisfies xi ge (.Internal sparse.fn.nv_put_core) (PutCore.funSpec ge) := by
  refine satisfies_internal (Entry := fun args m₀ e le m =>
    ∃ S : Start args m₀, e = empty_env ∧ le = entryTemps sparseIds sparse.fn.nv_put_core S ∧ m = m₀)
    ?_ ?_ (record := ?_)
  · rintro args m hp
    obtain ⟨S⟩ := pre_start hp
    refine ⟨empty_env, entryTemps sparseIds sparse.fn.nv_put_core S, m, ⟨?_, ?_, ?_, .nil _ _, ?_⟩, S,
      rfl, rfl, rfl⟩
    · exact .nil _
    · exact norepet_of_nodup (by decide)
    · exact disjoint_of (by decide)
    · exact bind_sparse S
  · rintro args m₀ -
    rw [triple_iff_wp]
    rintro e le m ⟨S, rfl, rfl, rfl⟩
    rw [sparse.fn.nv_put_core.fn_body_eq, sparse_core_body]
    exact core_wp sparseIds (.inr rfl) rfl S (entry_tmp sparseIds (.inr rfl) _ S)
      fun m' hc _ _ => ⟨rfl, hc _⟩
  · intro R hR heq args m t v m' _ hpost
    simp only [recordedFunctions, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact hpost
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)

end NautyVerified.Proofs.PutCore
