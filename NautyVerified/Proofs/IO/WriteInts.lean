import NautyVerified.Proofs.IO.WriteIntsOps

/-!
# The new `nv_put_ints` meets `putIntsSpecB`

c/opt/nv_io.c's `nv_put_ints` (`PutCore.intsBody`): for each `a[j]`, the flush check, then
either the fast path (`a[j]` in `[0, 9999]`: `nv_put_core` writes the lines of a run of
`a[j], a[j+1], ...` into `nv_pis`, which the loop copies byte by byte into `nv_outbuf`) or the
slow path (`nv_put`'s body). The loop invariant carries the memory, which only `nv_pis`'s
block changes (`Unch`), with the array, the permissions and `PisOk`.

The call's premise `CallPre.j_lt` comes from the loop test `j < n` (`j_lt_of_test`).
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Proofs.PutCore (Ids denseIds sparseIds ln callSpec CallPre CallPost intsBody)
open NautyVerified.Proofs.RefineCells (base)
open NautyVerified.Proofs.IO.PutAux NautyVerified.Proofs.IO.IntsAux

set_option linter.unusedSimpArgs false

namespace IntsAux

/-- The loop test `j < n`, for `j` holding `k` and `n` holding `L`, evaluates to `decide (k < L)`. -/
theorem eval_test {ge : genv} {le : temp_env} {m : mem} {k L : Nat} (hk : k < 2 ^ 63) (hL : L < 2 ^ 63)
    (hj : PTree.get PutCore.id.j le = some (.Vlong (ln k)))
    (hn : PTree.get PutCore.id.n le = some (.Vlong (ln L))) :
    Exec.evalExpr ge empty_env le m (.Ebinop .Olt (PutCore.tl PutCore.id.j) (PutCore.tl PutCore.id.n) tint) =
      some (Val.of_bool (decide (k < L))) := by
  simp only [Exec.evalExpr, hj, hn, typeof, lt_ll', PutCore.ltN hk hL]

/-- `CallPre.j_lt` from the loop test: when `j < n` evaluates to true, `j`'s value `k` is below
`n`'s value `L`. -/
theorem j_lt_of_test {ge : genv} {le : temp_env} {m : mem} {k L : Nat} (hk : k < 2 ^ 63) (hL : L < 2 ^ 63)
    (hj : PTree.get PutCore.id.j le = some (.Vlong (ln k)))
    (hn : PTree.get PutCore.id.n le = some (.Vlong (ln L)))
    (htest : Exec.evalExpr ge empty_env le m
      (.Ebinop .Olt (PutCore.tl PutCore.id.j) (PutCore.tl PutCore.id.n) tint) = some (Val.of_bool true)) :
    k < L := by
  rw [eval_test hk hL hj hn] at htest
  have h2 := congrArg (fun o : Option Common.Values.val => o.bind fun v => Cfrontend.Cop.bool_val v tint m) htest
  simp only [Option.bind, Exec.bool_of_bool, Option.some.injEq, decide_eq_true_eq] at h2
  exact h2

/-- The call's premises at `r = nv_put_core(a, n, j, (long)pos, nv_pis)`: `j < n` is the loop
test (`j_lt_of_test`). -/
theorem callPre_at {ge : genv} {le : temp_env} {m : mem} {b : block} {ofs : ptrofs} {xs : List Int}
    {bp : block} {k pos : Nat}
    (harr : ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) (fun i => .Vint (ir xs[i]!)) xs.length)
    (hints : ∀ x ∈ xs, -2 ^ 31 ≤ x ∧ x < 2 ^ 31) (hpis : PisOk m bp) (hb : b ≠ bp)
    (hn : xs.length < 2 ^ 31)
    (hj : PTree.get PutCore.id.j le = some (.Vlong (ln k)))
    (hnv : PTree.get PutCore.id.n le = some (.Vlong (ln xs.length))) (hk : k < 2 ^ 63)
    (htest : Exec.evalExpr ge empty_env le m
      (.Ebinop .Olt (PutCore.tl PutCore.id.j) (PutCore.tl PutCore.id.n) tint) = some (Val.of_bool true))
    (hsmall : NautyVerified.PutCore.Small xs[k]!) (hpos : pos ≤ NautyVerified.PutCore.limit) :
    CallPre m b ofs xs bp k pos where
  arr := harr
  ints := hints
  pis := hpis
  apart := hb
  j_lt := j_lt_of_test hk (by omega) hj hnv htest
  n_lt := hn
  first := hsmall
  pos_le := hpos

theorem flatMap_take_add (xs : List Int) (k K : Nat) :
    (xs.take (k + K)).flatMap lineD = (xs.take k).flatMap lineD ++ ((xs.drop k).take K).flatMap lineD := by
  rw [List.take_add, List.flatMap_append]

theorem perm_iff_of_access {m m' : mem} (h : m'.mem_access = m.mem_access) (z : block) (o : Z)
    (k : CompCert4Lean.Common.Memtype.perm_kind) (p : CompCert4Lean.Common.Memtype.permission) :
    Mem.perm m z o k p ↔ Mem.perm m' z o k p := by
  unfold Mem.perm; rw [h]

theorem valid_iff_of_next {m m' : mem} (h : m'.nextblock = m.nextblock) (z : block) :
    Mem.valid_block m z ↔ Mem.valid_block m' z := by
  unfold Mem.valid_block; rw [h]

theorem lval_pis {ge : genv} {I : Ids} {bp : block}
    (hpis : Genv.find_symbol ge.genv_genv I.pis = some bp) :
    Exec.lvalOfVar ge empty_env I.pis (tarray tuchar 32768) = some (bp, Ptrofs.zero, .Full) := by
  simp [Exec.lvalOfVar, empty_env, hpis]

theorem eval_pis {ge : genv} {I : Ids} {bp : block}
    (hpis : Genv.find_symbol ge.genv_genv I.pis = some bp) (le : temp_env) (m : mem) :
    Exec.evalExpr ge empty_env le m (PutCore.pisArr I) = some (.Vptr bp Ptrofs.zero) := by
  simp only [Exec.evalExpr, lval_pis hpis, Exec.derefLoc, Cfrontend.Ctypes.access_mode]

theorem base_zero_ln {ce : composite_env} {c : Nat} (h : c < 2 ^ 63) :
    base (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (sizeof ce tuchar)) (Ptrofs.of_int64 (ln c)))) = c := by
  unfold base
  rw [PutCore.sizeof_tuchar, show (zOfInt 1 : Z) = zOfInt ((1 : Nat) : Int) from rfl, PutCore.addr_ln (sz := 1) (by decide) (by rw [show base Ptrofs.zero = 0 from rfl]; omega),
    intOfZ_zOfInt, show base Ptrofs.zero = 0 from rfl]
  omega

/-- The fast path: `r = nv_put_core(a, n, j, (long)pos, nv_pis)`, the unpacking, the two
copies into `nv_outbuf`, `pos += m; continue;`. -/
theorem wp_fast (I : Ids) (hI : I = denseIds ∨ I = sparseIds) {ge : genv}
    (E : OutEnv ge I.sw I.ob) {f : function} {Q : Post} {le : temp_env} {m : mem}
    {bp bc : block} (hpis : Genv.find_symbol ge.genv_genv I.pis = some bp)
    (hcore : Genv.find_symbol ge.genv_genv I.core = some bc) {coreFn : function}
    (hfc : Genv.find_funct_ptr ge.genv_genv bc = some (.Internal coreFn))
    (hS : ∀ ba oa xs j pos, Satisfies Statement.xi ge (.Internal coreFn) (callSpec ge ba oa xs bp j pos))
    (hty : type_of_fundef (.Internal coreFn) =
      .Tfunction [tptr tint, tlong, tlong, tlong, tptr tuchar] tlong cc_default)
    {b : block} {ofs : ptrofs} {xs : List Int} (k : Nat) (Bf : List Nat) {t1 : trace} {P F : List Nat}
    (hpre : CallPre m b ofs xs bp k Bf.length)
    (hj : PTree.get PI.j le = some (.Vlong (ln k)))
    (hn : PTree.get PI.n le = some (.Vlong (ln xs.length)))
    (ha : PTree.get PI.a le = some (.Vptr b ofs))
    (hpos : PTree.get PI.pos le = some (.Vint (ir Bf.length)))
    (hW1 : Wrote I.ob t1 P F (· < Bf.length) (fun i => Bf[i]!)) (hFB : F ++ Bf = P)
    (hQ : ∀ t le' m' K, 0 < K → k + K ≤ xs.length → (Bf ++ ((xs.drop k).take K).flatMap lineD).length ≤ putMax →
      Appends I.ob (t1 ++ t) P (((xs.drop k).take K).flatMap lineD) (Bf ++ ((xs.drop k).take K).flatMap lineD) →
      Unch m m' (· = bp) → m'.mem_access = m.mem_access → m'.nextblock = m.nextblock → PisOk m' bp →
      PTree.get PI.j le' = some (.Vlong (ln (k + K))) →
      PTree.get PI.n le' = some (.Vlong (ln xs.length)) →
      PTree.get PI.a le' = some (.Vptr b ofs) →
      PTree.get PI.pos le' = some (.Vint (ir (Bf ++ ((xs.drop k).take K).flatMap lineD).length)) →
      Q.cont t empty_env le' m') :
    Wp Statement.xi ge f (PutCore.fast I) Q empty_env le m := by
  have hk := hpre.j_lt
  have hnl := hpre.n_lt
  have hBl := hpre.pos_le
  have hlim : NautyVerified.PutCore.limit = 32744 := rfl
  rcases hI with rfl | rfl
  all_goals
    apply wp_seq; apply wp_seq; apply PutCore.wp_sk
    refine wp_call (vf := .Vptr bc Ptrofs.zero) (vargs := [.Vptr b ofs, .Vlong (ln xs.length), .Vlong (ln k), .Vlong (ln Bf.length),
        .Vptr bp Ptrofs.zero]) (.Internal coreFn) (callSpec ge b ofs xs bp k Bf.length)
      (hS b ofs xs k Bf.length) rfl ?_ ?_ ?_ hty ⟨rfl, hpre⟩ fun t2 v m2 hpost => ?_
    · simp [Exec.evalExpr, Exec.lvalOfVar, empty_env, hcore, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
    · simp only [Exec.evalExprlist, Exec.evalExpr, ha, hn, hj, hpos, typeof, cast_pi, cast_ss,
        PutCore.cast_is, PutCore.castN (show Bf.length < 2 ^ 31 by omega), lval_pis hpis, Exec.derefLoc,
        Cfrontend.Ctypes.access_mode, cast_au]
    · simp [Genv.find_funct, hfc]
    obtain ⟨rfl, -, K, len, rfl, hK, hkK, hlen, hTl, hTb, hU2, hacc2, hnb2, hpk2⟩ := hpost
    simp only [seqPost, set_opttemp, PutCore.after_E0']
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    simp only [seqPost, PutCore.after_E0']
    have hlen32 : len < 2 ^ 32 := by omega
    have hbig : K * 2 ^ 32 + len < 2 ^ 63 := by omega
    -- `m = r & 0xffffffff;`
    refine PutCore.wp_sset (v := .Vlong (ln len)) ?_ ?_
    · simp only [Exec.evalExpr, temps_gss, typeof, and_ss, lo32N (K := K) hlen32 (by omega)]
    -- `j = j + (r >> 32);`
    refine PutCore.wp_sset (v := .Vlong (ln (k + K))) ?_ ?_
    · simp (config := {decide := true}) only [Exec.evalExpr, temps_gso, temps_gss, hj, typeof, shr_si,
        PutCore.sh32.1, PutCore.sh32.2, ite_true, PutCore.add_ss]
      rw [shr32N hbig, hi32 hlen32, PutCore.addN]
    -- `o = nv_outbuf + pos;`
    refine PutCore.wp_sset (v := .Vptr E.bOb (Ptrofs.add Ptrofs.zero (Ptrofs.mul
      (Ptrofs.repr (sizeof ge.genv_cenv vuchar)) (Ptrofs.of_ints (ir (Bf.length : Int)))))) ?_ ?_
    · simp (config := {decide := true}) only [Exec.evalExpr, temps_gso, temps_gss, hpos, typeof,
        lval_ob E, Exec.derefLoc, Cfrontend.Ctypes.access_mode, Exec.add_ai]
    -- `p = nv_pis;`
    refine PutCore.wp_sset (v := .Vptr bp Ptrofs.zero) (eval_pis hpis _ _) ?_
    -- `e = nv_pis + (m & ~3L);`
    refine PutCore.wp_sset (v := .Vptr bp (Ptrofs.add Ptrofs.zero (Ptrofs.mul
      (Ptrofs.repr (sizeof ge.genv_cenv tuchar)) (Ptrofs.of_int64 (ln (Nat.land len M3)))))) ?_ ?_
    · simp (config := {decide := true}) only [Exec.evalExpr, temps_gso, temps_gss, typeof,
        lval_pis hpis, Exec.derefLoc, Cfrontend.Ctypes.access_mode, notint_s, and_ss, andM3 (show len < 2 ^ 64 by omega),
        add_al]
    -- the copies
    have hT256 := flatMap_lineD_lt ((xs.drop k).take K)
    have hTb' := hTb
    rw [← hTl] at hTb'
    have hBT : Bf.length + (((xs.drop k).take K).flatMap lineD).length ≤ 32749 := by omega
    have hW1' := hW1.mono (K' := (· < Bf.length))
        (W' := fun q => (Bf ++ ((xs.drop k).take K).flatMap lineD)[q]!)
        fun q hq => ⟨hq, (getD_append_left hq).symm⟩
    apply wp_seq
    refine wp_copy4 (by first | exact .inl rfl | exact .inr rfl) E hpk2 hTb' hT256 hBT (L4 := Nat.land len M3)
      (Nat.le_trans (land_M3_le len) (Nat.le_of_eq hTl.symm)) (land_M3_mod len)
      ⟨⟨Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (sizeof ge.genv_cenv vuchar))
          (Ptrofs.of_ints (ir (Bf.length : Int)))), ?_, ?_⟩, ⟨Ptrofs.zero, ?_, rfl⟩⟩
      (oe := Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (sizeof ge.genv_cenv tuchar))
          (Ptrofs.of_int64 (ln (Nat.land len M3))))) ?_ (base_zero_ln (by have := land_M3_le len; omega)) hW1'
      fun t3 le3 hst3 hW3 ho3 => ?_
    · simp (config := {decide := true}) only [temps_gso, temps_gss]
    · exact (base_step (ce := ge.genv_cenv) (t := vuchar) rfl (o := Ptrofs.zero) (b := 0) rfl (c := Bf.length)
        (by omega) (by omega)).trans (by push_cast; omega)
    · simp (config := {decide := true}) only [temps_gso, temps_gss]
    · simp (config := {decide := true}) only [temps_gso, temps_gss]
    simp only [seqPost]
    -- `e = nv_pis + m;`
    have hm3 : PTree.get PutCore.id.m le3 = some (.Vlong (ln len)) := by
      rw [ho3 _ (by decide) (by decide)]; simp (config := {decide := true}) only [temps_gso, temps_gss]
    refine PutCore.wp_sset (v := .Vptr bp (Ptrofs.add Ptrofs.zero (Ptrofs.mul
      (Ptrofs.repr (sizeof ge.genv_cenv tuchar)) (Ptrofs.of_int64 (ln len))))) ?_ ?_
    · simp only [Exec.evalExpr, hm3, typeof, lval_pis hpis, Exec.derefLoc, Cfrontend.Ctypes.access_mode, add_al]
    apply wp_seq
    obtain ⟨⟨oo3, ho3o, hbo3⟩, ⟨op3, hp3, hbp3⟩⟩ := hst3
    refine wp_copy1 (by first | exact .inl rfl | exact .inr rfl) E hpk2 hTb' hT256 hBT
      (Nat.le_trans (land_M3_le len) (Nat.le_of_eq hTl.symm))
      ⟨⟨oo3, by simp (config := {decide := true}) only [temps_gso]; exact ho3o, hbo3⟩,
        ⟨op3, by simp (config := {decide := true}) only [temps_gso]; exact hp3, hbp3⟩⟩
      (temps_gss _ _ _) ((base_zero_ln (c := len) (by omega)).trans (by rw [hTl])) hW3
      fun t4 le4 hW4 ho4 => ?_
    simp only [seqPost]
    have hpos4 : PTree.get PI.pos le4 = some (.Vint (ir Bf.length)) := by
      rw [ho4 _ (by decide) (by decide)]; simp (config := {decide := true}) only [temps_gso]
      rw [ho3 _ (by decide) (by decide)]; simp (config := {decide := true}) only [temps_gso, hpos]
    have hm4 : PTree.get PutCore.id.m le4 = some (.Vlong (ln len)) := by
      rw [ho4 _ (by decide) (by decide)]; simp (config := {decide := true}) only [temps_gso, hm3]
    have hj4 : PTree.get PI.j le4 = some (.Vlong (ln (k + K))) := by
      rw [ho4 _ (by decide) (by decide)]; simp (config := {decide := true}) only [temps_gso]
      rw [ho3 _ (by decide) (by decide)]; simp (config := {decide := true}) only [temps_gso, temps_gss]
    have hn4 : PTree.get PI.n le4 = some (.Vlong (ln xs.length)) := by
      rw [ho4 _ (by decide) (by decide)]; simp (config := {decide := true}) only [temps_gso]
      rw [ho3 _ (by decide) (by decide)]; simp (config := {decide := true}) only [temps_gso, hn]
    have ha4 : PTree.get PI.a le4 = some (.Vptr b ofs) := by
      rw [ho4 _ (by decide) (by decide)]; simp (config := {decide := true}) only [temps_gso]
      rw [ho3 _ (by decide) (by decide)]; simp (config := {decide := true}) only [temps_gso, ha]
    -- `pos = (int)(pos + m); continue;`
    apply wp_seq
    refine PutCore.wp_sset1 (v := .Vint (ir ((Bf.length + len : Nat) : Int))) ?_ ?_
    · simp only [Exec.evalExpr, hpos4, hm4, typeof, add_is, PutCore.castN (show Bf.length < 2 ^ 31 by omega),
        PutCore.addN, cast_si, PutCore.unsignedN (show Bf.length + len < 2 ^ 64 by omega)]
    simp only [seqPost]
    apply wp_continue
    simp only [Post.after, E0_append, append_E0]
    refine hQ (t3 ++ t4) _ m2 K hK hkK ?_ ?_ hU2 hacc2 hnb2 hpk2 ?_ ?_ ?_ ?_
    · rw [List.length_append, hTl]; unfold putMax Statement.nvCap; omega
    · have := hW4.appends (bs := ((xs.drop k).take K).flatMap lineD)
        (P' := Bf ++ ((xs.drop k).take K).flatMap lineD)
        (fun q hq => ⟨by rw [List.length_append] at hq; exact hq, rfl⟩)
        (by rw [List.length_append, hTl]; unfold Statement.nvCap; omega)
        (by rw [← hFB, List.append_assoc])
      rw [← trace_append_assoc]; exact this
    · rw [temps_gso _ _ (by decide)]; exact hj4
    · rw [temps_gso _ _ (by decide)]; exact hn4
    · rw [temps_gso _ _ (by decide)]; exact ha4
    · rw [temps_gss, List.length_append, hTl]

end IntsAux

open IntsAux in
set_option maxHeartbeats 4000000 in
/-- `nv_put_ints` meets `putIntsSpecB`, in a program where its Clight is `intsBody I` over the
link's identifiers and `nv_put_core` meets `callSpec`. -/
theorem put_ints_satisfies (I : Ids) (hI : I = denseIds ∨ I = sparseIds) {ge : genv}
    (E : OutEnv ge I.sw I.ob) {f : function} (hbody : f.fn_body = intsBody I)
    (hparams : f.fn_params = [(PI.pos, tint), (PI.a, tptr tint), (PI.n, tlong)])
    (hvars : f.fn_vars = []) (hret : f.fn_return = tint)
    (hdis : CompCert4Lean.Lib.Coqlib.list_disjoint [PI.pos, PI.a, PI.n] (var_names f.fn_temps))
    (hne : f ≠ Source.dense.fn.nextelement) (hrec : Unrecorded f)
    {bp bc : block} (hpis : Genv.find_symbol ge.genv_genv I.pis = some bp)
    (hcore : Genv.find_symbol ge.genv_genv I.core = some bc) {coreFn : function}
    (hfc : Genv.find_funct_ptr ge.genv_genv bc = some (.Internal coreFn))
    (hS : ∀ ba oa xs j pos, Satisfies Statement.xi ge (.Internal coreFn) (callSpec ge ba oa xs bp j pos))
    (hty : type_of_fundef (.Internal coreFn) =
      .Tfunction [tptr tint, tlong, tlong, tlong, tptr tuchar] tlong cc_default)
    (P : List Nat) (b : block) (ofs : ptrofs) (xs : List Int) :
    Satisfies Statement.xi ge (.Internal f) (putIntsSpecB I.ob bp P b ofs xs) := by
  have hne3 := ids_ne hI
  refine satisfies_internal (Entry := fun _ m₀ e le m => e = empty_env ∧
    le = PTree.set PI.n (.Vlong (lr xs.length)) (PTree.set PI.a (.Vptr b ofs)
      (PTree.set PI.pos (.Vint (ir P.length)) (create_undef_temps f.fn_temps))) ∧ m = m₀) ?_ ?_
    (fun h => absurd h hne) (record := fun R mem eq => absurd eq (hrec R mem))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, _, m, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [hvars]; exact .nil _
    · rw [hparams]
      exact .cons _ (fun h => by simp at h; rcases h with h | h <;> exact absurd h (by decide))
        (.cons _ (fun h => by simp at h; exact absurd h (by decide)) (.cons _ (fun h => by cases h) (.nil _)))
    · rw [hparams]; exact hdis
    · rw [hvars]; exact .nil _ _
    · rw [hparams]; rfl
  · rintro args m₀ ⟨rfl, hP, hxs, -, hxb, harr, hpok, hbb⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [hbody]
    let L := xs.length
    have hn : PTree.get PI.n (PTree.set PI.n (.Vlong (lr xs.length)) (PTree.set PI.a (.Vptr b ofs)
      (PTree.set PI.pos (.Vint (ir P.length)) (create_undef_temps f.fn_temps)))) =
        some (.Vlong (lr xs.length)) := temps_gss _ _ _
    generalize hle : PTree.set PI.n (.Vlong (lr xs.length)) (PTree.set PI.a (.Vptr b ofs)
      (PTree.set PI.pos (.Vint (ir P.length)) (create_undef_temps f.fn_temps))) = le0 at hn ⊢
    have ha0 : PTree.get PI.a le0 = some (.Vptr b ofs) := by
      rw [← hle, temps_gso _ _ (by decide), temps_gss]
    have hpos0 : PTree.get PI.pos le0 = some (.Vint (ir P.length)) := by
      rw [← hle, temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]
    -- `j = 0;` and the loop
    refine PutCore.wp_sset (v := .Vlong (lr 0)) (by
      simp only [Exec.evalExpr, typeof, cast_i_l, cast_int_long_ir (show InInt 0 by unfold InInt; omega)]) ?_
    apply wp_seq; simp only [seqPost]
    let Inv := fun (r : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧
      Unch m m' (· = bp) ∧ m'.mem_access = m.mem_access ∧ m'.nextblock = m.nextblock ∧ PisOk m' bp ∧
      ArrayAt m' .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) (fun i => .Vint (ir xs[i]!)) xs.length ∧
      ∃ k, k ≤ L ∧ r = L - k ∧ PTree.get PI.j le' = some (.Vlong (lr k)) ∧
        PTree.get PI.n le' = some (.Vlong (lr L)) ∧ PTree.get PI.a le' = some (.Vptr b ofs) ∧
        ∃ Pk : List Nat, Pk.length ≤ putMax ∧ PTree.get PI.pos le' = some (.Vint (ir Pk.length)) ∧
          Appends I.ob t P ((xs.take k).flatMap lineD) Pk
    refine wp_loop (I := Inv) (J := fun r t e' le' m' => ∃ r', r' < r ∧ Inv r' t e' le' m') (n := L) ?_ ?_
      ⟨rfl, Unch.refl _ _, rfl, rfl, hpok, harr, 0, Nat.zero_le _, rfl, temps_gss _ _ _,
        by rw [temps_gso _ _ (by decide)]; exact hn, by rw [temps_gso _ _ (by decide)]; exact ha0, P, hP,
        by rw [temps_gso _ _ (by decide)]; exact hpos0,
        by rw [List.take_zero, List.flatMap_nil]; exact Appends.nil _ P⟩
    · rintro r t e' le' m' ⟨rfl, hU, hacc, hnb, hpk, harr', k, hk, rfl, hj, hn', ha', Pk, hPk, hpos', hA⟩
      have hj' : PTree.get PutCore.id.j le' = some (.Vlong (ln k)) := hj
      have hn'' : PTree.get PutCore.id.n le' = some (.Vlong (ln xs.length)) := hn'
      apply wp_seq; simp only [seqPost]
      apply PutCore.wp_sk
      apply wp_if_eval
      rw [eval_test (by omega) (by omega) hj' hn'']
      simp only [Exec.bool_of_bool]
      by_cases hkL : k < xs.length
      · have htest := eval_test (ge := ge) (m := m') (by omega) (by omega) hj' hn''
        rw [decide_eq_true hkL] at htest
        simp only [decide_eq_true hkL, ↓reduceIte]
        apply wp_skip
        try simp only [after_E0]
        have hxk := hxb xs[k]! (PutCore.getElem!_mem hkL)
        refine PutCore.wp_sset (eval_xk harr' hxs ha' hkL hj (by unfold InInt; omega)) ?_
        apply wp_seq
        refine wp_putFlush E Pk hPk (by rw [temps_gso _ _ (by decide)]; exact hpos')
          fun t1 le1 F Bf hW1 hFB hBf hposB ho1 => ?_
        simp only [seqPost]
        have hx1 : PTree.get PI.x le1 = some (.Vlong (lr xs[k]!)) := by rw [ho1 _ (by decide), temps_gss]
        have hj1 : PTree.get PI.j le1 = some (.Vlong (ln k)) := by
          rw [ho1 _ (by decide), temps_gso _ _ (by decide)]; exact hj
        have hn1 : PTree.get PI.n le1 = some (.Vlong (ln xs.length)) := by
          rw [ho1 _ (by decide), temps_gso _ _ (by decide)]; exact hn'
        have ha1 : PTree.get PI.a le1 = some (.Vptr b ofs) := by
          rw [ho1 _ (by decide), temps_gso _ _ (by decide)]; exact ha'
        apply wp_seq; simp only [seqPost]
        apply PutCore.wp_sk
        apply wp_if_eval
        simp only [Exec.evalExpr, hx1, typeof, PutCore.cast_su, le_uu, PutCore.ltu_9999 hxk.1 hxk.2,
          Bool.not_not, Exec.bool_of_bool]
        by_cases hsm : NautyVerified.PutCore.Small xs[k]!
        · simp only [decide_eq_true hsm, ↓reduceIte]
          refine wp_fast I hI E hpis hcore hfc hS hty k Bf
            (callPre_at harr' hxb hpk hbb hxs hj' hn'' (by omega) htest hsm hBf) hj1 hn1 ha1 hposB hW1 hFB
            fun tf le2 m2 K hK hkK hlenP hA2 hU2 hacc2 hnb2 hpk2 hj2 hn2 ha2 hpos2 => ?_
          simp only [seqPost, Post.after]
          refine ⟨L - (k + K), by omega, rfl, hU.trans hU2, hacc2.trans hacc, hnb2.trans hnb, hpk2,
            harr'.unch hU2 hbb, k + K, hkK, rfl, hj2, hn2, ha2, _, hlenP, hpos2, ?_⟩
          rw [flatMap_take_add]
          exact hA.append hA2
        · simp only [decide_eq_false hsm, Bool.false_eq_true, ↓reduceIte]
          apply wp_skip
          simp only [seqPost, after_E0]
          refine wp_slowCore E xs[k]! (by omega) (by omega) hW1 hFB hBf hposB hx1
            fun t2 le2 P' hP' hA2 hnext ho2 => ?_
          refine PutCore.wp_sset hnext ?_
          have hj2 : PTree.get PI.j (PTree.set PI.pos (.Vint (ir P'.length)) le2) = some (.Vlong (ln k)) := by
            rw [temps_gso _ _ (by decide), ho2 _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hj1]
          refine PutCore.wp_sset1 (v := .Vlong (ln (k + 1))) ?_ ?_
          · simp only [Exec.evalExpr, hj2, typeof, add_l_i, cast_int_long_ir (show InInt 1 by unfold InInt; omega),
              lrI_add]
            push_cast; rfl
          simp only [Post.after]
          refine ⟨L - (k + 1), by omega, rfl, hU, hacc, hnb, hpk, harr', k + 1, hkL, rfl, temps_gss _ _ _, ?_, ?_,
            P', hP', ?_, ?_⟩
          · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), ho2 _ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide), hn1]
          · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), ho2 _ (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide), ha1]
          · rw [temps_gso _ _ (by decide), temps_gss]
          · rw [flatMap_take_succ hkL, append_E0]
            exact hA.append hA2
      · have hkL' : k = xs.length := by omega
        simp only [decide_eq_false hkL, Bool.false_eq_true, ↓reduceIte]
        apply wp_break
        simp only [Post.after, append_E0]
        apply PutCore.wp_sk
        apply wp_return_some_eval
        simp only [Exec.evalExpr, hpos', typeof, hret, cast_ii', after_E0]
        show match Mem.free_list _ [] with | some m' => _ | none => False
        simp only [Mem.free_list, Post.after, append_E0]
        refine ⟨hU, valid_iff_of_next hnb, perm_iff_of_access hacc, hpk, Pk, hPk, rfl, ?_⟩
        rw [hkL', List.take_of_length_le (Nat.le_refl _)] at hA
        exact hA
    · rintro r t e' le' m' ⟨r', hr', hI'⟩
      apply wp_skip
      exact ⟨r', hr', by simpa using hI'⟩

end NautyVerified.Proofs.IO
