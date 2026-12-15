import NautyVerified.Proofs.Harness.Output
import NautyVerified.Proofs.Harness.Words
import NautyVerified.Proofs.Harness.Spec
import NautyVerified.Proofs.Search.Frame
import NautyVerified.Proofs.Top.Globals

/-!
# After `densenauty`

`wp_tOut`: from what `densenautySpec` leaves in memory, the output puts,
the statistics and the flush write `outWords G`, the part of
`Statement.expected G` after the generators, and `main` returns 0.
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk longs)
open NautyVerified.Proofs.Search (Writes FieldAt)
open Hex.GraphIso Hex.GraphIso.Nauty

/-- `main`'s environment: the local `stats` in block `bst`. -/
abbrev envOf (bst : block) : env := PTree.set dense.id.stats (bst, Tstruct dense.id.«_1024» noattr) empty_env

theorem envOf_put (bst : block) : PTree.get dense.id.nv_put (envOf bst) = none := by
  rw [PTree.gso _ _ (by decide)]; rfl

theorem envOf_putInts (bst : block) : PTree.get dense.id.nv_put_ints (envOf bst) = none := by
  rw [PTree.gso _ _ (by decide)]; rfl

theorem envOf_flush (bst : block) : PTree.get dense.id.nv_flush (envOf bst) = none := by
  rw [PTree.gso _ _ (by decide)]; rfl

theorem envOf_readInts (bst : block) : PTree.get dense.id.nv_read_ints (envOf bst) = none := by
  rw [PTree.gso _ _ (by decide)]; rfl

theorem envOf_read (bst : block) : PTree.get dense.id.nv_read (envOf bst) = none := by
  rw [PTree.gso _ _ (by decide)]; rfl

/-- What `main` writes after the generators. -/
def outWords {n k : Nat} (G : Colored n k) : List Int :=
  let r := runColoredTraced G
  (2 :: r.result.canonlab.toList.map (fun (i : Nat) => (i : Int))) ++
  (3 :: (Statement.finalState G).orbits.toList.map (fun (i : Nat) => (i : Int))) ++
  (4 :: r.result.canong.toList.flatMap (Statement.rowWords (Statement.setwordsNeeded n))) ++
  [5, Statement.asInt r.result.numorbits, Statement.asInt r.result.numgenerators,
    Statement.asLong r.result.numnodes, Statement.asLong r.result.numbadleaves,
    Statement.asInt r.result.maxlevel, Statement.asLong r.result.tctotal,
    Statement.asLong r.result.canupdates, 0]

/-- `List.range n` read off an array of size `n`. -/
theorem range_map_get {a : Array Nat} {n : Nat} (h : a.size = n) :
    (List.range n).map (fun j => ((a[j]! : Nat) : Int)) = a.toList.map (fun (i : Nat) => (i : Int)) := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
  rw [getElem!_pos a i (by simp at h1; omega)]

theorem eval_ci (bst : block) {le : temp_env} (m : mem) (v : Nat) {P : List Nat}
    (hop : PTree.get dense.id.op le = some (.Vint (ir P.length))) :
    Exec.evalExprlist ge (envOf bst) le m [tv dense.id.op, ci v tint] [tint, tlong] =
      some [.Vint (ir P.length), .Vlong (Cfrontend.Cop.cast_int_long .Signed (ir v))] := by
  simp only [Exec.evalExprlist, Exec.evalExpr, hop, typeof, cop]

theorem write_ci (v : Nat) (h : v < 2147483648) :
    intOfZ (Lib.Integers.Int64.signed (Cfrontend.Cop.cast_int_long .Signed (ir v))) = v := by
  rw [cast_int_long_ir ⟨by omega, by omega⟩, signed_lr (by omega) (by omega)]

set_option maxRecDepth 100000 in
/-- The output loops, the statistics and the flush. -/
theorem wp_tOut {n k : Nat} (G : Colored n k) {Q : Post} {le : temp_env} {m : mem}
    {bst bl bo bc : block} (hfacts : (runColoredTraced G).result.canonlab.size = n ∧
      (∀ i < n, (runColoredTraced G).result.canonlab[i]! < 2147483648) ∧
      (Statement.finalState G).orbits.size = n ∧
      (∀ i < n, (Statement.finalState G).orbits[i]! < 2147483648) ∧
      (runColoredTraced G).result.canong.size = n)
    (hN : n < 2147483648) (hMN : wordsOf n * n < 2147483648)
    (hn : PTree.get dense.id.n le = some (.Vint (ir n)))
    (hm : PTree.get dense.id.m le = some (.Vint (ir (wordsOf n))))
    (hl : PTree.get dense.id.lab le = some (.Vptr bl Ptrofs.zero))
    (ho : PTree.get dense.id.orbits le = some (.Vptr bo Ptrofs.zero))
    (hc : PTree.get dense.id.canong le = some (.Vptr bc Ptrofs.zero))
    (hlab : ArrayAt m .Mint32 bl 0 (ints (runColoredTraced G).result.canonlab) n)
    (horb : ArrayAt m .Mint32 bo 0 (ints (Statement.finalState G).orbits) n)
    (hcg : ∃ cw, ArrayAt m .Mint64 bc 0 (longs cw) (wordsOf n * n) ∧
      ∀ v < n, SetRep (fun w => bv64 (cw (wordsOf n * v + w))) (wordsOf n)
        (runColoredTraced G).result.canong[v]!)
    (hst : let r := runColoredTraced G
      FieldAt m .Mint32 bst 12 (.Vint (ir r.result.numorbits)) ∧
      FieldAt m .Mint32 bst 16 (.Vint (ir r.result.numgenerators)) ∧
      FieldAt m .Mint32 bst 20 (.Vint (ir 0)) ∧
      FieldAt m .Mint64 bst 24 (.Vlong (lr r.result.numnodes)) ∧
      FieldAt m .Mint64 bst 32 (.Vlong (lr r.result.numbadleaves)) ∧
      FieldAt m .Mint32 bst 40 (.Vint (ir r.result.maxlevel)) ∧
      FieldAt m .Mint64 bst 48 (.Vlong (lr r.result.tctotal)) ∧
      FieldAt m .Mint64 bst 56 (.Vlong (lr r.result.canupdates)) ∧
      Mem.range_perm m bst (zOfInt 0) (zOfInt 88) .Cur .Freeable)
    (hpis : IO.PisOk m Search.Block.nvPis)
    (hne : ∀ z ∈ [bl, bo, bc, bst], z ≠ Search.Block.nvPis)
    (hQ : ∀ t m', Writes t (outWords G) → Q.ret t (.Vint (ir 0)) m') :
    Wp Statement.xi ge dense.fn.main tOut Q (envOf bst) le m := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hfacts
  obtain ⟨cw, hcw, hrep⟩ := hcg
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hfree⟩ := hst
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hne
  obtain ⟨nl, no, nc, ns⟩ := hne
  have hw := envOf_put bst
  have hwi := envOf_putInts bst
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  apply wp_set_eval
  simp only [Exec.evalExpr]
  simp only [seqPost, Post.after, E0_append]
  let le0 := PTree.set dense.id.op (.Vint (ir (([] : List Nat).length : Int))) le
  have hop0 : PTree.get dense.id.op le0 = some (.Vint (ir (([] : List Nat).length : Int))) :=
    temps_gss _ _ _
  have hle0 : ∀ x, x ≠ dense.id.op → PTree.get x le0 = PTree.get x le := fun x h => temps_gso _ _ h
  show Wp _ _ _ _ _ _ le0 _
  apply wp_seq
  refine wp_putopW putDense (idOf 717) dense.id.op hw (eval_ci bst m 2 hop0) (OutAt.start _)
    fun t1 P1 w1 => ?_
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putintsG putDense (idOf 718) dense.id.op dense.id.lab dense.id.n hwi (temps_gss _ _ _)
    (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), hle0 _ (by decide)]; exact hl)
    (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), hle0 _ (by decide)]; exact hn)
    hN hs2 hlab w1 hpis nl fun t2 P2 m2 w2 hu2 _ hp2 hpis2 => ?_
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW putDense (idOf 719) dense.id.op hw (eval_ci bst m2 3 (temps_gss _ _ _)) w2
    fun t3 P3 w3 => ?_
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putintsG putDense (idOf 720) dense.id.op dense.id.orbits dense.id.n hwi (temps_gss _ _ _)
    (by simp (config := {decide := true}) only [temps_gso]; rw [hle0 _ (by decide)]; exact ho)
    (by simp (config := {decide := true}) only [temps_gso]; rw [hle0 _ (by decide)]; exact hn)
    hN hs4 (horb.unch hu2 no) w3 hpis2 no fun t4 P4 m4 w4 hu4 _ hp4 _ => ?_
  have hu : Unch m m4 (· = Search.Block.nvPis) := hu2.trans hu4
  have hp : ∀ z o k p, Mem.perm m z o k p → Mem.perm m4 z o k p := fun z o k p h =>
    (hp4 z o k p).1 ((hp2 z o k p).1 h)
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW putDense (idOf 721) dense.id.op hw (eval_ci bst m4 4 (temps_gss _ _ _)) w4
    fun t5 P5 w5 => ?_
  simp only [seqPost, Post.after]
  apply wp_seq
  rw [cgOut_eq]
  refine wp_wordsOut cw hMN
    (by simp (config := {decide := true}) only [temps_gso]; rw [hle0 _ (by decide)]; exact hc)
    (by simp (config := {decide := true}) only [temps_gso]; rw [hle0 _ (by decide)]; exact hm)
    (by simp (config := {decide := true}) only [temps_gso]; rw [hle0 _ (by decide)]; exact hn)
    (hcw.unch hu nc) hw (temps_gss _ _ _) w5 fun t6 le6 P6 w6 hop6 _ => ?_
  simp only [seqPost, Post.after]
  refine wp_stats (h1.unch hu ns) (h2.unch hu ns) (h3.unch hu ns) (h4.unch hu ns) (h5.unch hu ns)
    (h6.unch hu ns) (h7.unch hu ns) (h8.unch hu ns) (fun o ho => hp _ _ _ _ (hfree o ho)) hop6 w6
    fun t7 m7 w7 => ?_
  refine hQ _ m7 ?_
  rw [write_ci 2 (by decide), write_ci 3 (by decide), write_ci 4 (by decide),
    range_map_get hs1, range_map_get hs3,
    words_eq_rowWords (fun j => bv64 (cw j)) _ hs5 hrep] at w7
  unfold Writes
  simp only [outWords, List.append_assoc, trace_append_assoc, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, E0_append] at w7 ⊢
  exact w7

/-- HexGraphIso's result has `n` entries where the harness reads `n`, each
fitting in an `int`. -/
abbrev ResultFacts {n k : Nat} (G : Colored n k) : Prop :=
  (runColoredTraced G).result.canonlab.size = n ∧
  (∀ i < n, (runColoredTraced G).result.canonlab[i]! < 2147483648) ∧
  (Statement.finalState G).orbits.size = n ∧
  (∀ i < n, (Statement.finalState G).orbits[i]! < 2147483648) ∧
  (runColoredTraced G).result.canong.size = n

set_option maxRecDepth 100000 in
/-- The `densenauty` call and everything after it. -/
theorem wp_tCall {n k : Nat} (G : Colored n k) (gens : List (Array Nat)) {Q : Post}
    {le : temp_env} {m : mem} {bg bl bp bo bst bc : block}
    (hdn : Satisfies Statement.xi ge (.Internal dense.fn.densenauty)
      (densenautySpec G gens bg bl bp bo bst bc))
    (hfacts : ResultFacts G) (hN : n < 2147483648) (hMN : wordsOf n * n < 2147483648)
    (hn : PTree.get dense.id.n le = some (.Vint (ir n)))
    (hm : PTree.get dense.id.m le = some (.Vint (ir (wordsOf n))))
    (hg : PTree.get dense.id.g le = some (.Vptr bg Ptrofs.zero))
    (hl : PTree.get dense.id.lab le = some (.Vptr bl Ptrofs.zero))
    (hp : PTree.get dense.id.ptn le = some (.Vptr bp Ptrofs.zero))
    (ho : PTree.get dense.id.orbits le = some (.Vptr bo Ptrofs.zero))
    (hc : PTree.get dense.id.canong le = some (.Vptr bc Ptrofs.zero))
    (hpre : (densenautySpec G gens bg bl bp bo bst bc).pre [.Vptr bg Ptrofs.zero,
      .Vptr bl Ptrofs.zero, .Vptr bp Ptrofs.zero, .Vptr bo Ptrofs.zero,
      .Vptr Block.options Ptrofs.zero, .Vptr bst Ptrofs.zero,
      .Vint (ir (wordsOf n)), .Vint (ir n), .Vptr bc Ptrofs.zero] m)
    (hQ : ∀ t m', NautyVerified.Proofs.Search.Emits t
      (NautyVerified.Proofs.Search.gensWords gens n ++ outWords G) → Q.ret t (.Vint (ir 0)) m') :
    Wp Statement.xi ge dense.fn.main tCall Q (envOf bst) le m := by
  wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.densenauty Ptrofs.zero) (cc := cc_default)
    (targs := [tptr tulong, tptr tint, tptr tint, tptr tint,
      tptr (Tstruct dense.id.optionstruct noattr), tptr (Tstruct dense.id.«_1024» noattr), tint, tint,
      tptr tulong]) (tres := .Tvoid) _ _ hdn ?_ ?_ ?_
    (by simp [Genv.find_funct, funct_densenauty]) ?_ hpre ?_
  · rfl
  · simp only [Exec.evalExpr, Exec.lvalOfVar]
    rw [PTree.gso _ _ (by decide)]
    simp only [find_densenauty]
    rfl
  · have h1 : PTree.get dense.id.stats (envOf bst) = some (bst, Tstruct dense.id.«_1024» noattr) :=
      PTree.gss _ _ _
    have h2 : PTree.get dense.id.«dense_main:options» (envOf bst) = none := by
      rw [PTree.gso _ _ (by decide)]; rfl
    simp only [Exec.evalExprlist, Exec.evalExpr, Exec.evalLvalue, Exec.lvalOfVar, hg, hl, hp, ho, hc,
      hm, hn, h1, h2, find_options]
    rfl
  · rfl
  obtain ⟨-, ⟨m₀, hm0, -, -, hfr⟩, -⟩ := hpre
  have hv0 := (Top.nautyInit_dense hm0).pis.valid
  have hne : ∀ z ∈ [bl, bo, bc, bst], z ≠ Search.Block.nvPis := by
    intro z hz e
    refine (hfr z ?_).1 (e ▸ hv0)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz ⊢
    rcases hz with h | h | h | h <;> simp [h]
  rintro t v m' ⟨hw, hlab, horb, hcg, h1, h2, h3, h4, h5, h6, h7, h8, hfree, -, hpis⟩
  exact wp_tOut G hfacts hN hMN hn hm hl ho hc hlab horb hcg
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, hfree⟩ hpis hne
    fun t' m'' hw' => hQ _ m'' (hw.append hw'.emits)

end NautyVerified.Proofs.Harness
