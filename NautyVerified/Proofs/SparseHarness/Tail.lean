import NautyVerified.Proofs.SparseHarness.Opts
import HexGraphIso.Nauty.Sparse.Result
import HexGraphIso.Nauty.Sparse.Orbits

/-!
# After `sparsenauty`

`wp_tailS`: from what `sparsenautySpec` leaves in memory, the output loops
and the statistics write `outWordsS G`, the part of `expectedSparse G` after
the generators, and `main` returns 0. `wp_callS`: the `sparsenauty` call
(through `sparsenautySpec`) and everything after it.
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.Search (Writes FieldAt Emits gensWords)
open NautyVerified.Proofs.Harness (tv pi ix wr IOEnv forT wp_wrSeqG wp_intsOutG wp_statsG StatsLay
  tStats range_map_get write_ci)
open NautyVerified.Proofs.Sparse (sgTy)
open NautyVerified.Proofs.Dispatch (Arrs sparseCanonRep)
open Hex.GraphIso

/-- What `sparse_main` writes after the generators. -/
def outWordsS {n k : Nat} (G : Sparse.Colored n k) : List Int :=
  let r := Nauty.Sparse.runColored G
  (2 :: r.canonlab.toList.map (fun (i : Nat) => (i : Int))) ++
  (3 :: r.orbits.toList.map (fun (i : Nat) => (i : Int))) ++
  (4 :: (List.range n).flatMap (Statement.sparseRow r.canong.toRows)) ++
  [5, Statement.asInt r.numorbits, Statement.asInt r.numgenerators, Statement.asLong r.numnodes,
    Statement.asLong r.numbadleaves, Statement.asInt r.maxlevel, Statement.asLong r.tctotal,
    Statement.asLong r.canupdates, 0]

/-- The output after `sparsenauty`. -/
abbrev tailS : statement :=
  .Ssequence (sk (wr (ci 2 tint)))
    (.Ssequence (forT sparse.id.i (tv sparse.id.n) (sk (wr (ix sparse.id.lab (tv sparse.id.i)))))
      (.Ssequence (sk (wr (ci 3 tint)))
        (.Ssequence (forT sparse.id.i (tv sparse.id.n) (sk (wr (ix sparse.id.orbits (tv sparse.id.i)))))
          (.Ssequence (sk (wr (ci 4 tint)))
            (.Ssequence (forT sparse.id.i (tv sparse.id.n) rowBody) tStats)))))

set_option maxRecDepth 100000 in
theorem statsLay_sparse : StatsLay sparseGe :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

set_option maxRecDepth 100000 in
theorem wp_tailS {n k : Nat} (G : Sparse.Colored n k) {f : function} (hret : f.fn_return = tint)
    (io : IOEnv sparseGe) {Q : Post} {e : env} {le : temp_env} {m : mem} {bst bl bo bc : block}
    {cl : Dispatch.CArrs} (hn0 : 0 < n) (hN : n < 2147483648)
    (hst : PTree.get dense.id.stats e = some (bst, Tstruct dense.id.«_1024» noattr))
    (hcg : PTree.get sparse.id.canong e = some (bc, sgTy)) (hw : PTree.get dense.id.nv_write e = none)
    (hn : PTree.get sparse.id.n le = some (.Vint (ir n)))
    (hl : PTree.get sparse.id.lab le = some (.Vptr bl Ptrofs.zero))
    (ho : PTree.get sparse.id.orbits le = some (.Vptr bo Ptrofs.zero))
    (hlab : ArrayAt m .Mint32 bl 0 (ints (Nauty.Sparse.runColored G).canonlab) n)
    (horb : ArrayAt m .Mint32 bo 0 (ints (Nauty.Sparse.runColored G).orbits) n)
    (hC : sparseCanonRep m cl bc Ptrofs.zero (Nauty.Sparse.runColored G).canong.toRows n)
    (hfields : let r := Nauty.Sparse.runColored G
      FieldAt m .Mint32 bst 12 (.Vint (ir r.numorbits)) ∧
      FieldAt m .Mint32 bst 16 (.Vint (ir r.numgenerators)) ∧
      FieldAt m .Mint32 bst 20 (.Vint (ir 0)) ∧
      FieldAt m .Mint64 bst 24 (.Vlong (lr r.numnodes)) ∧
      FieldAt m .Mint64 bst 32 (.Vlong (lr r.numbadleaves)) ∧
      FieldAt m .Mint32 bst 40 (.Vint (ir r.maxlevel)) ∧
      FieldAt m .Mint64 bst 48 (.Vlong (lr r.tctotal)) ∧
      FieldAt m .Mint64 bst 56 (.Vlong (lr r.canupdates)))
    (hfl : ∃ m', Mem.free_list m (blocks_of_env sparseGe e) = some m')
    (hQ : ∀ t m', Writes t (outWordsS G) → Q.ret t (.Vint (ir 0)) m') :
    Wp Statement.xi sparseGe f tailS Q e le m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfields
  have hs1 := Nauty.Sparse.canonlab_size G
  have hs2 : ∀ i < n, (Nauty.Sparse.runColored G).canonlab[i]! < 2147483648 := fun i hi => by
    have := Hex.GraphIso.Nauty.cellsReach_lt (Nauty.Sparse.canonlab_cellsReach G) i hi; omega
  have horbs := Nauty.Sparse.runColored_orbits G
  have hs3 : (Nauty.Sparse.runColored G).orbits.size = n := horbs.1
  have hs4 : ∀ i < n, (Nauty.Sparse.runColored G).orbits[i]! < 2147483648 := fun i hi => by
    have := (horbs.2 i hi).1; omega
  have hc : ∀ (v : Nat) (le' : temp_env), Exec.evalExprlist sparseGe e le' m [ci v tint] [tlong] =
      some [.Vlong (Cfrontend.Cop.cast_int_long .Signed (ir v))] := fun _ _ => rfl
  refine wp_wrSeqG io hw (hc 2 le) fun t1 w1 => ?_
  apply wp_seq
  refine wp_intsOutG io sparse.id.lab (by decide) _ hN hs2 hl hn hlab hw fun t2 le2 w2 hle2 => ?_
  simp only [seqPost, Post.after]
  refine wp_wrSeqG io hw (hc 3 le2) fun t3 w3 => ?_
  apply wp_seq
  refine wp_intsOutG io sparse.id.orbits (by decide) _ hN hs4 (by rw [hle2 _ (by decide)]; exact ho)
    (by rw [hle2 _ (by decide)]; exact hn) horb hw fun t4 le4 w4 hle4 => ?_
  simp only [seqPost, Post.after]
  refine wp_wrSeqG io hw (hc 4 le4) fun t5 w5 => ?_
  apply wp_seq
  refine wp_rowsOut io hn0 hN hcg hw hC.1
    (by rw [hle4 _ (by decide), hle2 _ (by decide)]; exact hn) fun t6 le6 w6 _ => ?_
  simp only [seqPost, Post.after]
  refine wp_statsG io statsLay_sparse hret hst hw h1 h2 h3 h4 h5 h6 h7 h8 hfl fun t7 m7 w7 => ?_
  refine hQ _ m7 ?_
  have h := w1.append (w2.append (w3.append (w4.append (w5.append (w6.append w7)))))
  rw [write_ci 2 (by decide), write_ci 3 (by decide), write_ci 4 (by decide),
    range_map_get hs1, range_map_get hs3] at h
  simpa [outWordsS, List.append_assoc] using h

/-- `sparsenauty(&sg, lab, ptn, orbits, &options, &stats, &canong)`. -/
abbrev callS : statement :=
  .Scall none
    (.Evar sparse.id.«sparsenauty»
      (tfun [(tptr (Tstruct sparse.id.«_1406» noattr)), (tptr tint), (tptr tint), (tptr tint),
        (tptr (Tstruct sparse.id.«optionstruct» noattr)), (tptr (Tstruct sparse.id.«_1024» noattr)),
        (tptr (Tstruct sparse.id.«_1406» noattr))] Tvoid))
    [(.Eaddrof (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) (tptr (Tstruct sparse.id.«_1406» noattr))),
     (pi sparse.id.«lab»), (pi sparse.id.«ptn»), (pi sparse.id.«orbits»),
     (.Eaddrof (.Evar sparse.id.«sparse_main:options» (Tstruct sparse.id.«optionstruct» noattr))
       (tptr (Tstruct sparse.id.«optionstruct» noattr))),
     (.Eaddrof (.Evar sparse.id.«stats» (Tstruct sparse.id.«_1024» noattr))
       (tptr (Tstruct sparse.id.«_1024» noattr))),
     (.Eaddrof (.Evar sparse.id.«canong» (Tstruct sparse.id.«_1406» noattr))
       (tptr (Tstruct sparse.id.«_1406» noattr)))]

set_option maxRecDepth 100000 in
/-- The `sparsenauty` call and everything after it. -/
theorem wp_callS {n k : Nat} (G : Sparse.Colored n k) (gens : List (Array Nat)) (gl : Arrs)
    {f : function} (hret : f.fn_return = tint) (io : IOEnv sparseGe) {Q : Post} {e : env}
    {le : temp_env} {m : mem} {bsg bl bp bo bst bc : block}
    (hsn : Satisfies Statement.xi sparseGe (.Internal sparse.fn.sparsenauty)
      (Sparsenauty.sparsenautySpec G gens gl bsg bl bp bo bst bc))
    (hn0 : 0 < n) (hN : n < 2147483648)
    (hst : PTree.get dense.id.stats e = some (bst, Tstruct dense.id.«_1024» noattr))
    (hsg : PTree.get sparse.id.sg e = some (bsg, sgTy))
    (hcg : PTree.get sparse.id.canong e = some (bc, sgTy)) (hw : PTree.get dense.id.nv_write e = none)
    (hEo : PTree.get sparse.id.«sparse_main:options» e = none)
    (hEs : PTree.get sparse.id.sparsenauty e = none)
    (hn : PTree.get sparse.id.n le = some (.Vint (ir n)))
    (hl : PTree.get sparse.id.lab le = some (.Vptr bl Ptrofs.zero))
    (hp : PTree.get sparse.id.ptn le = some (.Vptr bp Ptrofs.zero))
    (ho : PTree.get sparse.id.orbits le = some (.Vptr bo Ptrofs.zero))
    (hpre : (Sparsenauty.sparsenautySpec G gens gl bsg bl bp bo bst bc).pre [.Vptr bsg Ptrofs.zero,
      .Vptr bl Ptrofs.zero, .Vptr bp Ptrofs.zero, .Vptr bo Ptrofs.zero,
      .Vptr Sparsenauty.Block.options Ptrofs.zero, .Vptr bst Ptrofs.zero, .Vptr bc Ptrofs.zero] m)
    (hfree : ∀ m', Mem.range_perm m' bsg (zOfInt 0) (zOfInt 80) .Cur .Freeable →
      Mem.range_perm m' bc (zOfInt 0) (zOfInt 80) .Cur .Freeable →
      Mem.range_perm m' bst (zOfInt 0) (zOfInt 88) .Cur .Freeable →
      ∃ m'', Mem.free_list m' (blocks_of_env sparseGe e) = some m'')
    (hQ : ∀ t m', Emits t (gensWords gens n ++ outWordsS G) → Q.ret t (.Vint (ir 0)) m') :
    Wp Statement.xi sparseGe f (.Ssequence (sk callS) tailS) Q e le m := by
  wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Sparsenauty.Block.sparsenauty Ptrofs.zero) (cc := cc_default)
    (targs := [tptr (Tstruct sparse.id.«_1406» noattr), tptr tint, tptr tint, tptr tint,
      tptr (Tstruct sparse.id.«optionstruct» noattr), tptr (Tstruct sparse.id.«_1024» noattr),
      tptr (Tstruct sparse.id.«_1406» noattr)]) (tres := .Tvoid) _ _ hsn ?_ ?_ ?_
    (by simp [Genv.find_funct, Sparsenauty.funct_sparsenauty]) ?_ hpre ?_
  · rfl
  · simp only [Exec.evalExpr, Exec.lvalOfVar, hEs, Sparsenauty.find_sparsenauty]
    rfl
  · have hst' : PTree.get sparse.id.stats e = some (bst, Tstruct sparse.id.«_1024» noattr) := hst
    simp only [Exec.evalExprlist, Exec.evalExpr, Exec.evalLvalue, Exec.lvalOfVar, hl, hp, ho,
      hsg, hcg, hst', hEo, Sparsenauty.find_options]
    rfl
  · rfl
  rintro t v m' ⟨hem, hlab, horb, ⟨cl, hC⟩, h1, h2, h3, h4, h5, h6, h7, h8, hfst, -, hfg⟩
  exact wp_tailS G hret io hn0 hN hst hcg hw hn hl ho hlab horb hC ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    (hfree m' hfg hC.2.2.2 hfst) fun t' m'' hw' => hQ _ m'' (hem.append hw'.emits)

end NautyVerified.Proofs.SparseHarness
