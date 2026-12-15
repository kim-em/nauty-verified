import NautyVerified.Proofs.SparseHarness.Opts
import NautyVerified.Proofs.SparseHarness.Rows
import NautyVerified.Proofs.SparseHarness.Stats
import NautyVerified.Proofs.Harness.Tail
import HexGraphIso.Nauty.Sparse.Result
import HexGraphIso.Nauty.Sparse.Orbits

/-!
# After `sparsenauty`

`wp_tailS`: from what `sparsenautySpec` leaves in memory, the output (`op`
from 0 through `nv_put`, `nv_put_ints`, the rows and the statistics, then
`nv_flush`) writes `outWordsS G`, the part of `expectedSparse G` after the
generators, and `main` returns 0. `wp_callS`: the `sparsenauty` call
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
open NautyVerified.Proofs.Search (Writes FieldAt Emits gensWords putSparse)
open NautyVerified.Proofs.Harness (OutAt wp_putopG wp_putintsG StatsLay range_map_get)
open NautyVerified.Proofs.IO (Appends lineD)
open NautyVerified.Proofs.Sparse (sgTy)
open NautyVerified.Proofs.Dispatch (Arrs sparseCanonRep sparseRep)
open Hex.GraphIso

attribute [local instance] NautyEnv.sparse

/-- What `sparse_main` writes after the generators. -/
def outWordsS {n k : Nat} (G : Sparse.Colored n k) : List Int :=
  let r := Nauty.Sparse.runColored G
  (2 :: r.canonlab.toList.map (fun (i : Nat) => (i : Int))) ++
  (3 :: r.orbits.toList.map (fun (i : Nat) => (i : Int))) ++
  (4 :: (List.range n).flatMap (Statement.sparseRow r.canong.toRows)) ++
  [5, Statement.asInt r.numorbits, Statement.asInt r.numgenerators, Statement.asLong r.numnodes,
    Statement.asLong r.numbadleaves, Statement.asInt r.maxlevel, Statement.asLong r.tctotal,
    Statement.asLong r.canupdates, 0]

/-- `op = nv_put(op, c)` through `tmp`. -/
abbrev putC (tmp : ident) (c : Nat) : statement :=
  .Ssequence (sk (.Scall (some tmp) (.Evar sparse.id.nv_put (tfun [tint, tlong] tint))
    [tv sparse.id.op, ci c tint])) (.Sset sparse.id.op (tv tmp))

/-- `op = nv_put_ints(op, p, n)` through `tmp`. -/
abbrev putA (tmp p : ident) : statement :=
  .Ssequence (sk (.Scall (some tmp) (.Evar sparse.id.nv_put_ints (tfun [tint, tptr tint, tlong] tint))
    [tv sparse.id.op, pi p, tv sparse.id.n])) (.Sset sparse.id.op (tv tmp))

/-- The statistics, the flush and `return 0`. -/
abbrev statsS : statement :=
  (.Ssequence (putopS putSparse (idOf 734) (ci 5 tint))
  (.Ssequence (putopS putSparse (idOf 735)
    (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numorbits tint))
  (.Ssequence (putopS putSparse (idOf 736)
    (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numgenerators tint))
  (.Ssequence (putopS putSparse (idOf 737)
    (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numnodes tulong) tlong))
  (.Ssequence (putopS putSparse (idOf 738)
    (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numbadleaves tulong) tlong))
  (.Ssequence (putopS putSparse (idOf 739)
    (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.maxlevel tint))
  (.Ssequence (putopS putSparse (idOf 740)
    (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.tctotal tulong) tlong))
  (.Ssequence (putopS putSparse (idOf 741)
    (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.canupdates tulong) tlong))
  (.Ssequence (putopS putSparse (idOf 742)
    (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.errstatus tint))
  (.Ssequence (sk (.Scall none (.Evar putSparse.idFlush (tfun [tint] .Tvoid)) [tv sparse.id.op]))
    (sk (.Sreturn (some (ci 0 tint))))))))))))))

/-- The output after `sparsenauty`. -/
abbrev tailS : statement :=
  .Ssequence (sk (.Sset sparse.id.op (ci 0 tint)))
    (.Ssequence (putC (idOf 727) 2)
      (.Ssequence (putA (idOf 728) sparse.id.lab)
        (.Ssequence (putC (idOf 729) 3)
          (.Ssequence (putA (idOf 730) sparse.id.orbits)
            (.Ssequence (putC (idOf 731) 4)
              (.Ssequence (.Ssequence (sk (.Sset sparse.id.i (ci 0 tint))) rowOut) statsS))))))

set_option maxRecDepth 100000 in
theorem statsLay_sparse : StatsLay sparseGe :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

theorem eval_putC {e : env} {le : temp_env} {m : mem} {P : List Nat} (c : Nat) (hc : c < 2147483648)
    (hop : PTree.get sparse.id.op le = some (.Vint (ir P.length))) :
    Exec.evalExprlist sparseGe e le m [.Etempvar sparse.id.op tint, ci c tint] [tint, tlong] =
      some [.Vint (ir P.length), .Vlong (lr (c : Int))] := by
  simp only [Exec.evalExprlist, Exec.evalExpr, hop, typeof, cop]
  rw [show Lib.Integers.Int.repr (zOfInt (c : Int)) = ir (c : Int) from rfl,
    cast_int_long_ir ⟨by omega, by omega⟩]

set_option maxRecDepth 100000 in
theorem wp_tailS {n k : Nat} (G : Sparse.Colored n k) (io : IOFacts) {f : function}
    (hret : f.fn_return = tint) {Q : Post} {e : env} {le : temp_env} {m : mem} {bst bl bo bc : block}
    {cl : Dispatch.CArrs} (hn0 : 0 < n) (hN : n < 2147483648)
    (hst : PTree.get dense.id.stats e = some (bst, Tstruct dense.id.«_1024» noattr))
    (hcg : PTree.get sparse.id.canong e = some (bc, sgTy))
    (hw : PTree.get sparse.id.nv_put e = none) (hwi : PTree.get sparse.id.nv_put_ints e = none)
    (hwf : PTree.get sparse.id.nv_flush e = none)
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
    (hfl : ∀ m', (∀ z o k p, Mem.perm m z o k p → Mem.perm m' z o k p) →
      ∃ m'', Mem.free_list m' (blocks_of_env sparseGe e) = some m'')
    (hpis : IO.PisOk m pisS) (hne : ∀ z ∈ [bl, bo, bst], z ≠ pisS)
    (hcne : ∀ z ∈ sparseRep.canonBlocks cl bc, z ≠ pisS)
    (hQ : ∀ t m', Writes t (outWordsS G) → Q.ret t (.Vint (ir 0)) m') :
    Wp Statement.xi sparseGe f tailS Q e le m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfields
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hne
  obtain ⟨nl, no, ns⟩ := hne
  have hcb : sparseRep.canonBlocks cl bc = bc :: cl.bv :: cl.bd :: cl.es := rfl
  rw [hcb] at hcne
  have nc : bc ≠ pisS := hcne _ (by simp)
  have nv : cl.bv ≠ pisS := hcne _ (by simp)
  have nd : cl.bd ≠ pisS := hcne _ (by simp)
  have ne : 0 < (Nauty.Sparse.runColored G).canong.toRows.neighbors.size → cl.be ≠ pisS :=
    fun h => hcne _ (by rw [hC.2.2.1]; simp [Dispatch.esOf_mem _ h])
  have hs1 := Nauty.Sparse.canonlab_size G
  have hs2 : ∀ i < n, (Nauty.Sparse.runColored G).canonlab[i]! < 2147483648 := fun i hi => by
    have := Hex.GraphIso.Nauty.cellsReach_lt (Nauty.Sparse.canonlab_cellsReach G) i hi; omega
  have horbs := Nauty.Sparse.runColored_orbits G
  have hs3 : (Nauty.Sparse.runColored G).orbits.size = n := horbs.1
  have hs4 : ∀ i < n, (Nauty.Sparse.runColored G).orbits[i]! < 2147483648 := fun i hi => by
    have := (horbs.2 i hi).1; omega
  -- `op = 0`
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  apply wp_set_eval
  simp only [Exec.evalExpr]
  simp only [seqPost, Post.after, E0_append]
  let le0 := PTree.set sparse.id.op (.Vint (ir (([] : List Nat).length : Int))) le
  have hop0 : PTree.get sparse.id.op le0 = some (.Vint (ir (([] : List Nat).length : Int))) :=
    temps_gss _ _ _
  have hle0 : ∀ x, x ≠ sparse.id.op → PTree.get x le0 = PTree.get x le := fun x h => temps_gso _ _ h
  show Wp _ _ _ _ _ _ le0 _
  apply wp_seq
  refine wp_putopG putSparse (idOf 727) sparse.id.op hw (eval_putC 2 (by decide) hop0) (by omega)
    (by omega) (OutAt.start _) fun t1 P1 w1 => ?_
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putintsG putSparse (idOf 728) sparse.id.op sparse.id.lab sparse.id.n hwi (temps_gss _ _ _)
    (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), hle0 _ (by decide)]; exact hl)
    (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), hle0 _ (by decide)]; exact hn)
    hN hs2 hlab w1 hpis nl fun t2 P2 m2 w2 hu2 _ hp2 hpis2 => ?_
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopG putSparse (idOf 729) sparse.id.op hw (eval_putC 3 (by decide) (temps_gss _ _ _))
    (by omega) (by omega) w2 fun t3 P3 w3 => ?_
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putintsG putSparse (idOf 730) sparse.id.op sparse.id.orbits sparse.id.n hwi (temps_gss _ _ _)
    (by simp (config := {decide := true}) only [temps_gso]; rw [hle0 _ (by decide)]; exact ho)
    (by simp (config := {decide := true}) only [temps_gso]; rw [hle0 _ (by decide)]; exact hn)
    hN hs4 (horb.unch hu2 no) w3 hpis2 no fun t4 P4 m4 w4 hu4 _ hp4 hpis4 => ?_
  have hu : Unch m m4 (· = pisS) := hu2.trans hu4
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopG putSparse (idOf 731) sparse.id.op hw (eval_putC 4 (by decide) (temps_gss _ _ _))
    (by omega) (by omega) w4 fun t5 P5 w5 => ?_
  simp only [seqPost, Post.after]
  apply wp_seq
  rw [rowOut_eq]
  refine wp_rowsOut io hn0 hN hcg hw hwi (hC.1.unch hu nc nv nd ne)
    (by simp (config := {decide := true}) only [temps_gso]; rw [hle0 _ (by decide)]; exact hn)
    (temps_gss _ _ _) w5 hpis4 nc nv nd ne fun t6 le6 P6 m6 w6 hop6 _ hu6 _ hp6 _ => ?_
  simp only [seqPost, Post.after]
  have hu' : Unch m m6 (· = pisS) := hu.trans hu6
  have hp : ∀ z o k p, Mem.perm m z o k p → Mem.perm m6 z o k p := fun z o k p h =>
    (hp6 z o k p).1 ((hp4 z o k p).1 ((hp2 z o k p).1 h))
  refine wp_statsS putSparse statsLay_sparse hret hst hw hwf (h1.unch hu' ns) (h2.unch hu' ns)
    (h3.unch hu' ns) (h4.unch hu' ns) (h5.unch hu' ns) (h6.unch hu' ns) (h7.unch hu' ns)
    (h8.unch hu' ns) (hfl m6 hp) hop6 w6
    fun t7 m7 w7 => ?_
  refine hQ _ m7 ?_
  rw [range_map_get hs1, range_map_get hs3] at w7
  unfold Writes
  simp only [outWordsS, List.append_assoc, trace_append_assoc, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, E0_append, rowsBytes] at w7 ⊢
  exact w7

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
    (io : IOFacts) {f : function} (hret : f.fn_return = tint) {Q : Post} {e : env}
    {le : temp_env} {m : mem} {bsg bl bp bo bst bc : block}
    (hsn : Satisfies Statement.xi sparseGe (.Internal sparse.fn.sparsenauty)
      (Sparsenauty.sparsenautySpec G gens gl bsg bl bp bo bst bc))
    (hn0 : 0 < n) (hN : n < 2147483648)
    (hst : PTree.get dense.id.stats e = some (bst, Tstruct dense.id.«_1024» noattr))
    (hsg : PTree.get sparse.id.sg e = some (bsg, sgTy))
    (hcg : PTree.get sparse.id.canong e = some (bc, sgTy))
    (hw : PTree.get sparse.id.nv_put e = none) (hwi : PTree.get sparse.id.nv_put_ints e = none)
    (hwf : PTree.get sparse.id.nv_flush e = none)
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
  obtain ⟨-, ⟨m₀, hm0, -, -, hfr⟩, -⟩ := hpre
  have hv0 : Mem.valid_block m₀ pisS := (Top.nautyInit_sparse hm0).pis.valid
  have hne : ∀ z ∈ [bl, bo, bst], z ≠ pisS := by
    intro z hz e
    refine (hfr z ?_).1 (e ▸ hv0)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with h | h | h <;> simp [h, Sparsenauty.callerBlocks]
  rintro t v m' ⟨hem, hlab, horb, ⟨cl, hC, hcP⟩, h1, h2, h3, h4, h5, h6, h7, h8, hfst, -, hfg, hpis⟩
  exact wp_tailS G io hret hn0 hN hst hcg hw hwi hwf hn hl ho hlab horb hC ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    (fun m2 hp => hfree m2 (fun o ho => hp _ _ _ _ (hfg o ho)) (fun o ho => hp _ _ _ _ (hC.2.2.2 o ho))
      (fun o ho => hp _ _ _ _ (hfst o ho))) hpis hne hcP
    fun t' m'' hw' => hQ _ m'' (hem.append hw'.emits)

end NautyVerified.Proofs.SparseHarness
