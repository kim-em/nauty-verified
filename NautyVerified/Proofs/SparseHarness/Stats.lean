import NautyVerified.Proofs.Harness.Output

/-!
# The sparse harness's statistics block

`wp_statsS`: `wp_statsG` (`Proofs/Harness/Output.lean`) for `sparse_main`,
whose `op` and temporaries differ from the dense harness's.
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
open NautyVerified.Proofs.IO (Appends lineD)
open NautyVerified.Proofs.Harness (PutEnv StatsLay OutAt wp_putopW wp_flushOutG eval_stats write_ir
  write_lr ofs_numorbits ofs_numgenerators ofs_errstatus ofs_numnodes ofs_numbadleaves ofs_maxlevel
  ofs_tctotal ofs_canupdates tv)

/-- `op = nv_put(op, b)` through `tmp`, with `sparse_main`'s `op`. -/
abbrev putopS {ge : genv} (io : PutEnv ge) (tmp : ident) (b : expr) : statement :=
  .Ssequence (sk (.Scall (some tmp) (.Evar io.idPut (tfun [tint, tlong] tint)) [tv sparse.id.op, b]))
    (.Sset sparse.id.op (.Etempvar tmp tint))

set_option maxRecDepth 100000 in
open NautyVerified.Proofs.Search (FieldAt) in
/-- The statistics block, the flush and `return 0`, in any program and local
environment holding `stats`, with `op` holding the pending count. -/
theorem wp_statsS {ge : genv} (io : PutEnv ge) (L : StatsLay ge) {f : function}
    (hret : f.fn_return = tint) {Q : Post} {e : env} {le : temp_env} {m : mem} {bst : block}
    {no ng nn nb ml tc cu : Nat}
    (he : PTree.get dense.id.stats e = some (bst, Tstruct dense.id.«_1024» noattr))
    (hw : PTree.get io.idPut e = none) (hf : PTree.get io.idFlush e = none)
    (hno : FieldAt m .Mint32 bst 12 (.Vint (ir no))) (hng : FieldAt m .Mint32 bst 16 (.Vint (ir ng)))
    (her : FieldAt m .Mint32 bst 20 (.Vint (ir 0)))
    (hnn : FieldAt m .Mint64 bst 24 (.Vlong (lr nn))) (hnb : FieldAt m .Mint64 bst 32 (.Vlong (lr nb)))
    (hml : FieldAt m .Mint32 bst 40 (.Vint (ir ml)))
    (htc : FieldAt m .Mint64 bst 48 (.Vlong (lr tc))) (hcu : FieldAt m .Mint64 bst 56 (.Vlong (lr cu)))
    (hfl : ∃ m', Mem.free_list m (blocks_of_env ge e) = some m')
    {t₀ : trace} {bs P : List Nat} (hop : PTree.get sparse.id.op le = some (.Vint (ir P.length)))
    (hO : OutAt io.ob t₀ bs P)
    (hQ : ∀ t m', Appends io.ob (t₀ ++ t) [] (bs ++ [5, Statement.asInt no, Statement.asInt ng,
      Statement.asLong nn, Statement.asLong nb, Statement.asInt ml, Statement.asLong tc,
      Statement.asLong cu, 0].flatMap lineD) [] → Q.ret t (.Vint (ir 0)) m') :
    Wp Statement.xi ge f
      (.Ssequence (putopS io (idOf 734) (ci 5 tint))
      (.Ssequence (putopS io (idOf 735)
        (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numorbits tint))
      (.Ssequence (putopS io (idOf 736)
        (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numgenerators tint))
      (.Ssequence (putopS io (idOf 737)
        (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numnodes tulong) tlong))
      (.Ssequence (putopS io (idOf 738)
        (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numbadleaves tulong) tlong))
      (.Ssequence (putopS io (idOf 739)
        (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.maxlevel tint))
      (.Ssequence (putopS io (idOf 740)
        (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.tctotal tulong) tlong))
      (.Ssequence (putopS io (idOf 741)
        (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.canupdates tulong) tlong))
      (.Ssequence (putopS io (idOf 742)
        (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.errstatus tint))
      (.Ssequence (sk (.Scall none (.Evar io.idFlush (tfun [tint] .Tvoid)) [tv sparse.id.op]))
        (sk (.Sreturn (some (ci 0 tint)))))))))))))) Q e le m := by
  have hc : ∀ (le' : temp_env) (P' : List Nat), PTree.get sparse.id.op le' = some (.Vint (ir P'.length)) →
      Exec.evalExprlist ge e le' m [.Etempvar sparse.id.op tint, ci 5 tint] [tint, tlong] =
      some [.Vint (ir P'.length), .Vlong (Cfrontend.Cop.cast_int_long .Signed (ir (5 : Nat)))] :=
    fun le' P' h => by simp only [Exec.evalExprlist, Exec.evalExpr, h, typeof, cop]; rfl
  have hopv : ∀ (le' : temp_env) (P' : List Nat) (tmp : ident),
      PTree.get sparse.id.op (PTree.set sparse.id.op (.Vint (ir P'.length)) (PTree.set tmp (.Vint (ir P'.length)) le')) =
        some (.Vint (ir P'.length)) := fun _ _ _ => temps_gss _ _ _
  have hopE : ∀ (le' : temp_env) (P' : List Nat) (tmp : ident),
      Exec.evalExpr ge e (PTree.set sparse.id.op (.Vint (ir P'.length))
        (PTree.set tmp (.Vint (ir P'.length)) le')) m (.Etempvar sparse.id.op tint) =
        some (.Vint (ir P'.length)) := fun _ _ _ => by simp only [Exec.evalExpr, temps_gss]
  apply wp_seq
  refine wp_putopW io (idOf 734) sparse.id.op hw (hc le P hop) hO fun t1 P1 h1 => ?_
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 735) sparse.id.op (w := Cfrontend.Cop.cast_int_long .Signed (ir no)) hw ?_ h1
    fun t2 P2 h2 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [eval_stats he (L.numorbits bst) ofs_numorbits rfl hno.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 736) sparse.id.op (w := Cfrontend.Cop.cast_int_long .Signed (ir ng)) hw ?_ h2
    fun t3 P3 h3 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [eval_stats he (L.numgenerators bst) ofs_numgenerators rfl hng.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 737) sparse.id.op (w := lr nn) hw ?_ h3 fun t4 P4 h4 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [Exec.evalExpr, eval_stats he (L.numnodes bst) ofs_numnodes rfl hnn.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 738) sparse.id.op (w := lr nb) hw ?_ h4 fun t5 P5 h5 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [Exec.evalExpr, eval_stats he (L.numbadleaves bst) ofs_numbadleaves rfl hnb.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 739) sparse.id.op (w := Cfrontend.Cop.cast_int_long .Signed (ir ml)) hw ?_ h5
    fun t6 P6 h6 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [eval_stats he (L.maxlevel bst) ofs_maxlevel rfl hml.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 740) sparse.id.op (w := lr tc) hw ?_ h6 fun t7 P7 h7 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [Exec.evalExpr, eval_stats he (L.tctotal bst) ofs_tctotal rfl htc.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 741) sparse.id.op (w := lr cu) hw ?_ h7 fun t8 P8 h8 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [Exec.evalExpr, eval_stats he (L.canupdates bst) ofs_canupdates rfl hcu.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 742) sparse.id.op (w := Cfrontend.Cop.cast_int_long .Signed (ir 0)) hw ?_ h8
    fun t9 P9 h9 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [eval_stats he (L.errstatus bst) ofs_errstatus rfl her.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_flushOutG io sparse.id.op hf (hopv _ _ _) h9 fun t10 hap => ?_
  simp only [seqPost, Post.after]
  obtain ⟨m', hfm⟩ := hfl
  apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  apply wp_return_some_eval
  simp only [Exec.evalExpr]
  rw [hret, show Cfrontend.Cop.sem_cast (.Vint (Lib.Integers.Int.repr (zOfInt 0))) (typeof (ci 0 tint))
    tint m = some (.Vint (ir 0)) from rfl]
  simp only [hfm]
  refine hQ _ _ ?_
  rw [show (ir 0 : Lib.Integers.int) = ir ((0 : Nat) : Int) from rfl] at hap
  have h5 : Statement.asInt 5 = 5 := by decide
  have h0 : Statement.asInt 0 = 0 := by decide
  simp only [write_ir, write_lr, h5, h0, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
    trace_append_assoc, List.append_nil, append_E0] at hap ⊢
  exact hap

end NautyVerified.Proofs.SparseHarness
