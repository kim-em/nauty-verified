import NautyVerified.Proofs.SparseHarness.Layout
import NautyVerified.Proofs.SparseHarness.Tail
import NautyVerified.Proofs.Harness.Main

/-!
# Reading the graph

`wp_graphS`: from `SG_INIT(sg)` to the end of the edge loop (`graphS s`),
with the reads returning `G`'s degrees and neighbour lists, `sg` holds `G`
(`sparseGraphRep`, its arrays in three fresh blocks) and `canong` is as
`SG_INIT` leaves it.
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
open NautyVerified.Proofs.Harness (tv pi rd za IOEnv wp_zaG prefixArr prefixArr_get Reads)
open NautyVerified.Proofs.Sparse (sgTy fofs SparseGraphAt vVals dVals eVals)
open NautyVerified.Proofs.Dispatch (Arrs sparseGraphRep)
open NautyVerified.Proofs.Alloc (Fresh zb)
open Hex.GraphIso

attribute [local instance] NautyEnv.sparse

/-- From `SG_INIT(sg)` to the edge loop, then `s`. -/
abbrev graphS (s : statement) : statement :=
  (.Ssequence sgInit (.Ssequence cgInit (.Ssequence (sk (.Sassign (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«nv» tint) (tv sparse.id.«n»))) (.Ssequence (.Ssequence (sk (za (idOf 719) (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tulong tulong) tulong))) (.Sassign (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«v» (tptr tulong)) (.Etempvar (idOf 719) (tptr Tvoid)))) (.Ssequence (.Ssequence (sk (za (idOf 720) (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tint tulong) tulong))) (.Sassign (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint)) (.Etempvar (idOf 720) (tptr Tvoid)))) (.Ssequence (sk (.Sset sparse.id.«nde» (.Ecast (ci 0 tint) tulong))) (.Ssequence (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) degLoop) (.Ssequence (sk (.Sassign (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«nde» tulong) (.Etempvar sparse.id.«nde» tulong))) (.Ssequence (.Ssequence (.Ssequence (sk (.Sifthenelse (.Ebinop .Ogt (.Etempvar sparse.id.«nde» tulong) (ci 0 tint) tint) (sk (.Sset (idOf 722) (.Ecast (.Etempvar sparse.id.«nde» tulong) tulong))) (sk (.Sset (idOf 722) (.Ecast (ci 1 tint) tulong))))) (za (idOf 723) (.Ebinop .Omul (.Etempvar (idOf 722) tulong) (.Esizeof tint tulong) tulong))) (.Sassign (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«e» (tptr tint)) (.Etempvar (idOf 723) (tptr Tvoid)))) (.Ssequence (.Ssequence (sk (.Sset sparse.id.«k» (.Ecast (ci 0 tint) tulong))) edgeLoop)  s))))))))))

theorem SgAt.load {m : mem} {b : block} {vals : Nat → Option val} {j : Nat} {v : val}
    (h : SgAt m b vals) (hj : j < 10) (hv : vals j = some v) :
    Mem.load (sgChunk j) m b (fofs Ptrofs.zero ((8 * j : Nat) : Int)) = some v := by
  have := h.1 j hj
  rw [hv] at this
  rw [show fofs Ptrofs.zero ((8 * j : Nat) : Int) = zOfInt ((8 * j : Nat) : Int) from ofs_slot hj]
  exact this.load

theorem SgAt.writableF {m : mem} {b : block} {vals : Nat → Option val} {j : Nat}
    (h : SgAt m b vals) (hj : j < 10) :
    Mem.valid_access m (sgChunk j) b (fofs Ptrofs.zero ((8 * j : Nat) : Int)) .Writable := by
  rw [show fofs Ptrofs.zero ((8 * j : Nat) : Int) = zOfInt ((8 * j : Nat) : Int) from ofs_slot hj]
  exact (h.1 j hj).writable

/-- The first `E` entries of an array of `A ≥ E` entries. -/
theorem _root_.NautyVerified.Logic.ArrayAt.take {m : mem} {c : memory_chunk} {b : block}
    {base : Int} {vals : Nat → val} {A E : Nat} (h : ArrayAt m c b base vals A) (hle : E ≤ A) :
    ArrayAt m c b base vals E :=
  ⟨h.base_nonneg, by
    have := h.fits; have := csize_pos c
    have : csize c * (E : Int) ≤ csize c * (A : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega, fun i hi => h.load i (by omega), fun i hi => h.writable i (by omega)⟩

/-- `(size_t)n * sizeof(ty)` for a type of `sz` bytes. -/
theorem eval_sizeS {e : env} {le : temp_env} {m : mem} {N : Nat} (ty : Cfrontend.Ctypes.type)
    (sz : Nat) (hsz : Cfrontend.Ctypes.sizeof sparseGe.genv_cenv ty = zOfInt (sz : Nat))
    (hN : N < 2147483648)
    (hn : PTree.get sparse.id.n le = some (.Vint (ir N))) :
    Exec.evalExprlist sparseGe e le m
      [.Ebinop .Omul (.Ecast (tv sparse.id.n) tulong) (.Esizeof ty tulong) tulong] [tulong] =
      some [.Vlong (lr ((N * sz : Nat) : Int))] := by
  have h4 : Vptrofs (Ptrofs.repr (Cfrontend.Ctypes.sizeof sparseGe.genv_cenv ty)) =
      .Vlong (lr ((sz : Nat) : Int)) := by
    rw [hsz, Alloc.vptrofs_lr]
  simp only [Exec.evalExprlist, Exec.evalExpr, hn, typeof, cop, h4]
  simp only [cop, cast_int_long_ir (a := N) ⟨by omega, by omega⟩]
  have := Alloc.lr_mul N sz
  push_cast at this
  simpa using this

/-- The temporaries `graphS` sets. -/
abbrev GraphTemp (x : ident) : Prop :=
  x ≠ sparse.id.i ∧ x ≠ sparse.id.nde ∧ x ≠ sparse.id.k ∧ x ≠ idOf 709 ∧ x ≠ idOf 710 ∧
    x ≠ idOf 711 ∧ x ≠ idOf 712 ∧ x ≠ idOf 713 ∧ x ≠ idOf 714 ∧ x ≠ idOf 715 ∧ x ≠ idOf 716 ∧
    x ≠ idOf 717 ∧ x ≠ idOf 718 ∧ x ≠ idOf 719 ∧ x ≠ idOf 720 ∧ x ≠ idOf 721 ∧ x ≠ idOf 722 ∧
    x ≠ idOf 723 ∧ x ≠ idOf 724

/-- `canong` after `SG_INIT`. -/
theorem sgInit_of {m : mem} {b : block} (h : SgAt m b (initVals fun _ => none)) :
    Sparse.Init.SgInit m b Ptrofs.zero :=
  ⟨h.writableF (j := 0) (by decide), h.writableF (j := 2) (by decide),
    h.load (j := 5) (by decide) rfl, h.load (j := 1) (by decide) rfl, h.load (j := 3) (by decide) rfl,
    h.load (j := 4) (by decide) rfl, h.writableF (j := 1) (by decide), h.writableF (j := 3) (by decide),
    h.writableF (j := 4) (by decide), h.load (j := 6) (by decide) rfl, h.load (j := 7) (by decide) rfl,
    h.load (j := 8) (by decide) rfl, h.writableF (j := 6) (by decide), h.writableF (j := 7) (by decide),
    h.writableF (j := 8) (by decide)⟩

/-- `t722 = nde > 0 ? nde : 1`, the size of the edge array. -/
theorem wp_eSize {xi : ExternalCalls} {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}
    {E : Nat} (hE : E < 2 ^ 63) (hnde : PTree.get sparse.id.nde le = some (.Vlong (lr E)))
    (hQ : Q.normal E0 e (PTree.set (idOf 722) (.Vlong (lr ((if E = 0 then 1 else E : Nat) : Int))) le) m) :
    Wp xi sparseGe f (.Sifthenelse (.Ebinop .Ogt (.Etempvar sparse.id.«nde» tulong) (ci 0 tint) tint)
      (sk (.Sset (idOf 722) (.Ecast (.Etempvar sparse.id.«nde» tulong) tulong)))
      (sk (.Sset (idOf 722) (.Ecast (ci 1 tint) tulong)))) Q e le m := by
  apply wp_if_eval
  have hc : Cfrontend.Cop.sem_binary_operation sparseGe.genv_cenv .Ogt (.Vlong (lr E)) tulong
      (.Vint (Lib.Integers.Int.repr (zOfInt 0))) tint m =
      some (Val.of_bool (Lib.Integers.Int64.ltu (lr ((0 : Nat) : Int)) (lr E))) := rfl
  simp only [Exec.evalExpr, hnde, typeof, hc, Alloc.ltu_lr (a := 0) (by decide) hE]
  by_cases h0 : E = 0
  · subst h0
    simp only [Nat.lt_irrefl, decide_false]
    rw [show Cfrontend.Cop.bool_val (Val.of_bool false) tint m = some false from rfl]
    simp only [Bool.false_eq_true, ite_false]
    wp_seqs
    exact wp_setE (by rfl) hQ
  · rw [show decide (0 < E) = true from decide_eq_true (by omega),
      show Cfrontend.Cop.bool_val (Val.of_bool true) tint m = some true from rfl]
    simp only [ite_true]
    wp_seqs
    refine wp_setE (by simp only [Exec.evalExpr, hnde, typeof, cop]; rfl) ?_
    rw [if_neg h0] at hQ
    exact hQ

/-- What the blocks of `sg`'s arrays hold, and the frame of `graphS`. -/
abbrev GraphOut {n k : Nat} (G : Sparse.Colored n k) (m m' : mem) (bsg bc bv bd be : block) : Prop :=
  sparseGraphRep m' ⟨bv, Ptrofs.zero, bd, Ptrofs.zero, be, Ptrofs.zero⟩ bsg Ptrofs.zero
      (Sparsenauty.graphOf G) ∧
    Mem.range_perm m' bsg (zOfInt 0) (zOfInt 80) .Cur .Freeable ∧
    Sparse.Init.SgInit m' bc Ptrofs.zero ∧ Mem.range_perm m' bc (zOfInt 0) (zOfInt 80) .Cur .Freeable ∧
    Unch m m' (fun z => z = bsg ∨ z = bc ∨ ¬ Mem.valid_block m z) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    (∀ z ∈ [bv, bd, be], ¬ Mem.valid_block m z ∧ Mem.valid_block m' z) ∧
    [bv, bd, be].Pairwise (· ≠ ·)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem wp_graphS {n k : Nat} (G : Sparse.Colored n k) (io : IOEnv sparseGe) {f : function}
    {s : statement} {Q : Post} {e : env} {le : temp_env} {m : mem} {bsg bc : block}
    (hn0 : 0 < n) (hN : n < 2147483648) (hE : 4 * G.graph.neighbors.size < 2 ^ 62)
    (he : PTree.get dense.id.nv_read e = none) (hz : PTree.get dense.id.nauty_zalloc e = none)
    (hsg : PTree.get sparse.id.sg e = some (bsg, sgTy))
    (hcg : PTree.get sparse.id.canong e = some (bc, sgTy)) (hbc : bsg ≠ bc)
    (hS1 : SgAt m bsg (fun _ => none)) (hS2 : SgAt m bc (fun _ => none))
    (hn : PTree.get sparse.id.n le = some (.Vint (ir n)))
    {W : Nat → List Int} {o : Nat}
    (hW : IO.SegsFor W o ((degs G.graph).map (fun c : Nat => (c : Int)) ++
      (nbrList G.graph).map (fun c : Nat => (c : Int))))
    (hQ : ∀ t le' m' (bv bd be : block),
      Reads W o t ((degs G.graph).map (fun c : Nat => (c : Int)) ++
        (nbrList G.graph).map (fun c : Nat => (c : Int))) →
      GraphOut G m m' bsg bc bv bd be →
      (∀ x, GraphTemp x → PTree.get x le' = PTree.get x le) →
      Wp Statement.xi sparseGe f s (Q.after t) e le' m') :
    Wp Statement.xi sparseGe f (graphS s) Q e le m := by
  have hvsg : Mem.valid_block m bsg := Harness.valid_of_access (hS1.1 0 (by decide))
  have hvbc : Mem.valid_block m bc := Harness.valid_of_access (hS2.1 0 (by decide))
  -- SG_INIT(sg), SG_INIT(canong)
  wp_seqs
  refine wp_sgInitT (t1 := idOf 709) (t2 := idOf 710) (t3 := idOf 711) (t4 := idOf 712)
    (t5 := idOf 713) hsg hS1 fun le1 m1 h1 u1 g1 o1 => ?_
  wp_seqs
  refine wp_sgInitT (t1 := idOf 714) (t2 := idOf 715) (t3 := idOf 716) (t4 := idOf 717)
    (t5 := idOf 718) hcg (hS2.unch u1 (fun h => hbc h.symm)) fun le2 m2 h2 u2 g2 o2 => ?_
  have h1' := h1.unch u2 hbc
  have hn2 : PTree.get sparse.id.n le2 = some (.Vint (ir n)) := by
    rw [o2 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      o1 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hn
  -- sg.nv = n
  wp_seqs
  refine wp_sgStore 2 (by decide) hsg (Sparse.lval_nv bsg _) (by rfl) hn2 (by rfl) h1'
    fun m3 h3 u3 g3 => ?_
  -- sg.v = malloc(n * sizeof(size_t))
  wp_seqs
  refine wp_zaG (idOf 719) hz (eval_sizeS tulong 8 rfl hN hn2) (by omega) fun bv m4 f4 z4 => ?_
  wp_seqs
  have h3' := h3.unch f4.unch (fun h => f4.new (h ▸ g3 _ (g2 _ (g1 _ hvsg))))
  refine wp_sgStore 1 (by decide) hsg (Sparse.lval_v bsg _) (by rfl) (temps_gss _ _ _) (by rfl) h3'
    fun m5 h5 u5 g5 => ?_
  -- sg.d = malloc(n * sizeof(int))
  have hn5 : PTree.get sparse.id.n (PTree.set (idOf 719) (.Vptr bv Ptrofs.zero) le2) =
      some (.Vint (ir n)) := by rw [temps_gso _ _ (by decide)]; exact hn2
  wp_seqs
  refine wp_zaG (idOf 720) hz (eval_sizeS tint 4 rfl hN hn5) (by omega) fun bd m6 f6 z6 => ?_
  wp_seqs
  have h5' := h5.unch f6.unch (fun h => f6.new (h ▸ g5 _ (f4.grow _ (g3 _ (g2 _ (g1 _ hvsg))))))
  refine wp_sgStore 3 (by decide) hsg (Sparse.lval_d bsg _) (by rfl) (temps_gss _ _ _) (by rfl) h5'
    fun m7 h7 u7 g7 => ?_
  -- the arrays so far
  have hvm : ∀ z, Mem.valid_block m z → Mem.valid_block m7 z := fun z hz =>
    g7 _ (f6.grow _ (g5 _ (f4.grow _ (g3 _ (g2 _ (g1 _ hz))))))
  have nbv : ¬ Mem.valid_block m bv := fun h => f4.new (g3 _ (g2 _ (g1 _ h)))
  have nbd : ¬ Mem.valid_block m bd := fun h => f6.new (g5 _ (f4.grow _ (g3 _ (g2 _ (g1 _ h)))))
  have vbv : Mem.valid_block m4 bv := f4.valid (by omega)
  have hbvd : bv ≠ bd := fun h => f6.new (h ▸ g5 _ vbv)
  have hsgv : bsg ≠ bv := fun h => nbv (h ▸ hvsg)
  have hsgd : bsg ≠ bd := fun h => nbd (h ▸ hvsg)
  have hbcv : bc ≠ bv := fun h => nbv (h ▸ hvbc)
  have hbcd : bc ≠ bd := fun h => nbd (h ▸ hvbc)
  have hv0 : ArrayAt m7 .Mint64 bv 0 (fun _ => .Vlong (lr 0)) n :=
    (((f4.longs (N := n) z4 (by omega)).unch u5 (Ne.symm hsgv)).unch f6.unch hbvd).unch u7 (Ne.symm hsgv)
  have hd0 : ArrayAt m7 .Mint32 bd 0 (fun _ => .Vint (ir 0)) n :=
    (f6.ints (N := n) z6 (by omega)).unch u7 (Ne.symm hsgd)
  let le6 := PTree.set (idOf 720) (.Vptr bd Ptrofs.zero) (PTree.set (idOf 719) (.Vptr bv Ptrofs.zero) le2)
  have hn6 : PTree.get sparse.id.n le6 = some (.Vint (ir n)) := by
    simp only [le6]; rw [temps_gso _ _ (by decide)]; exact hn5
  -- nde = 0
  wp_seqs
  refine wp_setE (v := .Vlong (lr 0)) (by rfl) ?_
  -- the degree loop
  have hds : ∀ j < n, (degs G.graph)[j]! < 2147483648 := fun j hj => by
    rw [degs_get G.graph hj]; have := Sparse.degree_lt G.graph hj; omega
  have hsum : (degs G.graph).sum < 2 ^ 63 := by rw [degs_sum]; omega
  simp only [seqPost, Post.after, E0_append]
  apply wp_seq
  refine wp_degs io (degs G.graph) (degs_length _) hN hds hsum hW.left he hsg h7 rfl rfl
    (by rw [temps_gso _ _ (by decide)]; exact hn6) (temps_gss _ _ _) hd0 hv0 hbvd hsgv hsgd
    fun t8 le8 m8 r8 hd8 hv8 hS8 u8 g8 hnde8 o8 => ?_
  rw [degs_sum] at hnde8
  -- sg.nde = nde
  wp_seqs
  refine wp_sgStore 0 (by decide) hsg (Sparse.lval_nde bsg _) (by rfl) hnde8 (by rfl) hS8
    fun m9 h9 u9 g9 => ?_
  -- the edge array
  have hA : (if G.graph.neighbors.size = 0 then 1 else G.graph.neighbors.size : Nat) < 2 ^ 60 := by
    split <;> omega
  wp_seqs
  refine wp_eSize (by omega) hnde8 ?_
  generalize hAd : (if G.graph.neighbors.size = 0 then 1 else G.graph.neighbors.size : Nat) = A at hA
  have hEA : G.graph.neighbors.size ≤ A := by rw [← hAd]; split <;> omega
  have hA0 : 0 < A := by rw [← hAd]; split <;> omega
  wp_seqs
  have h4 : Vptrofs (Ptrofs.repr (Cfrontend.Ctypes.sizeof sparseGe.genv_cenv tint)) =
      .Vlong (lr ((4 : Nat) : Int)) := by
    rw [show Cfrontend.Ctypes.sizeof sparseGe.genv_cenv tint = zOfInt (4 : Nat) from rfl, Alloc.vptrofs_lr]
  refine wp_zaG (idOf 723) hz (sz := A * 4) (by
      simp only [Exec.evalExprlist, Exec.evalExpr, temps_gss, typeof, cop, h4]
      have := Alloc.lr_mul A 4; push_cast at this; simpa using this) (by omega)
    fun be m10 f10 z10 => ?_
  wp_seqs
  have hvm9 : ∀ z, Mem.valid_block m z → Mem.valid_block m9 z := fun z hz => g9 _ (g8 _ (hvm z hz))
  have nbe : ¬ Mem.valid_block m be := fun h => f10.new (hvm9 _ h)
  have hsge : bsg ≠ be := fun h => nbe (h ▸ hvsg)
  have hbce : bc ≠ be := fun h => nbe (h ▸ hvbc)
  have vbd9 : Mem.valid_block m9 bd := g9 _ (g8 _ (g7 _ (f6.valid (by omega))))
  have vbv9 : Mem.valid_block m9 bv := g9 _ (g8 _ (g7 _ (f6.grow _ (g5 _ vbv))))
  have hbde : bd ≠ be := fun h => f10.new (h ▸ vbd9)
  have hbve : bv ≠ be := fun h => f10.new (h ▸ vbv9)
  refine wp_sgStore 4 (by decide) hsg (Sparse.lval_e bsg _) (by rfl) (temps_gss _ _ _) (by rfl)
    (h9.unch f10.unch hsge) fun m11 h11 u11 g11 => ?_
  simp only [seqPost, Post.after, E0_append]
  apply wp_seq
  refine wp_edges io (nbrList G.graph) (nbrList_length _) hEA (by omega)
    (fun j hj => by have := nbrList_lt G.graph (j := j) (by rw [nbrList_length]; exact hj); omega)
    hW.right he hsg h11 rfl
    (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hnde8)
    ((f10.ints (N := A) z10 (by omega)).unch u11 (Ne.symm hsge)) hsge
    fun t12 le12 m12 r12 ha12 hS12 u12 g12 o12 => ?_
  have hz0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := rfl
  -- the frame
  have nm : ∀ {z}, ¬ Mem.valid_block m z → (z = bsg ∨ z = bc ∨ ¬ Mem.valid_block m z) :=
    fun h => .inr (.inr h)
  have U : Unch m m12 (fun z => z = bsg ∨ z = bc ∨ ¬ Mem.valid_block m z) :=
    (u1.mono fun _ h => .inl h).trans <| (u2.mono fun _ h => .inr (.inl h)).trans <|
    (u3.mono fun _ h => .inl h).trans <| (f4.unch.mono fun _ h => nm (h ▸ nbv)).trans <|
    (u5.mono fun _ h => .inl h).trans <| (f6.unch.mono fun _ h => nm (h ▸ nbd)).trans <|
    (u7.mono fun _ h => .inl h).trans <|
    (u8.mono fun _ h => h.elim (fun h => nm (h ▸ nbv)) (fun h => nm (h ▸ nbd))).trans <|
    (u9.mono fun _ h => .inl h).trans <| (f10.unch.mono fun _ h => nm (h ▸ nbe)).trans <|
    (u11.mono fun _ h => .inl h).trans (u12.mono fun _ h => nm (h ▸ nbe))
  have V : ∀ z, Mem.valid_block m z → Mem.valid_block m12 z := fun z hz =>
    g12 _ (g11 _ (f10.grow _ (hvm9 _ hz)))
  have c3 := h2.unch u3 (fun h => hbc h.symm)
  have c4 := c3.unch f4.unch hbcv
  have c5 := c4.unch u5 (fun h => hbc h.symm)
  have c6 := c5.unch f6.unch hbcd
  have c7 := c6.unch u7 (fun h => hbc h.symm)
  have c8 := c7.unch u8 (fun h => h.elim hbcv hbcd)
  have c9 := c8.unch u9 (fun h => hbc h.symm)
  have c10 := c9.unch f10.unch hbce
  have c11 := c10.unch u11 (fun h => hbc h.symm)
  have hc12 : SgAt m12 bc (initVals fun _ => none) := c11.unch u12 hbce
  have hv12 : ArrayAt m12 .Mint64 bv 0 (sumsArr (degs G.graph) n) n :=
    (((hv8.unch u9 (Ne.symm hsgv)).unch f10.unch hbve).unch u11 (Ne.symm hsgv)).unch u12 hbve
  have hd12 : ArrayAt m12 .Mint32 bd 0 (ints (prefixArr (degs G.graph) n n)) n :=
    (((hd8.unch u9 (Ne.symm hsgd)).unch f10.unch hbde).unch u11 (Ne.symm hsgd)).unch u12 hbde
  have hsga : SparseGraphAt m12 bsg Ptrofs.zero G.graph bv Ptrofs.zero bd Ptrofs.zero be Ptrofs.zero :=
    { nde := hS12.load (j := 0) (by decide) rfl
      v := hS12.load (j := 1) (by decide) rfl
      nv := hS12.load (j := 2) (by decide) rfl
      d := hS12.load (j := 3) (by decide) rfl
      e := hS12.load (j := 4) (by decide) rfl
      w := hS12.load (j := 5) (by decide) rfl
      varr := hz0 ▸ hv12.congr fun j hj => by
        simp only [sumsArr, if_pos hj, vVals]
        rw [show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G.graph).offsets = G.graph.offsets from rfl,
          offsets_eq G.graph (Nat.le_of_lt hj)]
      darr := hz0 ▸ hd12.congr fun j hj => by
        simp only [ints, prefixArr_get hj, if_pos hj, dVals]
        rw [degs_get G.graph hj]
      earr := hz0 ▸ (ha12.take hEA).congr fun j hj => by
        simp only [ints, prefixArr_get (Nat.lt_of_lt_of_le hj hEA), if_pos hj, eVals]
        rw [nbrList_get G.graph hj] }
  have hQ' := hQ (t8 ++ t12) le12 m12 bv bd be (r8.append r12)
    ⟨⟨G.graph, rfl, hsga, Mem.valid_access_implies _ _ _ _ _ _ (ha12.writable 0 hA0) (.perm_W_R),
      hS12.2⟩, hS12.2, sgInit_of hc12, hc12.2, U, V,
      by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨nbv, g12 _ (g11 _ (f10.grow _ vbv9))⟩, ⟨nbd, g12 _ (g11 _ (f10.grow _ vbd9))⟩, ⟨nbe, g12 _ (g11 _ (f10.valid (by omega)))⟩⟩,
      by
        simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨hbvd, hbve⟩, hbde, fun _ h => h.elim⟩⟩
    (fun x hx => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hx
      rw [o12 x h3 h19, temps_gso _ _ h18, temps_gso _ _ h17, o8 x h1 h2 h16, temps_gso _ _ h2,
        temps_gso _ _ h15, temps_gso _ _ h14,
        o2 x h9 h10 h11 h12 h13, o1 x h4 h5 h6 h7 h8])
  simp only [seqPost, Post.after, trace_append_assoc] at hQ' ⊢
  exact hQ'

end NautyVerified.Proofs.SparseHarness
