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

/-- `tmp = nv_read_ints(st, sg.f, c); st = tmp;`. -/
abbrev readSg (tmp f : ident) (c : expr) : statement :=
  .Ssequence
    (sk (.Scall (some tmp) (.Evar sparse.id.«nv_read_ints» (tfun [tlong, tptr tint, tlong] tlong))
      [.Etempvar sparse.id.«st» tlong, .Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) f (tptr tint),
       c]))
    (.Sset sparse.id.«st» (.Etempvar tmp tlong))

/-- From `SG_INIT(sg)` to the reading of the neighbours, then `s`. -/
abbrev graphS (s : statement) : statement :=
  (.Ssequence sgInit (.Ssequence cgInit (.Ssequence (sk (.Sassign (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«nv» tint) (tv sparse.id.«n»)))
  (.Ssequence (.Ssequence (sk (za (idOf 720) (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tulong tulong) tulong))) (.Sassign (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«v» (tptr tulong)) (.Etempvar (idOf 720) (tptr Tvoid))))
  (.Ssequence (.Ssequence (sk (za (idOf 721) (.Ebinop .Omul (.Ecast (tv sparse.id.«n») tulong) (.Esizeof tint tulong) tulong))) (.Sassign (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«d» (tptr tint)) (.Etempvar (idOf 721) (tptr Tvoid))))
  (.Ssequence (sk (.Sset sparse.id.«nde» (.Ecast (ci 0 tint) tulong)))
  (.Ssequence (readSg (idOf 722) sparse.id.«d» (tv sparse.id.«n»))
  (.Ssequence (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) degLoop)
  (.Ssequence (sk (.Sassign (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«nde» tulong) (.Etempvar sparse.id.«nde» tulong)))
  (.Ssequence (.Ssequence (.Ssequence (sk (.Sifthenelse (.Ebinop .Ogt (.Etempvar sparse.id.«nde» tulong) (ci 0 tint) tint) (sk (.Sset (idOf 723) (.Ecast (.Etempvar sparse.id.«nde» tulong) tulong))) (sk (.Sset (idOf 723) (.Ecast (ci 1 tint) tulong))))) (za (idOf 724) (.Ebinop .Omul (.Etempvar (idOf 723) tulong) (.Esizeof tint tulong) tulong))) (.Sassign (.Efield (.Evar sparse.id.«sg» (Tstruct sparse.id.«_1406» noattr)) sparse.id.«e» (tptr tint)) (.Etempvar (idOf 724) (tptr Tvoid))))
  (.Ssequence (readSg (idOf 725) sparse.id.«e» (.Ecast (.Etempvar sparse.id.«nde» tulong) tlong)) s)))))))))))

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
  x ≠ sparse.id.i ∧ x ≠ sparse.id.nde ∧ x ≠ sparse.id.st ∧ x ≠ idOf 710 ∧ x ≠ idOf 711 ∧
    x ≠ idOf 712 ∧ x ≠ idOf 713 ∧ x ≠ idOf 714 ∧ x ≠ idOf 715 ∧ x ≠ idOf 716 ∧ x ≠ idOf 717 ∧
    x ≠ idOf 718 ∧ x ≠ idOf 719 ∧ x ≠ idOf 720 ∧ x ≠ idOf 721 ∧ x ≠ idOf 722 ∧ x ≠ idOf 723 ∧
    x ≠ idOf 724 ∧ x ≠ idOf 725

/-- Three arguments, each evaluated and cast. -/
theorem evalExprlist3 {ge : genv} {e : env} {le : temp_env} {m : mem} {a b c : expr}
    {ta tb tc : Cfrontend.Ctypes.type} {va vb vc wa wb wc : val}
    (ha : Exec.evalExpr ge e le m a = some va) (hca : Cfrontend.Cop.sem_cast va (typeof a) ta m = some wa)
    (hb : Exec.evalExpr ge e le m b = some vb) (hcb : Cfrontend.Cop.sem_cast vb (typeof b) tb m = some wb)
    (hc : Exec.evalExpr ge e le m c = some vc) (hcc : Cfrontend.Cop.sem_cast vc (typeof c) tc m = some wc) :
    Exec.evalExprlist ge e le m [a, b, c] [ta, tb, tc] = some [wa, wb, wc] := by
  simp only [Exec.evalExprlist, ha, hca, hb, hcb, hc, hcc]

/-- The low 32 bits of a small natural number. -/
theorem lo32_nat {x : Nat} (h : x < 2 ^ 32) : lo32 (x : Int) = x := by
  unfold lo32; omega

/-- `canong` after `SG_INIT`. -/
theorem sgInit_of {m : mem} {b : block} (h : SgAt m b (initVals fun _ => none)) :
    Sparse.Init.SgInit m b Ptrofs.zero :=
  ⟨h.writableF (j := 0) (by decide), h.writableF (j := 2) (by decide),
    h.load (j := 5) (by decide) rfl, h.load (j := 1) (by decide) rfl, h.load (j := 3) (by decide) rfl,
    h.load (j := 4) (by decide) rfl, h.writableF (j := 1) (by decide), h.writableF (j := 3) (by decide),
    h.writableF (j := 4) (by decide), h.load (j := 6) (by decide) rfl, h.load (j := 7) (by decide) rfl,
    h.load (j := 8) (by decide) rfl, h.writableF (j := 6) (by decide), h.writableF (j := 7) (by decide),
    h.writableF (j := 8) (by decide)⟩

/-- `t723 = nde > 0 ? nde : 1`, the size of the edge array. -/
theorem wp_eSize {xi : ExternalCalls} {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}
    {E : Nat} (hE : E < 2 ^ 63) (hnde : PTree.get sparse.id.nde le = some (.Vlong (lr E)))
    (hQ : Q.normal E0 e (PTree.set (idOf 723) (.Vlong (lr ((if E = 0 then 1 else E : Nat) : Int))) le) m) :
    Wp xi sparseGe f (.Sifthenelse (.Ebinop .Ogt (.Etempvar sparse.id.«nde» tulong) (ci 0 tint) tint)
      (sk (.Sset (idOf 723) (.Ecast (.Etempvar sparse.id.«nde» tulong) tulong)))
      (sk (.Sset (idOf 723) (.Ecast (ci 1 tint) tulong)))) Q e le m := by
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
set_option maxHeartbeats 4000000 in
theorem wp_graphS {n k : Nat} (G : Sparse.Colored n k) (io : IOFacts) {f : function}
    {s : statement} {Q : Post} {e : env} {le : temp_env} {m : mem} {bsg bc : block}
    (hn0 : 0 < n) (hN : n < 2147483648) (hE : 4 * G.graph.neighbors.size < 2 ^ 62)
    (he : PTree.get sparse.id.nv_read_ints e = none) (hz : PTree.get dense.id.nauty_zalloc e = none)
    (hsg : PTree.get sparse.id.sg e = some (bsg, sgTy))
    (hcg : PTree.get sparse.id.canong e = some (bc, sgTy)) (hbc : bsg ≠ bc)
    (hS1 : SgAt m bsg (fun _ => none)) (hS2 : SgAt m bc (fun _ => none))
    (hn : PTree.get sparse.id.n le = some (.Vint (ir n)))
    {σ : InState} {pos len lo : Nat} {rem rem1 rem2 : List Nat}
    (hst : PTree.get sparse.id.st le = some (.Vlong (packSt pos len lo))) (hlo : lo < 2 ^ 32)
    (hcur : Cursor ibS σ pos len rem)
    (hc1 : ConsumesL ((degs G.graph).map (fun c : Nat => (c : Int))) rem rem1)
    (hc2 : ConsumesL ((nbrList G.graph).map (fun c : Nat => (c : Int))) rem1 rem2)
    (hQ : ∀ t le' m' (bv bd be : block) (σ' : InState) (pos' len' : Nat),
      inRunS σ t = some σ' → InOnly ibS t → Cursor ibS σ' pos' len' rem2 →
      PTree.get sparse.id.st le' = some (.Vlong (packSt pos' len' 0)) →
      GraphOut G m m' bsg bc bv bd be →
      (∀ x, GraphTemp x → PTree.get x le' = PTree.get x le) →
      Wp Statement.xi sparseGe f s (Q.after t) e le' m') :
    Wp Statement.xi sparseGe f (graphS s) Q e le m := by
  have hvsg : Mem.valid_block m bsg := Harness.valid_of_access (hS1.1 0 (by decide))
  have hvbc : Mem.valid_block m bc := Harness.valid_of_access (hS2.1 0 (by decide))
  -- SG_INIT(sg), SG_INIT(canong)
  wp_seqs
  refine wp_sgInitT (t1 := idOf 710) (t2 := idOf 711) (t3 := idOf 712) (t4 := idOf 713)
    (t5 := idOf 714) hsg hS1 fun le1 m1 h1 u1 g1 o1 => ?_
  wp_seqs
  refine wp_sgInitT (t1 := idOf 715) (t2 := idOf 716) (t3 := idOf 717) (t4 := idOf 718)
    (t5 := idOf 719) hcg (hS2.unch u1 (fun h => hbc h.symm)) fun le2 m2 h2 u2 g2 o2 => ?_
  have h1' := h1.unch u2 hbc
  have o12 : ∀ x, x ≠ idOf 710 → x ≠ idOf 711 → x ≠ idOf 712 → x ≠ idOf 713 → x ≠ idOf 714 →
      x ≠ idOf 715 → x ≠ idOf 716 → x ≠ idOf 717 → x ≠ idOf 718 → x ≠ idOf 719 →
      PTree.get x le2 = PTree.get x le := fun x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    rw [o2 x a6 a7 a8 a9 a10, o1 x a1 a2 a3 a4 a5]
  have hn2 : PTree.get sparse.id.n le2 = some (.Vint (ir n)) := by
    rw [o12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact hn
  have hst2 : PTree.get sparse.id.st le2 = some (.Vlong (packSt pos len lo)) := by
    rw [o12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact hst
  -- sg.nv = n
  wp_seqs
  refine wp_sgStore 2 (by decide) hsg (Sparse.lval_nv bsg _) (by rfl) hn2 (by rfl) h1'
    fun m3 h3 u3 g3 => ?_
  -- sg.v = malloc(n * sizeof(size_t))
  wp_seqs
  refine wp_zaG (idOf 720) hz (eval_sizeS tulong 8 rfl hN hn2) (by omega) fun bv m4 f4 z4 => ?_
  wp_seqs
  have h3' := h3.unch f4.unch (fun h => f4.new (h ▸ g3 _ (g2 _ (g1 _ hvsg))))
  refine wp_sgStore 1 (by decide) hsg (Sparse.lval_v bsg _) (by rfl) (temps_gss _ _ _) (by rfl) h3'
    fun m5 h5 u5 g5 => ?_
  -- sg.d = malloc(n * sizeof(int))
  have hn5 : PTree.get sparse.id.n (PTree.set (idOf 720) (.Vptr bv Ptrofs.zero) le2) =
      some (.Vint (ir n)) := by rw [temps_gso _ _ (by decide)]; exact hn2
  wp_seqs
  refine wp_zaG (idOf 721) hz (eval_sizeS tint 4 rfl hN hn5) (by omega) fun bd m6 f6 z6 => ?_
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
  let le6 := PTree.set (idOf 721) (.Vptr bd Ptrofs.zero) (PTree.set (idOf 720) (.Vptr bv Ptrofs.zero) le2)
  have hn6 : PTree.get sparse.id.n le6 = some (.Vint (ir n)) := by
    simp only [le6]; rw [temps_gso _ _ (by decide)]; exact hn5
  have hst6 : PTree.get sparse.id.st le6 = some (.Vlong (packSt pos len lo)) := by
    simp only [le6]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hst2
  -- nde = 0
  wp_seqs
  refine wp_setE (v := .Vlong (lr 0)) (by rfl) ?_
  -- st = nv_read_ints(st, sg.d, n)
  have hz0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := rfl
  have hdl : ((degs G.graph).map (fun c : Nat => (c : Int))).length = n := by
    simp [degs_length]
  have hds : ∀ j < n, (degs G.graph)[j]! < 2147483648 := fun j hj => by
    rw [degs_get G.graph hj]; have := Sparse.degree_lt G.graph hj; omega
  wp_seqs
  refine wp_readIntsSt io (idOf 722) sparse.id.st (σ := σ) (pos := pos) (len := len) (lo := lo)
    (rem := rem) (rem' := rem1) (b := bd) (ofs := Ptrofs.zero) (vals := fun _ => .Vint (ir 0)) he
    (evalExprlist3 (by simp only [Exec.evalExpr]; rw [temps_gso _ _ (by decide)]; exact hst6) rfl
      (eval_slot (j := 3) (by decide) hsg (Sparse.lval_d bsg _) rfl h7 rfl) rfl
      (by simp only [Exec.evalExpr]; rw [temps_gso _ _ (by decide)]; exact hn6)
      (by rw [hdl]; simp only [typeof, Cfrontend.Cop.sem_cast, Cfrontend.Cop.classify_cast,
        cast_int_long_ir (a := n) ⟨by omega, by omega⟩]; rfl))
    hlo hcur hc1 (by omega) (by rw [hdl, hz0]; exact hd0) fun t1 σ1 pos1 len1 m8 r1 i1 c1 a8 u8 v8 p8 => ?_
  rw [hdl, hz0] at a8
  have hd8 : ArrayAt m8 .Mint32 bd 0 (ints (prefixArr (degs G.graph) n n)) n :=
    a8.congr fun j hj => by
      simp only [ints, prefixArr_get hj, if_pos hj, List.getElem!_map_of_lt _ (by rw [degs_length]; exact hj)]
      rw [lo32_nat (by have := hds j hj; omega)]
  have hS8 : SgAt m8 bsg (upd (upd (initVals fun _ => none) 2 (some (.Vint (ir n)))) 1 (some (.Vptr bv Ptrofs.zero)) |> fun v => upd v 3 (some (.Vptr bd Ptrofs.zero))) := h7.unch u8 hsgd
  sorry

end NautyVerified.Proofs.SparseHarness
