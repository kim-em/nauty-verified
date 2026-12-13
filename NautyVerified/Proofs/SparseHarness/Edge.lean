import NautyVerified.Proofs.SparseHarness.Deg

/-!
# The edge loop

`wp_forUL`: `for (k = 0; k < bound; ++k) body` over an `unsigned long`
counter. `wp_edges`: `for (k = 0; k < nde; ++k) sg.e[k] = (int)nv_read();`,
with the reads returning `es`, leaves `es` in `e`.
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
open NautyVerified.Proofs.Harness (tv pi rd IOEnv wp_rdG prefixArr prefixArr_get
  ints_prefixArr_succ Reads rdTr signed_lr seg_lr)
open NautyVerified.Proofs.Sparse (sgTy eval_idx_l wp_idx_store_l)
open NautyVerified.Proofs.Alloc (ltu_lr add_lr_one)

/-- `for (k = 0; k < bound; ++k) body` over an `unsigned long` `k`. -/
abbrev forUL (k : ident) (bound : expr) (body : statement) : statement :=
  .Ssequence (sk (.Sset k (.Ecast (ci 0 tint) tulong)))
    (.Sloop
      (.Ssequence (sk (.Sifthenelse (.Ebinop .Olt (.Etempvar k tulong) bound tint) .Sskip .Sbreak)) body)
      (sk (.Sset k (.Ebinop .Oadd (.Etempvar k tulong) (ci 1 tint) tulong))))

theorem wp_forUL {xi : ExternalCalls} {ge : genv} {f : function} {Q : Post} {e : env}
    {le : temp_env} {m : mem}
    (k : ident) (bound : expr) (body : statement) (N : Nat) (hN : N < 2 ^ 63)
    (Inv : Nat → trace → temp_env → mem → Prop)
    (hinv : ∀ j t le m, Inv j t le m → j ≤ N ∧ PTree.get k le = some (.Vlong (lr j)) ∧
      Exec.evalExpr ge e le m bound = some (.Vlong (lr N)) ∧ typeof bound = tulong)
    (hinit : Inv 0 E0 (PTree.set k (.Vlong (lr 0)) le) m)
    (hbody : ∀ j t le m, j < N → Inv j t le m → Wp xi ge f body
      { normal := fun t' _ le' m' => PTree.get k le' = some (.Vlong (lr j)) ∧
          Inv (j + 1) (t ++ t') (PTree.set k (.Vlong (lr (j + 1))) le') m',
        brk := fun _ _ _ _ => False, cont := fun _ _ _ _ => False, ret := fun _ _ _ => False } e le m)
    (hexit : ∀ t le m, Inv N t le m → Q.normal t e le m) :
    Wp xi ge f (forUL k bound body) Q e le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [show Exec.evalExpr ge e le m (.Ecast (ci 0 tint) tulong) = some (.Vlong (lr 0)) from rfl]
  simp only [E0_append]
  refine wp_loop (I := fun v t e' le' m' => e = e' ∧ Inv (N - v) t le' m' ∧ v ≤ N)
    (J := fun v t e' le' m' => e = e' ∧ ∃ j, j < N ∧ v = N - j ∧
      PTree.get k le' = some (.Vlong (lr j)) ∧
      Inv (j + 1) t (PTree.set k (.Vlong (lr (j + 1))) le') m') ?_ ?_
    (n := N) ⟨rfl, by simpa using hinit, Nat.le_refl _⟩
  · rintro v t e' le' m' ⟨rfl, hI, hv⟩
    obtain ⟨hj, hk, hb, hty⟩ := hinv _ _ _ _ hI
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hk, hb, hty]
    simp only [typeof, cop, ltu_lr (a := N - v) (b := N) (by omega) hN]
    by_cases hlt : N - v < N
    · rw [ite_eq_left (by simpa using hlt)]
      apply wp_skip
      simp only [seqPost, Post.after, E0_append]
      refine wp_conseq ?_ ?_ ?_ ?_ (wp_env (hbody _ _ _ _ hlt hI))
      · rintro t' e'' le'' m'' ⟨rfl, hk', hI'⟩
        exact ⟨rfl, N - v, hlt, by omega, hk', hI'⟩
      · intro _ _ _ _ h; exact h.elim
      · intro _ _ _ _ h; exact h.elim
      · intro _ _ _ h; exact h.elim
    · rw [ite_eq_right (by simpa using hlt)]
      apply wp_break
      show Q.normal (t ++ E0) _ _ _
      rw [show t ++ E0 = t from List.append_nil t]
      apply hexit
      rw [show N = N - v by omega]
      exact hI
  · rintro v t e' le' m' ⟨rfl, j, hj, rfl, hk, hI⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hk, typeof, cop, add_lr_one]
    refine ⟨N - (j + 1), by omega, True.intro, ?_, by omega⟩
    rw [show N - (N - (j + 1)) = j + 1 by omega]
    simpa using hI

/-- `sg.e`. -/
abbrev sgE : expr := mem_ sparse.id.sg sparse.id.«e» (tptr tint)

/-- The body of the edge loop. -/
abbrev edgeBody : statement :=
  .Ssequence (sk (rd (idOf 724)))
    (.Sassign (.Ederef (.Ebinop .Oadd sgE (.Etempvar sparse.id.k tulong) (tptr tint)) tint)
      (.Ecast (.Etempvar (idOf 724) tlong) tint))

theorem edgeLoop_eq :
    .Ssequence (sk (.Sset sparse.id.k (.Ecast (ci 0 tint) tulong))) edgeLoop =
      forUL sparse.id.k (.Etempvar sparse.id.nde tulong) edgeBody := rfl

set_option maxRecDepth 100000 in
theorem wp_edges {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}
    (io : IOEnv sparseGe) {bsg be : block} {vals : Nat → Option val} {E A : Nat}
    (es : List Nat) (hlen : es.length = E) (hEA : E ≤ A) (hA : A < 2 ^ 61)
    (hes : ∀ j < E, es[j]! < 2147483648)
    {W : Nat → List Int} {o : Nat} (hW : IO.SegsFor W o (es.map (fun c : Nat => (c : Int))))
    (he : PTree.get dense.id.nv_read e = none)
    (hsg : PTree.get sparse.id.sg e = some (bsg, sgTy)) (hS : SgAt m bsg vals)
    (hv4 : vals 4 = some (.Vptr be Ptrofs.zero))
    (hnde : PTree.get sparse.id.nde le = some (.Vlong (lr E)))
    (he0 : ArrayAt m .Mint32 be 0 (fun _ => .Vint (ir 0)) A) (hb : bsg ≠ be)
    (hQ : ∀ t le' m', Reads W o t (es.map (fun c : Nat => (c : Int))) →
      ArrayAt m' .Mint32 be 0 (ints (prefixArr es A E)) A → SgAt m' bsg vals →
      Unch m m' (· = be) → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, x ≠ sparse.id.k → x ≠ idOf 724 → PTree.get x le' = PTree.get x le) →
      Q.normal t e le' m') :
    Wp Statement.xi sparseGe f (forUL sparse.id.k (.Etempvar sparse.id.nde tulong) edgeBody) Q e le m := by
  let Inv := fun (j : Nat) (t : trace) (le' : temp_env) (m' : mem) =>
    j ≤ E ∧ PTree.get sparse.id.k le' = some (.Vlong (lr j)) ∧
    Reads W o t ((es.take j).map (fun c : Nat => (c : Int))) ∧
    ArrayAt m' .Mint32 be 0 (ints (prefixArr es A j)) A ∧ SgAt m' bsg vals ∧
    Unch m m' (· = be) ∧
    (∀ x, x ≠ sparse.id.k → x ≠ idOf 724 → PTree.get x le' = PTree.get x le) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z)
  refine wp_forUL (Inv := Inv) sparse.id.k _ edgeBody E (by omega) ?_ ?_ ?_ ?_
  · rintro j t le' m' ⟨hj, hk, -, -, -, -, ho, -⟩
    refine ⟨hj, hk, ?_, rfl⟩
    show PTree.get _ _ = _
    rw [ho _ (by decide) (by decide)]; exact hnde
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, Reads.nil,
      he0.congr fun j hj => by simp [ints, prefixArr_get hj], hS, Unch.refl _ _,
      fun x h1 _ => temps_gso _ _ h1, fun _ h => h⟩
  · rintro j t le' m' hj ⟨-, hk, hr, ha, hS', hu, ho, hgr⟩
    have hej := hes j hj
    wp_seqs
    have hsk : IO.Seg (intOfZ (Lib.Integers.Int64.signed (lr (es[j]! : Int)))) (W (o + j)) :=
      seg_lr (by omega) (by omega) (hW.seg_map (by omega))
    refine wp_rdG io (idOf 724) (lr (es[j]! : Int)) (W (o + j)) hsk he ?_
    let le1 := PTree.set (idOf 724) (.Vlong (lr (es[j]! : Int))) le'
    have hk1 : PTree.get sparse.id.k le1 = some (.Vlong (lr j)) := by
      rw [temps_gso _ _ (by decide)]; exact hk
    have hE : Exec.evalExpr sparseGe e le1 m' sgE = some (.Vptr be Ptrofs.zero) :=
      eval_slot (j := 4) (by decide) hsg (Sparse.lval_e bsg _) rfl hS' hv4
    wp_seqs
    refine wp_idx_store_l (ty := tint) ha (by omega) hE rfl rfl rfl (.Etempvar sparse.id.k tulong) j
      (by omega) hk1 rfl _ tint rfl (.Vint (ir (es[j]! : Int))) (.Vint (ir (es[j]! : Int)))
      (by simp only [Exec.evalExpr, le1, temps_gss, typeof, cop]; rw [Refine.repr_unsigned_lr hej])
      rfl rfl ?_
    intro m1 ha1 hu1 _ hg1
    have hrk : Reads W o (t ++ rdTr (W (o + j)))
        ((es.take (j + 1)).map (fun c : Nat => (c : Int))) :=
      hr.snoc_map (by omega) hsk (signed_lr (by omega) (by omega))
    refine ⟨hk1, by omega, temps_gss _ _ _, by simpa only [append_E0] using hrk, ha1.congr fun x hx => ints_prefixArr_succ hx,
      hS'.unch hu1 (fun h => hb h), hu.trans hu1, fun x h1 h2 => ?_, fun z hz => hg1 _ (hgr _ hz)⟩
    rw [temps_gso _ _ h1, temps_gso _ _ h2, ho x h1 h2]
  · rintro t le' m' ⟨-, -, hr, ha, hS', hu, ho, hgr⟩
    rw [List.take_of_length_le (by omega)] at hr
    exact hQ t le' m' hr ha hS' hu hgr ho

end NautyVerified.Proofs.SparseHarness
