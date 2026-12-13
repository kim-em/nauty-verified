import NautyVerified.Proofs.Alloc.Zero
import NautyVerified.Proofs.Set.Syntax
import NautyVerified.Logic.For
import NautyVerified.Program.Sparse
import NautyVerified.Statement.IOModel

/-!
# The sparse harness's basic vocabulary

The expression and statement shapes of `sparse_main`'s Clight (`tv`, `pi`,
`ix`, `za`, `forT`), the `for` loop rule `wp_forT`, `wp_zaG` for
`nauty_zalloc`, and the memory frames the harness tracks (`Since`, `NewIn`).
They are the dense harness's (`Proofs/Harness/Syntax.lean`, `Loop.lean`,
`Calls.lean`), stated here so that the sparse harness does not depend on the
dense harness's proofs.
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Alloc (Fresh zallocSpec zalloc_satisfies zb)

abbrev tv (x : Common.AST.ident) : expr := .Etempvar x tint
abbrev pi (x : Common.AST.ident) : expr := .Etempvar x (tptr tint)
abbrev pl (x : Common.AST.ident) : expr := .Etempvar x (tptr tulong)
abbrev ix (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (pi p) a (tptr tint)) tint
/-- `t = nauty_zalloc(e)`. -/
abbrev za (t : Common.AST.ident) (e : expr) : statement :=
  .Scall (some t) (.Evar dense.id.nauty_zalloc (tfun [tulong] (tptr .Tvoid))) [e]

variable {xi : ExternalCalls} {ge : genv}

/-- `for (i = 0; i < bound; ++i) body`, as SimplExpr writes it. -/
abbrev forT (i : ident) (bound : expr) (body : statement) : statement :=
  .Ssequence
    (.Ssequence .Sskip (.Sset i (ci 0 tint)))
    (.Sloop
      (.Ssequence
        (.Ssequence .Sskip (.Sifthenelse (.Ebinop .Olt (.Etempvar i tint) bound tint) .Sskip .Sbreak))
        body)
      (.Ssequence .Sskip (.Sset i (.Ebinop .Oadd (.Etempvar i tint) (ci 1 tint) tint))))

theorem wp_forT {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}
    (i : ident) (bound : expr) (body : statement) (N : Nat) (hN : N < 2147483648)
    (Inv : Nat → trace → temp_env → mem → Prop)
    (hinv : ∀ k t le m, Inv k t le m → k ≤ N ∧ PTree.get i le = some (.Vint (ir k)) ∧
      Exec.evalExpr ge e le m bound = some (.Vint (ir N)) ∧ typeof bound = tint)
    (hinit : Inv 0 E0 (PTree.set i (.Vint (ir 0)) le) m)
    (hbody : ∀ k t le m, k < N → Inv k t le m → Wp xi ge f body
      { normal := fun t' _ le' m' => PTree.get i le' = some (.Vint (ir k)) ∧
          Inv (k + 1) (t ++ t') (PTree.set i (.Vint (ir (k + 1))) le') m',
        brk := fun _ _ _ _ => False, cont := fun _ _ _ _ => False, ret := fun _ _ _ => False } e le m)
    (hexit : ∀ t le m, Inv N t le m → Q.normal t e le m) :
    Wp xi ge f (forT i bound body) Q e le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  refine wp_loop (I := fun v t e' le' m' => e = e' ∧ Inv (N - v) t le' m' ∧ v ≤ N)
    (J := fun v t e' le' m' => e = e' ∧ ∃ k, k < N ∧ v = N - k ∧
      PTree.get i le' = some (.Vint (ir k)) ∧
      Inv (k + 1) t (PTree.set i (.Vint (ir (k + 1))) le') m') ?_ ?_
    (n := N) ⟨rfl, by simpa using hinit, Nat.le_refl _⟩
  · rintro v t e' le' m' ⟨rfl, hI, hv⟩
    obtain ⟨hk, hi, hb, hty⟩ := hinv _ _ _ _ hI
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hi, hb, hty]
    simp only [typeof, cop,
      ir_lt (a := ((N - v : Nat) : Int)) (b := N) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hlt : N - v < N
    · rw [ite_eq_left (by simpa using hlt)]
      apply wp_skip
      simp only [seqPost, Post.after, E0_append]
      refine wp_conseq ?_ ?_ ?_ ?_ (wp_env (hbody _ _ _ _ hlt hI))
      · rintro t' e'' le'' m'' ⟨rfl, hi', hI'⟩
        refine ⟨rfl, N - v, hlt, by omega, hi', ?_⟩
        simpa using hI'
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
  · rintro v t e' le' m' ⟨rfl, k, hk, rfl, hi, hI⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hi, typeof, cop, ir_add]
    refine ⟨N - (k + 1), by omega, True.intro, ?_, by omega⟩
    rw [show N - (N - (k + 1)) = k + 1 by omega]
    simpa using hI

/-- `t = nauty_zalloc(a)`, in any program with a `NautyEnv`. -/
theorem wp_zaG [E : NautyEnv ge] {f : function} {Q : Post} {e : env} {le : temp_env}
    {m : mem} {a : expr} (t : ident) {sz : Nat}
    (he : PTree.get dense.id.nauty_zalloc e = none)
    (ha : Exec.evalExprlist ge e le m [a] [tulong] = some [.Vlong (lr sz)]) (hsz : sz < 2 ^ 62)
    (hQ : ∀ b m', Fresh m m' b sz →
      Mem.loadbytes m' b (zOfInt 0) (zOfInt sz) = some (List.replicate sz zb) →
      Q.normal E0 e (PTree.set t (.Vptr b Ptrofs.zero) le) m') :
    Wp Statement.xi ge f (za t a) Q e le m := by
  refine wp_call (vf := .Vptr E.zalloc Ptrofs.zero) (targs := [tulong]) (tres := tptr .Tvoid)
    (cc := cc_default) _ (zallocSpec sz) (zalloc_satisfies sz) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, E.find_zalloc, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, E.funct_zalloc]) rfl ⟨rfl, hsz⟩ ?_
  rintro t' v m' ⟨rfl, b, rfl, hfr, hz⟩
  exact hQ b m' hfr hz

/-! ## Memory frames -/

theorem unch_range_perm {m m' : mem} {S : block → Prop} {b : block} {lo hi : Z} (hu : Unch m m' S)
    (hb : ¬ S b) (h : Mem.range_perm m b lo hi .Cur .Freeable) :
    Mem.range_perm m' b lo hi .Cur .Freeable := by
  intro ofs ⟨hl, hh⟩
  change intOfZ _ ≤ intOfZ _ at hl
  change intOfZ _ < intOfZ _ at hh
  have h1 : intOfZ (Common.Memdata.size_chunk .Mint8unsigned) = 1 := rfl
  have hva : Mem.valid_access m .Mint8unsigned b ofs .Freeable := by
    refine ⟨fun o ⟨ho1, ho2⟩ => h o ⟨?_, ?_⟩, ZArith.BinInt.Z.divide_1_l ofs⟩
    · change intOfZ _ ≤ intOfZ _ at ho1 ⊢; omega
    · change intOfZ _ < intOfZ (ZArith.BinInt.Z.add _ _) at ho2
      change intOfZ _ < intOfZ _
      simp only [intOfZ_add, h1] at ho2; omega
  refine (hu.access _ _ _ _ hb hva).1 ofs ⟨?_, ?_⟩
  · change intOfZ _ ≤ intOfZ _; omega
  · change intOfZ _ < intOfZ (ZArith.BinInt.Z.add _ _); simp only [intOfZ_add, h1]; omega

theorem valid_of_access {m : mem} {c : memory_chunk} {b : block} {ofs : Z} {p : Common.Memtype.permission}
    (h : Mem.valid_access m c b ofs p) : Mem.valid_block m b := by
  have : 0 < intOfZ (Common.Memdata.size_chunk c) := csize_pos c
  refine Mem.perm_valid_block m b ofs .Cur p (h.1 ofs ⟨?_, ?_⟩)
  · change intOfZ _ ≤ intOfZ _; omega
  · change intOfZ _ < intOfZ (ZArith.BinInt.Z.add _ _); simp only [intOfZ_add]; omega

/-- `b` was not valid in `m₀` and is valid in `m`. -/
abbrev NewIn (m₀ m : mem) (b : block) : Prop := ¬ Mem.valid_block m₀ b ∧ Mem.valid_block m b

/-- The frame since the initial memory: only fresh blocks changed, and
valid blocks stay valid. -/
abbrev Since (m₀ m : mem) : Prop :=
  Unch m₀ m (fun z => ¬ Mem.valid_block m₀ z) ∧ ∀ z, Mem.valid_block m₀ z → Mem.valid_block m z

theorem Since.fresh {m₀ m m' : mem} {b : block} {sz : Nat} (h : Since m₀ m) (hfr : Fresh m m' b sz) :
    Since m₀ m' ∧ ¬ Mem.valid_block m₀ b :=
  have hb : ¬ Mem.valid_block m₀ b := fun hv => hfr.new (h.2 _ hv)
  ⟨⟨h.1.trans (hfr.unch.mono fun _ hz => hz ▸ hb), fun _ hz => hfr.grow _ (h.2 _ hz)⟩, hb⟩

theorem fresh_valid {m m' : mem} {b : block} {sz : Nat} (hfr : Fresh m m' b sz) (h0 : 0 < sz) :
    Mem.valid_block m' b :=
  Mem.perm_valid_block m' b (zOfInt 0) .Cur .Freeable (hfr.perm 0 (by omega) (by omega))

theorem fresh_ne {m m' : mem} {b z : block} {sz : Nat} (hfr : Fresh m m' b sz)
    (hz : Mem.valid_block m z) : z ≠ b := fun h => hfr.new (h ▸ hz)

theorem fresh_ints {m m' : mem} {b : block} {N : Nat} (hfr : Fresh m m' b (N * 4))
    (hz : Mem.loadbytes m' b (zOfInt 0) (zOfInt (N * 4 : Nat)) = some (List.replicate (N * 4) zb))
    (hN : N * 4 < 2 ^ 62) : ArrayAt m' .Mint32 b 0 (fun _ => .Vint (ir 0)) N :=
  Alloc.zero_ints hz (fun ofs h0 h1 => hfr.perm ofs (by omega) h1) hN N (by omega)

theorem fresh_longs {m m' : mem} {b : block} {N : Nat} (hfr : Fresh m m' b (N * 8))
    (hz : Mem.loadbytes m' b (zOfInt 0) (zOfInt (N * 8 : Nat)) = some (List.replicate (N * 8) zb))
    (hN : N * 8 < 2 ^ 62) : ArrayAt m' .Mint64 b 0 (fun _ => .Vlong (lr 0)) N :=
  Alloc.zero_longs hz (fun ofs h0 h1 => hfr.perm ofs (by omega) h1) hN N (by omega)

/-! ## Arrays -/

/-- The list `cs`'s first `k` entries, padded with 0 to `N` entries. -/
def prefixArr (cs : List Nat) (N k : Nat) : Array Nat :=
  Array.ofFn (n := N) fun j => if j.val < k then cs[j.val]! else 0

theorem prefixArr_get {cs : List Nat} {N k j : Nat} (hj : j < N) :
    (prefixArr cs N k)[j]! = if j < k then cs[j]! else 0 := by
  simp [prefixArr, hj]

theorem map_cast_get {l : List Nat} {j : Nat} (hj : j < l.length) :
    (l.map (fun c : Nat => (c : Int)))[j]! = ((l[j]! : Nat) : Int) := by
  rw [getElem!_pos _ j (by simpa using hj), getElem!_pos l j hj, List.getElem_map]

/-- A window of an array. -/
theorem ArrayAt.window {m : mem} {c : memory_chunk} {b : block} {base : Int} {vals : Nat → val}
    {N : Nat} (h : ArrayAt m c b base vals N) {k L : Nat} (hk : k + L ≤ N) :
    ArrayAt m c b (base + csize c * k) (fun i => vals (k + i)) L := by
  have hc := csize_pos c
  have hb := h.base_nonneg
  have hf := h.fits
  have e : ∀ i : Nat, base + csize c * k + csize c * i = base + csize c * ((k + i : Nat) : Int) := by
    intro i; push_cast; rw [Int.mul_add]; omega
  refine ⟨by have : 0 ≤ csize c * (k : Int) := Int.mul_nonneg (by omega) (by omega); omega, ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [e]
    have : csize c * ((k + L : Nat) : Int) ≤ csize c * (N : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · have := h.load (k + i) (by omega)
    simp only [elemOfs] at this ⊢
    rw [e]; exact this
  · have := h.writable (k + i) (by omega)
    simp only [elemOfs] at this ⊢
    rw [e]; exact this

end NautyVerified.Proofs.SparseHarness
