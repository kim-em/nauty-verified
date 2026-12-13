import NautyVerified.Proofs.Harness.Phases
import NautyVerified.Proofs.Harness.Facts
import NautyVerified.Statement.Dense
import NautyVerified.Statement.DenseOf

/-!
# `dense_main`'s `main`, relative to `densenautySpec`

`main_satisfies`: from the program's initial memory, reading an input text
`s` of the numbers `ins` that encode `G` (`Statement.Encodes`: each edge
once, in one orientation, so the edge count fits in an `int`), delivered in
the chunks `cs`, `main` meets `Statement.mainSpecB`: it returns 0 with a
trace that passes `inRunS` from `cs`, makes only accepted shim calls
(`SysOK`) and writes `render (Statement.expected G)`, given that
`densenauty` satisfies `densenautySpec` for the generators `gens` whose
words are `expected`'s first block. The input part of the trace writes
nothing (`neutral_of_in`); the rest is the search's and output's events
(`searchEv_inRunS`, `searchEv_sysOK`). The facts about HexGraphIso's result that
the output loops need (`ResultFacts G`) are `resultFacts`.
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk longs)
open NautyVerified.Proofs.Search (Writes gensWords)
open NautyVerified.Proofs.Alloc (Fresh zb)
open Hex.GraphIso Hex.GraphIso.Nauty


/-- The pairs `(u, v)` with `u < v < n`. -/
def pairsBelow : Nat → List (Nat × Nat)
  | 0 => []
  | v + 1 => pairsBelow v ++ (List.range v).map (fun u => (u, v))

theorem length_pairsBelow : ∀ n, 2 * (pairsBelow n).length = n * (n - 1)
  | 0 => rfl
  | v + 1 => by
    simp only [pairsBelow, List.length_append, List.length_map, List.length_range]
    have := length_pairsBelow v
    rw [Nat.mul_add, this]
    cases v with
    | zero => rfl
    | succ w =>
      simp only [Nat.add_sub_cancel] at this ⊢
      have e1 : (w + 1 + 1) * (w + 1) = (w + 1) * (w + 1) + (w + 1) := Nat.succ_mul _ _
      have e2 : (w + 1) * (w + 1) = (w + 1) * w + (w + 1) := Nat.mul_succ _ _
      omega

theorem mem_pairsBelow {u v : Nat} : ∀ n, u < v → v < n → (u, v) ∈ pairsBelow n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | w + 1, h1, h2 => by
    simp only [pairsBelow, List.mem_append, List.mem_map, List.mem_range]
    by_cases hv : v = w
    · subst hv; exact .inr ⟨u, h1, rfl⟩
    · exact .inl (mem_pairsBelow w h1 (by omega))

/-- An edge as the pair of its endpoints in increasing order. -/
def normPair {n : Nat} (e : Fin n × Fin n) : Nat × Nat :=
  (min e.1.val e.2.val, max e.1.val e.2.val)

/-- An edge list without repeats, reversals or loops has at most `n (n - 1) / 2`
entries. -/
theorem length_edges_le {n : Nat} (es : List (Fin n × Fin n)) (hnd : es.Nodup)
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) (hrev : ∀ u v, (u, v) ∈ es → (v, u) ∉ es) :
    2 * es.length ≤ n * (n - 1) := by
  have hnd' : (es.map normPair).Nodup := by
    unfold List.Nodup at hnd ⊢
    rw [List.pairwise_map]
    refine hnd.imp_of_mem fun {a b} ha hb hab h => ?_
    simp only [normPair, Prod.mk.injEq] at h
    have la := hloop a ha; have lb := hloop b hb
    have ha1 : a.1.val ≠ a.2.val := fun h => la (Fin.ext h)
    have key : (a.1.val = b.1.val ∧ a.2.val = b.2.val) ∨ (a.1.val = b.2.val ∧ a.2.val = b.1.val) := by
      omega
    rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact hab (Prod.ext (Fin.ext k1) (Fin.ext k2))
    · apply hrev a.1 a.2 ha
      have : (a.2, a.1) = b := Prod.ext (Fin.ext k2) (Fin.ext k1)
      rw [this]; exact hb
  have hsub : es.map normPair ⊆ pairsBelow n := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    have h1 : e.1.val ≠ e.2.val := fun h => hloop e he (Fin.ext h)
    exact mem_pairsBelow n (by omega) (by have := e.1.isLt; have := e.2.isLt; omega)
  have := hnd'.length_le_of_subset hsub
  rw [List.length_map] at this
  have := length_pairsBelow n
  omega

/-- The edge count of an encoding fits in an `int`. -/
theorem length_edges_lt {n : Nat} (es : List (Fin n × Fin n)) (hnd : es.Nodup)
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) (hrev : ∀ u v, (u, v) ∈ es → (v, u) ∉ es)
    (hmax : n ≤ 65536) : es.length < 2147483648 := by
  have h := length_edges_le es hnd hloop hrev
  have : n * (n - 1) ≤ 65536 * 65535 := Nat.mul_le_mul hmax (by omega)
  omega

open NautyVerified.Proofs.IO (InOnly SysOK inRunS Neutral OutOnly packSt lo32)

/-- An input trace leaves the output alone when the buffers differ. -/
theorem neutral_of_in {ib ob : ident} (hne : ib ≠ ob) {t : trace} (hok : SysOK ib ib t)
    (hin : InOnly t) : ∀ e ∈ (show List event from t), Neutral ob e := by
  intro e he
  rcases hin e he with ⟨c, id, ofs, ev, rfl⟩ | ⟨args, res, rfl⟩
  · exact .inl ⟨c, id, ofs, ev, rfl⟩
  · have h := (hok _ he _ _ _ rfl).1 rfl
    subst h
    exact .inr ⟨ib, Ptrofs.zero, _, res, rfl, hne⟩

/-- An input trace makes no `nv_syswrite` call. -/
theorem sysOK_of_in {ib ob : ident} {t : trace} (hok : SysOK ib ib t) (hin : InOnly t) :
    SysOK ib ob t := by
  intro e he name args res hev
  refine ⟨(hok e he name args res hev).1, fun hw => ?_⟩
  subst hev hw
  rcases hin _ he with ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩
  · cases h
  · simp only [event.Event_syscall.injEq] at h
    exact absurd h.1 IO.nameSyswrite_ne_sysread

/-- The search's and output's events. -/
abbrev OutEv (ob : ident) (e : event) : Prop :=
  (∃ id ofs, e = .Event_vload .Mint32 id ofs (.EVint Lib.Integers.Int.zero)) ∨ OutOnly ob [e]

theorem searchEv_inRunS {ob : ident} : ∀ {t : List event}, (∀ e ∈ t, OutEv ob e) →
    ∀ σ, ∃ σ', inRunS σ (show trace from t) = some σ'
  | [], _, σ => ⟨σ, rfl⟩
  | e :: t, h, σ => by
    have h1 : ∃ σ1, inRunS σ [e] = some σ1 := by
      rcases h e List.mem_cons_self with ⟨id, ofs, rfl⟩ | ho
      · exact ⟨σ, by simp [IO.inRunS, IO.inStepS, Statement.inStep]⟩
      · obtain ⟨σ1, h1, -⟩ := OutOnly.inRunS (t := [e]) ho σ
        exact ⟨σ1, h1⟩
    obtain ⟨σ1, h1⟩ := h1
    obtain ⟨σ2, h2⟩ := searchEv_inRunS (t := t) (fun e he => h e (List.mem_cons_of_mem _ he)) σ1
    refine ⟨σ2, ?_⟩
    rw [show (show trace from e :: t) = [e] ++ t from rfl, IO.inRunS_append, h1]
    exact h2

theorem searchEv_sysOK {ib ob : ident} {t : trace} (h : ∀ e ∈ (show List event from t), OutEv ob e) :
    SysOK ib ob t := by
  intro e he name args res hev
  rcases h e he with ⟨id, ofs, rfl⟩ | ho
  · cases hev
  · exact (ho.sysOK ib) e (List.mem_singleton_self e) name args res hev

/-- `t = nauty_zalloc(a); x = t;` -/
theorem wp_zaSet {Q : Post} {e : env} {le : temp_env} {m : mem} (t x : ident) {a : expr}
    {s : statement} {sz : Nat}
    (he : PTree.get dense.id.nauty_zalloc e = none)
    (ha : Exec.evalExprlist ge e le m [a] [tulong] = some [.Vlong (lr sz)]) (hsz : sz < 2 ^ 62)
    (hQ : ∀ b m', Fresh m m' b sz →
      Mem.loadbytes m' b (zOfInt 0) (zOfInt sz) = some (List.replicate sz zb) →
      Wp Statement.xi ge dense.fn.main s Q e
        (PTree.set x (.Vptr b Ptrofs.zero) (PTree.set t (.Vptr b Ptrofs.zero) le)) m') :
    Wp Statement.xi ge dense.fn.main
      (.Ssequence (.Ssequence (sk (za t a)) (.Sset x (.Etempvar t (tptr .Tvoid)))) s) Q e le m := by
  apply wp_seq; apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_za t he ha hsz fun b m' hfr hz => ?_
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  simp only [E0_append]
  exact hQ b m' hfr hz

/-- `(size_t)n * sizeof(int)`. -/
theorem eval_size4 {e : env} {le : temp_env} {m : mem} {N : Nat} (hN : N < 2147483648)
    (hn : PTree.get dense.id.n le = some (.Vint (ir N))) :
    Exec.evalExprlist ge e le m
      [.Ebinop .Omul (.Ecast (tv dense.id.n) tulong) (.Esizeof tint tulong) tulong] [tulong] =
      some [.Vlong (lr ((N * 4 : Nat) : Int))] := by
  have h4 : Vptrofs (Ptrofs.repr (Cfrontend.Ctypes.sizeof ge.genv_cenv tint)) =
      .Vlong (lr ((4 : Nat) : Int)) := by
    rw [show Cfrontend.Ctypes.sizeof ge.genv_cenv tint = zOfInt (4 : Nat) from rfl, Alloc.vptrofs_lr]
  simp only [Exec.evalExprlist, Exec.evalExpr, hn, typeof, cop, h4]
  simp only [cop, cast_int_long_ir (a := N) ⟨by omega, by omega⟩]
  have := Alloc.lr_mul N 4
  push_cast at this
  simpa using this

/-- `(size_t)m * (size_t)n * sizeof(graph)`. -/
theorem eval_size8 {e : env} {le : temp_env} {m : mem} {Mw N : Nat} (hN : N < 2147483648)
    (hM : Mw < 2147483648)
    (hn : PTree.get dense.id.n le = some (.Vint (ir N)))
    (hm : PTree.get dense.id.m le = some (.Vint (ir Mw))) :
    Exec.evalExprlist ge e le m
      [.Ebinop .Omul (.Ebinop .Omul (.Ecast (tv dense.id.m) tulong) (.Ecast (tv dense.id.n) tulong) tulong)
        (.Esizeof tulong tulong) tulong] [tulong] =
      some [.Vlong (lr ((Mw * N * 8 : Nat) : Int))] := by
  have h8 : Vptrofs (Ptrofs.repr (Cfrontend.Ctypes.sizeof ge.genv_cenv tulong)) =
      .Vlong (lr ((8 : Nat) : Int)) := by
    rw [show Cfrontend.Ctypes.sizeof ge.genv_cenv tulong = zOfInt (8 : Nat) from rfl, Alloc.vptrofs_lr]
  simp only [Exec.evalExprlist, Exec.evalExpr, hn, hm, typeof, cop, h8]
  simp only [cop, cast_int_long_ir (a := N) ⟨by omega, by omega⟩,
    cast_int_long_ir (a := Mw) ⟨by omega, by omega⟩]
  have h1 := Alloc.lr_mul Mw N
  have h2 := Alloc.lr_mul (Mw * N) 8
  push_cast at h1 h2
  rw [h1]; simpa using h2

/-- The frame since the initial memory: only fresh blocks changed, and
valid blocks stay valid. -/
abbrev Since (m₀ m : mem) : Prop :=
  Unch m₀ m (fun z => ¬ Mem.valid_block m₀ z) ∧ ∀ z, Mem.valid_block m₀ z → Mem.valid_block m z

theorem Since.fresh {m₀ m m' : mem} {b : block} {sz : Nat} (h : Since m₀ m) (hfr : Fresh m m' b sz) :
    Since m₀ m' ∧ ¬ Mem.valid_block m₀ b :=
  have hb : ¬ Mem.valid_block m₀ b := fun hv => hfr.new (h.2 _ hv)
  ⟨⟨h.1.trans (hfr.unch.mono fun _ hz => hz ▸ hb), fun _ hz => hfr.grow _ (h.2 _ hz)⟩, hb⟩

theorem _root_.NautyVerified.Proofs.Alloc.Fresh.valid {m m' : mem} {b : block} {sz : Nat} (hfr : Fresh m m' b sz) (h0 : 0 < sz) :
    Mem.valid_block m' b :=
  Mem.perm_valid_block m' b (zOfInt 0) .Cur .Freeable (hfr.perm 0 (by omega) (by omega))

theorem _root_.NautyVerified.Proofs.Alloc.Fresh.ne {m m' : mem} {b z : block} {sz : Nat} (hfr : Fresh m m' b sz)
    (hz : Mem.valid_block m z) : z ≠ b := fun h => hfr.new (h ▸ hz)

theorem _root_.NautyVerified.Proofs.Alloc.Fresh.ints {m m' : mem} {b : block} {N : Nat} (hfr : Fresh m m' b (N * 4))
    (hz : Mem.loadbytes m' b (zOfInt 0) (zOfInt (N * 4 : Nat)) = some (List.replicate (N * 4) zb))
    (hN : N * 4 < 2 ^ 62) : ArrayAt m' .Mint32 b 0 (fun _ => .Vint (ir 0)) N :=
  Alloc.zero_ints hz (fun ofs h0 h1 => hfr.perm ofs (by omega) h1) hN N (by omega)

theorem _root_.NautyVerified.Proofs.Alloc.Fresh.longs {m m' : mem} {b : block} {N : Nat} (hfr : Fresh m m' b (N * 8))
    (hz : Mem.loadbytes m' b (zOfInt 0) (zOfInt (N * 8 : Nat)) = some (List.replicate (N * 8) zb))
    (hN : N * 8 < 2 ^ 62) : ArrayAt m' .Mint64 b 0 (fun _ => .Vlong (lr 0)) N :=
  Alloc.zero_longs hz (fun ofs h0 h1 => hfr.perm ofs (by omega) h1) hN N (by omega)

/-- `expected`'s first block: the words of HexGraphIso's emitted generators. -/
def autosWords {n k : Nat} (G : Colored n k) : List Int :=
  (runColoredTraced G).emitted.toList.flatMap (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int)))

theorem expected_eq {n k : Nat} (G : Colored n k) :
    Statement.expected G = autosWords G ++ outWords G := by
  simp only [Statement.expected, autosWords, outWords, List.append_assoc]

MAIN_PLACEHOLDER

end NautyVerified.Proofs.Harness
