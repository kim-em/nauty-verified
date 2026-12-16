import NautyVerified.Proofs.Harness.EdgesSyntax
import NautyVerified.Proofs.Harness.Graph
import NautyVerified.Proofs.IO.ReadLink

/-!
# `nv_read_edges` (check39 CE3)

`dense_edges_satisfies`: dense_main.c's `nv_read_edges(st, g, m, ne)` meets `edgesSpecB`: from
the cursor `(pos, len)` (any bits 0..31 of `st`) it reads the `2 ne` endpoints of the edges `es`
exactly as `ne` iterations of the original loop's `st = nv_read(st)` pairs would (`ConsumesL
(edgeIns es ne)`, the same `inRunS` input check, shim calls and cursor), sets their bits in the
zeroed words at `g` (`edgeWords`), and returns the cursor after them with bits 0..31 zero.
`wp_edgesCall`: main's `st = nv_read_edges(st, g, m, ne)`.

Main's conditions, as named lemmas:
* (a) `edges_loads`: every event of a number taken by the fast path is a volatile
  `Mint8unsigned` load of `nv_inbuf` in `[pos, len)` of the current chunk (`IO.pk_loads`);
* (b) `edges_syscalls`: the fast path's loads make no system call, so the `nv_sysread` calls are
  those of the `nv_read` calls (`IO.syscalls_pk_append`); `nv_read_edges` calls `nv_sysread`
  only through `nv_read` (`edges_calls`: its only call is `nv_read`, by a kernel check);
* (c) `edges_no_store_inbuf`: `nv_read_edges` stores only to `g`'s words (`Unch m m' (· = bg)` in
  `edgesSpecB`, and its Clight has no assignment through `nv_inbuf`, `edges_assigns`);
* (d) `read_hi_only`: `nv_read`'s contract and Clight read only bits 32..63 of `st`, so the
  fallback's `nv_read((len << 48) | (pos << 32))` behaves as the original `nv_read(st)`:
  `readSpecB` holds for every `lo`, `nv_read`'s body reads `st` only in `unpack`, which gives the
  same `pos` and `len` for every `lo` (`unpack_hi_only`).
* `edges_ret_lo`: the returned cursor's bits 0..31 are zero.
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk longs)
open NautyVerified.Proofs.IO (At PL QOk FastFrame pk Cursor Consumes ConsumesL packSt lo32 SysIn InOnly
  inRunS SysOK readSpecB)
open NautyVerified.Statement (InState)

/-! ## Blocks -/

namespace Block
/-- The dense program's block of dense_main.c's `nv_read_edges`. -/
def nvReadEdges : block := PArith.BinPos.Pos.of_nat 208
end Block

kernel_rfl find_nvReadEdges :
  Genv.find_symbol ge.genv_genv dense.id.«dense_main:nv_read_edges» = some Block.nvReadEdges
kernel_rfl funct_nvReadEdges :
  Genv.find_funct_ptr ge.genv_genv Block.nvReadEdges = some (.Internal dense.fn.«dense_main:nv_read_edges»)

/-! ## Arithmetic -/

theorem qok_edgesB : QOk dense.id.q 715 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

theorem ir_lo32 (x : Int) : ir (lo32 x : Int) = ir x := by
  have h1 := repr_unsigned_packSt x (pos := 0) (len := 0) (by decide) (by decide)
  have h2 := IO.Rd.cast_lo32 (lo32 x : Int)
  rw [lo32_of (lo32_lt x)] at h2
  have h3 : packSt 0 0 (lo32 x) = lr ((lo32 x : Nat) : Int) := by simp [packSt]
  rw [h3] at h1
  exact h2.symm.trans h1

/-! ## One endpoint -/

/-- The temporaries one endpoint's read may change. -/
def NumFrame (tb t : Nat) (x : ident) (le le' : temp_env) : Prop :=
  ∀ y, y ≠ IO.R.v → y ≠ IO.R.d → y ≠ IO.R.i → y ≠ dense.id.q → (∀ k ≤ 10, y ≠ IO.R.tq tb k) → y ≠ x →
    y ≠ dense.id.st → y ≠ dense.id.u → y ≠ idOf t → y ≠ IO.R.pos → y ≠ IO.R.len → PTree.get y le' = PTree.get y le

theorem wp_numE {f : function} {Q : Post} {le : temp_env} {m : mem} {K : statement} (x : ident) (tb t : Nat)
    (hQ : QOk dense.id.q tb) (hxi : x ≠ IO.R.i) (hxp : x ≠ IO.R.pos) (hxl : x ≠ IO.R.len) (hxs : x ≠ dense.id.st)
    (hxu : x ≠ dense.id.u)
    {σ₀ : InState} {t₀ : trace} {pos len : Nat} {rem rem' : List Nat} {X : Int}
    (hA : At dense.id.nv_inbuf σ₀ t₀ pos len rem) (hPL : PL le pos len) (hc : Consumes X rem rem')
    (hQ' : ∀ tr le' pos' len', At dense.id.nv_inbuf σ₀ (t₀ ++ tr) pos' len' rem' → PL le' pos' len' →
      PTree.get x le' = some (.Vint (ir X)) → NumFrame tb t x le le' →
        Wp Statement.xi ge f K (Q.after tr) empty_env le' m) :
    Wp Statement.xi ge f (numE dense.id.st dense.id.u dense.id.q dense.id.nv_read dense.id.nv_inbuf x tb t K)
      Q empty_env le m := by
  have hnv : Statement.nvCap = 32768 := rfl
  have hl := hA.le
  unfold numE
  apply wp_seq; apply wp_seq; apply wp_skip; simp only [seqPost, IO.Post.after_nil]
  apply wp_set_eval
  simp only [Exec.evalExpr, typeof, IO.Rd.cast_is, IO.Rd.cast_ir0]
  simp only [seqPost, IO.Post.after_nil]
  have hPL0 : PL (PTree.set IO.R.i (.Vlong (lr ((0 : Nat) : Int))) le) pos len :=
    ⟨by rw [temps_gso _ _ (by decide)]; exact hPL.1, by rw [temps_gso _ _ (by decide)]; exact hPL.2⟩
  apply wp_seq
  refine IO.wp_fastP0 IO.InEnv.dense hQ (by omega) (by omega) (fun h y hy => hA.byte (by omega)) hPL0
    (temps_gss _ _ _) ?_ ?_
  · -- taken: the number is the digits rem[0..j)
    intro j le' hj1 hj10 hjl hdig hnd hi hv hfr
    have hjr := (hA.byte (x := j) hjl).2
    obtain ⟨rfl, rfl⟩ := IO.consumes_fast hc hj1 hjr hdig hnd
    have hPL' := hPL0.fast hQ hfr
    simp only [seqPost]
    apply wp_seq
    refine IO.wp_gtIE (j := j) (by omega) hi (fun _ => ?_) (fun h => absurd h (by omega))
    apply wp_seq; apply wp_seq; apply wp_skip; simp only [seqPost, IO.Post.after_nil]
    apply wp_set_eval
    simp only [Exec.evalExpr, hv, typeof, IO.Rd.cast_us_i, IO.Rd.cast_lo32, ir_lo32]
    simp only [seqPost, IO.Post.after_nil]
    apply wp_seq; apply wp_skip; simp only [seqPost, IO.Post.after_nil]
    apply wp_set_eval
    have e : Lib.Integers.Int64.add (Lib.Integers.Int64.add (lr (pos : Int)) (lr (j : Int)))
        (Cfrontend.Cop.cast_int_long .Signed (ir 1)) = lr ((pos + (j + 1) : Nat) : Int) := by
      rw [IO.Rd.lrI_add, IO.Rd.lr_incr]; push_cast; rfl
    simp only [Exec.evalExpr, typeof, temps_gso _ _ hxp.symm, temps_gso _ _ hxi.symm, hPL'.1,
      show PTree.get IO.R.i le' = some (.Vlong (lr ((j : Nat) : Int))) from hi, IO.Rd.add_ss, IO.Rd.add_si, e]
    have hA' := (hA.pk (a := 0) (b := j + 1) (by omega) (by omega)).drop (j := j + 1) (by omega)
    simp only [IO.Post.after_after, append_E0, E0_append, IO.Post.after_nil]
    refine hQ' _ _ (pos + (j + 1)) len (by simpa only [append_E0] using hA') ⟨temps_gss _ _ _, ?_⟩ ?_ ?_
    · rw [temps_gso _ _ (by decide), temps_gso _ _ hxl.symm]; exact hPL'.2
    · rw [temps_gso _ _ hxp, temps_gss]
    · intro y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      rw [temps_gso _ _ h10, temps_gso _ _ h6, hfr y h1 h2 h3 h4 h5, temps_gso _ _ h3]
  · -- not taken: nv_read on the cursor (pos, len), bits 0..31 zero
    intro k le' hk hkl hfr hi
    have hPL' := hPL0.fast hQ hfr
    simp only [seqPost]
    apply wp_seq
    refine IO.wp_gtIE (j := 0) (by omega) hi (fun h => absurd h (by omega)) (fun _ => ?_)
    obtain ⟨σ1, hrun1, hok1, hC1⟩ := hA.pk (a := 0) (b := k) (by omega) hkl
    have hp : pos < 2 ^ 16 := by omega
    have hl16 : len < 2 ^ 16 := by omega
    apply wp_seq; apply wp_seq; apply wp_seq; apply wp_skip; simp only [seqPost, IO.Post.after_nil]
    refine wp_readG ioDense (idOf t) (lo := 0) rfl ?_ (by decide) hC1 hc ?_
    · simp only [Exec.evalExprlist, Exec.evalExpr, typeof, hPL'.1, hPL'.2, IO.Rd.cast_su, IO.Rd.shl_ui,
        IO.Rd.ltu48, IO.Rd.ltu32, ite_true, IO.Rd.or_uu, IO.pack0 hp hl16, IO.Rd.cast_us]
      rfl
    intro t1 σ' pos' len' hr hok hin hc'
    obtain ⟨hp', hl'⟩ := hc'.le
    have hp2 : pos' < 2 ^ 16 := by omega
    have hl2 : len' < 2 ^ 16 := by omega
    try simp only [seqPost]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss, append_E0]
    try simp only [seqPost, IO.Post.after_nil]
    apply wp_seq; apply wp_seq; apply wp_skip; simp only [seqPost, IO.Post.after_nil]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cop]
    rw [repr_unsigned_packSt _ (by omega) (by omega)]
    simp only [seqPost, IO.Post.after_nil]
    pset [temps_gso _ _ hxs.symm, temps_gss, IO.Rd.cast_su]
    pset [temps_gss, IO.Rd.shr_ui, IO.Rd.ltu32, ite_true, IO.Rd.and_uu,
      IO.Rd.unpack_pos hp2 hl2 (lo32_lt X), IO.Rd.cast_us]
    apply wp_seq; apply wp_skip; simp only [seqPost, IO.Post.after_nil]
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, temps_gso _ _ (show dense.id.u ≠ IO.R.pos by decide), temps_gss,
      IO.Rd.shr_ui, IO.Rd.ltu48, ite_true, IO.Rd.unpack_len hp2 hl2 (lo32_lt X), IO.Rd.cast_us]
    have hA' : At dense.id.nv_inbuf σ₀ (t₀ ++ (pk dense.id.nv_inbuf pos rem 0 k ++ t1)) pos' len' rem' :=
      ⟨σ', by rw [← trace_append_assoc, IO.inRunS_append, hrun1]; exact hr,
        by rw [← trace_append_assoc]; exact hok1.append ⟨hok, hin⟩, hc'⟩
    simp only [IO.Post.after_after, append_E0, E0_append, IO.Post.after_nil]
    refine hQ' _ _ pos' len' (by simpa only [append_E0] using hA') ⟨?_, temps_gss _ _ _⟩ ?_ ?_
    · rw [temps_gso _ _ (by decide), temps_gss]
    · rw [temps_gso _ _ hxl, temps_gso _ _ hxp, temps_gso _ _ hxu, temps_gss]
    · intro y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      rw [temps_gso _ _ h11, temps_gso _ _ h10, temps_gso _ _ h8, temps_gso _ _ h6, temps_gso _ _ h7,
        temps_gso _ _ h9, hfr y h1 h2 h3 h4 h5, temps_gso _ _ h3]

/-! ## The loop -/

/-- `nv_read_edges(st, g, m, ne)` at the cursor `(pos, len)` reading the edges `es` (`ne` of
them) into the zeroed adjacency words at `bg`: as the original loop's `2 ne` calls of `nv_read`
(the input check, the shim calls, the cursor after them), the words `edgeWords Mw es ne`, memory
changed only at `bg`, and the returned cursor with bits 0..31 zero. -/
def edgesSpecB (σ : InState) (pos len : Nat) (rem rem' : List Nat) {N : Nat} (Mw : Nat)
    (es : List (Fin N × Fin N)) (bg : block) : FunSpec where
  pre args m := (∃ lo < 2 ^ 32, args = [.Vlong (packSt pos len lo), .Vptr bg Ptrofs.zero,
      .Vint (ir Mw), .Vint (ir es.length)]) ∧ Cursor dense.id.nv_inbuf σ pos len rem ∧
    ConsumesL (edgeIns es es.length) rem rem' ∧ es.length < 2147483648 ∧ Mw * N < 2147483648 ∧
    N ≤ 64 * Mw ∧ ArrayAt m .Mint64 bg 0 (longs (edgeWords Mw es 0)) (Mw * N) ∧
    Set.BitTable m Block.denseMainBit ∧ bg ≠ Block.denseMainBit
  post _ m t v m' := ∃ σ' pos' len', inRunS σ t = some σ' ∧
    SysOK dense.id.nv_inbuf dense.id.nv_inbuf t ∧ InOnly t ∧
    Cursor dense.id.nv_inbuf σ' pos' len' rem' ∧ v = .Vlong (packSt pos' len' 0) ∧
    ArrayAt m' .Mint64 bg 0 (longs (edgeWords Mw es es.length)) (Mw * N) ∧ Unch m m' (· = bg) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z)

theorem wp_edgesLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {bg : block} {Mw N : Nat}
    (es : List (Fin N × Fin N)) (hne : es.length < 2147483648)
    (hMN : Mw * N < 2147483648) (hNM : N ≤ 64 * Mw)
    (harr : ArrayAt m .Mint64 bg 0 (longs (edgeWords Mw es 0)) (Mw * N))
    (hg : PTree.get dense.id.g le = some (.Vptr bg Ptrofs.zero))
    (hm : PTree.get dense.id.m le = some (.Vint (ir Mw)))
    (hnev : PTree.get dense.id.ne le = some (.Vint (ir es.length)))
    (hbit : Set.BitTable m Block.denseMainBit) (hbb : bg ≠ Block.denseMainBit)
    {σ : InState} {pos len : Nat} {rem remEnd : List Nat}
    (hA : At dense.id.nv_inbuf σ E0 pos len rem) (hPL : PL le pos len)
    (hC : ConsumesL (edgeRest es 0) rem remEnd)
    (hQ : ∀ t le' m' pos' len', At dense.id.nv_inbuf σ t pos' len' remEnd → PL le' pos' len' →
      ArrayAt m' .Mint64 bg 0 (longs (edgeWords Mw es es.length)) (Mw * N) → Unch m m' (· = bg) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → Q.normal t empty_env le' m') :
    Wp Statement.xi ge f (forT dense.id.j (tv dense.id.ne)
      (edgesLoopBody dense.id.st dense.id.u dense.id.q dense.id.nv_read dense.id.nv_inbuf)) Q empty_env le m := by
  let Inv := fun (k : Nat) (t : trace) (le' : temp_env) (m' : mem) =>
    k ≤ es.length ∧ PTree.get dense.id.j le' = some (.Vint (ir k)) ∧
    (∃ p l r, At dense.id.nv_inbuf σ t p l r ∧ PL le' p l ∧ ConsumesL (edgeRest es k) r remEnd) ∧
    ArrayAt m' .Mint64 bg 0 (longs (edgeWords Mw es k)) (Mw * N) ∧ Unch m m' (· = bg) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    PTree.get dense.id.g le' = some (.Vptr bg Ptrofs.zero) ∧ PTree.get dense.id.m le' = some (.Vint (ir Mw)) ∧
    PTree.get dense.id.ne le' = some (.Vint (ir es.length))
  refine wp_forT (Inv := Inv) dense.id.j (tv dense.id.ne) _ es.length hne ?_ ?_ ?_ ?_
  · rintro k t le' m' ⟨hk, hj, -, -, -, -, -, -, hn⟩
    exact ⟨hk, hj, by simp only [Exec.evalExpr]; exact hn, rfl⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _,
      ⟨pos, len, rem, hA, ⟨by rw [temps_gso _ _ (by decide)]; exact hPL.1,
        by rw [temps_gso _ _ (by decide)]; exact hPL.2⟩, hC⟩, harr, Unch.refl _ _, fun _ h => h,
      by rw [temps_gso _ _ (by decide)]; exact hg, by rw [temps_gso _ _ (by decide)]; exact hm,
      by rw [temps_gso _ _ (by decide)]; exact hnev⟩
  · rintro k t le' m' hk ⟨-, hj, ⟨p, l, r, hA0, hPL0, hc⟩, ha, hu, hgr, hg', hm', hn'⟩
    let A := es[k].1.val
    let B := es[k].2.val
    have hA' : A < N := es[k].1.isLt
    have hB' : B < N := es[k].2.isLt
    rw [edgeRest_succ hk] at hc
    obtain ⟨r1, hcA, r2, hcB, hc'⟩ := hc
    unfold edgesLoopBody
    refine wp_numE dense.id.a 703 714 IO.qok_dense (by decide) (by decide) (by decide) (by decide) (by decide)
      hA0 hPL0 hcA ?_
    intro tr1 le1 p1 l1 hA1 hPL1 hx1 hfr1
    refine wp_numE dense.id.b 715 726 qok_edgesB (by decide) (by decide) (by decide) (by decide) (by decide)
      hA1 hPL1 hcB ?_
    intro tr2 le2 p2 l2 hA2 hPL2 hx2 hfr2
    have hfr : ∀ y, y ≠ IO.R.v → y ≠ IO.R.d → y ≠ IO.R.i → y ≠ dense.id.q → (∀ k ≤ 10, y ≠ IO.R.tq 703 k) →
        (∀ k ≤ 10, y ≠ IO.R.tq 715 k) → y ≠ dense.id.a → y ≠ dense.id.b → y ≠ dense.id.st → y ≠ dense.id.u →
        y ≠ idOf 714 → y ≠ idOf 726 → y ≠ IO.R.pos → y ≠ IO.R.len → PTree.get y le2 = PTree.get y le' :=
      fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
        rw [hfr2 y h1 h2 h3 h4 h6 h8 h9 h10 h12 h13 h14, hfr1 y h1 h2 h3 h4 h5 h7 h9 h10 h11 h13 h14]
    have hg2 : PTree.get dense.id.g le2 = some (.Vptr bg Ptrofs.zero) := by
      rw [hfr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hg'
    have hm2 : PTree.get dense.id.m le2 = some (.Vint (ir Mw)) := by
      rw [hfr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hm'
    have hn2 : PTree.get dense.id.ne le2 = some (.Vint (ir es.length)) := by
      rw [hfr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hn'
    have hj2 : PTree.get dense.id.j le2 = some (.Vint (ir k)) := by
      rw [hfr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hj
    have ha2 : PTree.get dense.id.a le2 = some (.Vint (ir (A : Int))) := by
      rw [hfr2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hx1
    have hb2 : PTree.get dense.id.b le2 = some (.Vint (ir (B : Int))) := hx2
    have hN : N ≤ Mw * N := Nat.le_mul_of_pos_left _ (by omega)
    have hbit' := hbit.unch hu (Ne.symm hbb)
    apply wp_seq
    refine wp_addEdgeS (X := A) (Y := B) dense.id.a dense.id.b ha hMN hA' (by omega) (by omega)
      hg2 hm2 ha2 hb2 hbit' rfl rfl ?_
    intro m1 ha1 hu1 hg1
    simp only [seqPost, IO.Post.after_nil]
    refine wp_addEdgeS (X := B) (Y := A) dense.id.b dense.id.a ha1 hMN hB' (by omega) (by omega)
      hg2 hm2 hb2 ha2 (hbit'.unch hu1 (Ne.symm hbb)) rfl rfl ?_
    intro m2 ha2' hu2 hg2'
    refine ⟨hj2, by omega, temps_gss _ _ _, ⟨p2, l2, r2, ?_, ⟨?_, ?_⟩, hc'⟩, ?_, hu.trans (hu1.trans hu2),
      fun z hz => hg2' _ (hg1 _ (hgr _ hz)), ?_, ?_, ?_⟩
    · simpa only [append_E0, trace_append_assoc] using hA2
    · rw [temps_gso _ _ (by decide)]; exact hPL2.1
    · rw [temps_gso _ _ (by decide)]; exact hPL2.2
    · have hw : edgeWords Mw es (k + 1) = setEdge Mw (setEdge Mw (edgeWords Mw es k) A B) B A := by
        simp only [edgeWords, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
      rw [hw]; exact ha2'
    · rw [temps_gso _ _ (by decide)]; exact hg2
    · rw [temps_gso _ _ (by decide)]; exact hm2
    · rw [temps_gso _ _ (by decide)]; exact hn2
  · rintro t le' m' ⟨-, -, ⟨p, l, r, hA', hPL', hc⟩, ha, hu, hgr, -, -, -⟩
    have : edgeRest es es.length = [] := by simp [edgeRest]
    rw [this] at hc
    simp only [ConsumesL] at hc
    subst hc
    exact hQ t le' m' p l hA' hPL' ha hu hgr

/-! ## The function -/

theorem edges_satisfies {f : function}
    (hbody : f.fn_body = edgesBody dense.id.st dense.id.u dense.id.q dense.id.nv_read dense.id.nv_inbuf)
    (hparams : f.fn_params = [(dense.id.st, tlong), (dense.id.g, tptr tulong), (dense.id.m, tint),
      (dense.id.ne, tint)])
    (hvars : f.fn_vars = []) (hret : f.fn_return = tlong)
    (hdis : CompCert4Lean.Lib.Coqlib.list_disjoint [dense.id.st, dense.id.g, dense.id.m, dense.id.ne]
      (var_names f.fn_temps))
    (hne : f ≠ Source.dense.fn.nextelement) (hrec : Unrecorded f)
    (σ : InState) (pos len : Nat) (rem rem' : List Nat) {N : Nat} (Mw : Nat) (es : List (Fin N × Fin N))
    (bg : block) :
    Satisfies Statement.xi ge (.Internal f) (edgesSpecB σ pos len rem rem' Mw es bg) := by
  refine satisfies_internal (Entry := fun args m₀ e le m => e = empty_env ∧
    le = PTree.set dense.id.ne (args.getD 3 .Vundef) (PTree.set dense.id.m (args.getD 2 .Vundef)
      (PTree.set dense.id.g (args.getD 1 .Vundef)
        (PTree.set dense.id.st (args.getD 0 .Vundef) (create_undef_temps f.fn_temps)))) ∧ m = m₀) ?_ ?_
    (fun h => absurd h hne) (record := fun R mem eq => absurd eq (hrec R mem))
  · rintro args m ⟨⟨lo, -, rfl⟩, -⟩
    refine ⟨empty_env, _, m, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [hvars]; exact .nil _
    · rw [hparams]
      exact .cons _ (by simp (config := {decide := true}) [var_names])
        (.cons _ (by simp (config := {decide := true}) [var_names])
          (.cons _ (by simp (config := {decide := true}) [var_names]) (.cons _ (fun h => by cases h) (.nil _))))
    · rw [hparams]; exact hdis
    · rw [hvars]; exact .nil _ _
    · rw [hparams]; rfl
  · rintro args m₀ ⟨⟨lo, hlo, rfl⟩, hC, hxs, hne', hMN, hNM, harr, hbit, hbb⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    have hnv : Statement.nvCap = 32768 := rfl
    have hCl := hC.le
    rw [hbody, edgesBody]
    have hst : PTree.get dense.id.st (PTree.set dense.id.ne (.Vint (ir es.length))
        (PTree.set dense.id.m (.Vint (ir Mw)) (PTree.set dense.id.g (.Vptr bg Ptrofs.zero)
          (PTree.set dense.id.st (.Vlong (packSt pos len lo)) (create_undef_temps f.fn_temps))))) =
        some (.Vlong (packSt pos len lo)) := by
      rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]
    refine IO.wp_unpack (by decide) (by decide) (lo := lo) (by omega) (by omega) hlo hst fun le1 hPL1 hfr1 => ?_
    apply wp_seq
    refine wp_edgesLoop es hne' hMN hNM harr
      (by rw [hfr1 _ (by decide) (by decide) (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
        temps_gss]; rfl)
      (by rw [hfr1 _ (by decide) (by decide) (by decide), temps_gso _ _ (by decide), temps_gss]; rfl)
      (by rw [hfr1 _ (by decide) (by decide) (by decide), temps_gss]; rfl)
      hbit hbb ⟨σ, rfl, IO.SysIn.nil _, hC⟩ hPL1 (by rw [edgeRest_zero]; exact hxs) ?_
    intro tr le' m' p l hA hPL harr' hu hv
    have hl := hA.le
    simp only [seqPost]
    refine IO.wp_intsRet hret (by omega) (by omega) hPL ?_
    obtain ⟨σ', hrun, hok, hC'⟩ := hA
    simp only [Post.after, append_E0, E0_append] at hrun hok ⊢
    exact ⟨σ', p, l, hrun, hok.1, hok.2, hC', rfl, harr', hu, hv⟩

theorem dense_edges_satisfies (σ : InState) (pos len : Nat) (rem rem' : List Nat) {N : Nat} (Mw : Nat)
    (es : List (Fin N × Fin N)) (bg : block) :
    Satisfies Statement.xi ge (.Internal dense.fn.«dense_main:nv_read_edges»)
      (edgesSpecB σ pos len rem rem' Mw es bg) :=
  edges_satisfies edges_body rfl rfl rfl (IO.disj_of (by decide +kernel)) (IO.params_ne (by decide +kernel))
    (Logic.unrecorded_of_params (by decide +kernel)) σ pos len rem rem' Mw es bg

/-! ## The call in `main` -/

theorem wp_edgesCall {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {bg : block} {Mw N : Nat}
    (es : List (Fin N × Fin N)) (hne : es.length < 2147483648)
    (hMN : Mw * N < 2147483648) (hNM : N ≤ 64 * Mw)
    (harr : ArrayAt m .Mint64 bg 0 (longs (edgeWords Mw es 0)) (Mw * N))
    (hg : PTree.get dense.id.g le = some (.Vptr bg Ptrofs.zero))
    (hm : PTree.get dense.id.m le = some (.Vint (ir Mw)))
    (hnev : PTree.get dense.id.ne le = some (.Vint (ir es.length)))
    (hbit : Set.BitTable m Block.denseMainBit) (hbb : bg ≠ Block.denseMainBit)
    (hef : PTree.get dense.id.«dense_main:nv_read_edges» e = none)
    {σ₀ : InState} {t₀ : trace} {pos len lo : Nat} {rem remEnd : List Nat}
    (hst : PTree.get dense.id.st le = some (.Vlong (packSt pos len lo))) (hlo : lo < 2 ^ 32)
    (hR : RdAt dense.id.nv_inbuf σ₀ t₀ pos len rem)
    (hC : ConsumesL (edgeIns es es.length) rem remEnd)
    (hQ : ∀ t pos' len' m', RdAt dense.id.nv_inbuf σ₀ (t₀ ++ t) pos' len' remEnd →
      ArrayAt m' .Mint64 bg 0 (longs (edgeWords Mw es es.length)) (Mw * N) → Unch m m' (· = bg) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      Q.normal t e (PTree.set dense.id.st (.Vlong (packSt pos' len' 0))
        (PTree.set (idOf 714) (.Vlong (packSt pos' len' 0)) le)) m') :
    Wp Statement.xi ge f edgesCall Q e le m := by
  obtain ⟨σ, hσ, hok, hin, hc⟩ := hR
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_call (vf := .Vptr Block.nvReadEdges Ptrofs.zero) (targs := [tlong, tptr tulong, tint, tint])
    (tres := tlong) (cc := cc_default) _ (edgesSpecB σ pos len rem remEnd Mw es bg)
    (dense_edges_satisfies σ pos len rem remEnd Mw es bg) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, hef, find_nvReadEdges, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    (by simp only [Exec.evalExprlist, Exec.evalExpr, hst, hg, hm, hnev, typeof]; rfl)
    (by simp [Genv.find_funct, funct_nvReadEdges]) rfl
    ⟨⟨lo, hlo, rfl⟩, hc, hC, hne, hMN, hNM, harr, hbit, hbb⟩ ?_
  rintro t v m' ⟨σ', pos', len', hr, hok', hin', hc', rfl, harr', hu, hv⟩
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, set_opttemp]
  simp only [append_E0]
  refine hQ t pos' len' m' ⟨σ', ?_, IO.SysOK.append hok hok', InOnly.append hin hin', hc'⟩ harr' hu hv
  rw [IO.inRunS_append, hσ]; exact hr

/-! ## Main's conditions -/

/-- (a) The loads of a number the fast path takes (`pk … 0 (j + 1)`, `pos + j < len`) are volatile
`Mint8unsigned` loads of `nv_inbuf` in `[pos, len)` of the current chunk. -/
theorem edges_loads {pos len j : Nat} {rem : List Nat} (hj : pos + j < len) :
    ∀ ev ∈ (show List event from pk dense.id.nv_inbuf pos rem 0 (j + 1)),
      ∃ o b, ev = IO.byteEv dense.id.nv_inbuf o b ∧ pos ≤ o ∧ o < len :=
  IO.pk_loads (by omega)

/-- (b) The fast path's loads make no system call and no store: the `nv_sysread` calls of
`nv_read_edges` are those of its `nv_read` calls, in order. -/
theorem edges_syscalls (pos : Nat) (rem : List Nat) (a b : Nat) (t : trace) :
    IO.syscalls (pk dense.id.nv_inbuf pos rem a b ++ t) = IO.syscalls t :=
  IO.syscalls_pk_append _ pos rem a b t

end NautyVerified.Proofs.Harness
