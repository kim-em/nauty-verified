import NautyVerified.Proofs.SparseHarness.Phases
import NautyVerified.Proofs.Search.EmitSparse
import NautyVerified.Proofs.Harness.Main
import NautyVerified.Statement.SparseOf
import NautyVerified.Proofs.Sparsenauty.Nauty

/-!
# `sparse_main`'s `main`, relative to `sparsenautySpec`

`sparse_main_satisfies`: from the sparse program's initial memory, with the
input delivered in the chunks `cs` of a text of the numbers `ins` encoding `G`
(`Statement.SparseEncodes`), `main` meets `Statement.sparseMainSpecB`: it
returns 0, its trace passes the strict input check from `⟨Cells.none, cs⟩`,
calls the shim only as it accepts, and writes `render (expectedSparse G)`,
given that `sparsenauty` satisfies `sparsenautySpec` for generators `gens`
whose words are `expectedSparse`'s first block (`autosWordsS G`).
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
open NautyVerified.Proofs.Harness (colours packSt_zero repr_unsigned_packSt neutral_of_in sysOK_of_in
  searchEv_inRunS searchEv_sysOK)
open NautyVerified.Proofs.IO (Cursor ConsumesL packSt lo32 SysIn inRunS)
open NautyVerified.Proofs.Search (Emits gensWords)
open NautyVerified.Proofs.Sparse (sgTy)
open NautyVerified.Proofs.Alloc (Fresh zb)
open NautyVerified.Proofs.Top (sparseProg)
open NautyVerified.Proofs.Set (sk)
open Hex.GraphIso

attribute [local instance] NautyEnv.sparse

/-- `expectedSparse`'s first block: the words of HexGraphIso's emitted generators. -/
def autosWordsS {n k : Nat} (G : Sparse.Colored n k) : List Int :=
  (Nauty.Sparse.runColored G).emitted.toList.flatMap
    (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int)))

theorem expectedSparse_eq {n k : Nat} (G : Sparse.Colored n k) :
    Statement.expectedSparse G = autosWordsS G ++ outWordsS G := by
  simp only [Statement.expectedSparse, Statement.sparseOutput, autosWordsS, outWordsS, List.append_assoc]

/-- `main`'s local environment: `stats`, `sg` and `canong`. -/
abbrev envS (bst bsg bc : block) : env :=
  PTree.set sparse.id.canong (bc, sgTy) (PTree.set sparse.id.sg (bsg, sgTy)
    (PTree.set dense.id.stats (bst, Tstruct dense.id.«_1024» noattr) empty_env))

/-- `t = nauty_zalloc(a); x = t;` in the sparse program. -/
theorem wp_zaSetS {Q : Post} {e : env} {le : temp_env} {m : mem} (t x : ident) {a : expr}
    {s : statement} {sz : Nat}
    (he : PTree.get dense.id.nauty_zalloc e = none)
    (ha : Exec.evalExprlist sparseGe e le m [a] [tulong] = some [.Vlong (lr sz)]) (hsz : sz < 2 ^ 62)
    (hQ : ∀ b m', Fresh m m' b sz →
      Mem.loadbytes m' b (zOfInt 0) (zOfInt sz) = some (List.replicate sz zb) →
      Wp Statement.xi sparseGe sparse.fn.main s Q e
        (PTree.set x (.Vptr b Ptrofs.zero) (PTree.set t (.Vptr b Ptrofs.zero) le)) m') :
    Wp Statement.xi sparseGe sparse.fn.main
      (.Ssequence (.Ssequence (sk (za t a)) (.Sset x (.Etempvar t (tptr .Tvoid)))) s) Q e le m := by
  apply wp_seq; apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_zaG t he ha hsz fun b m' hfr hz => ?_
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  simp only [E0_append]
  exact hQ b m' hfr hz

set_option maxRecDepth 100000 in
theorem blocks_envS (bst bsg bc : block) :
    blocks_of_env sparseGe (envS bst bsg bc) =
      [(bc, zOfInt 0, zOfInt 80), (bsg, zOfInt 0, zOfInt 80), (bst, zOfInt 0, zOfInt 88)] := rfl

theorem free_envS {m : mem} {bst bsg bc : block} (h1 : bc ≠ bsg) (h2 : bc ≠ bst) (h3 : bsg ≠ bst)
    (hsg : Mem.range_perm m bsg (zOfInt 0) (zOfInt 80) .Cur .Freeable)
    (hc : Mem.range_perm m bc (zOfInt 0) (zOfInt 80) .Cur .Freeable)
    (hst : Mem.range_perm m bst (zOfInt 0) (zOfInt 88) .Cur .Freeable) :
    ∃ m', Mem.free_list m (blocks_of_env sparseGe (envS bst bsg bc)) = some m' := by
  rw [blocks_envS]
  obtain ⟨m1, f1⟩ := Mem.range_perm_free m bc (zOfInt 0) (zOfInt 80) hc
  have hsg1 : Mem.range_perm m1 bsg (zOfInt 0) (zOfInt 80) .Cur .Freeable := fun o ho =>
    Mem.perm_free_1 _ _ _ _ _ f1 _ _ _ _ (.inl (Ne.symm h1)) (hsg o ho)
  obtain ⟨m2, f2⟩ := Mem.range_perm_free m1 bsg (zOfInt 0) (zOfInt 80) hsg1
  have hst2 : Mem.range_perm m2 bst (zOfInt 0) (zOfInt 88) .Cur .Freeable := fun o ho =>
    Mem.perm_free_1 _ _ _ _ _ f2 _ _ _ _ (.inl (Ne.symm h3))
      (Mem.perm_free_1 _ _ _ _ _ f1 _ _ _ _ (.inl (Ne.symm h2)) (hst o ho))
  obtain ⟨m3, f3⟩ := Mem.range_perm_free m2 bst (zOfInt 0) (zOfInt 88) hst2
  exact ⟨m3, by simp only [Mem.free_list, f1, f2, f3]⟩

theorem alloc_fresh {m m' : mem} {lo hi : Z} {b : block} (hal : Mem.alloc m lo hi = (m', b)) :
    ¬ Mem.valid_block m b ∧ Mem.valid_block m' b ∧ Mem.range_perm m' b lo hi .Cur .Freeable ∧
      Unch m m' (· = b) ∧ ∀ z, Mem.valid_block m z → Mem.valid_block m' z :=
  ⟨Mem.fresh_block_alloc _ _ _ _ _ hal, Mem.valid_new_block _ _ _ _ _ hal,
    fun o ho => Mem.perm_alloc_2 _ _ _ _ _ hal o .Cur ho, Alloc.Unch.alloc hal,
    fun z hz => Mem.valid_block_alloc _ _ _ _ _ hal _ hz⟩

theorem input_eq {n k : Nat} (G : Sparse.Colored n k) :
    [(n : Int)] ++ ((colours G.toDense).map (fun c : Nat => (c : Int)) ++
      ((degs G.graph).map (fun c : Nat => (c : Int)) ++ (nbrList G.graph).map (fun c : Nat => (c : Int)))) =
    Statement.sparseInput G := by
  simp only [Statement.sparseInput, colours, degs, nbrList, List.map_map, List.map_flatMap,
    Function.comp_def, List.append_assoc]
  rfl

/-- The post of `sparseMainSpecB` from the input reads and what the search
and output emit. -/
theorem sparseMainPost_of {n k : Nat} (G : Sparse.Colored n k) (cs : List (List Nat)) {t0 t2 : trace}
    (hr : ∃ σ, inRunS ⟨Statement.Cells.none, cs⟩ t0 = some σ) (hin : SysIn ibS t0)
    (hw : Emits t2 (Statement.expectedSparse G)) {T : trace} (hT : T = t0 ++ t2) (m₀ m' : mem) :
    (Statement.sparseMainSpecB ibS obS G cs).post [] m₀ T (.Vint (ir 0)) m' := by
  subst hT
  obtain ⟨σ, hσ⟩ := hr
  obtain ⟨hok, hin⟩ := hin
  obtain ⟨hev, he⟩ := hw
  refine ⟨rfl, ?_, ?_, ?_⟩
  · obtain ⟨σ2, h2⟩ := searchEv_inRunS (ob := sparse.id.nv_outbuf) hev σ
    exact ⟨σ2, by rw [IO.inRunS_append, hσ]; exact h2⟩
  · exact IO.SysOK.append (sysOK_of_in hok hin) (searchEv_sysOK (ob := sparse.id.nv_outbuf) hev)
  · have h := (IO.emits_neutral (neutral_of_in (by decide) hok hin) []).append he
    rw [h.writes, IO.render_eq]
    rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sparse_main_satisfies {n k : Nat} (G : Sparse.Colored n k) (gens : List (Array Nat))
    (io : IOFacts) (ins : List Int) (s : List Nat) (cs : List (List Nat))
    (hins : Statement.SparseEncodes G ins) (hs : Statement.InputText ins s) (hc : Statement.Chunks s cs)
    (hn0 : 0 < n) (hmax : n ≤ Statement.maxN) (hkmax : k ≤ Statement.maxN)
    (hgens : gensWords gens n = autosWordsS G)
    (hsn : ∀ gl bg bl bp bo bst bc, Satisfies Statement.xi sparseGe (.Internal sparse.fn.sparsenauty)
      (Sparsenauty.sparsenautySpec G gens gl bg bl bp bo bst bc)) :
    Satisfies Statement.xi sparseGe (.Internal sparse.fn.main) (Statement.sparseMainSpecB ibS obS G cs) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m => ∃ bst bsg bc, e = envS bst bsg bc ∧
    le = create_undef_temps sparse.fn.main.fn_temps ∧ Genv.init_mem sparseProg = some m₀ ∧
    Since m₀ m ∧ (∀ z ∈ [bst, bsg, bc], NewIn m₀ m z) ∧ [bst, bsg, bc].Pairwise (· ≠ ·) ∧
    Mem.range_perm m bst (zOfInt 0) (zOfInt 88) .Cur .Freeable ∧
    Mem.range_perm m bsg (zOfInt 0) (zOfInt 80) .Cur .Freeable ∧
    Mem.range_perm m bc (zOfInt 0) (zOfInt 80) .Cur .Freeable) ?_ ?_
  · rintro args m ⟨rfl, hm⟩
    have hal1 : Mem.alloc m (zOfInt 0) (zOfInt 88) =
        ((Mem.alloc m (zOfInt 0) (zOfInt 88)).1, (Mem.alloc m (zOfInt 0) (zOfInt 88)).2) := rfl
    generalize (Mem.alloc m (zOfInt 0) (zOfInt 88)).1 = m1 at hal1
    generalize (Mem.alloc m (zOfInt 0) (zOfInt 88)).2 = b1 at hal1
    have hal2 : Mem.alloc m1 (zOfInt 0) (zOfInt 80) =
        ((Mem.alloc m1 (zOfInt 0) (zOfInt 80)).1, (Mem.alloc m1 (zOfInt 0) (zOfInt 80)).2) := rfl
    generalize (Mem.alloc m1 (zOfInt 0) (zOfInt 80)).1 = m2 at hal2
    generalize (Mem.alloc m1 (zOfInt 0) (zOfInt 80)).2 = b2 at hal2
    have hal3 : Mem.alloc m2 (zOfInt 0) (zOfInt 80) =
        ((Mem.alloc m2 (zOfInt 0) (zOfInt 80)).1, (Mem.alloc m2 (zOfInt 0) (zOfInt 80)).2) := rfl
    generalize (Mem.alloc m2 (zOfInt 0) (zOfInt 80)).1 = m3 at hal3
    generalize (Mem.alloc m2 (zOfInt 0) (zOfInt 80)).2 = b3 at hal3
    obtain ⟨n1, v1, p1, u1, g1⟩ := alloc_fresh hal1
    obtain ⟨n2, v2, p2, u2, g2⟩ := alloc_fresh hal2
    obtain ⟨n3, v3, p3, u3, g3⟩ := alloc_fresh hal3
    have d12 : b1 ≠ b2 := fun h => n2 (h ▸ v1)
    have d13 : b1 ≠ b3 := fun h => n3 (h ▸ g2 _ v1)
    have d23 : b2 ≠ b3 := fun h => n3 (h ▸ v2)
    refine ⟨envS b1 b2 b3, _, m3,
      ⟨?_, ?_, ?_, .cons _ _ _ _ _ _ _ _ _ hal1 (.cons _ _ _ _ _ _ _ _ _ hal2
        (.cons _ _ _ _ _ _ _ _ _ hal3 (.nil _ _))), rfl⟩,
      b1, b2, b3, rfl, rfl, hm, ⟨?_, fun z hz => g3 _ (g2 _ (g1 _ hz))⟩, ?_, ?_, ?_, ?_, p3⟩
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact .nil _
    · exact Nextelement.disjoint_of (by decide)
    · exact (u1.mono fun z hz => hz ▸ n1).trans ((u2.mono fun z hz => fun h => n2 (hz ▸ g1 _ h)).trans
        (u3.mono fun z hz => fun h => n3 (hz ▸ g2 _ (g1 _ h))))
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨n1, g3 _ (g2 _ v1)⟩, ⟨fun h => n2 (g1 _ h), g3 _ v2⟩, ⟨fun h => n3 (g2 _ (g1 _ h)), v3⟩⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨d12, d13⟩, d23, fun _ h => h.elim⟩
    · exact unch_range_perm u3 d13 (unch_range_perm u2 d12 p1)
    · exact unch_range_perm u3 d23 p2
  · rintro args m₀ ⟨rfl, hm⟩
    rw [triple_iff_wp]
    rintro e le m ⟨bst, bsg, bc, rfl, rfl, hm₀, hS, hnew, hdist, hfst, hfsg, hfc⟩
    rw [sparse.fn.main.fn_body_eq, body_eq]
    have hmax : n ≤ 65536 := hmax
    have hE : 4 * G.graph.neighbors.size < 2 ^ 62 := by
      have := Nat.le_trans (size_le G.graph) (Nat.mul_le_mul hmax hmax)
      omega
    have hk : k < 2147483648 := by have : k ≤ 65536 := hkmax; omega
    have hN : n < 2147483648 := by omega
    have hEn : ∀ x, x ≠ sparse.id.canong → x ≠ sparse.id.sg → x ≠ dense.id.stats →
        PTree.get x (envS bst bsg bc) = none := fun x h1 h2 h3 => by
      rw [PTree.gso _ _ h1, PTree.gso _ _ h2, PTree.gso _ _ h3]; rfl
    obtain ⟨hC0, rEnd, hCall⟩ := IO.consumes_of_input ibS hs hc
    rw [hins, ← input_eq] at hCall
    obtain ⟨r1, hCn, hCrest⟩ := hCall
    -- `st = nv_read(0)`
    apply wp_seq; apply wp_seq; apply wp_seq; apply wp_seq; apply wp_skip
    simp only [seqPost, Post.after, E0_append]
    refine wp_readS io (idOf 703) (σ := ⟨Statement.Cells.none, cs⟩) (pos := 0) (len := 0) (rem := s)
      (x := (n : Int)) (rem' := r1) (vargs := [.Vlong (packSt 0 0 0)])
      (hEn _ (by decide) (by decide) (by decide)) (by rw [packSt_zero]; rfl)
      ⟨⟨0, by decide, rfl⟩, hC0, hCn⟩ ?_
    rintro t0 v m' ⟨hmm, σ', pos', len', hr0, hok0, hin0, hc', rfl⟩
    subst m'
    obtain ⟨hp0, hl0⟩ := hc'.le
    have hnv : Statement.nvCap = 32768 := rfl
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    simp only [seqPost, Post.after, E0_append, append_E0]
    -- `n = (int)st`
    apply wp_seq; apply wp_seq; apply wp_skip
    simp only [seqPost, Post.after, E0_append]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cop]
    rw [repr_unsigned_packSt _ (by omega) (by omega)]
    simp only [E0_append]
    -- `if (n <= 0)`
    apply wp_seq; apply wp_seq; apply wp_skip
    simp only [seqPost, Post.after, E0_append]
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cop]
    rw [show Lib.Integers.Int.repr (zOfInt 0) = ir 0 from rfl,
      ir_lt (a := 0) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    rw [ite_eq_right (by simp; omega)]
    apply wp_skip
    simp only [seqPost, Post.after, E0_append]
    let le0 := PTree.set sparse.id.n (.Vint (ir (n : Int)))
      (PTree.set sparse.id.st (.Vlong (packSt pos' len' (lo32 (n : Int))))
      (PTree.set (idOf 703) (.Vlong (packSt pos' len' (lo32 (n : Int))))
      (create_undef_temps sparse.fn.main.fn_temps)))
    have hn : PTree.get sparse.id.n le0 = some (.Vint (ir (n : Int))) := temps_gss _ _ _
    have hst0 : PTree.get sparse.id.st le0 = some (.Vlong (packSt pos' len' (lo32 (n : Int)))) := by
      simp only [le0]; rw [temps_gso _ _ (by decide), temps_gss]
    show Wp _ _ _ _ _ _ le0 _
    have hz : PTree.get dense.id.nauty_zalloc (envS bst bsg bc) = none :=
      hEn _ (by decide) (by decide) (by decide)
    have h4 : n * 4 < 2 ^ 62 := by omega
    have hp4 : 0 < n * 4 := by omega
    refine wp_zaSetS (idOf 705) sparse.id.colour hz (eval_sizeS tint 4 rfl hN hn) h4
      fun b1 m1 f1 z1 => ?_
    refine wp_zaSetS (idOf 706) sparse.id.lab hz
      (eval_sizeS tint 4 rfl hN (by simp (config := {decide := true}) only [temps_gso]; exact hn)) h4
      fun b2 m2 f2 z2 => ?_
    refine wp_zaSetS (idOf 707) sparse.id.ptn hz
      (eval_sizeS tint 4 rfl hN (by simp (config := {decide := true}) only [temps_gso]; exact hn)) h4
      fun b3 m3 f3 z3 => ?_
    refine wp_zaSetS (idOf 708) sparse.id.orbits hz
      (eval_sizeS tint 4 rfl hN (by simp (config := {decide := true}) only [temps_gso]; exact hn)) h4
      fun b4 m4 f4 z4 => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hnew
    obtain ⟨nst, nsg, nc⟩ := hnew
    simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hdist
    obtain ⟨⟨e12, e13⟩, e23, -⟩ := hdist
    obtain ⟨S1, n1⟩ := hS.fresh f1
    obtain ⟨S2, n2⟩ := S1.fresh f2
    obtain ⟨S3, n3⟩ := S2.fresh f3
    obtain ⟨S4, n4⟩ := S3.fresh f4
    have v1 := f1.valid hp4
    have v2 := f2.valid hp4
    have v3 := f3.valid hp4
    have v4 := f4.valid hp4
    have G1 : ∀ z, Mem.valid_block m z → Mem.valid_block m4 z := fun z hz =>
      f4.grow _ (f3.grow _ (f2.grow _ (f1.grow _ hz)))
    have a1 := (((f1.ints z1 h4).unch f2.unch (f2.ne v1)).unch f3.unch (f3.ne (f2.grow _ v1))).unch f4.unch
      (f4.ne (f3.grow _ (f2.grow _ v1)))
    have a2 := ((f2.ints z2 h4).unch f3.unch (f3.ne v2)).unch f4.unch (f4.ne (f3.grow _ v2))
    have a3 := (f3.ints z3 h4).unch f4.unch (f4.ne v3)
    have a4 := f4.ints z4 h4
    have u14 : Unch m m4 (fun z => ¬ Mem.valid_block m z) :=
      (f1.unch.mono fun z hz => hz ▸ f1.new).trans <| (f2.unch.mono fun z hz h => f2.new (hz ▸ f1.grow _ h)).trans <|
        (f3.unch.mono fun z hz h => f3.new (hz ▸ f2.grow _ (f1.grow _ h))).trans
        (f4.unch.mono fun z hz h => f4.new (hz ▸ f3.grow _ (f2.grow _ (f1.grow _ h))))
    have pr : ∀ {b lo hi}, Mem.valid_block m b → Mem.range_perm m b lo hi .Cur .Freeable →
        Mem.range_perm m4 b lo hi .Cur .Freeable := fun hb h => unch_range_perm u14 (fun h' => h' hb) h
    have vb : ∀ {z}, Mem.valid_block m z → Mem.valid_block m4 z := fun h => G1 _ h
    refine wp_restS G gens io hn0 hmax hk hE hsn hm₀ S4.1 S4.2 ?_ ?_ (pr nst.2 hfst) (pr nsg.2 hfsg)
      (pr nc.2 hfc) (PTree.gso _ _ (by decide) |>.trans (PTree.gso _ _ (by decide)) |>.trans (PTree.gss _ _ _))
      (PTree.gso _ _ (by decide) |>.trans (PTree.gss _ _ _)) (PTree.gss _ _ _) hEn
      (fun m' a b c => free_envS (Ne.symm e23) (Ne.symm e13) (Ne.symm e12) a b c)
      (by simp (config := {decide := true}) only [temps_gso]; exact hst0) (Harness.lo32_lt _) hc' hCrest
      (by simp (config := {decide := true}) only [temps_gso]; exact hn)
      (by simp (config := {decide := true}) only [temps_gso, temps_gss])
      (by simp (config := {decide := true}) only [temps_gso, temps_gss])
      (by simp (config := {decide := true}) only [temps_gso, temps_gss])
      (by simp (config := {decide := true}) only [temps_gss])
      a1 a2 a3 a4 ?_
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨nst.1, vb nst.2⟩, ⟨nsg.1, vb nsg.2⟩, ⟨nc.1, vb nc.2⟩,
        ⟨n1, f4.grow _ (f3.grow _ (f2.grow _ v1))⟩, ⟨n2, f4.grow _ (f3.grow _ v2)⟩,
        ⟨n3, f4.grow _ v3⟩, ⟨n4, v4⟩⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      refine ⟨⟨e12, e13, f1.ne nst.2, f2.ne (f1.grow _ nst.2), f3.ne (f2.grow _ (f1.grow _ nst.2)),
          f4.ne (f3.grow _ (f2.grow _ (f1.grow _ nst.2)))⟩,
        ⟨e23, f1.ne nsg.2, f2.ne (f1.grow _ nsg.2), f3.ne (f2.grow _ (f1.grow _ nsg.2)),
          f4.ne (f3.grow _ (f2.grow _ (f1.grow _ nsg.2)))⟩,
        ⟨f1.ne nc.2, f2.ne (f1.grow _ nc.2), f3.ne (f2.grow _ (f1.grow _ nc.2)),
          f4.ne (f3.grow _ (f2.grow _ (f1.grow _ nc.2)))⟩,
        ⟨f2.ne v1, f3.ne (f2.grow _ v1), f4.ne (f3.grow _ (f2.grow _ v1))⟩,
        ⟨f3.ne v2, f4.ne (f3.grow _ v2)⟩, f4.ne v3, fun _ h => h.elim⟩
    · intro t1 t2 m' ⟨σ1, hr1⟩ hin1 hw
      rw [hgens, ← expectedSparse_eq] at hw
      show (Statement.sparseMainSpecB _ _ G cs).post [] m₀ _ _ m'
      refine sparseMainPost_of G cs (t0 := t0 ++ t1) ⟨σ1, by rw [IO.inRunS_append, hr0]; exact hr1⟩
        (IO.SysIn.append ⟨hok0, hin0⟩ hin1) hw ?_ _ _
      simp only [append_E0, E0_append, trace_append_assoc]

/-- The emitted generators have `n` entries. -/
theorem sparse_emitted_size {n k : Nat} (G : Sparse.Colored n k) {γ : Array Nat}
    (h : γ ∈ (Nauty.Sparse.runColored G).emitted.toList) : γ.size = n := by
  rw [← Nauty.Sparse.emittedGenerators_raw G] at h
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
  simp

/-- The words of the emitted generators are `expectedSparse`'s first block. -/
theorem sparse_gensWords_emitted {n k : Nat} (G : Sparse.Colored n k) :
    gensWords (Nauty.Sparse.runColored G).emitted.toList n = autosWordsS G :=
  Top.gensWords_sized _ fun _ hγ => sparse_emitted_size G hγ

/-- `sparse_main`'s `main` meets its specification for every graph within
the bounds, every encoding, input text and chunking. -/
theorem sparse_main_ok : Statement.SparseMainOK ibS obS := by
  intro n k G ins s cs hins hn0 hmax hkmax hs hc
  have hmax' : n ≤ 65536 := hmax
  have hn' : n + 2 < Spec.SearchInf.nautyInfinity := by simp only [Spec.SearchInf.nautyInfinity]; omega
  exact sparse_main_satisfies G _ ioFacts ins s cs hins hs hc hn0 hmax hkmax (sparse_gensWords_emitted G)
    fun gl bg bl bp bo bst bc =>
      Sparsenauty.sparsenauty_ok G hn0 hmax' _ (Search.emLawOffG (Search.sparseSteps _))
        (Search.emLawFirstG (Search.sparseSteps _)) _ (Sparsenauty.sparse_emWords_root G hn0 hn') gl
        bg bl bp bo bst bc

end NautyVerified.Proofs.SparseHarness
