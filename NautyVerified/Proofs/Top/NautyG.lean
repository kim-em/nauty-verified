import NautyVerified.Proofs.Top.NautySpecG
import NautyVerified.Proofs.Top.NautyEntry
import NautyVerified.Proofs.Top.NautyFree
import NautyVerified.Proofs.Top.NautyPost
import NautyVerified.Proofs.Top.NautyInit
import NautyVerified.Proofs.Top.Opts
import NautyVerified.Proofs.Top.Ptn
import NautyVerified.Proofs.Top.NautyStats
import NautyVerified.Proofs.Top.NautyOrbits
import NautyVerified.Proofs.Top.NautyTc
import NautyVerified.Proofs.Top.NautyAlloc
import NautyVerified.Proofs.Top.NautyMain
import NautyVerified.Proofs.Top.NautySizes
import NautyVerified.Proofs.Top.Head

/-!
# `nauty()` satisfies `nautySpecG`, for any dispatch procedures

`nauty_satisfiesG`: `nauty()` meets `nautySpecG` for dispatch procedures `D`,
a classifier `C`, a search policy with link `L` and laws `Lw` on `G`, and an
emission `Em` obeying both generic laws. The proof enters the function
(`nauty_entryG`), runs the stages of `Top/NautySyntax.lean` through their
generic forms in order, builds the root state `SearchAtG … (rootG lab0 ends c0)`
from what they leave, calls the root node (`wp_tRootG`) and reads the result
off the policy's run.

Besides `D`'s specifications, the proof uses three facts about `D`'s store
representation (`TopLawsG`): `CanonPre` depends on `canong`'s block only, with
`init = NULL` the store has `canong`'s block alone, and after `init` the
store's blocks are distinct and none of the procedures' scratch blocks.
-/

namespace NautyVerified.Proofs.Top

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search
open NautyVerified.Proofs.Alloc (DynAt Keep Zeros)
open NautyVerified.Proofs.Dispatch (Ops DispatchRep DispatchC)
open Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false

/-- A change outside `b` keeps its permissions over a range. -/
theorem rperm_unch {m m' : mem} {W : block → Prop} (hu : Unch m m' W) {b : block} (hb : ¬ W b)
    {lo hi : Z} {p : Common.Memtype.permission} (h : Mem.range_perm m b lo hi .Cur p) :
    Mem.range_perm m' b lo hi .Cur p :=
  fun o ho => (Keep.unch hu hb).perm _ _ (h o ho)

/-- Kept accesses keep permissions. -/
theorem rperm_acc {m m' : mem} {b : block}
    (h : ∀ c o p, Mem.valid_access m c b o p → Mem.valid_access m' c b o p)
    {lo hi : Z} {p : Common.Memtype.permission} (hr : Mem.range_perm m b lo hi .Cur p) :
    Mem.range_perm m' b lo hi .Cur p := by
  intro ofs hofs
  have hva : Mem.valid_access m .Mint8unsigned b ofs p := by
    refine ⟨fun o ho => ?_, ⟨ofs, by
      apply intOfZ_injective
      simp [show intOfZ (Common.Memdata.align_chunk .Mint8unsigned) = 1 from rfl]⟩⟩
    have h1 : intOfZ ofs ≤ intOfZ o := ho.1
    have h2 : intOfZ o < intOfZ ofs + 1 := by
      have := ho.2; change intOfZ _ < intOfZ _ at this
      simpa [intOfZ_add, show intOfZ (Common.Memdata.size_chunk .Mint8unsigned) = 1 from rfl] using this
    rw [show o = ofs by apply intOfZ_injective; omega]
    exact hr ofs hofs
  exact (h _ _ _ hva).1 ofs ⟨by change intOfZ _ ≤ intOfZ _; exact Int.le_refl _, by
    change intOfZ _ < intOfZ _
    simp only [intOfZ_add, show intOfZ (Common.Memdata.size_chunk .Mint8unsigned) = 1 from rfl]; omega⟩

/-- A `DYNALLSTAT` pair at capacity 0 has no block in use. -/
theorem dyn_zero_ne {m : mem} {bp bs : block} {c cap : Nat} {b₀ b : block}
    (h0 : DynAt m bp bs c 0 b₀) (h : DynAt m bp bs c cap b) (hc : 0 < cap) : False := by
  have := h0.capLd.symm.trans h.capLd
  simp only [Option.some.injEq, val.Vlong.injEq] at this
  have := lr_nat_inj h0.capLt h.capLt this
  omega

/-- Zero bytes read as the `short` 0. -/
theorem decode_short0 :
    Common.Memdata.decode_val .Mint16signed (List.replicate 2 Alloc.zb) = .Vint (ir 0) := rfl

/-- An array's block has a permission at its start. -/
theorem perm0_of_array {m : mem} {c : memory_chunk} {b : block} {v : Nat → val} {N : Nat}
    (h : ArrayAt m c b 0 v N) (hN : 0 < N) : Mem.perm m b (zOfInt 0) .Cur .Nonempty := by
  have hw := h.writable 0 hN
  have : elemOfs c 0 0 = zOfInt 0 := by simp [elemOfs]
  rw [this] at hw
  exact Mem.perm_implies _ _ _ _ _ _ (hw.1 (zOfInt 0) ⟨by change intOfZ _ ≤ intOfZ _; exact Int.le_refl _,
    by change intOfZ _ < intOfZ _; rw [intOfZ_add]; have := csize_pos c
       simp only [intOfZ_zOfInt]; exact Int.lt_add_of_pos_right _ this⟩) (.perm_any_N _)

/-- A zero-filled `DYNALLSTAT` block as an array of zeros. -/
theorem arr_of_dyn {m : mem} {bp bs : block} {c cap : Nat} {b : block} (hd : DynAt m bp bs c cap b)
    (hz : Zeros m b (c * cap)) (hc : 0 < cap) (chunk : memory_chunk) (hcs : csize chunk = c)
    (ha : intOfZ (Common.Memdata.align_chunk chunk) = c) (v : val)
    (hv : Common.Memdata.decode_val chunk (List.replicate c Alloc.zb) = v) (k : Nat) (hk : k ≤ cap) :
    ArrayAt m chunk b 0 (fun _ => v) k :=
  hz.array (fun ofs h0 h1 => (hd.mal hc).perm ofs (by omega) h1) (by have := hd.small; omega)
    chunk c hcs ha v hv k (Nat.mul_le_mul_left c hk)

/-- Extending a frame by one more step. -/
theorem fam {m₀ m m' : mem} {X : block → Prop} {G G' : List block} {P : block → Prop}
    (h : Unch m₀ m (fun z => X z ∨ z ∈ G)) (hu : Unch m m' P) (hP : ∀ z, P z → X z ∨ z ∈ G') :
    Unch m₀ m' (fun z => X z ∨ z ∈ G ++ G') :=
  (h.mono fun _ hz => hz.elim .inl fun h => .inr (List.mem_append_left _ h)).trans
    (hu.mono fun z hz => (hP z hz).elim .inl fun h => .inr (List.mem_append_right _ h))

theorem ne_of_valid {m : mem} {a b : block} (ha : ¬ Mem.valid_block m a) (hb : Mem.valid_block m b) :
    a ≠ b := fun h => ha (h ▸ hb)

section Generic

variable {ge : genv} [E : NautyEnv ge] [T : TopEnv ge] {O : Ops} {n : Nat}

omit T in
theorem envMem_notGlobs {D : DispatchRep ge O} {z : block} (h : z ∈ E.blocks) : z ∉ D.wglobs :=
  fun hw => D.globs_env z (D.wglobs_sub z hw) h

variable [P : Generic.Policy (SearchState n (O.Canon n)) n (γ := O.Gr n)]

open Lean Meta Elab Tactic in
/-- `lne hd`: `a ≠ b` for two distinct entries of the pairwise-distinct list literal of
`hd`; fails otherwise. -/
elab "lne " hd:term : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some (_, a, b) := (← whnfR ty).not?.bind (·.eq?) |>.orElse fun _ =>
      (ty.app3? ``Ne).map fun (α, a, b) => (α, a, b)
    | throwError "lne: goal is not a disequality"
  let hdE ← elabTerm hd none
  let hdT ← whnf (← inferType hdE)
  let es ← Search.listEntries hdT.appArg!
  let idx (x : Expr) : MetaM (Option Nat) := do
    for i in [0:es.size] do
      if ← withReducibleAndInstances (isDefEq es[i]! x) then return some i
    return none
  match ← idx a, ← idx b with
  | some i, some j =>
    if i < j then
      evalTactic (← `(tactic| exact NautyVerified.Proofs.Refine.pw_ne $hd $(Syntax.mkNumLit (toString i))
        $(Syntax.mkNumLit (toString j)) (by decide) (by simp)))
    else if j < i then
      evalTactic (← `(tactic| exact Ne.symm (NautyVerified.Proofs.Refine.pw_ne $hd
        $(Syntax.mkNumLit (toString j)) $(Syntax.mkNumLit (toString i)) (by decide) (by simp))))
    else throwError "lne: both sides are entry {i}"
  | _, _ => throwError "lne: not two entries"

open Lean Meta Elab Tactic in
/-- `lmem`: `x ∈ l` for an entry `x` of the list literal `l`; fails otherwise. -/
elab "lmem" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  let args := ty.getAppArgs
  unless ty.isAppOf ``Membership.mem && args.size == 5 do throwError "lmem: not a membership"
  let l := args[3]!
  let x := args[4]!
  let es ← Search.listEntries l
  let mut idx : Option Nat := none
  for i in [0:es.size] do
    if ← withReducibleAndInstances (isDefEq es[i]! x) then
      idx := some i
      break
  let some i := idx | throwError "lmem: not an entry"
  let mut stx ← `(List.Mem.head _)
  for _ in [0:i] do
    stx ← `(List.Mem.tail _ $stx)
  evalTactic (← `(tactic| exact $stx))

set_option hygiene false in
/-- Non-membership of a block in a frame `¬ (¬ valid m z ∨ z ∈ L)`, and
disequalities among the blocks `nauty()` handles: two blocks of `E`
(`env_ne`), two caller or allocated blocks (`hP`), two external blocks (`hX`),
and the separations `hAE`, `hXE`, `hAX`, `hRE`, `hEw`, `hXw`, `hAg`; validity
from the initial memory (`hI`) and `hvO1`, `hvA1`, `hvO4`, `hvA4`. -/
macro "gn" : tactic => `(tactic| (
  (try simp only [_root_.not_or, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    false_or, Classical.not_not, List.not_mem_nil, not_false_eq_true, and_true, true_and, optTargetsG,
    List.map_cons, List.map_nil, List.nil_append, List.append_nil]) <;>
  (repeat' apply And.intro) <;>
  first
  | assumption
  | env_ne
  | lne hP
  | lne hX
  | (apply hAE <;> lmem)
  | (apply Ne.symm; apply hAE <;> lmem)
  | (apply hXE <;> lmem)
  | (apply Ne.symm; apply hXE <;> lmem)
  | (apply hAX <;> lmem)
  | (apply Ne.symm; apply hAX <;> lmem)
  | (apply hRE <;> lmem)
  | (apply hRA <;> lmem)
  | (apply Ne.symm; apply hRA <;> lmem)
  | (refine (hEw _ ?_).1; lmem)
  | (refine (hEw _ ?_).2.1; lmem)
  | (refine (hXw _ ?_).1; lmem)
  | (refine (hXw _ ?_).2.1; lmem)
  | (apply hI.envValid; lmem)
  | (apply hI.extValid; lmem)
  | (apply hvO1; apply hI.envValid; lmem)
  | (apply hvO1; apply hI.extValid; lmem)
  | (apply hvA1; lmem)
  | (apply hvO4; apply hI.envValid; lmem)
  | (apply hvO4; apply hI.extValid; lmem)
  | (apply hvA4; lmem)
  | (apply envMem_notGlobs; lmem)
  | (refine fun h => hAg _ ?_ (D.wglobs_sub _ h); lmem)
  | (refine fun h => (hXw _ ?_).2.2 (D.wglobs_sub _ h); lmem)
  | (refine (hI.fns _ ?_).wglobs; lmem)
  | (refine (hI.fns _ ?_).opt; lmem)
  | (refine (hI.fns _ ?_).wsP; lmem)
  | (refine (hI.fns _ ?_).wsS; lmem)
  | (refine Mem.perm_valid_block _ _ _ _ _ (hI.fns _ ?_).perm; lmem)
  | (refine hvO1 _ (Mem.perm_valid_block _ _ _ _ _ (hI.fns _ ?_).perm); lmem)
  | (refine hvO4 _ (Mem.perm_valid_block _ _ _ _ _ (hI.fns _ ?_).perm); lmem)
  | (intro he; apply hRO.env; rw [he]; lmem)
  | (intro he; refine hNew _ ?_ (he ▸ Mem.perm_valid_block _ _ _ _ _ hRO.perm); lmem)
  | exact hRO.opt
  | exact hRO.wsP
  | exact hRO.wsS
  | exact hRO.wglobs
  | exact Mem.perm_valid_block _ _ _ _ _ hRO.perm
  | exact D.wsP_nw
  | exact D.wsS_nw
  | (intro he; apply D.globs_env _ hzg; rw [he]; lmem)
  | (intro he; refine hAg _ ?_ (he ▸ hzg); lmem)
  | (intro he; refine (hXw _ ?_).2.2 (he ▸ hzg); lmem)
  | (apply hvO1; exact hI.globsValid _ hzg)
  | (apply hvO4; exact hI.globsValid _ hzg)
  | (apply hg1; exact (hgB _ hzG).2)
  | (apply hv14; apply hg1; exact (hgB _ hzG).2)
  | (intro he; apply (hgB _ hzG).1; rw [he]; apply hI.envValid; lmem)
  | (intro he; apply (hgB _ hzG).1; rw [he]; apply hI.extValid; lmem)
  | (apply hGA _ hzG; lmem)
  | (intro he; refine hC3 _ ?_ (he ▸ hv13 _ (hg1 _ (hgB _ hzG).2)); lmem)
  | (intro he; exact hbI (he ▸ (hgB _ hzG).2))))

variable {xi : ExternalCalls}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem nauty_satisfiesG (D : DispatchC ge O) (C : Classifier O) (L : PolicyLink O n) {G : O.Gr n}
    (Lw : NodeLaws L G) (Em : Bool → Nat → Nat → SearchState n (O.Canon n) → List Int)
    (hOff : EmLawOffG Em G) (hFirst : EmLawFirstG Em G) (hL : TopLawsG D.toDispatchRep)
    (gl : D.GLoc) (lab0 : Array Nat) (ends : List Nat) (c0 : O.Canon n) (gens : List (Array Nat))
    (hsort : ends.Pairwise (· < ·)) (hlt : ∀ e ∈ ends, e < n) (hlast : n - 1 ∈ ends)
    (hlen : ends.length ≤ n) (hblank : O.rows c0 = O.blank G)
    (hinv : SInvG O G (rootG lab0 ends c0))
    (hok : Lw.NodeOk true 1 ends.length (rootG lab0 ends c0))
    (hEm : Em true 1 ends.length (rootG lab0 ends c0) = gensWords gens n)
    (hcl : ∀ i < n, (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canonlab[i]! < n)
    (hcs : ∀ u < n, ∃ i < n, (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canonlab[i]! = u)
    (hfit : O.Fits G (O.rows (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canong)
      (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canonlab
      (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.samerows)
    (M : Nat) (bopt bout bua bdg : block) (hAut : AutomCb xi bua)
    (bg bl bp bo bst bc : block) (capD : Nat) (bD : block) :
    Satisfies xi ge (.Internal dense.fn.nauty)
      (nautySpecG D.toDispatchRep G gl lab0 ends c0 gens M bopt bout bua bdg bg bl bp bo bst bc
        capD bD) := by
  refine satisfies_internal (Entry := fun _ m e le m₁ => ∃ bI, e = nEnv bI ∧
    le = nTempsG bg bl bp bo bopt bst bD bc (2 * 500 * M) M n ∧
    ¬ Mem.valid_block m bI ∧ Mem.valid_access m₁ .Mint32 bI (zOfInt 0) .Freeable ∧
    Unch m m₁ (fun z => ¬ Mem.valid_block m z) ∧ (∀ z, Mem.valid_block m z → Mem.valid_block m₁ z))
    ?_ ?_
  · rintro args m ⟨rfl, -⟩
    obtain ⟨e, le, m₁, hfe, bI, he, hle, h⟩ := nauty_entryG bg bl bp bo bopt bst bD bc
      (2 * 500 * M) M n m
    exact ⟨e, le, m₁, hfe, bI, he, hle, h⟩
  rintro args mE ⟨rfl, ⟨m₀, hI, hu0, hgrow0, hfresh, hbD0, hbDn⟩, hWk, hnW, hTab, hDW, hcapD, hZD,
    hopt, hgr, hgok, hlab, hptn, ⟨ov, hob⟩, hcpre, hbcp, hstR, hpw, hn0, hnmax, hM0, hnM, hMl⟩
  rw [triple_iff_wp]
  rintro e le m1 ⟨bI, rfl, rfl, hbI, hfI, hu1, hg1⟩
  rw [dense.fn.nauty.fn_body_eq, Nauty.body_eq]
  -- sizes
  have hn6 : n < 1073741824 := by omega
  have hMl' : M < 33554432 := by omega
  let nT := nTempsG bg bl bp bo bopt bst bD bc (2 * 500 * M) M n
  let pars : List ident := [dense.id.g_arg, dense.id.lab, dense.id.ptn, dense.id.active_arg,
    dense.id.orbits_arg, dense.id.options, dense.id.stats_arg, dense.id.ws_arg, dense.id.worksize,
    dense.id.m_arg, dense.id.n_arg, dense.id.canong_arg]
  have hmA : PTree.get dense.id.m_arg nT = some (.Vint (ir M)) := by
    simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss]
  have hnA : PTree.get dense.id.n_arg nT = some (.Vint (ir n)) := by
    simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss]
  -- the caller's blocks, `initstatus` and the external blocks
  have hgB : ∀ z ∈ D.graphBlocks gl bg, ¬ Mem.valid_block m₀ z ∧ Mem.valid_block mE z :=
    fun z hz => hfresh z (List.mem_append_left _ hz)
  have hbg := D.graphBlocks_head gl bg
  have hNew : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], ¬ Mem.valid_block m₀ x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hgB _ hbg).1
    · exact (hfresh _ (by simp)).1
    · exact (hfresh _ (by simp)).1
    · exact (hfresh _ (by simp)).1
    · exact (hfresh _ (by simp)).1
    · exact (hfresh _ (by simp)).1
    · exact hbD0
    · exact fun h => hbI (hgrow0 _ h)
  have hcD : 0 < capD := by omega
  have hvD : Mem.valid_block mE bD :=
    Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((hDW.mal hcD).perm 0 (by decide) (by omega))
  have hvA1 : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], Mem.valid_block m1 x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg1 _ (hgB _ hbg).2
    · exact hg1 _ (hfresh _ (by simp)).2
    · exact hg1 _ (hfresh _ (by simp)).2
    · exact hg1 _ (hfresh _ (by simp)).2
    · exact hg1 _ (hfresh _ (by simp)).2
    · exact hg1 _ (hfresh _ (by simp)).2
    · exact hg1 _ hvD
    · exact Alloc.valid_of_access hfI
  have hP : [bg, bl, bp, bo, bst, bc, bD, bI].Pairwise (· ≠ ·) := by
    have h1 : [bg, bl, bp, bo, bst, bc].Pairwise (· ≠ ·) := by
      rw [List.pairwise_append] at hpw
      refine List.Pairwise.cons (fun b hb => hpw.2.2 bg hbg b hb) hpw.2.1
    have hbI' : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD], x ≠ bI := by
      intro x hx he; subst he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with h | h | h | h | h | h | h <;> rw [h] at hbI
      · exact hbI (hgB _ hbg).2
      all_goals first | exact hbI hvD | exact hbI (hfresh _ (by simp)).2
    have hbD' : ∀ x ∈ [bg, bl, bp, bo, bst, bc], x ≠ bD := by
      intro x hx he; subst he
      apply hbDn
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with h | h | h | h | h | h <;> rw [h]
      · exact List.mem_append_left _ hbg
      all_goals simp
    have hl : [bg, bl, bp, bo, bst, bc, bD, bI] = [bg, bl, bp, bo, bst, bc] ++ [bD, bI] := rfl
    rw [hl, List.pairwise_append]
    refine ⟨h1, List.Pairwise.cons (by simpa using hbI' bD (by simp)) (List.pairwise_singleton _ _), ?_⟩
    intro x hx y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl
    · exact hbD' x hx
    · refine hbI' x ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with h | h | h | h | h | h <;> simp [h]
  have hAE : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], ∀ z ∈ E.blocks, x ≠ z :=
    fun x hx z hz => ne_of_valid (hNew x hx) (hI.envValid z hz)
  have hX := hI.ext
  have hXE : ∀ x ∈ [bopt, bout, bua, bdg], ∀ z ∈ E.blocks, x ≠ z :=
    fun x hx z hz he => (hI.extEnv x hx).1 (he ▸ hz)
  have hAX : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], ∀ y ∈ [bopt, bout, bua, bdg], x ≠ y :=
    fun x hx y hy => ne_of_valid (hNew x hx) (hI.extValid y hy)
  have hEw : ∀ z ∈ E.blocks, z ≠ D.wsP ∧ z ≠ D.wsS ∧ z ∉ D.globs := fun z hz =>
    ⟨fun he => D.globs_env _ D.wsP_mem (he ▸ hz), fun he => D.globs_env _ D.wsS_mem (he ▸ hz),
      fun hg => D.globs_env _ hg hz⟩
  have hXw : ∀ x ∈ [bopt, bout, bua, bdg], x ≠ D.wsP ∧ x ≠ D.wsS ∧ x ∉ D.globs := fun x hx =>
    ⟨fun he => (hI.extEnv x hx).2 (he ▸ D.wsP_mem), fun he => (hI.extEnv x hx).2 (he ▸ D.wsS_mem),
      (hI.extEnv x hx).2⟩
  have hAg : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], x ∉ D.globs :=
    fun x hx hg => hNew x hx (hI.globsValid x hg)
  have hGA : ∀ z ∈ D.graphBlocks gl bg, ∀ b ∈ [bl, bp, bo, bst, bc], z ≠ b :=
    fun z hz b hb => (List.pairwise_append.1 hpw).2.2 z hz b hb
  have hRE : ∀ b ∈ fnsG D.toDispatchRep bout bua, ∀ z ∈ E.blocks, b ≠ z :=
    fun b hb z hz he => (hI.fns b hb).env (he ▸ hz)
  have hRA : ∀ b ∈ fnsG D.toDispatchRep bout bua, ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI], b ≠ x :=
    fun b hb x hx he => hNew x hx (he ▸ Mem.perm_valid_block _ _ _ _ _ (hI.fns b hb).perm)
  -- the frame from the initial memory to the entry
  have U01 : Unch m₀ m1 (fun z => ¬ Mem.valid_block m₀ z ∨ z ∈ [bopt, D.wsP, D.wsS]) :=
    (hu0.trans (hu1.mono fun z hz => .inr (.inr (.inr fun h => hz (hgrow0 _ h))))).mono
      fun z hz => by
        rcases hz with h | h | h | h
        · exact .inr (by simp [h])
        · exact .inr (by simp [h])
        · exact .inr (by simp [h])
        · exact .inl h
  have hvO1 : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m1 z := fun z h => hg1 _ (hgrow0 _ h)
  have hfn : ∀ b ∈ fnsG D.toDispatchRep bout bua, Mem.perm m1 b (zOfInt 0) .Cur .Nonempty := by
    intro b hb
    refine (Keep.unch U01 ?_).perm _ _ (hI.fns b hb).perm
    have := hI.fns b hb
    simp only [_root_.not_or, List.mem_cons, List.mem_nil_iff, or_false, Classical.not_not]
    exact ⟨Mem.perm_valid_block _ _ _ _ _ this.perm, this.opt, this.wsP, this.wsS⟩
  -- head: the dispatch copy
  have hdgr : Mem.range_perm m1 bdg (zOfInt 0) (zOfInt 88) .Cur .Readable :=
    rperm_unch U01 (by gn) hI.dvecR
  have hoE : OptionsAtG m1 bopt bout bua bdg :=
    hopt.unch hu1 (fun h => h (hgrow0 _ (hI.extValid _ (by simp))))
  refine wp_headG D.toDispatchRep (M := M)
    (by simp (config := {decide := true}) only [nTempsG, temps_gso, temps_gss])
    hoE (hXE _ (by simp) _ (by simp [NautyEnv.blocks]))
    (fun i hi => by rw [U01.load _ _ _ (by gn)]; exact hI.dvec i hi)
    ((Mem.valid_pointer_nonempty_perm _ _ _).2 (Mem.perm_implies _ _ _ _ _ _
      (hdgr (zOfInt 0) ⟨by change intOfZ _ ≤ intOfZ _; exact Int.le_refl _,
        by change intOfZ _ < intOfZ _; decide⟩) (.perm_any_N _)))
    (Ne.symm (hXE _ (by simp) _ (by simp [NautyEnv.blocks])))
    (rperm_unch U01 (by gn) hI.nauty.dispatch)
    (fun b hb => by
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact hfn _ (by simp [fnsG]))
    (by simp (config := {decide := true}) only [nTempsG, temps_gso, temps_gss])
    (by omega) ?_
  intro le2 m2 hD2 hu2 hg2 hle2
  have hL2 : ∀ x ∈ pars, PTree.get x le2 = PTree.get x nT := fun x hx =>
    hle2 x (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide)
      (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide)
  -- sizes
  refine wp_tSizes (M := M) (n := n)
    (by rw [hL2 _ (by decide)]; exact hmA) (by rw [hL2 _ (by decide)]; exact hnA)
    hn0 (by omega) hnM (by omega) ?_
  intro le3 hle3
  have hL3 : ∀ x ∈ pars, PTree.get x le3 = PTree.get x nT := fun x hx => by
    rw [hle3 x (by rintro rfl; revert hx; decide), hL2 x hx]
  -- the frames: `A` from the initial memory, `B` from the entry
  have B1 : Unch m1 m1 (fun z => ¬ Mem.valid_block m1 z ∨ z ∈ ([] : List block)) := Unch.refl _ _
  have A2 := fam (G' := [E.dispatch]) U01 hu2 (fun z h => .inr (by simp [h]))
  have B2 := fam (G' := [E.dispatch]) B1 hu2 (fun z h => .inr (by simp [h]))
  -- main: `m`, `n` and the checks
  refine wp_tMainG D (M := M) (n := n)
    (by rw [hle3 _ (by decide), hL2 _ (by decide)]; exact hmA)
    (by rw [hle3 _ (by decide), hL2 _ (by decide)]; exact hnA) (by omega) (by omega)
    ((hI.nauty.ints0 E.m (by simp [ints0G])).writable |> A2.access _ _ _ _ (by gn))
    ((hI.nauty.ints0 E.n (by simp [ints0G])).writable |> A2.access _ _ _ _ (by gn)) hD2
    ((Keep.unch hu2 (by gn)).perm _ _ (hfn _ (by simp [fnsG]))) (by gn) (by gn) ?_
  intro m3 hMm3 hNn3 hu3 hg3
  have A3 := fam (G' := [E.m, E.n]) A2 hu3 (fun z h => .inr (by rcases h with rfl | rfl <;> simp))
  have B3 := fam (G' := [E.m, E.n]) B2 hu3 (fun z h => .inr (by rcases h with rfl | rfl <;> simp))
  have hv13 : ∀ z, Mem.valid_block m1 z → Mem.valid_block m3 z := fun z h => hg3 _ (hg2 _ h)
  -- the nine allocations
  have hag : Alloc.DynD.globals (allocDsG M n) = [E.nautyDefltworkSz, E.nautyDefltwork, E.nautyFixedptsSz,
      E.nautyFixedpts, E.nautyActiveSz, E.nautyActive, E.nautyWorkpermSz, E.nautyWorkperm,
      E.nautyFirstlabSz, E.nautyFirstlab, E.nautyCanonlabSz, E.nautyCanonlab, E.nautyFirstcodeSz,
      E.nautyFirstcode, E.nautyCanoncodeSz, E.nautyCanoncode, E.nautyFirsttcSz, E.nautyFirsttc] := rfl
  refine wp_tAllocG (M := M) (n := n) hMm3 hNn3 hM0 hn0 hn6 hMl' ?_ ?_
  · intro d hd b
    simp only [allocDsG, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hI.nauty.nautyDefltwork _ b).keep A3 (by gn) (by gn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyFixedpts _ b).keep A3 (by gn) (by gn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyActive _ b).keep A3 (by gn) (by gn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyWorkperm _ b).keep A3 (by gn) (by gn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyFirstlab _ b).keep A3 (by gn) (by gn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyCanonlab _ b).keep A3 (by gn) (by gn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyFirstcode _ b).keep A3 (by gn) (by gn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyCanoncode _ b).keep A3 (by gn) (by gn) (fun h => absurd h (Nat.lt_irrefl 0))
    · exact (hI.nauty.nautyFirsttc _ b).keep A3 (by gn) (by gn) (fun h => absurd h (Nat.lt_irrefl 0))
  intro le4 m4 cb hcb hdist hu4 hg4 hle4
  rw [hag] at hu4
  have A4 := fam (G' := [E.nautyDefltworkSz, E.nautyDefltwork, E.nautyFixedptsSz,
      E.nautyFixedpts, E.nautyActiveSz, E.nautyActive, E.nautyWorkpermSz, E.nautyWorkperm,
      E.nautyFirstlabSz, E.nautyFirstlab, E.nautyCanonlabSz, E.nautyCanonlab, E.nautyFirstcodeSz,
      E.nautyFirstcode, E.nautyCanoncodeSz, E.nautyCanoncode, E.nautyFirsttcSz, E.nautyFirsttc])
    A3 hu4 (fun z h => h.elim .inr fun h => .inl fun hv => h (hv13 _ (hvO1 _ hv)))
  have B4 := fam (G' := [E.nautyDefltworkSz, E.nautyDefltwork, E.nautyFixedptsSz,
      E.nautyFixedpts, E.nautyActiveSz, E.nautyActive, E.nautyWorkpermSz, E.nautyWorkperm,
      E.nautyFirstlabSz, E.nautyFirstlab, E.nautyCanonlabSz, E.nautyCanonlab, E.nautyFirstcodeSz,
      E.nautyFirstcode, E.nautyCanoncodeSz, E.nautyCanoncode, E.nautyFirsttcSz, E.nautyFirsttc])
    B3 hu4 (fun z h => h.elim .inr fun h => .inl fun hv => h (hv13 _ hv))
  have F3 : Unch m3 m4 (fun z => ¬ Mem.valid_block m1 z ∨ z ∈ [E.nautyDefltworkSz, E.nautyDefltwork,
      E.nautyFixedptsSz, E.nautyFixedpts, E.nautyActiveSz, E.nautyActive, E.nautyWorkpermSz,
      E.nautyWorkperm, E.nautyFirstlabSz, E.nautyFirstlab, E.nautyCanonlabSz, E.nautyCanonlab,
      E.nautyFirstcodeSz, E.nautyFirstcode, E.nautyCanoncodeSz, E.nautyCanoncode, E.nautyFirsttcSz,
      E.nautyFirsttc]) := hu4.mono fun z h => h.elim .inr fun h => .inl fun hv => h (hv13 _ hv)
  obtain ⟨d0, c0', f0, z0⟩ := hcb 0 (by simp [allocDsG])
  obtain ⟨d1, c1, f1, z1⟩ := hcb 1 (by simp [allocDsG])
  obtain ⟨d2, c2, f2, z2⟩ := hcb 2 (by simp [allocDsG])
  obtain ⟨d3, c3, f3, z3⟩ := hcb 3 (by simp [allocDsG])
  obtain ⟨d4, c4, f4, z4⟩ := hcb 4 (by simp [allocDsG])
  obtain ⟨d5, c5, f5, z5⟩ := hcb 5 (by simp [allocDsG])
  obtain ⟨d6, c6, f6, z6⟩ := hcb 6 (by simp [allocDsG])
  obtain ⟨d7, c7, f7, z7⟩ := hcb 7 (by simp [allocDsG])
  obtain ⟨d8, c8, f8, z8⟩ := hcb 8 (by simp [allocDsG])
  simp only [allocDsG, List.getElem_cons_zero, List.getElem_cons_succ] at d0 c0' z0 d1 c1 z1 d2 c2 z2 d3 c3 z3 d4 c4 z4 d5 c5 z5 d6 c6 z6 d7 c7 z7 d8 c8 z8
  have hfA : ∀ i < 9, ¬ Mem.valid_block m3 (cb i).2 := fun i hi =>
    (hcb i (by simpa [allocDsG] using hi)).2.2.1
  have p0 : 0 < (cb 0).1 := by omega
  have p1 : 0 < (cb 1).1 := by omega
  have p2 : 0 < (cb 2).1 := by omega
  have p3 : 0 < (cb 3).1 := by omega
  have p4 : 0 < (cb 4).1 := by omega
  have p5 : 0 < (cb 5).1 := by omega
  have p6 : 0 < (cb 6).1 := by omega
  have p7 : 0 < (cb 7).1 := by omega
  have p8 : 0 < (cb 8).1 := by omega
  have hvC : ∀ x ∈ [(cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2,
      (cb 7).2, (cb 8).2], Mem.valid_block m4 x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d0.mal p0).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d1.mal p1).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d2.mal p2).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d3.mal p3).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d4.mal p4).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d5.mal p5).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d6.mal p6).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d7.mal p7).perm 0 (by decide) (by omega))
    · exact Mem.perm_valid_block _ _ (zOfInt 0) .Cur .Freeable ((d8.mal p8).perm 0 (by decide) (by omega))
  -- the caller's and the allocated blocks
  have hv14 : ∀ z, Mem.valid_block m1 z → Mem.valid_block m4 z := fun z h => hg4 _ (hv13 _ h)
  have hvO4 : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m4 z := fun z h => hv14 _ (hvO1 _ h)
  have hLl : [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2,
      (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2] = [bg, bl, bp, bo, bst, bc, bD, bI] ++
      [(cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2] := rfl
  have hC3 : ∀ x ∈ [(cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2,
      (cb 7).2, (cb 8).2], ¬ Mem.valid_block m3 x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact f0 | exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact f6 | exact f7 | exact f8
  have hNew' := hNew
  have hNew : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2,
      (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2], ¬ Mem.valid_block m₀ x := by
    intro x hx
    rw [hLl, List.mem_append] at hx
    rcases hx with h | h
    · exact hNew' x h
    · exact fun hv => hC3 x h (hv13 _ (hvO1 _ hv))
  have hvA4 : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2,
      (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2], Mem.valid_block m4 x := by
    intro x hx
    rw [hLl, List.mem_append] at hx
    rcases hx with h | h
    · exact hv14 _ (hvA1 x h)
    · exact hvC x h
  have hP' := hP
  have hP : [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2,
      (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2].Pairwise (· ≠ ·) := by
    rw [hLl, List.pairwise_append]
    refine ⟨hP', ?_, ?_⟩
    · have : [(cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2,
          (cb 8).2] = (List.range 9).map fun i => (cb i).2 := rfl
      rw [this, List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj hij => ?_
      exact hdist i j hij (by simpa [allocDsG] using List.mem_range.1 hj)
    · intro x hx y hy he
      exact hC3 y hy (he ▸ hv13 _ (hvA1 x hx))
  have hAE : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2,
      (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2], ∀ z ∈ E.blocks, x ≠ z :=
    fun x hx z hz => ne_of_valid (hNew x hx) (hI.envValid z hz)
  have hAX : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2,
      (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2], ∀ y ∈ [bopt, bout, bua, bdg], x ≠ y :=
    fun x hx y hy => ne_of_valid (hNew x hx) (hI.extValid y hy)
  have hAg : ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI, (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2,
      (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2], x ∉ D.globs :=
    fun x hx hg => hNew x hx (hI.globsValid x hg)
  have hRA : ∀ b ∈ fnsG D.toDispatchRep bout bua, ∀ x ∈ [bg, bl, bp, bo, bst, bc, bD, bI,
      (cb 0).2, (cb 1).2, (cb 2).2, (cb 3).2, (cb 4).2, (cb 5).2, (cb 6).2, (cb 7).2, (cb 8).2],
      b ≠ x :=
    fun b hb x hx he => hNew x hx (he ▸ Mem.perm_valid_block _ _ _ _ _ (hI.fns b hb).perm)
  -- the target-cell list
  have hL4 : ∀ x ∈ pars, PTree.get x le4 = PTree.get x nT := fun x hx => by
    rw [hle4 x (by
      intro d hd
      simp only [allocDsG, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by rintro rfl; revert hx; decide, by rintro rfl; revert hx; decide⟩), hL3 x hx]
  have F2 : Unch m2 m4 (fun z => ¬ Mem.valid_block m1 z ∨ z ∈ [E.m, E.n] ++ [E.nautyDefltworkSz,
      E.nautyDefltwork, E.nautyFixedptsSz, E.nautyFixedpts, E.nautyActiveSz, E.nautyActive,
      E.nautyWorkpermSz, E.nautyWorkperm, E.nautyFirstlabSz, E.nautyFirstlab, E.nautyCanonlabSz,
      E.nautyCanonlab, E.nautyFirstcodeSz, E.nautyFirstcode, E.nautyCanoncodeSz, E.nautyCanoncode,
      E.nautyFirsttcSz, E.nautyFirsttc]) :=
    fam (hu3.mono fun z h => .inr (by rcases h with rfl | rfl <;> simp)) F3 (fun z h => h)
  refine wp_tTc (M := M) (hMm3.unch F3 (by gn)) hM0 (by omega)
    (hI.nauty.allocM.unch A4 (by gn)) (hI.nauty.tcnode0.unch A4 (by gn)) ?_
  intro le5 m5 hA5 hT5 hu5 hg5 hle5
  have hp5 : ∀ z, (z = E.allocM ∨ z = E.tcnode0) → False ∨ z ∈ [E.allocM, E.tcnode0] :=
    fun z h => .inr (by rcases h with rfl | rfl <;> simp)
  have A5 := fam A4 hu5 (fun z h => (hp5 z h).elim False.elim .inr)
  have B5 := fam B4 hu5 (fun z h => (hp5 z h).elim False.elim .inr)
  have F2 := fam F2 hu5 (fun z h => (hp5 z h).elim False.elim .inr)
  have F3 := fam F3 hu5 (fun z h => (hp5 z h).elim False.elim .inr)
  have F4 : Unch m4 m5 (fun z => ¬ Mem.valid_block m4 z ∨ z ∈ [E.allocM, E.tcnode0]) :=
    hu5.mono fun z h => (hp5 z h).elim False.elim .inr
  have hL5 : ∀ x ∈ pars, PTree.get x le5 = PTree.get x nT := fun x hx => by
    rw [hle5 x (by rintro rfl; revert hx; decide), hL4 x hx]
  -- the option copies
  have hW6 : ∀ x ∈ optTargetsG, Mem.valid_access m5 x.1 x.2 (zOfInt 0) .Writable := by
    intro x hx
    simp only [optTargetsG, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h
    all_goals first
      | (refine A5.access _ _ _ _ (by gn) (hI.nauty.ints0 _ ?_).writable; simp [ints0G]; done)
      | (refine A5.access _ _ _ _ (by gn) (hI.nauty.ptrs0 _ ?_).writable; simp [ptrs0G]; done)
  refine wp_tOptsG (bo := bo) (bst := bst) (bc := bc)
    (by rw [hL5 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL5 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL5 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL5 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (hoE.unch B5 (by gn))
    (by
      intro x hx
      simp only [optTargetsG, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> gn)
    hW6 ((Keep.unch B5 (by gn)).perm _ _ (hfn bout (by simp [fnsG])))
    ((Keep.unch B5 (by gn)).perm _ _ ((Keep.unch hu1 (fun h => h (hfresh bc (by simp)).2)).perm _ _
      hbcp)) ?_
  intro le6 m6 hF6 hu6 hg6 hle6
  have A6 := fam (G' := optTargetsG.map Prod.snd) A5 hu6 (fun z h => .inr h)
  have B6 := fam (G' := optTargetsG.map Prod.snd) B5 hu6 (fun z h => .inr h)
  have F2 := fam (G' := optTargetsG.map Prod.snd) F2 hu6 (fun z h => .inr h)
  have F3 := fam (G' := optTargetsG.map Prod.snd) F3 hu6 (fun z h => .inr h)
  have F4 := fam (G' := optTargetsG.map Prod.snd) F4 hu6 (fun z h => .inr h)
  have F5 : Unch m5 m6 (fun z => ¬ Mem.valid_block m4 z ∨ z ∈ optTargetsG.map Prod.snd) :=
    hu6.mono fun z h => .inr h
  have hL6 : ∀ x ∈ pars, PTree.get x le6 = PTree.get x nT := fun x hx => by
    rw [hle6 x (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide)
      (by rintro rfl; revert hx; decide), hL5 x hx]
  -- `ptn` and `active`
  have hA6 : Mem.load .Mint64 m6 E.nautyActive (zOfInt 0) = some (.Vptr (cb 2).2 Ptrofs.zero) := by
    rw [F4.load _ _ _ (by gn)]; exact d2.ptr p2
  have haw6 := (arr_of_dyn d2 z2 p2 .Mint64 rfl rfl _ rfl _ c2).unch F4 (by gn)
  refine wp_tPtnG (ends := ends) hsort hlt hlast hn0 hn6 hnM hM0 hMl'
    (by rw [hL6 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (hoE.unch B6 (by gn))
    (by rw [hL6 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    (by rw [hL6 _ (by decide)]; simp (config := {decide := true}) only [nT, nTempsG, temps_gso, temps_gss])
    ((hptn.unch hu1 (fun h => h (hfresh bp (by simp)).2)).unch B6 (by gn))
    (hNn3.unch F3 (by gn)) (hMm3.unch F3 (by gn)) hA6 haw6
    (hI.nauty.tables.nautyBit.unch A6 (by gn))
    (by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨by gn, by gn⟩)
    (by gn) ?_
  intro le7 m7 harr7 hnc7 hact7 hk7 hu7 hg7 hle7
  have hp7 : ∀ z, (z = bp ∨ z = (cb 2).2) → False ∨ z ∈ [bp, (cb 2).2] :=
    fun z h => .inr (by rcases h with rfl | rfl <;> simp)
  have A7 := fam A6 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have B7 := fam B6 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have F2 := fam F2 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have F3 := fam F3 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have F4 := fam F4 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have F5 := fam F5 hu7 (fun z h => (hp7 z h).elim False.elim .inr)
  have F6 : Unch m6 m7 (fun z => ¬ Mem.valid_block m4 z ∨ z ∈ [bp, (cb 2).2]) :=
    hu7.mono fun z h => (hp7 z h).elim False.elim .inr
  have hL7 : ∀ x ∈ pars, PTree.get x le7 = PTree.get x nT := fun x hx => by
    rw [hle7 x (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide)
      (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide), hL6 x hx]
  have hv47 : ∀ z, Mem.valid_block m4 z → Mem.valid_block m7 z := fun z h => hg7 _ (hg6 _ (hg5 _ h))
  -- the procedures' state up to `init`
  have hW1 : D.Work m1 ∧ ∀ z, D.IsWork m1 z → D.IsWork mE z :=
    D.work_unch hWk hu1 (fun z hz h => h (D.globs_valid hWk z (D.wglobs_sub z hz)))
      (fun z hz => absurd hz (hnW z)) hg1
  have hTab1 : D.Tables m1 := D.tables_unch hTab hu1 (fun z hz _ h => h (D.globs_valid hWk z hz))
  have hW7 := D.work_unch hW1.1 B7 (fun z hz => by have hzg := D.wglobs_sub z hz; gn)
    (fun z hz => absurd (hW1.2 z hz) (hnW z)) (fun z h => hv47 _ (hv14 _ h))
  have hnW7 : ∀ z, ¬ D.IsWork m7 z := fun z h => hnW z (hW1.2 z (hW7.2 z h))
  have hTab7 := D.tables_unch hTab1 B7 (fun z hzg _ => by gn)
  have hET7 : Dispatch.ETables m7 := hI.nauty.tables.unch A7 (by gn) (by gn) (by gn)
  have hGR7 : D.GraphRep m7 gl bg Ptrofs.zero G M :=
    D.graph_unch (D.graph_unch hgr hu1 (fun z hz h => h (hgB z hz).2)) B7
      (fun z hzG => by gn)
  have hCP7 : D.CanonPre m7 bc Ptrofs.zero M n :=
    hL.pre_unch (hL.pre_unch hcpre hu1 (fun h => h (hfresh bc (by simp)).2)) B7 (by gn)
  sorry

end Generic

end NautyVerified.Proofs.Top
