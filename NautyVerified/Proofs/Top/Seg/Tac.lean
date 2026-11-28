import NautyVerified.Proofs.Top.Seg.Bundles

/-!
# Side goals of `nauty()`'s segments

The frame side goals of the segments are disequalities of blocks, list
memberships, validity of a block in a later memory, and frames composed along
a chain of steps. `tgn` normalises a goal (`¬ (A ∨ B)`, `z ∉ L`, `∧`) and
closes each part with the one closer its shape calls for:

- `top_ne` for `a ≠ b`: it classifies both sides as a block of the
  `NautyEnv` (`E.x`), an entry of `topNew` (the caller's blocks, the
  workspace, `initstatus`, the nine allocations; from the `TopBlocks`
  hypothesis in context), an external block (`TopArgs.ext`), or `D`'s
  workspace pair, and applies the lemma for that pair of classes;
- `top_mem` for `x ∈ L` with `x` an entry of the literal `L`;
- `top_valid` for `Mem.valid_block m z`: a path of validity-growth
  hypotheses `∀ z, valid A z → valid B z` from a memory where `z` is valid by
  assumption, by `TopCtx` (globals and external blocks in `m₀`, the caller's
  blocks in `mE`);
- `top_fresh` for `¬ Mem.valid_block m z` with `z` an entry of `topNew`;
- `top_unch` for `Unch A C W`: a path of `Unch` hypotheses from `A` to `C`,
  composed with `Unch.trans_or`, leaving the inclusion of the frames.
-/

namespace NautyVerified.Proofs.Top

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open NautyVerified NautyVerified.Logic NautyVerified.Program
open NautyVerified.Proofs.Search
open NautyVerified.Proofs.Dispatch (Ops DispatchRep DispatchC)
open Hex.GraphIso.Nauty

/-- Two steps compose, their frames joined. -/
theorem Unch.trans_or {m₁ m₂ m₃ : mem} {S T : block → Prop} (h₁ : Unch m₁ m₂ S)
    (h₂ : Unch m₂ m₃ T) : Unch m₁ m₃ (fun z => S z ∨ T z) :=
  (h₁.mono fun _ h => .inl h).trans (h₂.mono fun _ h => .inr h)

/-- Two entries of a pairwise-distinct list, cut around them. -/
theorem pw_split {l l₁ l₂ l₃ : List block} {a b : block} (h : l.Pairwise (· ≠ ·))
    (e : l = l₁ ++ a :: (l₂ ++ b :: l₃)) : a ≠ b := by
  subst e
  have h2 := (List.pairwise_append.1 h).2.1
  exact List.rel_of_pairwise_cons h2 (List.mem_append_right _ (List.mem_cons_self ..))

/-- A block not valid in `m` differs from one valid there. -/
theorem ne_of_valid' {m : mem} {a b : block} (ha : ¬ Mem.valid_block m a)
    (hb : Mem.valid_block m b) : a ≠ b := fun h => ha (h ▸ hb)

namespace Seg

open NautyVerified.Proofs.Alloc (DynAt Keep Zeros)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified.Word NautyVerified.Spec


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

end Seg

section Generic

variable {ge : genv} [E : NautyEnv ge] {O : Ops} {n : Nat}

theorem env_wsP' {D : DispatchC ge O} {z : block} (hz : z ∈ E.blocks) : z ≠ D.wsP :=
  fun h => D.globs_env _ D.wsP_mem (h ▸ hz)

theorem env_wsS' {D : DispatchC ge O} {z : block} (hz : z ∈ E.blocks) : z ≠ D.wsS :=
  fun h => D.globs_env _ D.wsS_mem (h ▸ hz)

theorem env_globs' {D : DispatchC ge O} {z : block} (hz : z ∈ E.blocks) : z ∉ D.globs :=
  fun h => D.globs_env _ h hz

theorem env_wglobs' {D : DispatchC ge O} {z : block} (hz : z ∈ E.blocks) : z ∉ D.wglobs :=
  fun h => D.globs_env _ (D.wglobs_sub _ h) hz

variable [T : TopEnv ge]
variable [P : Generic.Policy (SearchState n (O.Canon n)) n (γ := O.Gr n)]
variable {I : TopIn ge O n} {m₀ mE m1 : mem} {bI : block} {cb : Nat → Nat × block}

theorem TopCtx.ext_env (hC : TopCtx I m₀ mE m1 bI) {x z : block} (hx : x ∈ I.a.ext)
    (hz : z ∈ E.blocks) : x ≠ z := fun h => (hC.init.extEnv x hx).1 (h ▸ hz)

theorem TopCtx.ext_globs (hC : TopCtx I m₀ mE m1 bI) {x : block} (hx : x ∈ I.a.ext) :
    x ∉ I.D.globs := (hC.init.extEnv x hx).2

theorem TopCtx.ext_wsP (hC : TopCtx I m₀ mE m1 bI) {x : block} (hx : x ∈ I.a.ext) :
    x ≠ I.D.wsP := fun h => hC.ext_globs hx (h ▸ I.D.wsP_mem)

theorem TopCtx.ext_wsS (hC : TopCtx I m₀ mE m1 bI) {x : block} (hx : x ∈ I.a.ext) :
    x ≠ I.D.wsS := fun h => hC.ext_globs hx (h ▸ I.D.wsS_mem)

/-- The blocks of the caller, the workspace and `initstatus`: `topNew` before
the allocations. -/
abbrev topNew0 (I : TopIn ge O n) (bI : block) : List block :=
  [I.a.bg, I.a.bl, I.a.bp, I.a.bo, I.a.bst, I.a.bc, I.a.bD, bI]

/-- `topNew0` pairwise distinct and new in `m₀` (`TopBlocks` before the
allocations). -/
structure TopBlocks0 (I : TopIn ge O n) (m₀ : mem) (bI : block) : Prop where
  pw : (topNew0 I bI).Pairwise (· ≠ ·)
  fresh : ∀ x ∈ topNew0 I bI, ¬ Mem.valid_block m₀ x

variable {L : List block}

theorem fresh_ne_env (hf : ∀ x ∈ L, ¬ Mem.valid_block m₀ x) (hC : TopCtx I m₀ mE m1 bI)
    {x z : block} (hx : x ∈ L) (hz : z ∈ E.blocks) : x ≠ z :=
  ne_of_valid' (hf x hx) (hC.init.envValid z hz)

theorem fresh_ne_ext (hf : ∀ x ∈ L, ¬ Mem.valid_block m₀ x) (hC : TopCtx I m₀ mE m1 bI)
    {x y : block} (hx : x ∈ L) (hy : y ∈ I.a.ext) : x ≠ y :=
  ne_of_valid' (hf x hx) (hC.init.extValid y hy)

theorem fresh_notin_globs (hf : ∀ x ∈ L, ¬ Mem.valid_block m₀ x) (hC : TopCtx I m₀ mE m1 bI)
    {x : block} (hx : x ∈ L) : x ∉ I.D.globs :=
  fun h => hf x hx (hC.init.globsValid x h)

theorem fresh_notin_wglobs (hf : ∀ x ∈ L, ¬ Mem.valid_block m₀ x) (hC : TopCtx I m₀ mE m1 bI)
    {x : block} (hx : x ∈ L) : x ∉ I.D.wglobs :=
  fun h => fresh_notin_globs hf hC hx (I.D.wglobs_sub _ h)

theorem fresh_ne_wsP (hf : ∀ x ∈ L, ¬ Mem.valid_block m₀ x) (hC : TopCtx I m₀ mE m1 bI)
    {x : block} (hx : x ∈ L) : x ≠ I.D.wsP :=
  fun h => fresh_notin_globs hf hC hx (h ▸ I.D.wsP_mem)

theorem fresh_ne_wsS (hf : ∀ x ∈ L, ¬ Mem.valid_block m₀ x) (hC : TopCtx I m₀ mE m1 bI)
    {x : block} (hx : x ∈ L) : x ≠ I.D.wsS :=
  fun h => fresh_notin_globs hf hC hx (h ▸ I.D.wsS_mem)

theorem fresh_ne_fn (hf : ∀ x ∈ L, ¬ Mem.valid_block m₀ x) (hC : TopCtx I m₀ mE m1 bI)
    {x b : block} (hx : x ∈ L) (hb : b ∈ fnsG I.D.toDispatchRep I.a.bout I.a.bua) : x ≠ b :=
  ne_of_valid' (hf x hx) (Mem.perm_valid_block _ _ _ _ _ (hC.init.fns b hb).perm)

theorem TopCtx.graph_ne (hC : TopCtx I m₀ mE m1 bI) {z b : block}
    (hz : z ∈ I.D.graphBlocks I.a.gl I.a.bg) (hb : b ∈ [I.a.bl, I.a.bp, I.a.bo, I.a.bst, I.a.bc]) :
    z ≠ b := (List.pairwise_append.1 hC.pw).2.2 z hz b hb

theorem TopCtx.graph_bD (hC : TopCtx I m₀ mE m1 bI) {z : block}
    (hz : z ∈ I.D.graphBlocks I.a.gl I.a.bg) : z ≠ I.a.bD :=
  fun h => hC.bDn (h ▸ List.mem_append_left _ hz)

theorem TopCtx.graph_bI (hC : TopCtx I m₀ mE m1 bI) {z : block}
    (hz : z ∈ I.D.graphBlocks I.a.gl I.a.bg) : z ≠ bI :=
  Ne.symm (ne_of_valid' hC.bIfresh (hC.fresh z (List.mem_append_left _ hz)).2)

theorem TopCtx.graph_cb (hC : TopCtx I m₀ mE m1 bI) {cb : Nat → Nat × block}
    (hB : TopBlocks I m₀ m1 bI cb) {z : block} (hz : z ∈ I.D.graphBlocks I.a.gl I.a.bg) {k : Nat}
    (hk : k < 9) : z ≠ (cb k).2 :=
  Ne.symm (ne_of_valid' (hB.cbFresh k hk) (hC.g1 _ (hC.fresh z (List.mem_append_left _ hz)).2))

theorem TopCtx.fn_env (hC : TopCtx I m₀ mE m1 bI) {b z : block}
    (hb : b ∈ fnsG I.D.toDispatchRep I.a.bout I.a.bua) (hz : z ∈ E.blocks) : b ≠ z :=
  fun h => (hC.init.fns b hb).env (h ▸ hz)

theorem TopCtx.fn_opt (hC : TopCtx I m₀ mE m1 bI) {b : block}
    (hb : b ∈ fnsG I.D.toDispatchRep I.a.bout I.a.bua) : b ≠ I.a.bopt := (hC.init.fns b hb).opt

theorem TopCtx.fn_wsP (hC : TopCtx I m₀ mE m1 bI) {b : block}
    (hb : b ∈ fnsG I.D.toDispatchRep I.a.bout I.a.bua) : b ≠ I.D.wsP := (hC.init.fns b hb).wsP

theorem TopCtx.fn_wsS (hC : TopCtx I m₀ mE m1 bI) {b : block}
    (hb : b ∈ fnsG I.D.toDispatchRep I.a.bout I.a.bua) : b ≠ I.D.wsS := (hC.init.fns b hb).wsS

end Generic

open Lean Meta Elab Tactic

/-- The two sides of a disequality goal `a ≠ b` or `¬ a = b`. -/
def neSides (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← instantiateMVars ty
  if let some (_, a, b) := ty.app3? ``Ne then return some (a, b)
  if let some p := ty.not? then
    if let some (_, a, b) := (← whnfR p).eq? then return some (a, b)
  return none

/-- The index of `x` among the entries of the list literal `l`. -/
def entryIdx (l x : Expr) : MetaM (Option Nat) := do
  let es ← Search.listEntries l
  for i in [0:es.size] do
    if ← isDefEq es[i]! x then return some i
  return none

/-- `List.Mem` of entry `i`, as syntax. -/
def memStx (i : Nat) : TermElabM Term := do
  let mut stx ← `(List.Mem.head _)
  for _ in [0:i] do
    stx ← `(List.Mem.tail _ $stx)
  return stx

/-- The argument of type `TopIn …` among `as`. -/
def topInArg (as : Array Expr) : MetaM (Option Expr) := do
  for a in as do
    if (← whnfR (← inferType a)).isAppOf ``TopIn then return some a
  return none

/-- `e` is the field `f` of a `DispatchRep` applied to arguments (as a projection
function or a primitive projection). -/
def isRepField (e : Expr) (f : Name) : MetaM Bool := do
  match e.getAppFn with
  | .const nm _ => return nm == ``DispatchRep ++ f
  | .proj sn idx _ =>
    return sn == ``DispatchRep && (getStructureFields (← getEnv) sn)[idx]? == some f
  | _ => return false

/-- A local hypothesis whose type is an application of `c`. -/
def findHyp (c : Name) : MetaM (Option Expr) := do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.getAppFn.isConstOf c then return some d.toExpr
  return none

/-- `top_mem`: `x ∈ l` for an entry `x` of the list literal `l`. -/
elab "top_mem" : tactic => withoutRecover <| withMainContext do
  let goal ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  let args := ty.getAppArgs
  unless ty.isAppOf ``Membership.mem && args.size == 5 do throwError "top_mem: not a membership"
  let some i ← entryIdx args[3]! args[4]! | throwError "top_mem: not an entry"
  evalTactic (← `(tactic| exact $(← memStx i)))

/-- The fresh-block hypothesis in context (`TopBlocks`, else `TopBlocks0`) and
its list. -/
def freshList : MetaM (Option (Expr × Expr)) := do
  if let some hB ← findHyp ``TopBlocks then
    let as := (← instantiateMVars (← inferType hB)).getAppArgs
    let some I ← topInArg as | return none
    return some (hB, ← mkAppM ``topNew #[I, as[as.size - 2]!, as[as.size - 1]!])
  if let some hB ← findHyp ``TopBlocks0 then
    let as := (← instantiateMVars (← inferType hB)).getAppArgs
    let some I ← topInArg as | return none
    return some (hB, ← mkAppM ``topNew0 #[I, as[as.size - 1]!])
  return none

/-- `top_fresh`: `¬ Mem.valid_block m z`: by assumption, for an entry of the
fresh list (`m₀`), an allocated block (`TopBlocks.cbFresh`, `m1`), `initstatus`
(`mE`), or a block of the graph's representation (`m₀`). -/
elab "top_fresh" : tactic => withoutRecover <| withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some p := ty.not? | throwError "top_fresh: not a negation"
  let z := p.appArg!
  let mut alts : Array Term := #[]
  if let some (hB, l) ← freshList then
    let hBs ← Term.exprToSyntax hB
    if let some i ← entryIdx l z then alts := alts.push (← `(($hBs).fresh _ $(← memStx i)))
    alts := alts.push (← `(($hBs).cbFresh _ (by decide)))
  if let some hC ← findHyp ``TopCtx then
    let hCs ← Term.exprToSyntax hC
    alts := alts.push (← `(($hCs).bIfresh))
    alts := alts.push (← `((($hCs).fresh _ (List.mem_append_left _ ?_)).1))
    alts := alts.push (← `((($hCs).fresh _ (List.mem_append_right _ ?_)).1))
  let s ← saveState
  try evalTactic (← `(tactic| assumption)); return catch _ => s.restore
  for stx in alts do
    try
      evalTactic (← `(tactic| (refine $stx <;> first | assumption | top_mem); done))
      return
    catch _ => s.restore
  throwError "top_fresh: no freshness fact for {z}"

/-- The validity-growth hypotheses `∀ z, valid A z → valid B z` in context, as
`(proof, A, B)`, with `TopCtx`'s `grow0` and `g1`. -/
def growEdges : MetaM (Array (Expr × Expr × Expr)) := do
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some r ← growOf? d.toExpr t | continue
    out := out.push r
  if let some hC ← findHyp ``TopCtx then
    for f in [``TopCtx.grow0, ``TopCtx.g1] do
      let e ← mkAppM f #[hC]
      if let some r ← growOf? e (← inferType e) then out := out.push r
  return out
where
  growOf? (e t : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
    let .forallE _ _ body _ := t | return none
    let .forallE _ hA hB _ := body | return none
    unless hA.isAppOfArity ``Mem.valid_block 2 && hB.isAppOfArity ``Mem.valid_block 2 do
      return none
    return some (e, hA.appFn!.appArg!, hB.appFn!.appArg!)

/-- `top_valid`: `Mem.valid_block m z` along validity-growth hypotheses. -/
elab "top_valid" : tactic => withoutRecover <| withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOfArity ``Mem.valid_block 2 do throwError "top_valid: not a validity goal"
  let m := ty.appFn!.appArg!
  let z := ty.appArg!
  let edges ← growEdges
  let hC? ← findHyp ``TopCtx
  -- base facts: the validity of `z` in `X`, by assumption or `TopCtx`
  let base (X : Expr) : TacticM (Option Expr) := do
    let want ← mkAppM ``Mem.valid_block #[X, z]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if ← withReducible (isDefEq d.type want) then return some d.toExpr
    let some hC := hC? | return none
    let mv ← mkFreshExprMVar want
    let hCs ← Term.exprToSyntax hC
    let s ← saveState
    try
      let gs ← Tactic.run mv.mvarId! (withoutRecover <| evalTactic (← `(tactic|
        first
          | (refine ($hCs).init.envValid _ ?_ <;> first | assumption | top_mem)
          | (refine ($hCs).init.extValid _ ?_ <;> first | assumption | top_mem)
          | (refine (($hCs).fresh _ ?_).2 <;> first | assumption | top_mem)
          | (refine (($hCs).fresh _ (List.mem_append_left _ ?_)).2 <;> first | assumption | top_mem)
          | (refine (($hCs).fresh _ (List.mem_append_right _ ?_)).2 <;> first | assumption | top_mem)
          | (refine ($hCs).init.globsValid _ ?_ <;> first | assumption | top_mem))))
      if gs.isEmpty then return some (← instantiateMVars mv)
      s.restore
    catch _ => s.restore
    return none
  -- depth-first search backwards from `m`
  let rec go (X : Expr) (fuel : Nat) : TacticM (Option Expr) := do
    if let some p ← base X then return some p
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      for (e, A, B) in edges do
        if ← withReducible (isDefEq B X) then
          if let some p ← go A fuel then
            return some (mkApp2 e z p)
      return none
  let some p ← go m 8 | throwError "top_valid: no path to a validity fact for {z}"
  goal.assign p
  replaceMainGoal []

/-- The classes `top_ne` tells apart. -/
inductive BlkClass where
  | env | new (i : Nat) | ext (i : Nat) | fn (i : Nat) | wsP | wsS | glob (h : Expr) | graph (h : Expr) | other

/-- `top_ne`: `a ≠ b` by the classes of `a` and `b`; for other pairs, a block
fresh in some memory against one valid there, or a hypothesis. -/
elab "top_ne" : tactic => withoutRecover <| withMainContext do
  let goal ← getMainGoal
  let some (a, b) ← neSides (← goal.getType) | throwError "top_ne: goal is not a disequality"
  let fl? ← freshList
  let hC? ← findHyp ``TopCtx
  let lists? : Option (Expr × Expr) ← match hC? with
    | some hC => do
      let t ← instantiateMVars (← inferType hC)
      let some I ← topInArg t.getAppArgs | throwError "top_ne: no TopIn"
      let a ← mkAppM ``TopIn.a #[I]
      let D ← mkAppM ``TopIn.D #[I]
      let R ← mkAppM ``DispatchC.toDispatchRep #[D]
      pure (some (← mkAppM ``TopArgs.ext #[a],
        ← mkAppM ``fnsG #[R, ← mkAppM ``TopArgs.bout #[a], ← mkAppM ``TopArgs.bua #[a]]))
    | none => pure none
  let classify (x : Expr) : MetaM BlkClass := do
    let x ← instantiateMVars x
    if let .const nm _ := x.getAppFn then
      if (`NautyVerified.Program.NautyEnv).isPrefixOf nm && x.getAppNumArgs == 2 then
        return .env
      if nm == ``DispatchRep.wsP then return .wsP
      if nm == ``DispatchRep.wsS then return .wsS
    if let .proj sn idx _ := x then
      if sn == ``DispatchRep then
        let fs := getStructureFields (← getEnv) sn
        if fs[idx]? == some `wsP then return .wsP
        if fs[idx]? == some `wsS then return .wsS
    if let some (_, l) := fl? then
      if let some i ← entryIdx l x then return .new i
    if let some (le, lf) := lists? then
      if let some i ← entryIdx le x then return .ext i
      if let some i ← entryIdx lf x then return .fn i
    -- a block with a hypothesis `x ∈ D.globs`
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``Membership.mem 5 then
        let l := t.getAppArgs[3]!
        if ← isRepField l `globs then
          if ← isDefEq t.getAppArgs[4]! x then return .glob d.toExpr
        if ← isRepField l `graphBlocks then
          if ← isDefEq t.getAppArgs[4]! x then return .graph d.toExpr
    return .other
  let ca ← classify a
  let cb' ← classify b
  let hBs : TermElabM Term := do Term.exprToSyntax fl?.get!.1
  let hCs : TermElabM Term := do Term.exprToSyntax hC?.get!
  let pwNe (h : Term) (l : Expr) (i j : Nat) : TacticM Unit := do
    let ls ← Term.exprToSyntax l
    let (i, j, sym) := if i < j then (i, j, false) else (j, i, true)
    if i == j then throwError "top_ne: both sides are the same entry"
    let core ← `(pw_split $h (l₁ := List.take $(Syntax.mkNumLit (toString i)) $ls)
      (l₂ := List.take $(Syntax.mkNumLit (toString (j - i - 1)))
        (List.drop $(Syntax.mkNumLit (toString (i + 1))) $ls))
      (l₃ := List.drop $(Syntax.mkNumLit (toString (j + 1))) $ls) rfl)
    if sym then evalTactic (← `(tactic| exact Ne.symm $core))
    else evalTactic (← `(tactic| exact $core))
  -- `one` closes `x ≠ y` for the ordered pair of classes (`symm`: the goal is `y ≠ x`).
  let one (c d : BlkClass) (symm : Bool) : TacticM Bool := do
    let fin (stx : Term) : TacticM Bool := do
      let stx ← if symm then `(Ne.symm $stx) else pure stx
      let s ← saveState
      try
        evalTactic (← `(tactic| (refine $stx <;> first | assumption | top_mem); done))
        return true
      catch _ => s.restore; return false
    match c, d with
    | .env, .env =>
      let (x, y) := if symm then (b, a) else (a, b)
      let x ← instantiateMVars x
      let dist ← mkAppOptM ``NautyEnv.distinct #[none, x.getAppArgs[1]!]
      let l := (← whnf (← inferType dist)).appArg!
      let some i ← entryIdx l x | return false
      let some j ← entryIdx l y | return false
      pwNe (← Term.exprToSyntax dist) l i j; return true
    | .new i, .new j =>
      pwNe (← `(($(← hBs)).pw)) fl?.get!.2 (if symm then j else i) (if symm then i else j); return true
    | .ext i, .ext j =>
      pwNe (← `(($(← hCs)).init.ext)) lists?.get!.1 (if symm then j else i) (if symm then i else j); return true
    | .new i, .env => fin (← `(fresh_ne_env ($(← hBs)).fresh $(← hCs) $(← memStx i) ?_))
    | .new i, .ext j =>
      fin (← `(fresh_ne_ext ($(← hBs)).fresh $(← hCs) $(← memStx i) $(← memStx j)))
    | .new i, .fn j =>
      fin (← `(fresh_ne_fn ($(← hBs)).fresh $(← hCs) $(← memStx i) $(← memStx j)))
    | .new i, .wsP => fin (← `(fresh_ne_wsP ($(← hBs)).fresh $(← hCs) $(← memStx i)))
    | .new i, .wsS => fin (← `(fresh_ne_wsS ($(← hBs)).fresh $(← hCs) $(← memStx i)))
    | .ext i, .env => fin (← `(TopCtx.ext_env $(← hCs) $(← memStx i) ?_))
    | .ext i, .wsP => fin (← `(TopCtx.ext_wsP $(← hCs) $(← memStx i)))
    | .ext i, .wsS => fin (← `(TopCtx.ext_wsS $(← hCs) $(← memStx i)))
    | .fn i, .env => fin (← `(TopCtx.fn_env $(← hCs) $(← memStx i) ?_))
    | .fn i, .ext 0 => fin (← `(TopCtx.fn_opt $(← hCs) $(← memStx i)))
    | .fn i, .wsP => fin (← `(TopCtx.fn_wsP $(← hCs) $(← memStx i)))
    | .fn i, .wsS => fin (← `(TopCtx.fn_wsS $(← hCs) $(← memStx i)))
    | .glob h, .env =>
      fin (← `(fun he => env_globs' ?_ (he ▸ $(← Term.exprToSyntax h))))
    | .glob h, .new i =>
      fin (← `(fun he => fresh_notin_globs ($(← hBs)).fresh $(← hCs) $(← memStx i)
        (he ▸ $(← Term.exprToSyntax h))))
    | .glob h, .ext i =>
      fin (← `(fun he => TopCtx.ext_globs $(← hCs) $(← memStx i) (he ▸ $(← Term.exprToSyntax h))))
    | .graph h, .new i =>
      let hs ← Term.exprToSyntax h
      if 1 ≤ i ∧ i ≤ 5 then fin (← `(TopCtx.graph_ne $(← hCs) $hs $(← memStx (i - 1))))
      else if i == 6 then fin (← `(TopCtx.graph_bD $(← hCs) $hs))
      else if i == 7 then fin (← `(TopCtx.graph_bI $(← hCs) $hs))
      else if i ≥ 8 then
        fin (← `(TopCtx.graph_cb $(← hCs) $(← hBs) $hs (k := $(Syntax.mkNumLit (toString (i - 8))))
          (by decide)))
      else return false
    | .env, .wsP => fin (← `(env_wsP' ?_))
    | .env, .wsS => fin (← `(env_wsS' ?_))
    | _, _ => return false
  if ← one ca cb' false then return
  match ca, cb' with
  | .env, .env | .new _, .new _ | .ext _, .ext _ => pure ()
  | _, _ => if ← one cb' ca true then return
  -- otherwise: fresh in some memory against valid there, or a hypothesis
  let leftOld := match ca with
    | .env | .ext _ | .fn _ | .wsP | .wsS => true
    | _ => false
  if leftOld then
    evalTactic (← `(tactic|
      first
        | assumption
        | (apply Ne.symm; assumption)
        | (apply Ne.symm; apply ne_of_valid'; top_fresh; top_valid)))
  else
    evalTactic (← `(tactic|
      first
        | assumption
        | (apply Ne.symm; assumption)
        | (apply ne_of_valid'; top_fresh; top_valid)
        | (apply Ne.symm; apply ne_of_valid'; top_fresh; top_valid)))

/-- `top_unch`: `Unch A C W` from a path of `Unch` hypotheses from `A` to `C`,
leaving the inclusion of the joined frames in `W` (closed when trivial). -/
elab "top_unch" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOfArity ``Unch 3 do throwError "top_unch: not an Unch goal"
  let A := ty.getAppArgs[0]!
  let C := ty.getAppArgs[1]!
  let mut hs : Array (Expr × Expr × Expr) := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Unch 3 then hs := hs.push (d.toExpr, t.getAppArgs[0]!, t.getAppArgs[1]!)
  let rec go (X : Expr) (fuel : Nat) : MetaM (Option Expr) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      for (h, X', Y) in hs do
        if ← withReducible (isDefEq X' X) then
          if ← withReducible (isDefEq Y C) then return some h
          if let some r ← go Y fuel then return some (← mkAppM ``Unch.trans_or #[h, r])
      return none
  let some p ← go A 12 | throwError "top_unch: no path of Unch hypotheses"
  let ps ← Term.exprToSyntax p
  evalTactic (← `(tactic| refine Unch.mono $ps ?_))
  evalTactic (← `(tactic| try exact fun _ h => h))

/-- One normalised side goal, by its shape. -/
elab "top_one" : tactic => withoutRecover <| withMainContext do
  let goal ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  if (← neSides ty).isSome then evalTactic (← `(tactic| top_ne)); return
  if ty.isAppOfArity ``Mem.valid_block 2 then evalTactic (← `(tactic| top_valid)); return
  if ty.isAppOf ``Membership.mem then evalTactic (← `(tactic| first | assumption | top_mem)); return
  if ty.isAppOfArity ``Unch 3 then evalTactic (← `(tactic| top_unch)); return
  if let some p := ty.not? then
    if p.isAppOfArity ``Mem.valid_block 2 then evalTactic (← `(tactic| top_fresh)); return
    if p.isAppOf ``Membership.mem then
      -- a block outside an opaque list of `D`
      evalTactic (← `(tactic|
        first
          | assumption
          | (refine fresh_notin_wglobs (TopBlocks.fresh ?_) ?_ ?_ <;> first | assumption | top_mem)
          | (refine fresh_notin_globs (TopBlocks.fresh ?_) ?_ ?_ <;> first | assumption | top_mem)
          | (refine fresh_notin_wglobs (TopBlocks0.fresh ?_) ?_ ?_ <;> first | assumption | top_mem)
          | (refine fresh_notin_globs (TopBlocks0.fresh ?_) ?_ ?_ <;> first | assumption | top_mem)
          | (refine env_wglobs' ?_ <;> first | assumption | top_mem)
          | (refine env_globs' ?_ <;> first | assumption | top_mem)
          | (refine TopCtx.ext_globs ?_ ?_ <;> first | assumption | top_mem)
          | (refine fun h => TopCtx.ext_globs ?_ ?_ (DispatchRep.wglobs_sub _ _ h) <;>
              first | assumption | top_mem)))
      return
  evalTactic (← `(tactic| assumption))

/-- `tgn`: a frame side goal, normalised (`¬ (A ∨ B)`, `z ∉ L` and `∧` split), each
part closed by `top_one`. -/
macro "tgn" : tactic => `(tactic| (
  (try simp only [_root_.not_or, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    false_or, Classical.not_not, List.not_mem_nil, not_false_eq_true, and_true, true_and,
    List.map_cons, List.map_nil, List.nil_append, List.append_nil, ne_eq, writesA, writesB,
    optTargetsG]) <;>
  (repeat' apply And.intro) <;> top_one))

end NautyVerified.Proofs.Top
