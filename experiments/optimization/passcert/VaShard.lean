import NautyVerified.Build.DenseRTL
import NautyVerified.Build.KernelRun
import NautyVerified.Build.BackendToExpr

/-!
# Milestone 1 of the pass certificates: sharded value-analysis replay

CompCert4Lean's value analysis (`ValueAnalysis.analyze`) is a Kildall fixpoint:
`PrimIter.iterate (Dataflow_Solver.step code successors transfer') start`. This
file replays it for one function of `denseRTL.renumbered` in shards of `K` solver
steps. Each shard is a separate `kernel_run` of CompCert4Lean's own `step`:

  `shard r_i = .inr r_{i+1}`  (and `.inl result` for the last one),

where the `r_i` are solver states recorded by a native run, emitted as terms.

A state is projected to its `aval` tree and its worklist. The `visited` field is
a ghost `positive → Prop` that `step` only ever extends, so `mk` fills it with
`fun _ => True`; `step_proj` (below) shows that the projection of a step does
not depend on it. That lemma is what lets the shards compose.

Run: `VA_FN=<global> VA_K=<steps> lake env lean experiments/optimization/passcert/VaShard.lean`.
It prints, per shard, the kernel time and the process's resident and peak memory.
-/

open Lean Elab Command Meta CompCert4Lean Backend Common.AST Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Prototype NautyVerified.Build.KernelRun
open CompCert4Lean.Backend.ValueDomain CompCert4Lean.Backend.Kildall CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Heaps

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

namespace VaShard

/-! ## Reifying solver states -/

deriving instance ToExpr for aptr
deriving instance ToExpr for aval
deriving instance ToExpr for acontent
deriving instance ToExpr for ablock
deriving instance ToExpr for amem
deriving instance ToExpr for AE.t'
instance : ToExpr aenv := inferInstanceAs (ToExpr AE.t')
deriving instance ToExpr for VA.t'
instance : ToExpr romem := inferInstanceAs (ToExpr (PTree.tree ablock))

/-- A decision procedure for `E.lt`, from `E.compare`. -/
def ltDec (E : CompCert4Lean.Lib.Heaps.OrderedType) (x y : E.t) : Decidable (E.lt x y) :=
  match E.compare x y with
  | .LT h => isTrue h
  | .EQ h => isFalse fun hl => E.lt_not_eq x y hl h
  | .GT h => isFalse fun hl => E.lt_not_eq x x (E.lt_trans x y x hl h) (E.eq_refl x)

def ltHeapDec (E : CompCert4Lean.Lib.Heaps.OrderedType) (x : E.t) : (h : SplayHeapSet.R.heap E) →
    Decidable (SplayHeapSet.R.lt_heap E h x)
  | .Empty => isTrue trivial
  | .Node a y b =>
    have := ltHeapDec E x a
    have := ltDec E y x
    have := ltHeapDec E x b
    decidable_of_iff (SplayHeapSet.R.lt_heap E a x ∧ E.lt y x ∧ SplayHeapSet.R.lt_heap E b x)
      Iff.rfl

def gtHeapDec (E : CompCert4Lean.Lib.Heaps.OrderedType) (x : E.t) : (h : SplayHeapSet.R.heap E) →
    Decidable (SplayHeapSet.R.gt_heap E h x)
  | .Empty => isTrue trivial
  | .Node a y b =>
    have := gtHeapDec E x a
    have := ltDec E x y
    have := gtHeapDec E x b
    decidable_of_iff (SplayHeapSet.R.gt_heap E a x ∧ E.lt x y ∧ SplayHeapSet.R.gt_heap E b x)
      Iff.rfl

/-- `bst` is decidable, so an emitted worklist's invariant is `of_decide_eq_true rfl`. -/
def bstDec (E : CompCert4Lean.Lib.Heaps.OrderedType) : (h : SplayHeapSet.R.heap E) → Decidable (SplayHeapSet.R.bst E h)
  | .Empty => isTrue trivial
  | .Node a x b =>
    have := bstDec E a
    have := bstDec E b
    have := ltHeapDec E x a
    have := gtHeapDec E x b
    decidable_of_iff (SplayHeapSet.R.bst E a ∧ SplayHeapSet.R.bst E b ∧
      SplayHeapSet.R.lt_heap E a x ∧ SplayHeapSet.R.gt_heap E b x) Iff.rfl

/-! ## The solver, projected -/

def cfgT : Config.CompilerConfig := Config.pinnedLinuxX86_64 false 2 false true true true false

abbrev St := ValueAnalysis.DS.state cfgT
abbrev Res := PMap.t VA.t

/-- A solver state without its ghost `visited` set. -/
structure Raw where
  aval : PTree.t VA.t
  wl : PHeap.t

instance : Inhabited Raw := ⟨⟨PTree.empty _, PHeap.empty⟩⟩
instance : ToExpr Res := inferInstanceAs (ToExpr (VA.t × PTree.t VA.t))

def proj (s : St) : Raw := ⟨s.aval, s.worklist⟩
def mk (r : Raw) : St := { aval := r.aval, worklist := r.wl, visited := fun _ => True }

/-- The solver step of `ValueAnalysis.analyze` for `f`, with the last uses `lu`
and read-only memory `rm` given. -/
def stepF (f : RTL.function) (lu : PTree.t (List Registers.reg)) (rm : romem) :
    St → Sum Res St :=
  Dataflow_Solver.step f.fn_code RTL.successors_instr
    (fun pc before => ValueAnalysis.transfer' cfgT f lu rm pc before)

def stepN (step : St → Sum Res St) : Nat → St → Sum Res St
  | 0, s => .inr s
  | k + 1, s => match step s with
    | .inl r => .inl r
    | .inr s' => stepN step k s'

def shard (f : RTL.function) (lu : PTree.t (List Registers.reg)) (rm : romem) (k : Nat)
    (r : Raw) : Sum Res Raw :=
  match stepN (stepF f lu rm) k (mk r) with
  | .inl x => .inl x
  | .inr s => .inr (proj s)

/-! ## `step` does not read `visited` -/

theorem propagate_succ_proj {LAT : SemiLattice} {NS : NodeSetOps}
    (s s' : Dataflow_Solver.state LAT NS) (h1 : s.aval = s'.aval) (h2 : s.worklist = s'.worklist)
    (out : LAT.t) (n : positive) :
    (Dataflow_Solver.propagate_succ s out n).aval = (Dataflow_Solver.propagate_succ s' out n).aval ∧
    (Dataflow_Solver.propagate_succ s out n).worklist =
      (Dataflow_Solver.propagate_succ s' out n).worklist := by
  obtain ⟨a, w, v⟩ := s
  obtain ⟨a', w', v'⟩ := s'
  simp only at h1 h2
  subst h1 h2
  unfold Dataflow_Solver.propagate_succ
  dsimp only
  cases PTree.get n a with
  | none => exact ⟨rfl, rfl⟩
  | some o =>
    dsimp only
    by_cases hb : LAT.beq o (LAT.lub o out) = true
    · simp [hb]
    · simp [hb]

theorem propagate_succ_list_proj {LAT : SemiLattice} {NS : NodeSetOps} (out : LAT.t) :
    ∀ (l : List positive) (s s' : Dataflow_Solver.state LAT NS), s.aval = s'.aval →
    s.worklist = s'.worklist →
    (Dataflow_Solver.propagate_succ_list s out l).aval =
      (Dataflow_Solver.propagate_succ_list s' out l).aval ∧
    (Dataflow_Solver.propagate_succ_list s out l).worklist =
      (Dataflow_Solver.propagate_succ_list s' out l).worklist
  | [], s, s', h1, h2 => ⟨h1, h2⟩
  | n :: l, s, s', h1, h2 => by
    have := propagate_succ_proj s s' h1 h2 out n
    exact propagate_succ_list_proj out l _ _ this.1 this.2

/-- One step's result, projected, depends only on the projected state. -/
theorem step_proj {A : Type} {LAT : SemiLattice} {NS : NodeSetOps} (code : PTree.t A)
    (succ : A → List positive) (transf : positive → LAT.t → LAT.t)
    (s s' : Dataflow_Solver.state LAT NS) (h1 : s.aval = s'.aval) (h2 : s.worklist = s'.worklist) :
    (match Dataflow_Solver.step code succ transf s with
      | .inl r => Sum.inl r | .inr t => .inr (t.aval, t.worklist)) =
    (match Dataflow_Solver.step code succ transf s' with
      | .inl r => Sum.inl r | .inr t => .inr (t.aval, t.worklist)) := by
  obtain ⟨a, w, v⟩ := s
  obtain ⟨a', w', v'⟩ := s'
  simp only at h1 h2
  subst h1 h2
  unfold Dataflow_Solver.step Dataflow_Solver.abstr_value
  dsimp only
  cases NS.pick w with
  | none => rfl
  | some p =>
    obtain ⟨n, rem⟩ := p
    dsimp only
    cases PTree.get n code with
    | none => rfl
    | some instr =>
      dsimp only
      have := propagate_succ_list_proj (LAT := LAT) (NS := NS)
        (transf n (match PTree.get n a with | none => LAT.bot | some v => v)) (succ instr)
        { aval := a, worklist := rem, visited := v }
        { aval := a, worklist := rem, visited := v' } rfl rfl
      exact congrArg Sum.inr (Prod.ext this.1 this.2)

/-! ## Native recording and the kernel shards -/

def fnOf (g : globdef RTL.fundef Unit) : RTL.function :=
  match g with
  | .Gfun (.Internal f) => f
  | _ => { fn_sig := ⟨[], .Xvoid, ⟨none, false, false⟩⟩, fn_params := [], fn_stacksize := .Z0,
           fn_code := .Empty, fn_entrypoint := .xH }

def prog : RTL.program := NautyVerified.Build.denseRTL.renumbered

/-- The native run: the projected state after every step, and the result. -/
def record (f : RTL.function) (lu : PTree.t (List Registers.reg)) (rm : romem) :
    Array Raw × Res := Id.run do
  let entry := VA.State (einit_regs f.fn_params f.fn_sig.sig_args)
    ValueAnalysis.mfunction_entry
  let mut s : St := Dataflow_Solver.start_state (NS := NodeSetForward) f.fn_entrypoint entry
  let mut out := #[proj s]
  for _ in [0:100000000] do
    match stepF f lu rm s with
    | .inl r => return (out, r)
    | .inr s' => s := s'; out := out.push (proj s')
  return (out, (VA.Bot, PTree.empty _))

partial def heapExpr {E : CompCert4Lean.Lib.Heaps.OrderedType} (ee : Expr) (elt : E.t → Expr) :
    SplayHeapSet.R.heap E → Expr
  | .Empty => mkApp (mkConst ``SplayHeapSet.R.heap.Empty) ee
  | .Node a x b => mkApp4 (mkConst ``SplayHeapSet.R.heap.Node) ee (heapExpr ee elt a) (elt x)
      (heapExpr ee elt b)

def rawExpr (ee : Expr) (r : Raw) : Expr :=
  let h := heapExpr ee (fun (x : positive) => toExpr x) r.wl.1
  let ht := mkApp (mkConst ``SplayHeapSet.R.heap) ee
  let bst := mkApp (mkConst ``SplayHeapSet.R.bst) ee
  let prop := mkApp bst h
  let pf := mkApp3 (mkConst ``of_decide_eq_true) prop (mkApp2 (mkConst ``bstDec) ee h)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let wl := mkApp4 (mkConst ``Subtype.mk [1]) ht bst h pf
  mkApp2 (mkConst ``Raw.mk) (toExpr r.aval) wl

def rss : IO String := do
  let s ← IO.FS.readFile "/proc/self/status"
  let get (k : String) := (s.splitOn "\n").find? (·.startsWith k) |>.getD "" |>.replace " " ""
  return s!"{get "VmRSS:"} {get "VmHWM:"}"

/-- With `VA_ALL` set: the native solver-step count and node count of every internal function. -/
def countAll : IO Unit := do
  let rm := ValueAnalysis.romem_for cfgT prog
  let mut total := 0
  for (_, g) in prog.prog_defs do
    match g with
    | .Gfun (.Internal f) =>
      let a ← IO.monoMsNow
      let (states, _) := record f (Liveness.last_uses f) rm
      let b ← IO.monoMsNow
      total := total + (states.size - 1)
      IO.println s!"fn nodes {(PTree.elements f.fn_code).length} steps {states.size - 1} native {b - a} ms"
    | _ => pure ()
  IO.println s!"total steps {total}"

elab "va_shards" : command => do
  if (← IO.getEnv "VA_ALL").isSome then
    countAll
    return
  let fnName := (← IO.getEnv "VA_FN").getD "naugraph:bestcell"
  let k := ((← IO.getEnv "VA_K").getD "1000000").toNat!
  let only := ((← IO.getEnv "VA_ONLY").getD "1000000").toNat!
  let g := mkConst (`NautyVerified.Build.denseRTL.renumbered.global ++ Name.mkSimple fnName)
  let ee ← liftTermElabM do
    let t ← whnfR (mkConst ``PHeap.t)
    return t.appArg!
  -- Whole-program and per-function inputs, emitted once.
  let t0 ← IO.monoMsNow
  let rm ← liftTermElabM <| unsafe evalExpr romem (mkConst ``romem)
    (mkApp2 (mkConst ``ValueAnalysis.romem_for) (mkConst ``cfgT) (mkConst ``prog))
  let f ← liftTermElabM <| unsafe evalExpr RTL.function (mkConst ``RTL.function)
    (mkApp (mkConst ``fnOf) g)
  let lu := Liveness.last_uses f
  NautyVerified.Source.addDef `VaShard.rmV (mkConst ``romem) (toExpr rm)
  NautyVerified.Source.addDef `VaShard.fV (mkConst ``RTL.function) (toExpr f)
  NautyVerified.Source.addDef `VaShard.luV
    (mkApp (mkConst ``PTree.tree) (mkApp (mkConst ``List [0]) (mkConst ``Registers.reg))) (toExpr lu)
  let (states, res) := record f lu rm
  let t1 ← IO.monoMsNow
  let n := states.size - 1
  logInfo m!"{fnName}: {n} solver steps, native {t1 - t0} ms; shard size {k}"
  let rawT := mkConst ``Raw
  let shT ← liftTermElabM <| mkArrow rawT (mkApp2 (mkConst ``Sum [0, 0]) (mkConst ``Res) rawT)
  NautyVerified.Source.addDef `VaShard.shardV shT
    (mkAppN (mkConst ``shard) #[mkConst `VaShard.fV, mkConst `VaShard.luV, mkConst `VaShard.rmV,
      toExpr k])
  let mut i := 0
  let mut cnt := 0
  let mut total := 0
  let mut done := false
  while !done && cnt < only do
    let j := min (i + k) n
    let src := Name.mkSimple s!"r{i}"
    if i == 0 then NautyVerified.Source.addDef (`VaShard ++ src) rawT (rawExpr ee states[i]!)
    let eqn := mkIdent (Name.mkSimple s!"shard{i}")
    let srcId := mkIdent (`VaShard ++ src)
    let stx ← if i + k ≥ n + 1 then do
        NautyVerified.Source.addDef `VaShard.result (mkConst ``Res) (toExpr res)
        `(kernel_run $eqn : $(mkIdent `VaShard.shardV) $srcId = Sum.inl $(mkIdent `VaShard.result))
      else do
        let dst := `VaShard ++ Name.mkSimple s!"r{j}"
        NautyVerified.Source.addDef dst rawT (rawExpr ee states[j]!)
        `(kernel_run $eqn : $(mkIdent `VaShard.shardV) $srcId = Sum.inr $(mkIdent dst))
    let a ← IO.monoMsNow
    elabCommand stx
    let b ← IO.monoMsNow
    total := total + (b - a)
    logInfo m!"shard {i}..{j}: kernel {b - a} ms; {← rss}"
    if i + k ≥ n + 1 then done := true
    i := j
    cnt := cnt + 1
  logInfo m!"total kernel {total} ms over {cnt} shards"

va_shards

end VaShard
