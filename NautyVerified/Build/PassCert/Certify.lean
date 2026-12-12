import NautyVerified.Build.PassCert.Chain
import NautyVerified.Build.KernelRun
import NautyVerified.Build.BackendToExpr
import NautyVerified.Build.GlobalPass
import CompCert4Lean.Backend.Constprop
import CompCert4Lean.Backend.CSE
import CompCert4Lean.Backend.Deadcode

/-!
# Certifying the analysis-based RTL passes, one function at a time

Constant propagation, CSE and dead-code elimination each run the value analysis
`ValueAnalysis.analyze cfg rm f` and then a cheap rewrite of the code. For one
function `src` of a pass's input program, `certify_va_pass` proves

  `GlobalPass.one (pass cfg …) src = .OK (.Gfun (.Internal out))`

in three steps:

* `analyze_eq : ValueAnalysis.analyze cfg rm f = result`, by a chain of
  kernel-checked shards of `K` solver steps (`analyze_of_chain`); the states come
  from a native run, and the last uses from `kernel_run lu_eq`;
* `core_eq : <core> (f, result) = .OK out`, the rest of the pass given the
  analysis, by `kernel_run`;
* `transf_eq`, from the two by `cp_one`/`cse_one`/`dc_one`.

`certify_va_stage` joins the per-function results along the input program's
globals into `transform_partial_program (pass …) input = .OK ⟨defs, …⟩`.
-/

namespace NautyVerified.Build.PassCert

open Lean Elab Command Meta CompCert4Lean Backend Common.AST Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.ValueDomain CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Heaps
open CompCert4Lean.Backend.Kildall

/-! ## Reifying analysis results and solver states -/

deriving instance ToExpr for aptr
deriving instance ToExpr for aval
deriving instance ToExpr for acontent
deriving instance ToExpr for ablock
deriving instance ToExpr for amem
deriving instance ToExpr for AE.t'
instance : ToExpr aenv := inferInstanceAs (ToExpr AE.t')
deriving instance ToExpr for VA.t'
instance : ToExpr romem := inferInstanceAs (ToExpr (PTree.tree ablock))
instance : Inhabited Raw := ⟨⟨PTree.empty _, PHeap.empty⟩⟩
instance : ToExpr Res := inferInstanceAs (ToExpr (VA.t × PTree.t VA.t))

/-- A decision procedure for `E.lt`, from `E.compare`. -/
def ltDec (E : OrderedType) (x y : E.t) : Decidable (E.lt x y) :=
  match E.compare x y with
  | .LT h => isTrue h
  | .EQ h => isFalse fun hl => E.lt_not_eq x y hl h
  | .GT h => isFalse fun hl => E.lt_not_eq x x (E.lt_trans x y x hl h) (E.eq_refl x)

def ltHeapDec (E : OrderedType) (x : E.t) : (h : SplayHeapSet.R.heap E) →
    Decidable (SplayHeapSet.R.lt_heap E h x)
  | .Empty => isTrue trivial
  | .Node a y b =>
    have := ltHeapDec E x a
    have := ltDec E y x
    have := ltHeapDec E x b
    decidable_of_iff (SplayHeapSet.R.lt_heap E a x ∧ E.lt y x ∧ SplayHeapSet.R.lt_heap E b x)
      Iff.rfl

def gtHeapDec (E : OrderedType) (x : E.t) : (h : SplayHeapSet.R.heap E) →
    Decidable (SplayHeapSet.R.gt_heap E h x)
  | .Empty => isTrue trivial
  | .Node a y b =>
    have := gtHeapDec E x a
    have := ltDec E x y
    have := gtHeapDec E x b
    decidable_of_iff (SplayHeapSet.R.gt_heap E a x ∧ E.lt x y ∧ SplayHeapSet.R.gt_heap E b x)
      Iff.rfl

/-- `bst` is decidable, so an emitted worklist's invariant is `of_decide_eq_true rfl`. -/
def bstDec (E : OrderedType) : (h : SplayHeapSet.R.heap E) → Decidable (SplayHeapSet.R.bst E h)
  | .Empty => isTrue trivial
  | .Node a x b =>
    have := bstDec E a
    have := bstDec E b
    have := ltHeapDec E x a
    have := gtHeapDec E x b
    decidable_of_iff (SplayHeapSet.R.bst E a ∧ SplayHeapSet.R.bst E b ∧
      SplayHeapSet.R.lt_heap E a x ∧ SplayHeapSet.R.gt_heap E b x) Iff.rfl

partial def heapExpr {E : OrderedType} (ee : Expr) (elt : E.t → Expr) :
    SplayHeapSet.R.heap E → Expr
  | .Empty => mkApp (mkConst ``SplayHeapSet.R.heap.Empty) ee
  | .Node a x b => mkApp4 (mkConst ``SplayHeapSet.R.heap.Node) ee (heapExpr ee elt a) (elt x)
      (heapExpr ee elt b)

def rawExpr (ee : Expr) (r : Raw) : Expr :=
  let h := heapExpr ee (fun (x : positive) => toExpr x) r.wl.1
  let ht := mkApp (mkConst ``SplayHeapSet.R.heap) ee
  let bst := mkApp (mkConst ``SplayHeapSet.R.bst) ee
  let pf := mkApp3 (mkConst ``of_decide_eq_true) (mkApp bst h) (mkApp2 (mkConst ``bstDec) ee h)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  mkApp2 (mkConst ``Raw.mk) (toExpr r.aval) (mkApp4 (mkConst ``Subtype.mk [1]) ht bst h pf)

/-- The function of a global, or an empty one. -/
def fnOf (g : globdef RTL.fundef Unit) : RTL.function :=
  match g with
  | .Gfun (.Internal f) => f
  | _ => { fn_sig := ⟨[], .Xvoid, ⟨none, false, false⟩⟩, fn_params := [], fn_stacksize := .Z0,
           fn_code := .Empty, fn_entrypoint := .xH }

/-! ## The passes, given the analysis -/

section
variable [b64 : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [b32 : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

/-- The native run of `analyze cfg rm f`: the projected state after every step, and the result. -/
def record (cfg : Config.CompilerConfig) (f : RTL.function) (lu : PTree.t (List Registers.reg))
    (rm : romem) : Array Raw × Res := Id.run do
  let entry := VA.State (einit_regs f.fn_params f.fn_sig.sig_args) ValueAnalysis.mfunction_entry
  let mut s : ValueAnalysis.DS.state cfg :=
    Dataflow_Solver.start_state (NS := NodeSetForward) f.fn_entrypoint entry
  let mut out := #[proj cfg s]
  for _ in [0:1000000000] do
    match stepF cfg f lu rm s with
    | .inl r => return (out, r)
    | .inr s' => s := s'; out := out.push (proj cfg s')
  return (out, (VA.Bot, PTree.empty _))

/-- Constant propagation of `f` given its analysis `an`. -/
def cpCore (cfg : Config.CompilerConfig) (rm : romem) (f : RTL.function) (an : Res) :
    Common.Errors.res RTL.function :=
  .OK ⟨f.fn_sig, f.fn_params, f.fn_stacksize,
    PTree.map (Constprop.transf_instr cfg f an rm) f.fn_code, f.fn_entrypoint⟩

/-- CSE of `f` given its value analysis `an`. -/
def cseCore (cfg : Config.CompilerConfig) (dm : PTree.t (globdef RTL.fundef Unit))
    (f : RTL.function) (an : Res) : Common.Errors.res RTL.function :=
  match CSE.analyze cfg f dm an with
  | none => .Error []
  | some approxs => .OK ⟨f.fn_sig, f.fn_params, f.fn_stacksize,
      CSE.transf_code dm approxs f.fn_code, f.fn_entrypoint⟩

/-- Dead-code elimination of `f` given its value analysis `an`. -/
def dcCore (cfg : Config.CompilerConfig) (dm : PTree.t (globdef RTL.fundef Unit))
    (f : RTL.function) (an : Res) : Common.Errors.res RTL.function :=
  match Deadcode.analyze cfg f dm an with
  | some na => .OK ⟨f.fn_sig, f.fn_params, f.fn_stacksize,
      PTree.map (Deadcode.transf_instr cfg dm an na) f.fn_code, f.fn_entrypoint⟩
  | none => .Error []

/-- Constant propagation as a partial pass over function definitions. -/
def cpPass (cfg : Config.CompilerConfig) (rm : romem) (fd : RTL.fundef) :
    Common.Errors.res RTL.fundef :=
  .OK (Constprop.transf_fundef cfg rm fd)

theorem cp_one {cfg : Config.CompilerConfig} {rm : romem} {f out : RTL.function} {an : Res}
    {src : globdef RTL.fundef Unit} (hsrc : src = .Gfun (.Internal f))
    (ha : ValueAnalysis.analyze cfg rm f = an) (hc : cpCore cfg rm f an = .OK out) :
    GlobalPass.one (cpPass cfg rm) src = .OK (.Gfun (.Internal out)) := by
  subst hsrc
  simp only [cpCore, Common.Errors.res.OK.injEq] at hc
  subst hc
  simp only [GlobalPass.one, cpPass, Constprop.transf_fundef, transf_fundef, Constprop.transf_function, ha]

theorem cse_one {cfg : Config.CompilerConfig} {dm : PTree.t (globdef RTL.fundef Unit)} {rm : romem}
    {f out : RTL.function} {an : Res} {src : globdef RTL.fundef Unit}
    (hsrc : src = .Gfun (.Internal f))
    (ha : ValueAnalysis.analyze cfg rm f = an) (hc : cseCore cfg dm f an = .OK out) :
    GlobalPass.one (CSE.transf_fundef cfg dm rm) src = .OK (.Gfun (.Internal out)) := by
  subst hsrc
  unfold cseCore at hc
  simp only [GlobalPass.one, CSE.transf_fundef, transf_partial_fundef, CSE.transf_function,
    CSE.vanalyze, ha]
  split at hc
  · cases hc
  · next approxs h =>
    simp only [Common.Errors.res.OK.injEq] at hc
    subst hc
    simp only [h, Common.Errors.bind]

theorem dc_one {cfg : Config.CompilerConfig} {dm : PTree.t (globdef RTL.fundef Unit)} {rm : romem}
    {f out : RTL.function} {an : Res} {src : globdef RTL.fundef Unit}
    (hsrc : src = .Gfun (.Internal f))
    (ha : ValueAnalysis.analyze cfg rm f = an) (hc : dcCore cfg dm f an = .OK out) :
    GlobalPass.one (Deadcode.transf_fundef cfg dm rm) src = .OK (.Gfun (.Internal out)) := by
  subst hsrc
  unfold dcCore at hc
  simp only [GlobalPass.one, Deadcode.transf_fundef, transf_partial_fundef, Deadcode.transf_function, ha]
  split at hc
  · next na h =>
    simp only [Common.Errors.res.OK.injEq] at hc
    subst hc
    simp only [h, Common.Errors.bind]
  · cases hc

end

/-! ## Emitting the certificates -/

/-- Elaborate and add a command, logging its time with `what` when `PASSCERT_TIMES` is set. -/
private def timed (what : String) (stx : Syntax) : CommandElabM Unit := do
  let a ← IO.monoMsNow
  elabCommand stx
  let b ← IO.monoMsNow
  if (← IO.getEnv "PASSCERT_TIMES").isSome then logInfo m!"{what}: {b - a} ms"

private def evalConst (α : Type) (ty : Expr) (e : Expr) : CommandElabM α :=
  liftTermElabM <| unsafe evalExpr α ty e

/-- Prove `ns.analyze_eq : ValueAnalysis.analyze cfg rm f = ns.result` for constants
`cfg`, `rm` and `f`, in shards of `k` solver steps. -/
def certifyAnalyze (ns cfgN rmN fN : Name) (k : Nat) : CommandElabM Unit := do
  let cfg ← evalConst Config.CompilerConfig (mkConst ``Config.CompilerConfig) (mkConst cfgN)
  let rm ← evalConst romem (mkConst ``romem) (mkConst rmN)
  let f ← evalConst RTL.function (mkConst ``RTL.function) (mkConst fN)
  let ee ← liftTermElabM do return (← whnfR (mkConst ``PHeap.t)).appArg!
  let id (n : Name) : Ident := Source.rootIdent (ns ++ n)
  let lu := Liveness.last_uses f
  Source.addDef (ns ++ `luV)
    (mkApp (mkConst ``PTree.tree) (mkApp (mkConst ``List [0]) (mkConst ``Registers.reg))) (toExpr lu)
  timed "lu_eq" (← `(kernel_run $(id `lu_eq) : Liveness.last_uses $(Source.rootIdent fN) = $(id `luV)))
  let (states, res) := record cfg f lu rm
  let n := states.size - 1
  Source.addDef (ns ++ `result) (mkConst ``Res) (toExpr res)
  let kLit := Syntax.mkNumLit (toString k)
  elabCommand (← `(def $(id `startW) : RTL.function → Raw := startRaw $(Source.rootIdent cfgN)))
  elabCommand (← `(def $(id `shardV) : Raw → Sum Res Raw :=
    shard $(Source.rootIdent cfgN) $(Source.rootIdent fN) $(id `luV) $(Source.rootIdent rmN) $kLit))
  Source.addDef (ns ++ `r0) (mkConst ``Raw) (rawExpr ee states[0]!)
  timed "start_eq" (← `(kernel_run $(id `start_eq) : $(id `startW) $(Source.rootIdent fN) = $(id `r0)))
  let mut starts : Array Nat := #[]
  let mut i := 0
  let mut done := false
  while !done do
    starts := starts.push i
    let src := id (Name.mkSimple s!"r{i}")
    let eqn := id (Name.mkSimple s!"shard{i}")
    if i + k ≥ n + 1 then
      timed s!"shard {i}..end" (← `(kernel_run $eqn : $(id `shardV) $src = Sum.inl $(id `result)))
      done := true
    else
      let j := i + k
      Source.addDef (ns ++ Name.mkSimple s!"r{j}") (mkConst ``Raw) (rawExpr ee states[j]!)
      timed s!"shard {i}..{j}"
        (← `(kernel_run $eqn : $(id `shardV) $src = Sum.inr $(id (Name.mkSimple s!"r{j}"))))
      i := j
  let mut chain ← `(Chain.last $(id (Name.mkSimple s!"shard{starts.back!}")))
  for idx in (List.range (starts.size - 1)).reverse do
    chain ← `(Chain.step $(id (Name.mkSimple s!"shard{starts[idx]!}")) $chain)
  let m := Syntax.mkNumLit (toString starts.size)
  elabCommand (← `(theorem $(id `analyze_eq) :
      ValueAnalysis.analyze $(Source.rootIdent cfgN) $(Source.rootIdent rmN) $(Source.rootIdent fN) =
        $(id `result) :=
      analyze_of_chain (K := $kLit) (n := $m) $(Source.rootIdent rmN) $(Source.rootIdent fN) $(id `luV)
        $(id `r0) $(id `result) $(id `shardV) $(id `lu_eq) rfl $(id `start_eq) $chain (by decide)))

/-- Which pass `certify_va_pass` certifies. -/
inductive Kind | cp | cse | dc

def Kind.ofName : Name → Option Kind
  | `constprop => some .cp
  | `cse => some .cse
  | `deadcode => some .dc
  | _ => none

/-- The pass over function definitions, as a term. -/
def passTerm (kind : Kind) (cfgN rmN dmN : Name) : CommandElabM Term := do
  let cfg := Source.rootIdent cfgN
  let rm := Source.rootIdent rmN
  let dm := Source.rootIdent dmN
  match kind with
  | .cp => `(cpPass $cfg $rm)
  | .cse => `(CSE.transf_fundef $cfg $dm $rm)
  | .dc => `(Deadcode.transf_fundef $cfg $dm $rm)

/-- Certify one function `src` (a `globdef` constant) of the pass's input program. -/
def certifyPass (kind : Kind) (ns cfgN rmN dmN srcN : Name) (k : Nat) : CommandElabM Unit := do
  let id (n : Name) : Ident := Source.rootIdent (ns ++ n)
  let f ← evalConst RTL.function (mkConst ``RTL.function) (mkApp (mkConst ``fnOf) (mkConst srcN))
  Source.addDef (ns ++ `fV) (mkConst ``RTL.function) (toExpr f)
  Source.addKernelRfl (ns ++ `src_eq)
    (← Source.elabType (← `($(Source.rootIdent srcN) = .Gfun (.Internal $(id `fV)))))
  certifyAnalyze ns cfgN rmN (ns ++ `fV) k
  let cfg := Source.rootIdent cfgN
  let core ← match kind with
    | .cp => `(fun p : RTL.function × Res => cpCore $cfg $(Source.rootIdent rmN) p.1 p.2)
    | .cse => `(fun p : RTL.function × Res => cseCore $cfg $(Source.rootIdent dmN) p.1 p.2)
    | .dc => `(fun p : RTL.function × Res => dcCore $cfg $(Source.rootIdent dmN) p.1 p.2)
  elabCommand (← `(def $(id `coreFn) : RTL.function × Res → Common.Errors.res RTL.function := $core))
  elabCommand (← `(def $(id `coreIn) : RTL.function × Res := ($(id `fV), $(id `result))))
  let resTy := mkApp (mkConst ``Common.Errors.res [0]) (mkConst ``RTL.function)
  let out ← evalConst (Common.Errors.res RTL.function) resTy
    (mkApp (mkConst (ns ++ `coreFn)) (mkConst (ns ++ `coreIn)))
  let .OK o := out | throwError "the pass failed on {srcN}"
  Source.addDef (ns ++ `out) (mkConst ``RTL.function) (toExpr o)
  timed "core_eq" (← `(kernel_run $(id `core_eq) : $(id `coreFn) $(id `coreIn) = .OK $(id `out)))
  let pass ← passTerm kind cfgN rmN dmN
  let lemma : Ident := mkIdent (match kind with | .cp => ``cp_one | .cse => ``cse_one | .dc => ``dc_one)
  elabCommand (← `(theorem $(id `transf_eq) :
      GlobalPass.one $pass $(Source.rootIdent srcN) = .OK (.Gfun (.Internal $(id `out))) :=
      $lemma $(id `src_eq) $(id `analyze_eq) $(id `core_eq)))

/-- `certify_va_pass kind ns cfg rm dm src` (`kind` is `constprop`, `cse` or `deadcode`;
`dm` is ignored by `constprop`). The shard size is `PASSCERT_K` (default 50). -/
elab "certify_va_pass " kind:ident ns:ident cfg:ident rm:ident dm:ident src:ident : command => do
  let some kd := Kind.ofName kind.getId | throwError "unknown pass {kind}"
  let k := ((← IO.getEnv "PASSCERT_K").getD "50").toNat!
  let r (i : Ident) : CommandElabM Name := liftCoreM <| realizeGlobalConstNoOverload i
  certifyPass kd ((← getCurrNamespace) ++ ns.getId) (← r cfg) (← r rm) (← r dm) (← r src) k

/-- `certify_romem ns cfg prog` emits `ns.rmV` and `ns.rm_eq : romem_for cfg prog = ns.rmV`. -/
elab "certify_romem " ns:ident cfg:ident prog:ident : command => do
  let r (i : Ident) : CommandElabM Name := liftCoreM <| realizeGlobalConstNoOverload i
  let cfgN ← r cfg
  let progN ← r prog
  let ns := (← getCurrNamespace) ++ ns.getId
  let id (n : Name) : Ident := Source.rootIdent (ns ++ n)
  let rm ← evalConst romem (mkConst ``romem)
    (mkApp2 (mkConst ``ValueAnalysis.romem_for) (mkConst cfgN) (mkConst progN))
  Source.addDef (ns ++ `rmV) (mkConst ``romem) (toExpr rm)
  elabCommand (← `(def $(id `rmW) : RTL.program → romem :=
    ValueAnalysis.romem_for $(Source.rootIdent cfgN)))
  timed "rm_eq" (← `(kernel_run $(id `rmW_eq) : $(id `rmW) $(Source.rootIdent progN) = $(id `rmV)))
  elabCommand (← `(theorem $(id `rm_eq) :
      ValueAnalysis.romem_for $(Source.rootIdent cfgN) $(Source.rootIdent progN) = $(id `rmV) :=
    $(id `rmW_eq)))

end NautyVerified.Build.PassCert
