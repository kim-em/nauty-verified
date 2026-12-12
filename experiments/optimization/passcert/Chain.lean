import NautyVerified.Build.DenseRTL
import NautyVerified.Build.KernelRun
import NautyVerified.Build.BackendToExpr

/-!
# Chaining value-analysis shards

`ValueAnalysis.analyze` is `PrimIter.iterate (Dataflow_Solver.step ...) start`.
This file proves that a chain of shard equations

  `shard r_0 = .inr r_1`, ..., `shard r_{m-1} = .inr r_m`, `shard r_m = .inl res`

(each shard runs `K` solver steps from a state with no ghost `visited` set)
starting at the projection of the real start state gives `analyze cfg rm f = res`,
provided `(m + 1) * K < 10 ^ 12` (CompCert's `num_iterations`).

The lemmas need only `CompCert4Lean.Backend.ValueAnalysis`; the demo at the end
(`cheapautom_analyze`) needs the dense RTL program and `kernel_run`.

Run: `VA_FN=<global> VA_K=<steps> lake env lean experiments/optimization/passcert/Chain.lean`
(default `cheapautom`, `K = 50`).
-/

open CompCert4Lean CompCert4Lean.Backend CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.Kildall CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Iteration
open CompCert4Lean.Backend.ValueDomain CompCert4Lean.Lib.Heaps

namespace VaChain

/-! ## `PrimIter.iter` as fuel-bounded iteration -/

/-- `n` steps of fuel: `none` when they run out. -/
def itN {A B : Type} (step : A → Sum B A) : Nat → A → Option B
  | 0, _ => none
  | n + 1, a => match step a with
    | .inl b => some b
    | .inr a' => itN step n a'

theorem iter_unfold {A B : Type} (step : A → Sum B A) (p : positive) (a : A) :
    PrimIter.iter A B step p a =
      PrimIter.iter_step A B step p (fun y _ => PrimIter.iter A B step y) a := by
  show CompCert4Lean.Lib.Wfsimpl.Fix (B := A → Option B) _ _ p a = _
  rw [CompCert4Lean.Lib.Wfsimpl.unroll_Fix]
  rfl

theorem iter_xH {A B : Type} (step : A → Sum B A) (a : A) :
    PrimIter.iter A B step xH a = none := by
  rw [iter_unfold]
  unfold PrimIter.iter_step
  cases h : Lib.Coqlib.peq xH xH with
  | left _ => rfl
  | right hne => exact absurd rfl hne

theorem iter_ne_xH {A B : Type} (step : A → Sum B A) (p : positive) (hp : p ≠ xH) (a : A) :
    PrimIter.iter A B step p a = match step a with
      | .inl b => some b
      | .inr a' => PrimIter.iter A B step (PArith.BinPos.Pos.pred p) a' := by
  rw [iter_unfold]
  unfold PrimIter.iter_step
  cases h : Lib.Coqlib.peq p xH with
  | left heq => exact absurd heq hp
  | right _ => rfl

theorem posToNat_pos (p : positive) : 1 ≤ posToNat p := by
  induction p with
  | xH => exact Nat.le_refl 1
  | xI q _ => simp only [posToNat]; omega
  | xO q ih => simp only [posToNat]; omega

theorem posToNat_pred_double (p : positive) :
    posToNat (PArith.BinPos.Pos.pred_double p) = 2 * posToNat p - 1 := by
  induction p with
  | xH => rfl
  | xI q _ => simp only [PArith.BinPos.Pos.pred_double, posToNat]; omega
  | xO q ih =>
    simp only [PArith.BinPos.Pos.pred_double, posToNat, ih]
    have := posToNat_pos q
    omega

theorem posToNat_pred (p : positive) (hp : p ≠ xH) :
    posToNat (PArith.BinPos.Pos.pred p) = posToNat p - 1 := by
  cases p with
  | xH => exact absurd rfl hp
  | xI q => simp only [PArith.BinPos.Pos.pred, posToNat]; omega
  | xO q => simp only [PArith.BinPos.Pos.pred, posToNat, posToNat_pred_double]

theorem iter_eq_itN {A B : Type} (step : A → Sum B A) :
    ∀ (n : Nat) (p : positive), posToNat p = n + 1 → ∀ a,
      PrimIter.iter A B step p a = itN step n a
  | 0, p, hp, a => by
    cases p with
    | xH => exact iter_xH step a
    | xI q => have := posToNat_pos q; simp only [posToNat] at hp; omega
    | xO q => have := posToNat_pos q; simp only [posToNat] at hp; omega
  | n + 1, p, hp, a => by
    have hne : p ≠ xH := by rintro rfl; simp [posToNat] at hp
    rw [iter_ne_xH step p hne]
    have hpred : posToNat (PArith.BinPos.Pos.pred p) = n + 1 := by
      rw [posToNat_pred p hne]; omega
    unfold itN
    cases step a with
    | inl b => rfl
    | inr a' => exact iter_eq_itN step n _ hpred a'

theorem posToNat_num_iterations : posToNat PrimIter.num_iterations = 10 ^ 12 :=
  posToNat_posOfNat (by decide)

theorem iterate_eq_itN {A B : Type} (step : A → Sum B A) (a : A) :
    PrimIter.iterate A B step a = itN step (10 ^ 12 - 1) a :=
  iter_eq_itN step _ _ (by rw [posToNat_num_iterations]) a

theorem itN_mono {A B : Type} (step : A → Sum B A) :
    ∀ (n m : Nat) (a : A) (b : B), n ≤ m → itN step n a = some b → itN step m a = some b
  | 0, _, _, _, _, h => by simp [itN] at h
  | n + 1, 0, _, _, hle, _ => absurd hle (by omega)
  | n + 1, m + 1, a, b, hle, h => by
    unfold itN at h ⊢
    cases hs : step a with
    | inl b' => rw [hs] at h; exact h
    | inr a' => rw [hs] at h; exact itN_mono step n m a' b (by omega) h

/-- `k` steps, stopping early at a result. -/
def stepN {A B : Type} (step : A → Sum B A) : Nat → A → Sum B A
  | 0, s => .inr s
  | k + 1, s => match step s with
    | .inl r => .inl r
    | .inr s' => stepN step k s'

theorem itN_of_stepN_inl {A B : Type} (step : A → Sum B A) :
    ∀ (k : Nat) (a : A) (b : B), stepN step k a = .inl b → itN step k a = some b
  | 0, _, _, h => by simp [stepN] at h
  | k + 1, a, b, h => by
    unfold stepN at h
    unfold itN
    cases hs : step a with
    | inl b' => rw [hs] at h; cases h; rfl
    | inr a' => rw [hs] at h; exact itN_of_stepN_inl step k a' b h

theorem itN_of_stepN_inr {A B : Type} (step : A → Sum B A) :
    ∀ (k m : Nat) (a a' : A), stepN step k a = .inr a' → itN step (k + m) a = itN step m a'
  | 0, m, a, a', h => by simp only [stepN, Sum.inr.injEq] at h; subst h; simp
  | k + 1, m, a, a', h => by
    unfold stepN at h
    rw [show k + 1 + m = (k + m) + 1 by omega, itN.eq_2]
    cases hs : step a with
    | inl b' => rw [hs] at h; cases h
    | inr a'' => rw [hs] at h; exact itN_of_stepN_inr step k m a'' a' h

/-! ## The solver step does not read `visited` -/

/-- Two solver states agree except possibly on the ghost `visited` set. -/
def Rel {LAT : SemiLattice} {NS : NodeSetOps} (s t : Dataflow_Solver.state LAT NS) : Prop :=
  s.aval = t.aval ∧ s.worklist = t.worklist

theorem propagate_succ_rel {LAT : SemiLattice} {NS : NodeSetOps}
    (s s' : Dataflow_Solver.state LAT NS) (h : Rel s s') (out : LAT.t) (n : positive) :
    Rel (Dataflow_Solver.propagate_succ s out n) (Dataflow_Solver.propagate_succ s' out n) := by
  obtain ⟨a, w, v⟩ := s
  obtain ⟨a', w', v'⟩ := s'
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1 h2
  unfold Dataflow_Solver.propagate_succ
  dsimp only
  cases PTree.get n a with
  | none => exact ⟨rfl, rfl⟩
  | some o =>
    dsimp only
    by_cases hb : LAT.beq o (LAT.lub o out) = true
    · simp [hb]; exact ⟨rfl, rfl⟩
    · simp [hb]; exact ⟨rfl, rfl⟩

theorem propagate_succ_list_rel {LAT : SemiLattice} {NS : NodeSetOps} (out : LAT.t) :
    ∀ (l : List positive) (s s' : Dataflow_Solver.state LAT NS), Rel s s' →
    Rel (Dataflow_Solver.propagate_succ_list s out l) (Dataflow_Solver.propagate_succ_list s' out l)
  | [], _, _, h => h
  | n :: l, s, s', h => propagate_succ_list_rel out l _ _ (propagate_succ_rel s s' h out n)

/-- One solver step from related states: the same result, or related states. -/
theorem step_rel {A : Type} {LAT : SemiLattice} {NS : NodeSetOps} (code : PTree.t A)
    (succ : A → List positive) (transf : positive → LAT.t → LAT.t)
    (s s' : Dataflow_Solver.state LAT NS) (h : Rel s s') :
    (∃ r, Dataflow_Solver.step code succ transf s = .inl r ∧
        Dataflow_Solver.step code succ transf s' = .inl r) ∨
    (∃ t t', Dataflow_Solver.step code succ transf s = .inr t ∧
        Dataflow_Solver.step code succ transf s' = .inr t' ∧ Rel t t') := by
  obtain ⟨a, w, v⟩ := s
  obtain ⟨a', w', v'⟩ := s'
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1 h2
  unfold Dataflow_Solver.step Dataflow_Solver.abstr_value
  dsimp only
  cases NS.pick w with
  | none => exact .inl ⟨_, rfl, rfl⟩
  | some p =>
    obtain ⟨n, rem⟩ := p
    dsimp only
    cases PTree.get n code with
    | none => exact .inr ⟨_, _, rfl, rfl, rfl, rfl⟩
    | some instr =>
      exact .inr ⟨_, _, rfl, rfl, propagate_succ_list_rel _ _ _ _ ⟨rfl, rfl⟩⟩

theorem itN_rel {A : Type} {LAT : SemiLattice} {NS : NodeSetOps} (code : PTree.t A)
    (succ : A → List positive) (transf : positive → LAT.t → LAT.t) :
    ∀ (n : Nat) (s s' : Dataflow_Solver.state LAT NS), Rel s s' →
      itN (Dataflow_Solver.step code succ transf) n s =
        itN (Dataflow_Solver.step code succ transf) n s'
  | 0, _, _, _ => rfl
  | n + 1, s, s', h => by
    unfold itN
    rcases step_rel code succ transf s s' h with ⟨r, h1, h2⟩ | ⟨t, t', h1, h2, ht⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact itN_rel code succ transf n t t' ht

/-! ## Shards over projected states -/

/-- A value-analysis solver state without its ghost `visited` set. -/
structure Raw where
  aval : PTree.t VA.t
  wl : PHeap.t

abbrev Res := PMap.t VA.t

section
variable (cfg : Config.CompilerConfig)

def proj (s : ValueAnalysis.DS.state cfg) : Raw := ⟨s.aval, s.worklist⟩
def mk (r : Raw) : ValueAnalysis.DS.state cfg :=
  { aval := r.aval, worklist := r.wl, visited := fun _ => True }

variable [b64 : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [b32 : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

/-- The solver step of `ValueAnalysis.analyze cfg rm f`, with the last uses `lu`. -/
def stepF (f : RTL.function) (lu : PTree.t (List Registers.reg)) (rm : romem) :
    ValueAnalysis.DS.state cfg → Sum Res (ValueAnalysis.DS.state cfg) :=
  Dataflow_Solver.step f.fn_code RTL.successors_instr
    (fun pc before => ValueAnalysis.transfer' cfg f lu rm pc before)

/-- `k` solver steps from `mk r`, projected. -/
def shard (f : RTL.function) (lu : PTree.t (List Registers.reg)) (rm : romem) (k : Nat)
    (r : Raw) : Sum Res Raw :=
  match stepN (stepF cfg f lu rm) k (mk cfg r) with
  | .inl x => .inl x
  | .inr s => .inr (proj cfg s)

/-- The projected start state of `analyze cfg rm f`. -/
def startRaw (f : RTL.function) : Raw :=
  proj cfg (Dataflow_Solver.start_state (NS := NodeSetForward) f.fn_entrypoint
    (VA.State (einit_regs f.fn_params f.fn_sig.sig_args)
      ValueAnalysis.mfunction_entry))

end

/-- `Chain sh res n r`: `n` applications of the shard function `sh`, starting at `r`,
pass through `.inr` states and end in `.inl res`. A generated module builds it as
`Chain.step e0 (Chain.step e1 (... (Chain.last em)))` from shard equations `ei`. -/
inductive Chain (sh : Raw → Sum Res Raw) (res : Res) : Nat → Raw → Prop
  | last {r : Raw} : sh r = .inl res → Chain sh res 1 r
  | step {n : Nat} {r r' : Raw} : sh r = .inr r' → Chain sh res n r' → Chain sh res (n + 1) r

section
variable {cfg : Config.CompilerConfig}
  [b64 : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [b32 : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

theorem itN_of_chain {f : RTL.function} {lu : PTree.t (List Registers.reg)} {rm : romem}
    {K : Nat} {res : Res} {n : Nat} {r : Raw} (hc : Chain (shard cfg f lu rm K) res n r)
    (s : ValueAnalysis.DS.state cfg) (hs : proj cfg s = r) :
    itN (stepF cfg f lu rm) (n * K) s = some res := by
  induction hc generalizing s with
  | @last r h =>
    subst hs
    have hrel : ∀ m, itN (stepF cfg f lu rm) m s =
        itN (stepF cfg f lu rm) m (mk cfg (proj cfg s)) :=
      fun m => itN_rel _ _ _ m s _ ⟨rfl, rfl⟩
    rw [Nat.one_mul, hrel]
    unfold shard at h
    split at h
    · next x hx => cases h; exact itN_of_stepN_inl _ _ _ _ hx
    · cases h
  | @step n r r' h _ ih =>
    subst hs
    have hrel : ∀ m, itN (stepF cfg f lu rm) m s =
        itN (stepF cfg f lu rm) m (mk cfg (proj cfg s)) :=
      fun m => itN_rel _ _ _ m s _ ⟨rfl, rfl⟩
    rw [hrel]
    unfold shard at h
    split at h
    · cases h
    · next t ht =>
      cases h
      rw [Nat.succ_mul, Nat.add_comm, itN_of_stepN_inr _ _ _ _ _ ht]
      exact ih t rfl

/-- The chaining lemma: a shard chain from the projected start state, within CompCert's
iteration bound, determines `ValueAnalysis.analyze`. -/
theorem analyze_of_chain (rm : romem) (f : RTL.function) (lu : PTree.t (List Registers.reg))
    (K n : Nat) (r0 : Raw) (res : Res) (sh : Raw → Sum Res Raw)
    (hlu : Liveness.last_uses f = lu) (hsh : sh = shard cfg f lu rm K)
    (h0 : startRaw cfg f = r0) (hc : Chain sh res n r0) (hfuel : n * K < 10 ^ 12) :
    ValueAnalysis.analyze cfg rm f = res := by
  subst hlu hsh h0
  have h := itN_of_chain hc _ rfl
  have hfix : ValueAnalysis.DS.fixpoint cfg f.fn_code RTL.successors_instr
      (fun pc before => ValueAnalysis.transfer' cfg f (Liveness.last_uses f) rm pc before)
      f.fn_entrypoint
      (VA.State (einit_regs f.fn_params f.fn_sig.sig_args)
        ValueAnalysis.mfunction_entry) = some res := by
    show PrimIter.iterate _ _ _ _ = _
    rw [iterate_eq_itN]
    exact itN_mono _ _ _ _ _ (by omega) h
  unfold ValueAnalysis.analyze
  dsimp only
  rw [hfix]

end

/-! ## Demo: one function of `denseRTL.renumbered` -/

namespace Demo

open Lean Elab Command Meta CompCert4Lean.Lib.Heaps CompCert4Lean.Common.AST
open NautyVerified.Build.KernelRun

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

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

def cfgT : Config.CompilerConfig := Config.pinnedLinuxX86_64 false 2 false true true true false

def prog : RTL.program := NautyVerified.Build.denseRTL.renumbered

def fnOf (g : globdef RTL.fundef Unit) : RTL.function :=
  match g with
  | .Gfun (.Internal f) => f
  | _ => { fn_sig := ⟨[], .Xvoid, ⟨none, false, false⟩⟩, fn_params := [], fn_stacksize := .Z0,
           fn_code := .Empty, fn_entrypoint := .xH }

/-- Unary wrappers, so that `kernel_run` sees `pass input = expected`. -/
def startT (f : RTL.function) : Raw := startRaw cfgT f
def romemT (p : RTL.program) : romem := ValueAnalysis.romem_for cfgT p

/-- The native run: the projected state after every step, and the result. -/
def record (f : RTL.function) (lu : PTree.t (List Registers.reg)) (rm : romem) :
    Array Raw × Res := Id.run do
  let entry := VA.State (einit_regs f.fn_params f.fn_sig.sig_args) ValueAnalysis.mfunction_entry
  let mut s : ValueAnalysis.DS.state cfgT :=
    Dataflow_Solver.start_state (NS := NodeSetForward) f.fn_entrypoint entry
  let mut out := #[proj cfgT s]
  for _ in [0:100000000] do
    match stepF cfgT f lu rm s with
    | .inl r => return (out, r)
    | .inr s' => s := s'; out := out.push (proj cfgT s')
  return (out, (VA.Bot, PTree.empty _))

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

set_option hygiene false in
/-- Emit the inputs, the states, the shard equations, and
`theorem <fn>_analyze : ValueAnalysis.analyze cfgT (romemT prog) (fnOf g) = result`. -/
elab "va_chain_demo" : command => do
  let fnName := (← IO.getEnv "VA_FN").getD "cheapautom"
  let k := ((← IO.getEnv "VA_K").getD "50").toNat!
  let gId := mkIdent (`NautyVerified.Build.denseRTL.renumbered.global ++ Name.mkSimple fnName)
  let ns := `VaChain.Demo
  let ee ← liftTermElabM do return (← whnfR (mkConst ``PHeap.t)).appArg!
  let rm ← liftTermElabM <| unsafe evalExpr romem (mkConst ``romem)
    (mkApp (mkConst ``romemT) (mkConst ``prog))
  let f ← liftTermElabM <| unsafe evalExpr RTL.function (mkConst ``RTL.function)
    (mkApp (mkConst ``fnOf) (mkConst gId.getId))
  let lu := Liveness.last_uses f
  NautyVerified.Source.addDef (ns ++ `rmV) (mkConst ``romem) (toExpr rm)
  NautyVerified.Source.addDef (ns ++ `fV) (mkConst ``RTL.function) (toExpr f)
  NautyVerified.Source.addDef (ns ++ `luV)
    (mkApp (mkConst ``PTree.tree) (mkApp (mkConst ``List [0]) (mkConst ``Registers.reg))) (toExpr lu)
  let (states, res) := record f lu rm
  let n := states.size - 1
  logInfo m!"{fnName}: {n + 1} solver steps ({n} to .inr states, then the result); shard size {k}"
  NautyVerified.Source.addDef (ns ++ `result) (mkConst ``Res) (toExpr res)
  let kLit := Syntax.mkNumLit (toString k)
  elabCommand (← `(def shardV : Raw → Sum Res Raw := shard cfgT fV luV rmV $kLit))
  let time (stx : Syntax) (what : String) : CommandElabM Unit := do
    let a ← IO.monoMsNow
    elabCommand stx
    let b ← IO.monoMsNow
    logInfo m!"{what}: {b - a} ms"
  time (← `(kernel_run fn_eq : fnOf $gId = fV)) "fn_eq"
  time (← `(kernel_run rm_eq : romemT prog = rmV)) "rm_eq"
  time (← `(kernel_run lu_eq : Liveness.last_uses fV = luV)) "lu_eq"
  NautyVerified.Source.addDef (ns ++ `r0) (mkConst ``Raw) (rawExpr ee states[0]!)
  time (← `(kernel_run start_eq : startT fV = r0)) "start_eq"
  -- Shards from `r_i`, i = 0, K, 2K, ...; the last one returns the result.
  let mut starts : Array Nat := #[]
  let mut i := 0
  let mut done := false
  while !done do
    starts := starts.push i
    let src := mkIdent (Name.mkSimple s!"r{i}")
    let eqn := mkIdent (Name.mkSimple s!"shard{i}")
    if i + k ≥ n + 1 then
      time (← `(kernel_run $eqn : shardV $src = Sum.inl result)) s!"shard {i}..end"
      done := true
    else
      let j := i + k
      NautyVerified.Source.addDef (ns ++ Name.mkSimple s!"r{j}") (mkConst ``Raw) (rawExpr ee states[j]!)
      time (← `(kernel_run $eqn : shardV $src = Sum.inr $(mkIdent (Name.mkSimple s!"r{j}"))))
        s!"shard {i}..{j}"
      i := j
  -- `Chain.step shard0 (Chain.step shardK (... (Chain.last shardMK)))`
  let mut chain ← `(Chain.last $(mkIdent (Name.mkSimple s!"shard{starts.back!}")))
  for idx in (List.range (starts.size - 1)).reverse do
    chain ← `(Chain.step $(mkIdent (Name.mkSimple s!"shard{starts[idx]!}")) $chain)
  let m := Syntax.mkNumLit (toString starts.size)
  let thm := mkIdent (Name.mkSimple s!"{fnName}_analyze")
  time (← `(theorem $thm : ValueAnalysis.analyze cfgT (romemT prog) (fnOf $gId) = result := by
      rw [rm_eq, fn_eq]
      exact analyze_of_chain (K := $kLit) (n := $m) rmV fV luV r0 result shardV lu_eq rfl
        start_eq $chain (by decide))) s!"{fnName}_analyze ({starts.size} shards)"

va_chain_demo

/-- info: 'VaChain.analyze_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms analyze_of_chain

/-- info: 'VaChain.Demo.cheapautom_analyze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cheapautom_analyze

end Demo

end VaChain
