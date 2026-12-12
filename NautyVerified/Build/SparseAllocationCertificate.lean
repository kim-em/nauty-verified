import NautyVerified.Build.AllocationRanges
import NautyVerified.Build.SparseAllocationValidation
import NautyVerified.Build.ColorLookup
import NautyVerified.Build.SparseInsertionCertificate
import NautyVerified.Build.SparseCleanCertificate
import NautyVerified.Build.AssignSort
import NautyVerified.Build.KernelArrays
import NautyVerified.Build.SparseRangeCertificate
import NautyVerified.Build.SparseColorCertificate
import NautyVerified.Build.SparseAllocation.Rules

/-! Per-function certificates for the sparse program's production register allocator. -/

namespace NautyVerified.Build.SparseAllocationCertificate

open Lean Elab Command CompCert4Lean Backend Allocator Common.AST Lib.Maps

-- Expose each internal function to its checked equation when walking program definitions.
attribute [sparse_allocation] transf_globdefs Allocation.transf_fundef transf_partial_fundef

private def splitTree (f : RTL.function) (ty : RTLtyping.regenv) := do
  let lookup := AllocationRanges.treeLookup f
  let initial ← AllocationRanges.initialRanges f ty lookup
  let solved ← AllocationRanges.solveRanges initial
  AllocationRanges.finishRanges f ty lookup solved

private theorem split_tree_eq : splitLiveRanges = splitTree := by
  funext f ty
  exact AllocationRanges.split_eq f ty

private def oracle := regalloc config .empty
private def prepare (p : XFunction × IndexSet × Nat) := AllocationRounds.prepare p.1 p.2.1 p.2.2
-- Convert the spill equation before specializing to a large function. This keeps
-- elaboration from evaluating insertSpills while matching a checkpoint's type.
private theorem prepare_after (f : XFunction) (requests : IndexSet) (r : Nat) (out : XFunction × Nat)
    (h : insertSpills f requests (r+1) = .ok out) : AllocationRounds.prepare f requests (r+1) = .ok out := h

private def atStage (name : Name) (action : CommandElabM Unit) : CommandElabM Unit := do
  action
  if (← get).messages.hasErrors then
    throwError "allocation certificate stopped at {name}"

private abbrev Checkpoints := IO.Ref (NameMap Term)

/-- A supplied stage proof must have exactly the equation the ordinary checker would prove. -/
private def stageProof (o : Output) (k : Name) (hints : Checkpoints) (eqn : Term)
    (generate : CommandElabM Unit) : CommandElabM Unit := do
  let key := o.path ++ k
  if let some proof := (← hints.get).find? key then
    hints.modify (·.erase key)
    atStage key <| elabCommand (← `(theorem $(o.id k) : $eqn := $proof))
  else
    atStage key generate

private def Output.check (o : Output) (k : Name) (hints : Checkpoints) (eqn : Term) : CommandElabM Unit := do
  stageProof o k hints eqn <| elabCommand (← `(kernel_run $(o.id k) using split_tree_eq, AssignColors.sort_eq,
    array_for_eq, array_fold_eq, array_get_eq, array_set_eq : $eqn))

private def verifyRounds (o : Output) (t : Trace) (hints : Checkpoints) : CommandElabM Unit := do
  let original := o.ref `trimmed
  let dead := o.ref `deadCount
  let mut previous : Term ← `(({} : IndexSet))
  let mut requests : IndexSet := {}
  let mut retries : Array Term := #[]
  for (round,r) in t.rounds.zipIdx do
    let stage := o.round r
    let fn := if r == 0 then original else stage.ref `function
    let c := stage.ref `colors
    let rTerm := quote r
    let reuse := quote round.reused
    if r == 0 then
      stage.check `prepared hints (← `(prepare ($original,$previous,$rTerm) = .ok ($fn,$reuse)))
    else
      stageProof stage `prepared hints (← `(insertSpills $original $previous $rTerm = .ok ($fn,$reuse))) <|
        SparseInsertionCertificate.verify
          {stage with path := stage.path ++ `prepared} t.trimmed requests r original fn previous
    stageProof stage `colored hints (← `(AllocationRounds.color $fn = .ok $c)) <|
      SparseColorCertificate.verify (stage.path ++ `colored) round.function fn c
    atStage (stage.path ++ `locations) <| ColorLookup.verifyTable stage round.colors c
    -- `allocate` enters `allocationRounds` with fuel 40 at round 0 and decrements the
    -- fuel each time it increments the round, so entering round `r` the remaining fuel
    -- is `40 - r`; `retry` and `completeRound` match on `fuel + 1`, hence `39 - r`.
    let fuel := quote (39-r)
    let hp : Term ← if r == 0 then pure (stage.ref `prepared) else
      `(prepare_after $original $previous $(quote (r-1)) ($fn,$reuse) $(stage.ref `prepared))
    let hc := stage.ref `colored
    let hs := stage.ref `spills
    if round.needed.isEmpty then
      atStage (stage.path ++ `spills) <| ColorLookup.verifySpills stage c fn (← `(({} : IndexSet)))
      let a := o.ref `allocated
      let m := o.ref `removedMoves
      let w := o.ref `stackWords
      atStage (stage.path ++ `emitted) <| ColorLookup.verifyEmission stage c fn a m w
      let mut proof : Term ← `(AllocationRounds.completeRound $original $fn $dead $fuel $rTerm $reuse $m $w
        $previous $c $a $hp $hc $hs $(stage.ref `emitted))
      for retry in retries.reverse do proof ← `(Eq.trans $retry $proof)
      elabCommand (← `(theorem $(o.id `regalloc_eq) : regalloc config .empty $(o.ref `rtl) = .OK $a :=
        AllocationRounds.of_rounds _ _ $(o.ref `xtl) $original $dead $a _ $(o.ref `types_eq)
          $(o.ref `built) $(o.ref `cleaned) $proof))
      return
    let n := stage.ref `needed
    atStage (stage.path ++ `spills) <| ColorLookup.verifySpills stage c fn n
    elabCommand (← `(kernel_rfl $(stage.id `nonempty) : ($n).isEmpty = false))
    elabCommand (← `(kernel_rfl $(stage.id `originals) :
      ($n).toList.any (fun i => i >= ($original).variables.size) = false))
    retries := retries.push (← `(AllocationRounds.retry $original $fn $dead $fuel $rTerm $reuse
      $previous $n $c $hp $hc $hs $(stage.ref `nonempty) $(stage.ref `originals)))
    elabCommand (← `(def $(stage.id `requested) := setUnion $previous $n))
    previous := stage.ref `requested
    requests := setUnion requests round.needed
  throwError "allocation trace has no successful final round"

private def verify (source : InputSource) (o : Output) (name : Ident) (staged prepared : Bool)
    (hints : Checkpoints) : CommandElabM Unit := do
  let i ← readInputFrom source name
  let src := o.ref `rtl
  let tgt := o.ref `allocated
  let ty := o.ref `types
  if prepared then
    let global := source.global name
    atStage (o.path ++ `rtl_eq) <| elabCommand (← `(example : $global = .Gfun (.Internal $src) := $(o.ref `rtl_eq)))
  else
    saveInputFor source o name i
  if staged then
    let t ← checked "allocation rounds" (traceRounds i)
    unless prepared do saveTrace o t
    let xt := o.ref `xtl
    stageProof o `built hints (← `(buildXTL config $src $ty = .ok $xt)) <|
      SparseRangeCertificate.verify (o.path ++ `built) i.rtl i.types src ty xt
    let trimmed := o.ref `trimmed
    let dead := o.ref `deadCount
    stageProof o `cleaned hints (← `(AllocationRounds.clean $xt = .ok ($trimmed,$dead))) <|
      SparseCleanCertificate.verify {o with path := o.path ++ `cleaned} t.xtl xt trimmed dead
    verifyRounds o t hints
  else
    o.check `computed hints (← `(oracle $src = .OK $tgt))
    elabCommand (← `(theorem $(o.id `regalloc_eq) : regalloc config .empty $src = .OK $tgt := $(o.ref `computed)))
  if let (key,_) :: _ := (← hints.get).toList then throwError "unused allocation checkpoint {key}"
  unless prepared && (← getEnv).contains (o.root ++ o.path ++ `validator_accepts) do
    atStage (o.path ++ `validator_accepts) (verifyValidator o i)
  elabCommand (← `(theorem $(o.id `transf_eq) :
    Allocation.transf_function config (regalloc config .empty) $src = .OK $tgt :=
    fromOracle _ _ _ _ $(o.ref `types_eq) $(o.ref `regalloc_eq) $(o.ref `validator_accepts)))

private def verifySparse (o : Output) (name : Ident) (staged prepared : Bool) (hints : Checkpoints) : CommandElabM Unit := do
  verify (← snapshotSource sparseSnapshots name) o name staged prepared hints
  elabCommand (← `(attribute [sparse_allocation] $(o.ref `rtl_eq) $(o.ref `regalloc_eq)
    $(o.ref `validator_accepts) $(o.ref `transf_eq)))

/-- Resume a prepared certificate (`StagedAllocation`) for a function read from `source`,
in the current namespace, with checkpoint proofs `hints`. -/
def verifyPrepared (source : InputSource) (name : Ident) (hints : NameMap Term) (sparse : Bool) :
    CommandElabM Unit := do
  let o : Output := ⟨.anonymous, ← getCurrNamespace⟩
  verify source o name true true (← IO.mkRef hints)
  if sparse then
    elabCommand (← `(attribute [sparse_allocation] $(o.ref `rtl_eq) $(o.ref `regalloc_eq)
      $(o.ref `validator_accepts) $(o.ref `transf_eq)))

/-- Certify an internal function from a supplied RTL program using the staged checker. -/
def verifyStaged (o : Output) (name : Ident) (source : InputSource) : CommandElabM Unit := do
  verify source o name true false (← IO.mkRef {})

/-- Certify one internal function from the fixed sparse RTL program. The optional
`staged` form checks XTL, dead-code elimination, and each allocation round separately. -/
elab "certify_sparse_allocation " output:ident " for " fn:ident mode:(" staged")? : command => do
  verifySparse ⟨output.getId, ← getCurrNamespace⟩ fn mode.isSome false (← IO.mkRef {})

/-- Certify a sparse RTL global with the staged checker. Use `as` to choose a
shorter namespace for a translation-unit-qualified C name. -/
macro "certify_sparse_allocation " fn:ident " as " output:ident : command =>
  `(set_option Elab.async false in
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 32000000 in
    certify_sparse_allocation $output for $fn staged)

/-- Certify the global and use its own name for the generated declarations. -/
macro "certify_sparse_allocation " fn:ident : command =>
  `(certify_sparse_allocation $fn as $fn)

declare_syntax_cat sparseAllocationCheckpoint
syntax "|" ident " => " term : sparseAllocationCheckpoint

/-- Resume a prepared certificate in its namespace. Each named checkpoint supplies a
previously checked proof for one stage. All other stages follow the usual staged path. -/
elab "certify_sparse_allocation " "from_prepared " fn:ident " using " entries:sparseAllocationCheckpoint+ : command => do
  let mut map : NameMap Term := {}
  for entry in entries do
    let `(sparseAllocationCheckpoint| | $key:ident => $proof:term) := entry | throwUnsupportedSyntax
    if map.contains key.getId then throwErrorAt key "duplicate allocation checkpoint {key.getId}"
    map := map.insert key.getId proof
  verifySparse ⟨.anonymous, ← getCurrNamespace⟩ fn true true (← IO.mkRef map)

end NautyVerified.Build.SparseAllocationCertificate
