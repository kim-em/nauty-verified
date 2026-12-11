import NautyVerified.Build.ColorWorkEndpoint

namespace NautyVerified.Build.ColorWorkShards

open Lean Elab Command ColorWorkState

/-- Absolute end positions and theorem names. A shard starts at the preceding end. -/
structure Plan where
  bounds : Name
  ends : List (Nat × Name)

def Plan.named (bounds : Name) (stem : String) (stops : List Nat) : Plan :=
  ⟨bounds, stops.map fun k => (k, Name.mkSimple s!"{stem}{k}")⟩

private def Plan.boundary (p : Plan) (ns : Name) (k : Nat) : Ident :=
  Source.rootIdent (ns ++ p.bounds ++ Name.mkSimple s!"s{k}")

def Plan.saveBounds (p : Plan) (layout : Layout) (s : ColorWorkState.State) (initial : Term) : CommandElabM Unit := do
  ColorWorkCertificate.edges p.bounds layout s initial (p.ends.map Prod.fst)

def Plan.checkTo (p : Plan) (stop : Nat) (layout : Layout) (s : ColorWorkState.State) (lt base : Term) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let mut offset := 0
  for (k,proof) in p.ends do
    if k < offset then throwError "coloring shard ends decreased from {offset} to {k}"
    if k == stop then
      let first := if offset == 0 then base else p.boundary ns offset
      ColorWorkCertificate.interval proof layout s lt base first (p.boundary ns k) offset (k-offset)
      return
    offset := k
  throwError "no coloring shard ends at {stop}"

def Plan.endpoint (p : Plan) (name : Name) (fuel : Nat) (lt base fn expected : Term) : CommandElabM Unit := do
  let some (k,_) := p.ends.getLast? | throwError "empty coloring shard plan"
  ColorWorkEndpoint.verify name fuel lt base (p.boundary (← getCurrNamespace) k) fn expected

def Plan.finish (p : Plan) (name : Name) (fuel : Nat) (lt base fn graph expected valid initEq : Term)
    (endpoint : Name) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let ref := fun k => Source.rootIdent (ns ++ k)
  let mut first := 0
  let mut proofs : Array (Nat × Term × Term) := #[]
  for (last,thm) in p.ends do
    proofs := proofs.push (last-first, p.boundary ns last, ref thm)
    first := last
  ColorWorkCertificate.finish name fuel lt base fn graph expected valid initEq (ref (endpoint ++ `done))
    (ref (endpoint ++ `decoded)) (ref (endpoint ++ `budget)) proofs.toList

end NautyVerified.Build.ColorWorkShards
