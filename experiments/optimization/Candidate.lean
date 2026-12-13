import NautyVerified.Statement.Final

open Lean Elab Command

/-- Preserve the stock identifier table. When SWAR replaces the bytecount table,
    give the new helper its vacated identifier. -/
local elab "use_stable_dense_keys" : command => do
  let .defnInfo info ← getConstInfo ``NautyVerified.Source.denseStock.keys
    | throwError "expected the pinned dense key table definition"
  let some keys := NautyVerified.Source.stringsOf info.value
    | throwError "expected a literal list of dense keys"
  let oldKey := "naugraph:bytecount"
  let newKey := "naugraph:nv_popcount"
  unless (keys.filter (· == oldKey)).length == 1 && !keys.contains newKey do
    throwError "expected one bytecount key and no nv_popcount key"
  let unit ← NautyVerified.Source.readUnitFile "c/csyntax/naugraph.json"
  let hasStatic (name : String) :=
    unit.names.any fun (id, key) => key == name && unit.statics.contains id
  let keys := if hasStatic "nv_popcount" && !hasStatic "bytecount" then
    keys.map fun key => if key == oldKey then newKey else key
  else keys
  NautyVerified.Source.addDef ((← getCurrNamespace) ++ `pinnedDense.keys) info.type (toExpr keys)

namespace NautyVerified.Optimization.Candidate
open NautyVerified.Source CompCert4Lean
open CompCert4Lean.Common.Behaviors Hex.GraphIso NautyVerified.Statement

c_unit dense_main from "c/csyntax/dense_main.json"
c_unit nauty from "c/csyntax/nauty.json"
c_unit nautil from "c/csyntax/nautil.json"
c_unit naugraph from "c/csyntax/naugraph.json"
c_unit schreier from "c/csyntax/schreier.json"
c_unit naurng from "c/csyntax/naurng.json"
c_unit zalloc from "c/csyntax/zalloc.json"
c_unit nv_io from "c/csyntax/nv_io.json"
use_stable_dense_keys
c_link dense := dense_main nauty nautil naugraph schreier naurng zalloc nv_io extending pinnedDense

/-- The exact claim to establish before accepting a C change. Successful
    compilation and full reference-output equality refer to this candidate. -/
def Correct : Prop :=
  ∃ tp, Build.compile dense.fresh dense.program = .ok tp ∧
    ∀ {n k : Nat} (G : Colored n k), 0 < n → n ≤ maxN → k ≤ maxN →
      ∀ {ins : List _root_.Int}, Encodes G ins →
        ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
          ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G)

end NautyVerified.Optimization.Candidate
