import NautyVerified.Statement.SparseFinal

open Lean Elab Command

/-- The sparse program numbers its identifiers extending the dense program's
    stock table (`Source/Sparse.lean`); copy that table here for `c_link`. -/
local elab "use_dense_stock_keys" : command => do
  let .defnInfo info ← getConstInfo ``NautyVerified.Source.denseStock.keys
    | throwError "expected the pinned dense key table definition"
  NautyVerified.Source.addDef ((← getCurrNamespace) ++ `pinnedDense.keys) info.type info.value

namespace NautyVerified.Optimization.SparseCandidate
open NautyVerified.Source CompCert4Lean
open CompCert4Lean.Common.Behaviors Hex.GraphIso NautyVerified.Statement

c_unit sparse_main from "c/csyntax/sparse_main.json"
c_unit nauty from "c/csyntax/nauty.json"
c_unit nautil from "c/csyntax/nautil.json"
c_unit nausparse from "c/csyntax/nausparse.json"
c_unit schreier from "c/csyntax/schreier.json"
c_unit naurng from "c/csyntax/naurng.json"
c_unit zalloc from "c/csyntax/zalloc.json"
c_unit nv_io from "c/csyntax/nv_io.json"
use_dense_stock_keys
c_link sparse := sparse_main nauty nautil nausparse schreier naurng zalloc nv_io extending pinnedDense

/-- The exact claim to establish before accepting a sparse C change. Successful
    compilation and full reference-output equality refer to this candidate. -/
def Correct : Prop :=
  ∃ tp, Build.compile sparse.fresh sparse.program = .ok tp ∧
    ∀ {n k : Nat} (G : Sparse.Colored n k), 0 < n → n ≤ maxN → k ≤ maxN →
      ∀ {ins : List _root_.Int}, SparseEncodes G ins →
        ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
          ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G)

end NautyVerified.Optimization.SparseCandidate
