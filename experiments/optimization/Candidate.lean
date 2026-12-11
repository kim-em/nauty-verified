import NautyVerified.Statement.Final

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
c_link dense := dense_main nauty nautil naugraph schreier naurng zalloc

/-- The exact claim to establish before accepting a C change. Successful
    compilation and full reference-output equality refer to this candidate. -/
def Correct : Prop :=
  ∃ tp, Build.compile dense.fresh dense.program = .ok tp ∧
    ∀ {n k : Nat} (G : Colored n k), 0 < n → n ≤ maxN → k ≤ maxN →
      ∀ {ins : List _root_.Int}, Encodes G ins →
        ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
          ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = expected G

end NautyVerified.Optimization.Candidate
