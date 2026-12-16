import Track4.Sp.Fn.RefineSg.Iface
import Track4.Sp.Fn.DistvalsStmt
import Track4.Sp.Fn.SortStmt
import Track4.Sp.Fn.T3Distvals.Addr

/-!
# `refine_sg`: the contracts of `distvals`, `sortints`, `sortindirect` it uses

`Iface.lean`'s `SegDist`, `SegTrivial`, `SegNontrivial` take the callee contracts as `Prop`
parameters. The segment proofs prove them at the published statements below
(`SegDist DistvalsSpec SortindirectSpec`, `SegTrivial SortintsSpec`,
`SegNontrivial SortintsSpec SortindirectSpec`); the assembly (`Main.lean`) discharges the
hypotheses with the proved theorems (`Track4.Sp.Fn.sparse_distvals_spec` in `Sp/Fn/Distvals.lean`,
`Track4.Sp.Fn.SortStmt.sparse_sortints_spec`/`sparse_sortindirect_spec`). The call targets
(`Calls.c211`, `c1013`, `c1144`, `c1151`, `c1382`) are `t3sDistvalsA`, `sortindirectA`,
`t3sSortintsA`: since sparse iteration 9 the `distvals` call goes to track 3's `t3s_distvals`
(`Track4.Sp.Fn.Distvals.T3.t3s_distvals_spec`); since sparse iteration 2 both `sortints` calls go to track 3's `t3s_sortints`
(`Track3.SpSortints.t3s_sortints_spec`), which falls back to gcc's `sortints` at `sortintsA`.
-/

namespace Track4.Sp.Fn.RefineSg

open Track4.Sp.Fn.SortStmt

/-- `distvals`' contract (`Track4.Sp.Fn.DistvalsC`) at every argument. -/
def DistvalsSpec : Prop :=
  ∀ {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : Track4.SparseDispatch.SgLoc)
    (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (R : Mem 64 → Prop) (ra : Int64),
    Track4.Sp.Fn.DistvalsC (Int64.ofInt Track4.Sp.Fn.t3sDistvalsA) G sg L v0 pd D dcap qSz q R ra

/-- `sortints`' contract (`SortStmt.SortintsC`) at every argument. -/
def SortintsSpec : Prop :=
  ∀ (p : BitVec 64) (X : Array Nat) (start len : Nat) (R : Mem 64 → Prop) (ra : Int64),
    SortintsC (Int64.ofInt t3sSortintsA) p X start len R ra

/-- `sortindirect`'s contract (`SortStmt.SortindirectC`) at every argument. -/
def SortindirectSpec : Prop :=
  ∀ (p : BitVec 64) (X : Array Nat) (start len : Nat) (q : BitVec 64) (Y : Array Nat)
    (R : Mem 64 → Prop) (ra : Int64),
    SortindirectC (Int64.ofInt sortindirectA) p X start len q Y R ra

end Track4.Sp.Fn.RefineSg
