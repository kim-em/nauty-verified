import NautyVerified.Proofs.Top.Seg.A
import NautyVerified.Proofs.Top.Seg.B
import NautyVerified.Proofs.Top.Seg.C
import NautyVerified.Proofs.Top.Seg.D
import NautyVerified.Proofs.Top.Seg.E

/-!
# `nauty()` for any dispatch procedures

`nauty_satisfiesG`: for any `D : DispatchC`, classifier, policy link and node
laws, `nauty()` meets `nautySpecG`, given the emission laws, the store laws
`TopLawsG`, and HexGraphIso's facts about the root state and the final state
(`nauty_satisfiesG_of` with the five segments `segA`..`segE`).

`topLaws_dense`: the store laws of `denseRep` (the sparse ones,
`topLaws_sparse`, are in `Sparsenauty/Nauty.lean`).
-/

namespace NautyVerified.Proofs.Top

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Memory
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search
open NautyVerified.Proofs.Dispatch (Ops DispatchRep DispatchC denseRep)
open Hex.GraphIso.Nauty

section Generic

variable {ge : genv} [E : NautyEnv ge] [T : TopEnv ge] {O : Ops} {n : Nat}
variable [P : Generic.Policy (SearchState n (O.Canon n)) n (γ := O.Gr n)]
variable {xi : ExternalCalls}

/-- `nauty()` meets `nautySpecG` for the dispatch `D`. -/
theorem nauty_satisfiesG (D : DispatchC ge O) (C : Classifier O) (L : PolicyLink O n)
    {G : O.Gr n} (Lw : NodeLaws L G) (Em : Bool → Nat → Nat → SearchState n (O.Canon n) → List Int)
    (hOff : EmLawOffG Em G) (hFirst : EmLawFirstG Em G) (hL : TopLawsG D.toDispatchRep)
    (gl : D.GLoc) (lab0 : Array Nat) (ends : List Nat) (c0 : O.Canon n) (gens : List (Array Nat))
    (hsort : ends.Pairwise (· < ·)) (hlt : ∀ e ∈ ends, e < n) (hlast : n - 1 ∈ ends)
    (hlen : ends.length ≤ n) (hblank : O.rows c0 = O.blank G)
    (hinv : SInvG O G (rootG lab0 ends c0))
    (hok : Lw.NodeOk true 1 ends.length (rootG lab0 ends c0))
    (hEm : Em true 1 ends.length (rootG lab0 ends c0) = gensWords gens n)
    (hcl : ∀ i < n, (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canonlab[i]! < n)
    (hcs : ∀ u < n, ∃ i < n, (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canonlab[i]! = u)
    (hfit : O.Fits G (O.rows (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canong)
      (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.canonlab
      (hexNodeG true G 1 ends.length (rootG lab0 ends c0)).2.samerows)
    (M : Nat) (bopt bout bua bdg : block) (hAut : AutomCb xi bua)
    (bg bl bp bo bst bc : block) (capD : Nat) (bD : block) :
    Satisfies xi ge (.Internal dense.fn.nauty)
      (nautySpecG D.toDispatchRep G gl lab0 ends c0 gens M bopt bout bua bdg bg bl bp bo bst bc
        capD bD) :=
  nauty_satisfiesG_of D C L Lw Em hOff hFirst hL gl lab0 ends c0 gens hsort hlt hlast hlen hblank
    hinv hok hEm hcl hcs hfit M bopt bout bua bdg hAut bg bl bp bo bst bc capD bD
    (segA _) (segB _) (segC _) (segD _) (segE _)

end Generic

/-- The store laws of naugraph.c's dense store. -/
theorem topLaws_dense : TopLawsG denseRep where
  pre_unch h hu hb := let ⟨cw, ha⟩ := h; ⟨cw, ha.unch hu hb⟩
  null_blocks _ _ _ := rfl

end NautyVerified.Proofs.Top
