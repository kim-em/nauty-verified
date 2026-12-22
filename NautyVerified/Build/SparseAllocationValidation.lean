import NautyVerified.Build.SparseAllocationInputs

namespace NautyVerified.Build.SparseAllocationCertificate

open Lean Elab Command CompCert4Lean Backend Lib.Maps

deriving instance ToExpr for Allocation.move
instance : ToExpr Allocation.moves := inferInstanceAs (ToExpr (List Allocation.move))
deriving instance ToExpr for Allocation.block_shape

private def checkBlocks (f : RTL.function) (l : LTL.function) (env : RTLtyping.regenv)
    (b : PTree.tree Allocation.block_shape) : Common.Errors.res Unit :=
  match Allocation.analyze false config f env b with
  | none => .Error []
  | some a => Allocation.check_entrypoints config f l env b a

private theorem fromBlocks (f : RTL.function) (l : LTL.function) (env : RTLtyping.regenv)
    (b : PTree.tree Allocation.block_shape) (hb : Allocation.pair_codes f l = b)
    (h : checkBlocks f l env b = .OK ()) : Allocation.check_function false config f l env = .OK () := by
  unfold Allocation.check_function
  rw [hb]
  dsimp only
  unfold checkBlocks at h
  cases ha : Allocation.analyze false config f env b <;> rw [ha] at h
  · cases h
  · exact h

theorem fromOracle (f : RTL.function) (l : LTL.function) (env : RTLtyping.regenv)
    (oracle : Allocation.RegallocOracle)
    (ht : RTLtyping.type_function config f = .OK env) (ho : oracle f = .OK l)
    (hv : Allocation.check_function false config f l env = .OK ()) :
    Allocation.transf_function false config oracle f = .OK l := by
  simp only [Allocation.transf_function, Allocation.regalloc, ht, ho, hv]

/-- Check the production validator against the saved RTL/LTL block pairing. -/
def verifyValidator (o : Output) (i : Input) : CommandElabM Unit := do
  let rtl := o.ref `rtl
  let ltl := o.ref `allocated
  let ty := o.ref `types
  o.save `blocks (Allocation.pair_codes i.rtl i.allocated)
  let blocks := o.ref `blocks
  elabCommand (← `(kernel_rfl $(o.id `blocks_eq) : Allocation.pair_codes $rtl $ltl = $blocks))
  elabCommand (← `(def $(o.id `checkSaved) := checkBlocks $rtl $ltl $ty))
  elabCommand (← `(kernel_run $(o.id `saved_eq) : $(o.ref `checkSaved) $blocks = .OK ()))
  elabCommand (← `(theorem $(o.id `validator_accepts) : Allocation.check_function false config $rtl $ltl $ty = .OK () :=
    fromBlocks _ _ _ _ $(o.ref `blocks_eq) $(o.ref `saved_eq)))

end NautyVerified.Build.SparseAllocationCertificate
