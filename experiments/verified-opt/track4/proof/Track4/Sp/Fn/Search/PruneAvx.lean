import Kraken.Attribute

/-!
# `use_sp_prune_avx` (spSearchC)

The sparse counterpart of `Fn/TargetcellCore.lean`'s `use_prune_avx`. In the sparse chain both
`Track4.Fn.KStep` (through dense image-free helpers such as `Fn.Refine1.PlaceQuad`) and
`Track4.Sp.Fn.KStep` register 16-byte `kspec` lemmas next to `Track4.Sp.Fn.Prune`'s, which makes
`kstep` reject `movdqu`. This drops both `KStep` pairs (keeping `Prune`'s) until the end of the
current section. A distinct token, so that it can coexist with the dense `use_prune_avx`.
-/

namespace Track4.Sp

syntax (name := useSpPruneAvx) "use_sp_prune_avx" : command

open Lean Elab Command in
@[command_elab useSpPruneAvx] def elabUseSpPruneAvx : CommandElab := fun _ =>
  modifyEnv fun env => kspecExtension.modifyState env fun s =>
    (((s.erase `Track4.Fn.loadAvx_sep).erase `Track4.Fn.storeAvx_sep).erase
      `Track4.Sp.Fn.loadAvx_sep).erase `Track4.Sp.Fn.storeAvx_sep

end Track4.Sp
