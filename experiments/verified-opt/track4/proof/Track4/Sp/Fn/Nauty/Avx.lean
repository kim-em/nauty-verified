import Kraken.Attribute

/-!
# `use_sp_nauty_avx` (spNautyA; not a port)

The sparse `nauty()` chain's counterpart of `Fn/TargetcellCore.lean`'s `use_prune_avx`. From
`Sp/Fn/Nauty/Frame.lean` on, both `Track4.Fn.KStep` (through dense image-free leaves such as
`Fn.Memset`) and `Track4.Sp.Fn.KStep` register the same 16-byte `kspec` lemmas, which makes
`kstep` reject `movdqu`/`movups`. Unlike the first-path chain, `Sp/Fn/Shortprune`'s `Prune` copy
is not in this chain, so `use_sp_prune_avx` (which drops both `KStep` pairs) would leave none.
This command drops every copy except `Track4.Sp.Fn`'s (`Sp/Fn/KStep.lean`) until the end of the
current section.
-/

namespace Track4.Sp

syntax (name := useSpNautyAvx) "use_sp_nauty_avx" : command

open Lean Elab Command in
@[command_elab useSpNautyAvx] def elabUseSpNautyAvx : CommandElab := fun _ =>
  modifyEnv fun env => kspecExtension.modifyState env fun s =>
    (((((s.erase `Track4.Fn.loadAvx_sep).erase `Track4.Fn.storeAvx_sep).erase
      `Track4.Fn.Prune.loadAvx_sep).erase `Track4.Fn.Prune.storeAvx_sep).erase
      `Track4.Sp.Fn.Prune.loadAvx_sep).erase `Track4.Sp.Fn.Prune.storeAvx_sep

end Track4.Sp
