import CaLift
import CaRealize
import SparseCaPrograms

/-!
# The linked `cheapautom` and `cheapautom_sg`

`caProgram` (dense ELF) and `sparseCaProgram` (sparse ELF) are generated (`CaPrograms`,
`SparseCaPrograms`); each is `caBody` behind its entry label, by `rfl` (`caProgram_eq`,
`sparseCaProgram_eq`). `ca_native_dense` and `ca_native_sparse`: under every layout (the
end-to-end theorems use `linkedCaLayout` and `sparseCaLayout`, the ELFs' addresses) the
linked bytes meet `CaAsm.CaNative` (`CaAsm.ca_native_of`), so they realize
`Footprint.Sem CheapautomLeaf.spec` with the register arguments `rdi, rsi, rdx, rcx`
(`ca_realizes_dense`, `ca_realizes_sparse`, by `Abi.ca_realizes`).
-/

namespace NautyVerified.Hybrid.Abi

/-- The linked `cheapautom` (dense). -/
abbrev caExe [Kraken.WellFormedLayout caProgram] : Executable := caProgram.toExecutable

/-- The linked `cheapautom_sg` (sparse). -/
abbrev sparseCaExe [Kraken.WellFormedLayout sparseCaProgram] : Executable := sparseCaProgram.toExecutable

theorem ca_native_dense [Kraken.WellFormedLayout caProgram] : CaAsm.CaNative caExe :=
  CaAsm.ca_native_of caProgram "cheapautom" caProgram_eq

theorem ca_native_sparse [Kraken.WellFormedLayout sparseCaProgram] : CaAsm.CaNative sparseCaExe :=
  CaAsm.ca_native_of sparseCaProgram "cheapautom_sg" sparseCaProgram_eq

/-- The linked bytes of the dense `cheapautom` realize its footprint semantics. -/
theorem ca_realizes_dense [Kraken.WellFormedLayout caProgram] :
    Realizes caExe (Footprint.Sem CheapautomLeaf.spec) [.DI, .SI, .DX, .CX] (fun _ _ => True) :=
  ca_realizes ca_native_dense

/-- The linked bytes of the sparse `cheapautom_sg` realize the same footprint semantics. -/
theorem ca_realizes_sparse [Kraken.WellFormedLayout sparseCaProgram] :
    Realizes sparseCaExe (Footprint.Sem CheapautomLeaf.spec) [.DI, .SI, .DX, .CX] (fun _ _ => True) :=
  ca_realizes ca_native_sparse

end NautyVerified.Hybrid.Abi
