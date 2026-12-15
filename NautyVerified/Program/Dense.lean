import NautyVerified.Source.Dense

/-!
# The linked dense program's global environment

The global environment `ge` of `dense.locals`, the blocks of the globals the
proofs use, and the functions at those blocks, each fact checked by the kernel.
-/

namespace NautyVerified.Program

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Source

/-- The global environment of the linked dense program. -/
abbrev ge : genv := globalenv dense.locals

namespace Block
def nextelement : Common.Values.block := PArith.BinPos.Pos.of_nat 13
def leftbit : Common.Values.block := PArith.BinPos.Pos.of_nat 296
/-- naugraph.c's static `refine_trivial`, `refine`'s outlined trivial-splitter pass. -/
def refineTrivial : Common.Values.block := PArith.BinPos.Pos.of_nat 40
/-- nautil.c's static `bit[64]`. -/
def nautilBit : Common.Values.block := PArith.BinPos.Pos.of_nat 225
/-- naugraph.c's `refine_cells`, `refine`'s outlined nontrivial-splitter cell loop. -/
def refineCells : Common.Values.block := PArith.BinPos.Pos.of_nat 302
/-- naugraph.c's `bestcell_core`, `bestcell`'s outlined cell scan. -/
def bestcellCore : Common.Values.block := PArith.BinPos.Pos.of_nat 320
/-- naugraph.c's `isautom_core`, `isautom`'s body. -/
def isautomCore : Common.Values.block := PArith.BinPos.Pos.of_nat 17
/-- naugraph.c's `refine_core`, `refine`'s body after its allocations. -/
def refineCore : Common.Values.block := PArith.BinPos.Pos.of_nat 214
/-- naugraph.c's `permset_core`, `testcanlab`'s and `updatecan`'s `permset`. -/
def permsetCore : Common.Values.block := PArith.BinPos.Pos.of_nat 196
end Block

kernel_rfl find_nextelement :
  Genv.find_symbol ge.genv_genv dense.id.nextelement = some Block.nextelement

kernel_rfl find_leftbit :
  Genv.find_symbol ge.genv_genv dense.id.«nautil:leftbit» = some Block.leftbit

kernel_rfl find_nautilBit :
  Genv.find_symbol ge.genv_genv dense.id.«nautil:bit» = some Block.nautilBit

kernel_rfl find_refineTrivial :
  Genv.find_symbol ge.genv_genv dense.id.refine_trivial = some Block.refineTrivial

kernel_rfl funct_refineTrivial :
  Genv.find_funct_ptr ge.genv_genv Block.refineTrivial =
    some (.Internal dense.fn.refine_trivial)

kernel_rfl find_refineCells :
  Genv.find_symbol ge.genv_genv dense.id.refine_cells = some Block.refineCells

kernel_rfl funct_refineCells :
  Genv.find_funct_ptr ge.genv_genv Block.refineCells = some (.Internal dense.fn.refine_cells)

kernel_rfl find_bestcellCore :
  Genv.find_symbol ge.genv_genv dense.id.bestcell_core = some Block.bestcellCore

kernel_rfl funct_bestcellCore :
  Genv.find_funct_ptr ge.genv_genv Block.bestcellCore = some (.Internal dense.fn.bestcell_core)

kernel_rfl find_isautomCore :
  Genv.find_symbol ge.genv_genv dense.id.isautom_core = some Block.isautomCore

kernel_rfl funct_isautomCore :
  Genv.find_funct_ptr ge.genv_genv Block.isautomCore = some (.Internal dense.fn.isautom_core)

kernel_rfl find_refineCore :
  Genv.find_symbol ge.genv_genv dense.id.refine_core = some Block.refineCore

kernel_rfl funct_refineCore :
  Genv.find_funct_ptr ge.genv_genv Block.refineCore = some (.Internal dense.fn.refine_core)

kernel_rfl find_permsetCore :
  Genv.find_symbol ge.genv_genv dense.id.permset_core = some Block.permsetCore

kernel_rfl funct_permsetCore :
  Genv.find_funct_ptr ge.genv_genv Block.permsetCore = some (.Internal dense.fn.permset_core)

kernel_rfl funct_nextelement :
  Genv.find_funct_ptr ge.genv_genv Block.nextelement = some (.Internal dense.fn.nextelement)

end NautyVerified.Program
