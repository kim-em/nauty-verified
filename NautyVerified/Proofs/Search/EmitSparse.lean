import NautyVerified.Proofs.Search.Emit
import NautyVerified.Program.Sparse

/-!
# The sparse harness's automorphism callback

`sparse_main.c`'s `emit_generator` is `emitFnOf` for the sparse program's
`op` and output functions, and the sparse program links `nv_io.c`'s `nv_put`,
`nv_put_ints` and `nv_flush` (`putSparse`), so `automCb_emitAt` gives
`AutomCb` for its block in `sparseGe`.
-/

namespace NautyVerified.Proofs.Search

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.AST CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified NautyVerified.Program NautyVerified.Source

namespace SparseBlock
/-- `sparse_main.c`'s `emit_generator`. -/
def emitGenerator : Common.Values.block := PArith.BinPos.Pos.of_nat 196
end SparseBlock

/-- The sparse program's output functions. -/
def putSparse : Harness.PutEnv sparseGe where
  ob := sparse.id.nv_outbuf
  idPut := sparse.id.nv_put
  idPutInts := sparse.id.nv_put_ints
  idFlush := sparse.id.nv_flush
  bPut := SparseIOBlock.nvPut
  bPutInts := SparseIOBlock.nvPutInts
  bFlush := SparseIOBlock.nvFlush
  bPis := SparseIOBlock.nvPis
  fPut := sparse.fn.nv_put
  fPutInts := sparse.fn.nv_put_ints
  fFlush := sparse.fn.nv_flush
  find_put := SparseIOBlock.find_nvPut
  find_putInts := SparseIOBlock.find_nvPutInts
  find_flush := SparseIOBlock.find_nvFlush
  funct_put := SparseIOBlock.funct_nvPut
  funct_putInts := SparseIOBlock.funct_nvPutInts
  funct_flush := SparseIOBlock.funct_nvFlush
  ty_put := rfl
  ty_putInts := rfl
  ty_flush := rfl
  sat_put := IO.sparse_put_satisfies
  sat_putInts := IO.sparse_put_ints_satisfies
  sat_flush := IO.sparse_flush_satisfies

kernel_rfl sparse_find_emitGenerator :
  Genv.find_symbol sparseGe.genv_genv sparse.id.«sparse_main:emit_generator» =
    some SparseBlock.emitGenerator
kernel_rfl sparse_funct_emitGenerator :
  Genv.find_funct_ptr sparseGe.genv_genv SparseBlock.emitGenerator =
    some (.Internal (emitFnOf (idOf 66253) sparse.id.nv_put sparse.id.nv_put_ints sparse.id.nv_flush))

attribute [local instance] NautyEnv.sparse in
theorem automCb_emit_sparse : AutomCb Statement.xi SparseBlock.emitGenerator :=
  automCb_emitAt putSparse rfl rfl (op := idOf 66253) (by decide) sparse_funct_emitGenerator

end NautyVerified.Proofs.Search
