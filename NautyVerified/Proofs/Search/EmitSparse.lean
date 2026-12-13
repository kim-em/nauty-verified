import NautyVerified.Proofs.Search.Emit
import NautyVerified.Program.Sparse

/-!
# The sparse harness's automorphism callback

`sparse_main.c`'s `emit_generator` has the Clight of `dense_main.c`'s, and the
sparse program links `nv_io.c`'s `nv_read` and `nv_write` over its own
`nv_getc`/`nv_putc` (`ioSparse`), so `automCb_emitAt` gives `AutomCb` for its
block in `sparseGe`.
-/

namespace NautyVerified.Proofs.Search

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.AST CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified NautyVerified.Program NautyVerified.Source

namespace SparseBlock
/-- `sparse_main.c`'s `emit_generator`. -/
def emitGenerator : Common.Values.block := PArith.BinPos.Pos.of_nat 234
/-- The harness's `nv_read`. -/
def nvRead : Common.Values.block := PArith.BinPos.Pos.of_nat 357
/-- The harness's `nv_write`. -/
def nvWrite : Common.Values.block := PArith.BinPos.Pos.of_nat 2
/-- The shim's `nv_getc`. -/
def nvGetc : Common.Values.block := PArith.BinPos.Pos.of_nat 174
/-- The shim's `nv_putc`. -/
def nvPutc : Common.Values.block := PArith.BinPos.Pos.of_nat 332
end SparseBlock

kernel_rfl sparse_find_nvRead :
  Genv.find_symbol sparseGe.genv_genv dense.id.nv_read = some SparseBlock.nvRead
kernel_rfl sparse_find_nvWrite :
  Genv.find_symbol sparseGe.genv_genv dense.id.nv_write = some SparseBlock.nvWrite
kernel_rfl sparse_funct_nvRead : Genv.find_funct_ptr sparseGe.genv_genv SparseBlock.nvRead =
  some (.Internal sparse.fn.nv_read)
kernel_rfl sparse_funct_nvWrite : Genv.find_funct_ptr sparseGe.genv_genv SparseBlock.nvWrite =
  some (.Internal sparse.fn.nv_write)
kernel_rfl sparse_find_nvGetc :
  Genv.find_symbol sparseGe.genv_genv sparse.id.nv_getc = some SparseBlock.nvGetc
kernel_rfl sparse_find_nvPutc :
  Genv.find_symbol sparseGe.genv_genv sparse.id.nv_putc = some SparseBlock.nvPutc
kernel_rfl sparse_funct_nvGetc : Genv.find_funct_ptr sparseGe.genv_genv SparseBlock.nvGetc =
  some (.External (.EF_external Statement.nameGetc Statement.sigGetc) [] tint cc_default)
kernel_rfl sparse_funct_nvPutc : Genv.find_funct_ptr sparseGe.genv_genv SparseBlock.nvPutc =
  some (.External (.EF_external Statement.namePutc Statement.sigPutc) [tint] .Tvoid cc_default)

theorem sparse_read_body :
    sparse.fn.nv_read.fn_body = IO.readBody sparse.id.nv_getc sparse.id.nv_fail := by
  rw [sparse.fn.nv_read.fn_body_eq]; with_unfolding_all rfl

theorem sparse_write_body : sparse.fn.nv_write.fn_body = IO.writeBody sparse.id.nv_putc := by
  rw [sparse.fn.nv_write.fn_body_eq]; with_unfolding_all rfl

theorem sparse_write_disjoint :
    CompCert4Lean.Lib.Coqlib.list_disjoint [IO.W.x] (var_names sparse.fn.nv_write.fn_temps) := by
  intro a b ha hb; simp only [List.mem_singleton] at ha; subst ha; revert b hb; decide +kernel

/-- The sparse program's `nv_getc` and `nv_putc`. -/
def shimSparse : IO.ShimEnv sparseGe sparse.id.nv_getc sparse.id.nv_putc :=
  ⟨_, _, sparse_find_nvGetc, sparse_find_nvPutc, sparse_funct_nvGetc, sparse_funct_nvPutc⟩

/-- The sparse program's `nv_read` and `nv_write`. -/
def ioSparse : Harness.IOEnv sparseGe where
  nvRead := SparseBlock.nvRead
  nvWrite := SparseBlock.nvWrite
  fRead := sparse.fn.nv_read
  fWrite := sparse.fn.nv_write
  find_nvRead := sparse_find_nvRead
  find_nvWrite := sparse_find_nvWrite
  funct_nvRead := sparse_funct_nvRead
  funct_nvWrite := sparse_funct_nvWrite
  ty_read := rfl
  ty_write := rfl
  sat_read := Harness.read_satisfiesB shimSparse sparse_read_body rfl rfl rfl
    (fun eq => absurd (congrArg (fun g : function => g.fn_params.map Prod.fst) eq) (by decide +kernel))
    (Logic.unrecorded_of_params (by decide +kernel))
  sat_write := Harness.write_satisfiesB shimSparse sparse_write_body rfl rfl sparse_write_disjoint
    (fun eq => absurd (congrArg (fun g : function => g.fn_params.map Prod.fst) eq) (by decide +kernel))
    (Logic.unrecorded_of_params (by decide +kernel))
kernel_rfl sparse_find_emitGenerator :
  Genv.find_symbol sparseGe.genv_genv sparse.id.«sparse_main:emit_generator» =
    some SparseBlock.emitGenerator
kernel_rfl sparse_funct_emitGenerator :
  Genv.find_funct_ptr sparseGe.genv_genv SparseBlock.emitGenerator =
    some (.Internal dense.fn.«dense_main:emit_generator»)

attribute [local instance] NautyEnv.sparse in
theorem automCb_emit_sparse : AutomCb Statement.xi SparseBlock.emitGenerator :=
  automCb_emitAt ioSparse sparse_funct_emitGenerator

end NautyVerified.Proofs.Search
