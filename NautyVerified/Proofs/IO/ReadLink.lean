import NautyVerified.Proofs.IO.Read
import NautyVerified.Proofs.IO.WriteLink
import NautyVerified.Program.IOBlocks

/-!
# The input functions in the dense and the sparse program

`InEnv` for the linked dense and sparse programs (`nv_sysread` and
`nv_inbuf` are numbered differently in the two, as are `nv_read`'s locals
`st` and `u`), each fact checked by the kernel, and `nv_read` and
`nv_read_ints` meeting their specifications in both.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified NautyVerified.Logic NautyVerified.Source NautyVerified.Proofs

kernel_rfl dense_public_ib :
  Genv.public_symbol (globalenv dense.locals).genv_genv dense.id.nv_inbuf = true
kernel_rfl dense_volatile_ib :
  Genv.block_is_volatile (globalenv dense.locals).genv_genv Program.IOBlock.nvInbuf = true
kernel_rfl sparse_public_ib :
  Genv.public_symbol (globalenv sparse.locals).genv_genv sparse.id.nv_inbuf = true
kernel_rfl sparse_volatile_ib :
  Genv.block_is_volatile (globalenv sparse.locals).genv_genv Program.SparseIOBlock.nvInbuf = true

/-- The dense program's `nv_sysread` and `nv_inbuf`. -/
def InEnv.dense : InEnv (globalenv dense.locals) dense.id.nv_sysread dense.id.nv_inbuf :=
  ⟨_, _, Program.IOBlock.find_nvSysread, Program.IOBlock.find_nvInbuf, Program.IOBlock.funct_nvSysread,
    dense_public_ib, dense_volatile_ib⟩

/-- The sparse program's `nv_sysread` and `nv_inbuf`. -/
def InEnv.sparse : InEnv (globalenv sparse.locals) sparse.id.nv_sysread sparse.id.nv_inbuf :=
  ⟨_, _, Program.SparseIOBlock.find_nvSysread, Program.SparseIOBlock.find_nvInbuf,
    Program.SparseIOBlock.funct_nvSysread, sparse_public_ib, sparse_volatile_ib⟩

/-- The fast path's pointer `q` (dense and sparse number it differently) is none of the
other temporaries the proofs track. -/
theorem qok_dense : QOk dense.id.q 703 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
theorem qok_sparse : QOk sparse.id.q 703 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

theorem sparse_read_body :
    sparse.fn.nv_read.fn_body =
      readBody sparse.id.st sparse.id.u sparse.id.q sparse.id.nv_sysread sparse.id.nv_fail sparse.id.nv_inbuf := by
  with_unfolding_all rfl

theorem sparse_readInts_body :
    sparse.fn.nv_read_ints.fn_body =
      readIntsBody sparse.id.st sparse.id.u sparse.id.q sparse.id.nv_sysread sparse.id.nv_fail sparse.id.nv_inbuf := by
  with_unfolding_all rfl

theorem dense_read_satisfies (σ : Statement.InState) (pos len : Nat) (rem : List Nat) (x : Int)
    (rem' : List Nat) :
    Satisfies Statement.xi (globalenv dense.locals) (.Internal dense.fn.nv_read)
      (readSpecB dense.id.nv_inbuf σ pos len rem x rem') :=
  read_satisfies InEnv.dense qok_dense dense_read_body rfl rfl rfl (disj_of (by decide +kernel))
    (params_ne (by decide +kernel)) (Logic.unrecorded_of_params (by decide +kernel)) (by decide) (by decide) σ pos len rem x rem'

theorem dense_readInts_satisfies (σ : Statement.InState) (pos len : Nat) (rem : List Nat)
    (xs : List Int) (rem' : List Nat) (b : Common.Values.block) (ofs : Lib.Integers.ptrofs) :
    Satisfies Statement.xi (globalenv dense.locals) (.Internal dense.fn.nv_read_ints)
      (readIntsSpecB dense.id.nv_inbuf σ pos len rem xs rem' b ofs) :=
  readInts_satisfies InEnv.dense qok_dense dense_readInts_body rfl rfl rfl (disj_of (by decide +kernel))
    (params_ne (by decide +kernel)) (Logic.unrecorded_of_params (by decide +kernel)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) σ pos len rem xs rem' b ofs

theorem sparse_read_satisfies (σ : Statement.InState) (pos len : Nat) (rem : List Nat) (x : Int)
    (rem' : List Nat) :
    Satisfies Statement.xi (globalenv sparse.locals) (.Internal sparse.fn.nv_read)
      (readSpecB sparse.id.nv_inbuf σ pos len rem x rem') :=
  read_satisfies InEnv.sparse qok_sparse sparse_read_body rfl rfl rfl (disj_of (by decide +kernel))
    (params_ne (by decide +kernel)) (Logic.unrecorded_of_params (by decide +kernel)) (by decide) (by decide) σ pos len rem x rem'

theorem sparse_readInts_satisfies (σ : Statement.InState) (pos len : Nat) (rem : List Nat)
    (xs : List Int) (rem' : List Nat) (b : Common.Values.block) (ofs : Lib.Integers.ptrofs) :
    Satisfies Statement.xi (globalenv sparse.locals) (.Internal sparse.fn.nv_read_ints)
      (readIntsSpecB sparse.id.nv_inbuf σ pos len rem xs rem' b ofs) :=
  readInts_satisfies InEnv.sparse qok_sparse sparse_readInts_body rfl rfl rfl (disj_of (by decide +kernel))
    (params_ne (by decide +kernel)) (Logic.unrecorded_of_params (by decide +kernel)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) σ pos len rem xs rem' b ofs

end NautyVerified.Proofs.IO
