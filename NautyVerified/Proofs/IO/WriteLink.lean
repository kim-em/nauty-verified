import NautyVerified.Proofs.IO.WriteInts
import NautyVerified.Program.IOBlocks

/-!
# The output functions in the dense and the sparse program

`OutEnv` for the linked dense and sparse programs (`nv_syswrite` and
`nv_outbuf` are numbered differently in the two), each fact checked by the
kernel, and `nv_put`, `nv_put_ints` and `nv_flush` meeting their
specifications in both.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified NautyVerified.Logic NautyVerified.Source NautyVerified.Proofs
open NautyVerified.Proofs.IO.PutAux

namespace OutBlock
/-- `nv_syswrite`'s block in the dense program. -/
def denseSw : Common.Values.block := PArith.BinPos.Pos.of_nat 264
/-- `nv_outbuf`'s block in the dense program. -/
def denseOb : Common.Values.block := PArith.BinPos.Pos.of_nat 192
/-- `nv_syswrite`'s block in the sparse program. -/
def sparseSw : Common.Values.block := PArith.BinPos.Pos.of_nat 240
/-- `nv_outbuf`'s block in the sparse program. -/
def sparseOb : Common.Values.block := PArith.BinPos.Pos.of_nat 336
end OutBlock

kernel_rfl dense_find_sw :
  Genv.find_symbol (globalenv dense.locals).genv_genv dense.id.nv_syswrite = some OutBlock.denseSw
kernel_rfl dense_funct_sw :
  Genv.find_funct_ptr (globalenv dense.locals).genv_genv OutBlock.denseSw =
    some (.External (.EF_external Statement.nameSyswrite Statement.sigSyswrite)
      [tptr vuchar, tlong] .Tvoid Common.AST.cc_default)
kernel_rfl dense_find_ob :
  Genv.find_symbol (globalenv dense.locals).genv_genv dense.id.nv_outbuf = some OutBlock.denseOb
kernel_rfl dense_public_ob :
  Genv.public_symbol (globalenv dense.locals).genv_genv dense.id.nv_outbuf = true
kernel_rfl dense_volatile_ob :
  Genv.block_is_volatile (globalenv dense.locals).genv_genv OutBlock.denseOb = true

kernel_rfl sparse_find_sw :
  Genv.find_symbol (globalenv sparse.locals).genv_genv sparse.id.nv_syswrite = some OutBlock.sparseSw
kernel_rfl sparse_funct_sw :
  Genv.find_funct_ptr (globalenv sparse.locals).genv_genv OutBlock.sparseSw =
    some (.External (.EF_external Statement.nameSyswrite Statement.sigSyswrite)
      [tptr vuchar, tlong] .Tvoid Common.AST.cc_default)
kernel_rfl sparse_find_ob :
  Genv.find_symbol (globalenv sparse.locals).genv_genv sparse.id.nv_outbuf = some OutBlock.sparseOb
kernel_rfl sparse_public_ob :
  Genv.public_symbol (globalenv sparse.locals).genv_genv sparse.id.nv_outbuf = true
kernel_rfl sparse_volatile_ob :
  Genv.block_is_volatile (globalenv sparse.locals).genv_genv OutBlock.sparseOb = true

/-- The dense program's `nv_syswrite` and `nv_outbuf`. -/
def OutEnv.dense : OutEnv (globalenv dense.locals) dense.id.nv_syswrite dense.id.nv_outbuf :=
  ⟨_, _, dense_find_sw, dense_funct_sw, dense_find_ob, dense_public_ob, dense_volatile_ob⟩

/-- The sparse program's `nv_syswrite` and `nv_outbuf`. -/
def OutEnv.sparse : OutEnv (globalenv sparse.locals) sparse.id.nv_syswrite sparse.id.nv_outbuf :=
  ⟨_, _, sparse_find_sw, sparse_funct_sw, sparse_find_ob, sparse_public_ob, sparse_volatile_ob⟩

theorem sparse_put_body :
    sparse.fn.nv_put.fn_body = putBody sparse.id.nv_syswrite sparse.id.nv_outbuf := by
  unfold putBody putCore putFlush putSign putCount putCountT putNl putDigits; rfl

theorem sparse_flush_body :
    sparse.fn.nv_flush.fn_body = flushBody sparse.id.nv_syswrite sparse.id.nv_outbuf := rfl

theorem disj_of {l1 l2 : List Common.AST.ident} (h : ∀ a ∈ l1, a ∉ l2) :
    CompCert4Lean.Lib.Coqlib.list_disjoint l1 l2 :=
  fun a _ ha hb hab => h a ha (hab ▸ hb)

theorem params_ne {f : function} (h : (f.fn_params.map Prod.fst ≠
    Source.dense.fn.nextelement.fn_params.map Prod.fst)) : f ≠ Source.dense.fn.nextelement :=
  fun e => h (by rw [e])

theorem dense_put_satisfies (P : List Nat) (x : Int) :
    Satisfies Statement.xi (globalenv dense.locals) (.Internal dense.fn.nv_put)
      (putSpecB dense.id.nv_outbuf P x) :=
  put_satisfies OutEnv.dense dense_put_body rfl rfl rfl (disj_of (by decide +kernel))
    (params_ne (by decide +kernel)) (Logic.unrecorded_of_params (by decide +kernel)) P x

theorem dense_put_ints_satisfies (P : List Nat) (b : Common.Values.block) (ofs : Lib.Integers.ptrofs)
    (xs : List Int) :
    Satisfies Statement.xi (globalenv dense.locals) (.Internal dense.fn.nv_put_ints)
      (putIntsSpecB dense.id.nv_outbuf Program.IOBlock.nvPis P b ofs xs) :=
  put_ints_satisfies PutCore.denseIds (.inl rfl) OutEnv.dense
    (dense.fn.nv_put_ints.fn_body_eq.trans PutCore.dense_ints_body) rfl rfl rfl (disj_of (by decide +kernel))
    (params_ne (by decide +kernel)) (Logic.unrecorded_of_params (by decide +kernel))
    Program.IOBlock.find_nvPis Program.IOBlock.find_nvPutCore Program.IOBlock.funct_nvPutCore
    (fun ba oa xs j pos => PutCore.denseCall_satisfies ba oa xs _ j pos) rfl P b ofs xs

theorem dense_flush_satisfies (P : List Nat) :
    Satisfies Statement.xi (globalenv dense.locals) (.Internal dense.fn.nv_flush)
      (flushSpecB dense.id.nv_outbuf P) :=
  flush_satisfies OutEnv.dense dense_flush_body rfl rfl (disj_of (by decide +kernel))
    (params_ne (by decide +kernel)) (Logic.unrecorded_of_params (by decide +kernel)) P

theorem sparse_put_satisfies (P : List Nat) (x : Int) :
    Satisfies Statement.xi (globalenv sparse.locals) (.Internal sparse.fn.nv_put)
      (putSpecB sparse.id.nv_outbuf P x) :=
  put_satisfies OutEnv.sparse sparse_put_body rfl rfl rfl (disj_of (by decide +kernel))
    (params_ne (by decide +kernel)) (Logic.unrecorded_of_params (by decide +kernel)) P x

theorem sparse_put_ints_satisfies (P : List Nat) (b : Common.Values.block) (ofs : Lib.Integers.ptrofs)
    (xs : List Int) :
    Satisfies Statement.xi (globalenv sparse.locals) (.Internal sparse.fn.nv_put_ints)
      (putIntsSpecB sparse.id.nv_outbuf Program.SparseIOBlock.nvPis P b ofs xs) :=
  put_ints_satisfies PutCore.sparseIds (.inr rfl) OutEnv.sparse
    (sparse.fn.nv_put_ints.fn_body_eq.trans PutCore.sparse_ints_body) rfl rfl rfl (disj_of (by decide +kernel))
    (params_ne (by decide +kernel)) (Logic.unrecorded_of_params (by decide +kernel))
    Program.SparseIOBlock.find_nvPis Program.SparseIOBlock.find_nvPutCore Program.SparseIOBlock.funct_nvPutCore
    (fun ba oa xs j pos => PutCore.sparseCall_satisfies ba oa xs _ j pos) rfl P b ofs xs

theorem sparse_flush_satisfies (P : List Nat) :
    Satisfies Statement.xi (globalenv sparse.locals) (.Internal sparse.fn.nv_flush)
      (flushSpecB sparse.id.nv_outbuf P) :=
  flush_satisfies OutEnv.sparse sparse_flush_body rfl rfl (disj_of (by decide +kernel))
    (params_ne (by decide +kernel)) (Logic.unrecorded_of_params (by decide +kernel)) P

#print axioms dense_put_ints_satisfies
#print axioms sparse_put_ints_satisfies

end NautyVerified.Proofs.IO
