import NautyVerified.Program.Dense
import NautyVerified.Program.Sparse
import NautyVerified.Statement.IOModel
import NautyVerified.Proofs.Syntax

/-!
# The blocks of the I/O globals

The blocks of `nv_io.c`'s functions and of the shim's functions and buffers
(`c/harness/nv_sys.h`) in the linked dense and sparse programs, and the
definitions at those blocks, each fact checked by the kernel.
-/

namespace NautyVerified.Program

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Source NautyVerified.Proofs

namespace IOBlock
/-- The dense program's block of harness's `nv_read`. -/
def nvRead : Common.Values.block := PArith.BinPos.Pos.of_nat 323
/-- The dense program's block of harness's `nv_read_ints`. -/
def nvReadInts : Common.Values.block := PArith.BinPos.Pos.of_nat 322
/-- The dense program's block of harness's `nv_put`. -/
def nvPut : Common.Values.block := PArith.BinPos.Pos.of_nat 5
/-- The dense program's block of harness's `nv_put_ints`. -/
def nvPutInts : Common.Values.block := PArith.BinPos.Pos.of_nat 186
/-- The dense program's block of harness's `nv_flush`. -/
def nvFlush : Common.Values.block := PArith.BinPos.Pos.of_nat 94
/-- The dense program's block of shim's `nv_sysread`. -/
def nvSysread : Common.Values.block := PArith.BinPos.Pos.of_nat 193
/-- The dense program's block of shim's `nv_syswrite`. -/
def nvSyswrite : Common.Values.block := PArith.BinPos.Pos.of_nat 101
/-- The dense program's block of shim's `nv_fail`. -/
def nvFail : Common.Values.block := PArith.BinPos.Pos.of_nat 263
/-- The dense program's block of shim's `nv_inbuf`. -/
def nvInbuf : Common.Values.block := PArith.BinPos.Pos.of_nat 319
/-- The dense program's block of shim's `nv_outbuf`. -/
def nvOutbuf : Common.Values.block := PArith.BinPos.Pos.of_nat 14
end IOBlock

namespace IOBlock
kernel_rfl find_nvRead : Genv.find_symbol ge.genv_genv dense.id.nv_read = some nvRead
kernel_rfl find_nvReadInts : Genv.find_symbol ge.genv_genv dense.id.nv_read_ints = some nvReadInts
kernel_rfl find_nvPut : Genv.find_symbol ge.genv_genv dense.id.nv_put = some nvPut
kernel_rfl find_nvPutInts : Genv.find_symbol ge.genv_genv dense.id.nv_put_ints = some nvPutInts
kernel_rfl find_nvFlush : Genv.find_symbol ge.genv_genv dense.id.nv_flush = some nvFlush
kernel_rfl find_nvSysread : Genv.find_symbol ge.genv_genv dense.id.nv_sysread = some nvSysread
kernel_rfl find_nvSyswrite : Genv.find_symbol ge.genv_genv dense.id.nv_syswrite = some nvSyswrite
kernel_rfl find_nvFail : Genv.find_symbol ge.genv_genv dense.id.nv_fail = some nvFail
kernel_rfl find_nvInbuf : Genv.find_symbol ge.genv_genv dense.id.nv_inbuf = some nvInbuf
kernel_rfl find_nvOutbuf : Genv.find_symbol ge.genv_genv dense.id.nv_outbuf = some nvOutbuf
kernel_rfl funct_nvRead :
  Genv.find_funct_ptr ge.genv_genv nvRead = some (.Internal dense.fn.nv_read)
kernel_rfl funct_nvReadInts :
  Genv.find_funct_ptr ge.genv_genv nvReadInts = some (.Internal dense.fn.nv_read_ints)
kernel_rfl funct_nvPut :
  Genv.find_funct_ptr ge.genv_genv nvPut = some (.Internal dense.fn.nv_put)
kernel_rfl funct_nvPutInts :
  Genv.find_funct_ptr ge.genv_genv nvPutInts = some (.Internal dense.fn.nv_put_ints)
kernel_rfl funct_nvFlush :
  Genv.find_funct_ptr ge.genv_genv nvFlush = some (.Internal dense.fn.nv_flush)
-- The shim's buffers: `volatile unsigned char[NV_CAP]`, volatile, without initialiser.
kernel_rfl var_nvInbuf : Genv.find_var_info ge.genv_genv nvInbuf =
  some { gvar_info := tarray (.Tint .I8 .Unsigned vattr) 32768, gvar_init := [],
         gvar_readonly := false, gvar_volatile := true }
kernel_rfl var_nvOutbuf : Genv.find_var_info ge.genv_genv nvOutbuf =
  some { gvar_info := tarray (.Tint .I8 .Unsigned vattr) 32768, gvar_init := [],
         gvar_readonly := false, gvar_volatile := true }
kernel_rfl funct_nvSysread : Genv.find_funct_ptr ge.genv_genv nvSysread =
  some (.External (.EF_external Statement.nameSysread Statement.sigSysread)
    [tptr (.Tint .I8 .Unsigned vattr), tlong] tlong Common.AST.cc_default)
kernel_rfl funct_nvSyswrite : Genv.find_funct_ptr ge.genv_genv nvSyswrite =
  some (.External (.EF_external Statement.nameSyswrite Statement.sigSyswrite)
    [tptr (.Tint .I8 .Unsigned vattr), tlong] .Tvoid Common.AST.cc_default)
end IOBlock

namespace SparseIOBlock
/-- The sparse program's block of harness's `nv_read`. -/
def nvRead : Common.Values.block := PArith.BinPos.Pos.of_nat 362
/-- The sparse program's block of harness's `nv_read_ints`. -/
def nvReadInts : Common.Values.block := PArith.BinPos.Pos.of_nat 226
/-- The sparse program's block of harness's `nv_put`. -/
def nvPut : Common.Values.block := PArith.BinPos.Pos.of_nat 128
/-- The sparse program's block of harness's `nv_put_ints`. -/
def nvPutInts : Common.Values.block := PArith.BinPos.Pos.of_nat 308
/-- The sparse program's block of harness's `nv_flush`. -/
def nvFlush : Common.Values.block := PArith.BinPos.Pos.of_nat 76
/-- The sparse program's block of shim's `nv_sysread`. -/
def nvSysread : Common.Values.block := PArith.BinPos.Pos.of_nat 332
/-- The sparse program's block of shim's `nv_syswrite`. -/
def nvSyswrite : Common.Values.block := PArith.BinPos.Pos.of_nat 31
/-- The sparse program's block of shim's `nv_fail`. -/
def nvFail : Common.Values.block := PArith.BinPos.Pos.of_nat 229
/-- The sparse program's block of shim's `nv_inbuf`. -/
def nvInbuf : Common.Values.block := PArith.BinPos.Pos.of_nat 249
/-- The sparse program's block of shim's `nv_outbuf`. -/
def nvOutbuf : Common.Values.block := PArith.BinPos.Pos.of_nat 156
end SparseIOBlock

namespace SparseIOBlock
kernel_rfl find_nvRead : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_read = some nvRead
kernel_rfl find_nvReadInts : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_read_ints = some nvReadInts
kernel_rfl find_nvPut : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_put = some nvPut
kernel_rfl find_nvPutInts : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_put_ints = some nvPutInts
kernel_rfl find_nvFlush : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_flush = some nvFlush
kernel_rfl find_nvSysread : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_sysread = some nvSysread
kernel_rfl find_nvSyswrite : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_syswrite = some nvSyswrite
kernel_rfl find_nvFail : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_fail = some nvFail
kernel_rfl find_nvInbuf : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_inbuf = some nvInbuf
kernel_rfl find_nvOutbuf : Genv.find_symbol sparseGe.genv_genv sparse.id.nv_outbuf = some nvOutbuf
kernel_rfl funct_nvRead :
  Genv.find_funct_ptr sparseGe.genv_genv nvRead = some (.Internal sparse.fn.nv_read)
kernel_rfl funct_nvReadInts :
  Genv.find_funct_ptr sparseGe.genv_genv nvReadInts = some (.Internal sparse.fn.nv_read_ints)
kernel_rfl funct_nvPut :
  Genv.find_funct_ptr sparseGe.genv_genv nvPut = some (.Internal sparse.fn.nv_put)
kernel_rfl funct_nvPutInts :
  Genv.find_funct_ptr sparseGe.genv_genv nvPutInts = some (.Internal sparse.fn.nv_put_ints)
kernel_rfl funct_nvFlush :
  Genv.find_funct_ptr sparseGe.genv_genv nvFlush = some (.Internal sparse.fn.nv_flush)
-- The shim's buffers: `volatile unsigned char[NV_CAP]`, volatile, without initialiser.
kernel_rfl var_nvInbuf : Genv.find_var_info sparseGe.genv_genv nvInbuf =
  some { gvar_info := tarray (.Tint .I8 .Unsigned vattr) 32768, gvar_init := [],
         gvar_readonly := false, gvar_volatile := true }
kernel_rfl var_nvOutbuf : Genv.find_var_info sparseGe.genv_genv nvOutbuf =
  some { gvar_info := tarray (.Tint .I8 .Unsigned vattr) 32768, gvar_init := [],
         gvar_readonly := false, gvar_volatile := true }
kernel_rfl funct_nvSysread : Genv.find_funct_ptr sparseGe.genv_genv nvSysread =
  some (.External (.EF_external Statement.nameSysread Statement.sigSysread)
    [tptr (.Tint .I8 .Unsigned vattr), tlong] tlong Common.AST.cc_default)
kernel_rfl funct_nvSyswrite : Genv.find_funct_ptr sparseGe.genv_genv nvSyswrite =
  some (.External (.EF_external Statement.nameSyswrite Statement.sigSyswrite)
    [tptr (.Tint .I8 .Unsigned vattr), tlong] .Tvoid Common.AST.cc_default)
end SparseIOBlock

end NautyVerified.Program
