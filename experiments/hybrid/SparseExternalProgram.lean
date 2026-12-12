import ExternalProgram
import NautyVerified.Build.SparsePostAllocationTailData

/-! The sparse harness with `nextelement` declared external, as in
`ExternalProgram.lean` for dense. The JSON export lives in
`SparseExternalJson.lean`, so this module can be imported next to the dense one. -/

namespace NautyVerified.Hybrid.Sparse

open CompCert4Lean Cfrontend Common.AST

/-- The compiled sparse callers with just the replaced definition delegated to Kraken. -/
def externalTarget : X86.Asm.program :=
  { Build.sparseAsm.program with prog_defs := Build.sparseAsm.program.prog_defs.map fun (id, gd) =>
      (id, if id = Source.sparse.id.nextelement then .Gfun (.External leafFunction) else gd) }

def externalSource : Clight.program :=
  { Source.sparse.locals with prog_defs := Source.sparse.locals.prog_defs.map fun (id, gd) =>
      let original := Source.sparse.fn.nextelement
      let fd := Ctypes.fundef.External leafFunction (Ctypes.type_of_params original.fn_params)
        original.fn_return original.fn_callconv
      (id, if id = Source.sparse.id.nextelement then .Gfun fd else gd) }

def compileExternal := Driver.Compiler.transf_clight2_program Build.config (Prototype.selectionFor Build.config)
  Build.inlining (Allocator.regalloc Build.config .empty) Prototype.enumeration externalSource

def compileExternalJson : Except String Lean.Json := do
  let .OK actual := compileExternal | throw "externalized sparse program failed to compile"
  let expected ← Prototype.enc_AProgram Prototype.codecFuel externalTarget
  let output ← Prototype.enc_AProgram Prototype.codecFuel actual
  if output != expected then throw "compiler output differs from the sparse external target"
  return Lean.Json.mkObj [("format", .str Prototype.formatVersion), ("target", .str "x86_64-linux-sysv-O0"),
    ("allocator", .str "irc"), ("program", output)]

end NautyVerified.Hybrid.Sparse
