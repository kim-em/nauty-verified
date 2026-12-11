import CompCert4Lean.Driver.ClightCompiler
import NautyVerified.Build.DensePostAllocationTailData

namespace NautyVerified.Hybrid

open CompCert4Lean Cfrontend Common.AST

def leafSignature : Common.AST.signature :=
  ⟨[.Xptr, .Xint, .Xint], .Xint, Common.AST.cc_default⟩

def leafName := Prototype.rocqString "nextelement"
def leafFunction := Common.AST.EF_external leafName leafSignature

/-- The compiled callers with just the replaced definition delegated to Kraken. -/
def externalTarget : X86.Asm.program :=
  { Build.denseAsm.program with prog_defs := Build.denseAsm.program.prog_defs.map fun (id, gd) =>
      (id, if id = Source.dense.id.nextelement then .Gfun (.External leafFunction) else gd) }

def externalSource : Clight.program :=
  { Source.dense.locals with prog_defs := Source.dense.locals.prog_defs.map fun (id, gd) =>
      let original := Source.dense.fn.nextelement
      let fd := Ctypes.fundef.External leafFunction (Ctypes.type_of_params original.fn_params)
        original.fn_return original.fn_callconv
      (id, if id = Source.dense.id.nextelement then .Gfun fd else gd) }

def compileExternal := Driver.Compiler.transf_clight2_program Build.config (Prototype.selectionFor Build.config)
  Build.inlining (Allocator.regalloc Build.config .empty) Prototype.enumeration externalSource

/-- Export the result of compiling the program with an external leaf.
    The complete interchange is checked against the fixed target used by the call proofs. -/
def compileExternalJson : Except String Lean.Json := do
  let .OK actual := compileExternal | throw "externalized dense program failed to compile"
  let expected ← Prototype.enc_AProgram Prototype.codecFuel externalTarget
  let output ← Prototype.enc_AProgram Prototype.codecFuel actual
  if output != expected then throw "compiler output differs from the external target"
  return Lean.Json.mkObj [("format", .str Prototype.formatVersion), ("target", .str "x86_64-linux-sysv-O0"),
    ("allocator", .str "irc"), ("program", output)]

end NautyVerified.Hybrid

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an output path for the assembly interchange")
  IO.FS.writeFile path (← IO.ofExcept NautyVerified.Hybrid.compileExternalJson).compress
