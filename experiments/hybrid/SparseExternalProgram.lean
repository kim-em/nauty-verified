import ExternalProgram
import NautyVerified.Build.SparsePostAllocationTailData

/-! The sparse harness with `nextelement` and `refine_sg_pure` declared external, as in
`ExternalProgram.lean` for dense. The JSON export lives in
`SparseExternalJson.lean`, so this module can be imported next to the dense one. -/

namespace NautyVerified.Hybrid.Sparse

open CompCert4Lean Cfrontend Common.AST

/-- `long refine_sg_pure(struct nv_sg *)` (`RefineSg.sg`). -/
def sgSignature : Common.AST.signature :=
  ⟨[.Xptr], .Xlong, Common.AST.cc_default⟩

def sgName := Prototype.rocqString "refine_sg_pure"
def sgFunction := Common.AST.EF_external sgName sgSignature

/-- The replaced definitions: `nextelement` and `refine_sg_pure` become externals. -/
def replaced {F V : Type} (id : Common.AST.ident) (leaf sg : F) (gd : globdef F V) : globdef F V :=
  if id = Source.sparse.id.nextelement then .Gfun leaf
  else if id = Source.sparse.id.refine_sg_pure then .Gfun sg
  else gd

/-- The compiled sparse callers with the replaced definitions delegated to the linked routines. -/
def externalTarget : X86.Asm.program :=
  { Build.sparseAsm.program with prog_defs := Build.sparseAsm.program.prog_defs.map fun (id, gd) =>
      (id, replaced id (.External leafFunction) (.External sgFunction) gd) }

def externalSource : Clight.program :=
  { Source.sparse.locals with prog_defs := Source.sparse.locals.prog_defs.map fun (id, gd) =>
      (id, replaced id (externalDecl leafFunction Source.sparse.fn.nextelement)
        (externalDecl sgFunction Source.sparse.fn.refine_sg_pure) gd) }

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
