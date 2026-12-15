import ExternalProgram
import NautyVerified.Build.SparsePostAllocationTailData

/-! The sparse harness with `nextelement`, `refine_sg_pure` and `bestcell_sg_core` declared
external, as in `ExternalProgram.lean` for dense. With `bestcell_sg_core` external, its static
callee `bestcell_sg_count` has no caller left, so CompCert's Unusedglob pass drops it:
`externalTarget` is the compiled program without it. The JSON export lives in
`SparseExternalJson.lean`, so this module can be imported next to the dense one. -/

namespace NautyVerified.Hybrid.Sparse

open CompCert4Lean Cfrontend Common.AST

/-- `long refine_sg_pure(struct nv_sg *)` (`RefineSg.sg`). -/
def sgSignature : Common.AST.signature :=
  ⟨[.Xptr], .Xlong, Common.AST.cc_default⟩

def sgName := Prototype.rocqString "refine_sg_pure"
def sgFunction := Common.AST.EF_external sgName sgSignature

/-- `long bestcell_sg_core(struct nv_bcsg *)` (`BestcellSgCore.sg`). -/
def bcsgSignature : Common.AST.signature :=
  ⟨[.Xptr], .Xlong, Common.AST.cc_default⟩

def bcsgName := Prototype.rocqString "bestcell_sg_core"
def bcsgFunction := Common.AST.EF_external bcsgName bcsgSignature

/-- The replaced definitions: `nextelement`, `refine_sg_pure`, `bestcell_sg_core` and
    `nv_put_core` (`puFunction`, as in dense) become externals. -/
def replaced {F V : Type} (id : Common.AST.ident) (leaf sg bcsg pu : F) (gd : globdef F V) :
    globdef F V :=
  if id = Source.sparse.id.nextelement then .Gfun leaf
  else if id = Source.sparse.id.refine_sg_pure then .Gfun sg
  else if id = Source.sparse.id.bestcell_sg_core then .Gfun bcsg
  else if id = Source.sparse.id.nv_put_core then .Gfun pu
  else gd

/-- Every global but `bestcell_sg_count`, which only `bestcell_sg_core` calls. -/
def kept {G : Type} (g : Common.AST.ident × G) : Bool :=
  g.1 != Source.sparse.id.«nausparse:bestcell_sg_count»

/-- The compiled sparse callers with the replaced definitions delegated to the linked routines,
    without `bestcell_sg_count`. -/
def externalTarget : X86.Asm.program :=
  { Build.sparseAsm.program with prog_defs := (Build.sparseAsm.program.prog_defs.filter kept).map (
      fun (id, gd) => (id, replaced id (.External leafFunction) (.External sgFunction)
        (.External bcsgFunction) (.External puFunction) gd)) }

def externalSource : Clight.program :=
  { Source.sparse.locals with prog_defs := Source.sparse.locals.prog_defs.map fun (id, gd) =>
      (id, replaced id (externalDecl leafFunction Source.sparse.fn.nextelement)
        (externalDecl sgFunction Source.sparse.fn.refine_sg_pure)
        (externalDecl bcsgFunction Source.sparse.fn.bestcell_sg_core)
        (externalDecl puFunction Source.sparse.fn.nv_put_core) gd) }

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
