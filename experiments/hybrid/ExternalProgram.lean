import CompCert4Lean.Driver.ClightCompiler
import NautyVerified.Build.DensePostAllocationTailData

namespace NautyVerified.Hybrid

open CompCert4Lean Cfrontend Common.AST

def leafSignature : Common.AST.signature :=
  ⟨[.Xptr, .Xint, .Xint], .Xint, Common.AST.cc_default⟩

def leafName := Prototype.rocqString "nextelement"
def leafFunction := Common.AST.EF_external leafName leafSignature

/-- `long refine_cells(struct nv_cells *)` (`RefineCells.sg`). -/
def cellsSignature : Common.AST.signature :=
  ⟨[.Xptr], .Xlong, Common.AST.cc_default⟩

def cellsName := Prototype.rocqString "refine_cells"
def cellsFunction := Common.AST.EF_external cellsName cellsSignature

/-- `long refine_trivial(struct nv_triv *)` (`RefineTrivial.sg`). -/
def trivSignature : Common.AST.signature :=
  ⟨[.Xptr], .Xlong, Common.AST.cc_default⟩

def trivName := Prototype.rocqString "refine_trivial"
def trivFunction := Common.AST.EF_external trivName trivSignature

/-- `long bestcell_core(struct nv_bc *)` (`BestcellCore.sg`). -/
def bcSignature : Common.AST.signature :=
  ⟨[.Xptr], .Xlong, Common.AST.cc_default⟩

def bcName := Prototype.rocqString "bestcell_core"
def bcFunction := Common.AST.EF_external bcName bcSignature

/-- `long isautom_core(graph *, int *, int, int, int)` (`IsautomCore.sg`). -/
def iaSignature : Common.AST.signature :=
  ⟨[.Xptr, .Xptr, .Xint, .Xint, .Xint], .Xlong, Common.AST.cc_default⟩

def iaName := Prototype.rocqString "isautom_core"
def iaFunction := Common.AST.EF_external iaName iaSignature

/-- `int refine_core(struct nv_ref *)` (`RefineCore.sg`). -/
def rcSignature : Common.AST.signature :=
  ⟨[.Xptr], .Xint, Common.AST.cc_default⟩

def rcName := Prototype.rocqString "refine_core"
def rcFunction := Common.AST.EF_external rcName rcSignature

/-- `long permset_core(set *, set *, int, int, int *)` (`PermsetCore.sg`). -/
def psSignature : Common.AST.signature :=
  ⟨[.Xptr, .Xptr, .Xint, .Xint, .Xptr], .Xlong, Common.AST.cc_default⟩

def psName := Prototype.rocqString "permset_core"
def psFunction := Common.AST.EF_external psName psSignature

/-- `long nv_put_core(int *, long, long, long, unsigned char *)` (`PutCore.sg`), in the dense
    and the sparse program. -/
def puSignature : Common.AST.signature :=
  ⟨[.Xptr, .Xlong, .Xlong, .Xlong, .Xptr], .Xlong, Common.AST.cc_default⟩

def puName := Prototype.rocqString "nv_put_core"
def puFunction := Common.AST.EF_external puName puSignature

/-- `int cheapautom(int *, int, int, int)` (`CheapautomLeaf.sg`), dense; the sparse
    `cheapautom_sg` has the same signature (`caSgName`, SparseExternalProgram.lean). -/
def caSignature : Common.AST.signature :=
  ⟨[.Xptr, .Xint, .Xint, .Xint], .Xint, Common.AST.cc_default⟩

def caName := Prototype.rocqString "cheapautom"
def caFunction := Common.AST.EF_external caName caSignature

/-- The replaced definitions: `nextelement`, `refine_cells`, `refine_trivial`,
    `bestcell_core`, `isautom_core`, `refine_core`, `permset_core`, `nv_put_core` and `cheapautom` become
    externals. -/
def replaced {F V : Type} (id : Common.AST.ident) (leaf cells triv bc ia rc ps pu ca : F) (gd : globdef F V) :
    globdef F V :=
  if id = Source.dense.id.nextelement then .Gfun leaf
  else if id = Source.dense.id.refine_cells then .Gfun cells
  else if id = Source.dense.id.refine_trivial then .Gfun triv
  else if id = Source.dense.id.bestcell_core then .Gfun bc
  else if id = Source.dense.id.isautom_core then .Gfun ia
  else if id = Source.dense.id.refine_core then .Gfun rc
  else if id = Source.dense.id.permset_core then .Gfun ps
  else if id = Source.dense.id.nv_put_core then .Gfun pu
  else if id = Source.dense.id.cheapautom then .Gfun ca
  else gd

/-- The compiled callers with the replaced definitions delegated to the linked routines. -/
def externalTarget : X86.Asm.program :=
  { Build.denseAsm.program with prog_defs := Build.denseAsm.program.prog_defs.map fun (id, gd) =>
      (id, replaced id (.External leafFunction) (.External cellsFunction) (.External trivFunction)
        (.External bcFunction) (.External iaFunction) (.External rcFunction) (.External psFunction) (.External puFunction) (.External caFunction) gd) }

/-- The C declaration of an external with an original function's type. -/
def externalDecl (ef : Common.AST.external_function) (f : Clight.function) : Clight.fundef :=
  Ctypes.fundef.External ef (Ctypes.type_of_params f.fn_params) f.fn_return f.fn_callconv

def externalSource : Clight.program :=
  { Source.dense.locals with prog_defs := Source.dense.locals.prog_defs.map fun (id, gd) =>
      (id, replaced id (externalDecl leafFunction Source.dense.fn.nextelement)
        (externalDecl cellsFunction Source.dense.fn.refine_cells)
        (externalDecl trivFunction Source.dense.fn.refine_trivial)
        (externalDecl bcFunction Source.dense.fn.bestcell_core)
        (externalDecl iaFunction Source.dense.fn.isautom_core)
        (externalDecl rcFunction Source.dense.fn.refine_core)
        (externalDecl psFunction Source.dense.fn.permset_core)
        (externalDecl puFunction Source.dense.fn.nv_put_core)
        (externalDecl caFunction Source.dense.fn.cheapautom) gd) }

def compileExternal := Driver.Compiler.transf_clight2_program Build.config (Prototype.selectionFor Build.config)
  Build.inlining (Allocator.regalloc Build.config .empty) Prototype.enumeration externalSource

/-- Export the result of compiling the program with the external routines.
    The complete interchange is checked against the fixed target used by the call proofs. -/
def compileExternalJson : Except String Lean.Json := do
  let .OK actual := compileExternal | throw "externalized dense program failed to compile"
  let expected ← Prototype.enc_AProgram Prototype.codecFuel externalTarget
  let output ← Prototype.enc_AProgram Prototype.codecFuel actual
  if output != expected then throw "compiler output differs from the external target"
  return Lean.Json.mkObj [("format", .str Prototype.formatVersion), ("target", .str "x86_64-linux-sysv-O0"),
    ("allocator", .str "irc"), ("program", output)]

end NautyVerified.Hybrid

