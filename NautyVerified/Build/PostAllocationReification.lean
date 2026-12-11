import NautyVerified.Build.AllocationCertificateData

/-! Reification instances for the Linear, Mach, and assembly programs. -/

namespace NautyVerified.Build.PostAllocationReification

open Lean CompCert4Lean Backend Common.AST Foundation.Numbers.Rocq.Coq

instance : ToExpr Linear.label := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for Linear.instruction
instance : ToExpr Linear.code := inferInstanceAs (ToExpr (List Linear.instruction))
deriving instance ToExpr for Linear.function
instance : ToExpr Linear.fundef := inferInstanceAs (ToExpr (fundef Linear.function))

instance : ToExpr Mach.label := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for Mach.instruction
instance : ToExpr Mach.code := inferInstanceAs (ToExpr (List Mach.instruction))
deriving instance ToExpr for Mach.function
instance : ToExpr Mach.fundef := inferInstanceAs (ToExpr (fundef Mach.function))

instance : ToExpr X86.Asm.label := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for X86.Asm.ireg
deriving instance ToExpr for X86.Asm.freg
deriving instance ToExpr for X86.Asm.crbit
deriving instance ToExpr for X86.Asm.preg
deriving instance ToExpr for X86.Asm.addrmode
deriving instance ToExpr for X86.Asm.testcond
deriving instance ToExpr for X86.Asm.instruction
instance : ToExpr X86.Asm.code := inferInstanceAs (ToExpr (List X86.Asm.instruction))
deriving instance ToExpr for X86.Asm.function
instance : ToExpr X86.Asm.fundef := inferInstanceAs (ToExpr (fundef X86.Asm.function))

end NautyVerified.Build.PostAllocationReification
