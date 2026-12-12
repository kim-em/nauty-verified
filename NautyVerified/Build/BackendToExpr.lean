import NautyVerified.Source.Link
import CompCert4Lean.Driver.ClightCompiler

/-! Reification of the backend's intermediate languages (Cminor, CminorSel, RTL),
shared by both programs' pipelines and by the allocation certificates. -/

namespace NautyVerified.Build.BackendToExpr

open Lean CompCert4Lean Cfrontend Backend Common.AST Foundation.Numbers.Rocq.Coq

deriving instance ToExpr for Lib.Integers.comparison
deriving instance ToExpr for Cminor.constant
deriving instance ToExpr for Cminor.unary_operation
deriving instance ToExpr for Cminor.binary_operation
deriving instance ToExpr for Cminor.expr
instance : ToExpr Cminor.label := inferInstanceAs (ToExpr Common.AST.ident)
deriving instance ToExpr for Cminor.stmt
deriving instance ToExpr for Cminor.function
deriving instance ToExpr for Common.AST.fundef
instance : ToExpr Cminor.fundef := inferInstanceAs (ToExpr (Common.AST.fundef Cminor.function))

deriving instance ToExpr for X86.Op.condition
deriving instance ToExpr for X86.Op.addressing
deriving instance ToExpr for X86.Op.operation
deriving instance ToExpr for CminorSel.expr, CminorSel.exprlist, CminorSel.condexpr
deriving instance ToExpr for CminorSel.exitexpr
deriving instance ToExpr for builtin_arg
deriving instance ToExpr for builtin_res
deriving instance ToExpr for Sum
deriving instance ToExpr for CminorSel.stmt
deriving instance ToExpr for CminorSel.function
instance : ToExpr CminorSel.fundef := inferInstanceAs (ToExpr (Common.AST.fundef CminorSel.function))

instance : ToExpr Registers.reg := inferInstanceAs (ToExpr positive)
instance : ToExpr RTL.node := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for RTL.instruction
instance : ToExpr RTL.code := inferInstanceAs (ToExpr (Lib.Maps.PTree.tree RTL.instruction))
deriving instance ToExpr for RTL.function
instance : ToExpr RTL.fundef := inferInstanceAs (ToExpr (Common.AST.fundef RTL.function))

end NautyVerified.Build.BackendToExpr
