import CellsImage
import SgNative
import NautyVerified.Proofs.Sparse.RefineSg.Spec

/-!
# `refine_sg_pure`: the native contract realizes the footprint call

`sg_realize` combines the native contract `SgAsm.SgNative` with the CompCert-side images
of `CellsImage`: from a native entry state that realizes the entry memory of an event of
`Footprint.Sem RefineSg.spec`, the native run returns the event's result and realizes its
result memory. It is `CellsRealize.cells_realize` for `refine_sg_pure`.
-/

namespace NautyVerified.Hybrid.SgRealize

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Lib.Maps CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Hybrid.Footprint NautyVerified.Hybrid.CellsAsm
open NautyVerified.Hybrid.CellsImage NautyVerified.Sparse

theorem sg_realize {exe : Executable} (native : SgAsm.SgNative exe) (place : block → BitVec 64)
    {ge args m t v m'} (sem : Footprint.Sem RefineSg.spec ge args m t v m')
    (s : MachineState) (ra : _root_.Int64) (a : val) (args_eq : args = [a])
    (rdi : ∀ b o, a = .Vptr b o → s.data.regs.get64 .rdi = place b + bvp o)
    (entry : s.pc = exe.addrOf 0)
    (words : CellsImage.WordsOk place m s.data.dmem) (bytes : CellsImage.BytesOk place m s.data.dmem)
    (ptrs : CellsImage.PtrsOk place m s.data.dmem) (sep : CellsImage.Sep place m)
    (slot : CellsImage.SlotOk place m s.data.regs.rsp.toBitVec)
    (ret : _root_.Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int)) :
    t = E0 ∧ Eventually (step1 exe) (fun u => u.pc = ra ∧
      (∃ n, v = .Vlong n ∧ u.data.regs.rax.toBitVec = bv64 n) ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧ u.data.regs.r12 = s.data.regs.r12 ∧
        u.data.regs.r13 = s.data.regs.r13 ∧ u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧
      CellsImage.WordsOk place m' u.data.dmem ∧ CellsImage.BytesOk place m' u.data.dmem ∧
      CellsImage.PtrsOk place m' u.data.dmem) s := by
  sorry

end NautyVerified.Hybrid.SgRealize
