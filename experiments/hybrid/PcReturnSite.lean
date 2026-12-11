import PcReturnAddress
import PcReturnImage

namespace NautyVerified.Hybrid.PcReturnAddress

open CompCert4Lean Common.Values Common.Memory Common.Events Common.Globalenvs
open Foundation.Numbers.Rocq.Coq Lib.Integers NautyVerified.Word PcAlignment NativeFrame

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The E8 displacement is a signed x86 little-endian integer. -/
def decodeCall : List UInt8 → Option _root_.Int64
  | [0xe8,a,b,c,d] => some (.ofInt ((BitVec.ofInt 32 (_root_.Int.ofBytes [a,b,c,d])).toInt))
  | _ => none

def siteDisp := (decodeCall callBytes).get (by decide +kernel)
def siteCode : Program := [relativeCall siteDisp]
instance : Kraken.WellFormedLayout siteCode where
  start := .ofNat callAddress
  instrSize _ := 5
  instrSize_pos _ := by decide
  unique_labels := by decide +kernel
  no_overflow := by decide +kernel

private theorem pcmap_mem : pc126 ∈ linked := by
  unfold linked
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private abbrev nautyFrame : Fin linkedEntries.size := ⟨24,by decide⟩
private theorem calleeId : (linkedEntry nautyFrame).caller = 354 := by decide +kernel

private def callChecked : Bool := Id.run do
  let some b := Genv.find_symbol targetEnv (posOfNatDirect 126) | return false
  let some (.Internal fn) := Genv.find_funct_ptr targetEnv b | return false
  let some (.Pcall_s dest _) := X86.Asm.find_instr (Ptrofs.unsigned (siteOffset 100)) fn.fn_code | return false
  return decide (dest = posOfNatDirect 354)

private theorem checked : callChecked = true := by decide +kernel

private theorem callShape : ∃ b fn sg, Genv.find_symbol targetEnv (posOfNatDirect 126) = some b ∧
    Genv.find_funct_ptr targetEnv b = some (.Internal fn) ∧
    X86.Asm.find_instr (Ptrofs.unsigned (siteOffset 100)) fn.fn_code = some (.Pcall_s (posOfNatDirect 354) sg) := by
  have h := checked
  unfold callChecked at h
  simp only [Id.run, pure] at h
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  rename_i fn hf
  split at h <;> try contradiction
  rename_i dest sg hi
  have eq := of_decide_eq_true h
  exact ⟨b,fn,sg,hb,hf,eq ▸ hi⟩

/-- The concrete direct call at densenauty offset 100 pushes 0x407130.
    Both machines enter nauty, then its actual prologue preserves this code
    word in the slot 152 bytes above RSP, matching the abstract frame's RA. -/
theorem densenauty_calls_nauty (xi : Common.ExternalCalls.ExternalCalls)
    (rs : X86.Asm.regset) (m : mem) (s : MachineData)
    (pc : rs .PC = Genv.symbol_address targetEnv (posOfNatDirect 126) (siteOffset 100))
    (mapped : (_root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome)
    (linkMapped : let u := pushedCall s 0x407130
      ∃ w, _root_.Mem.loadInt u.dmem (u.regs.rsp.toBitVec - 152 + 40) 8 = some w) :
    ∃ r, X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State r m) ∧
      r .RA = Genv.symbol_address targetEnv (posOfNatDirect 126) (siteOffset 101) ∧
      Eventually (step1 siteCode.toExecutable) (fun t => t.pc = 0x4053a0 ∧
        _root_.Mem.loadInt t.data.dmem t.data.regs.rsp.toBitVec 8 = some 0x407130 ∧
        ∃ r' μ fresh, X86.Asm.step Build.config xi targetEnv (.State r m) E0 (.State r' μ) ∧
          r' (.IR .RSP) = .Vptr fresh Ptrofs.zero ∧
          Common.Memory.Mem.loadv Common.AST.Mptr μ (Val.offset_ptr (.Vptr fresh Ptrofs.zero)
            (siteOffset 152)) = some (r .RA) ∧ CodeWord (r .RA) 0x407130 ∧
          Eventually (step1 (@List.toExecutable _ _ (linkedEntry nautyFrame).code (linkedLayout nautyFrame).toLayout))
            (fun v => v.pc = 0x4053b4 ∧ _root_.Mem.loadInt v.data.dmem
              (v.data.regs.rsp.toBitVec + 152) 8 = some 0x407130) t)
        ⟨s,0x40712b⟩ := by
  obtain ⟨b,fn,sg,sym,hi,op⟩ := callShape
  have hp : rs .PC = .Vptr b (siteOffset 100) := by simpa only [Genv.symbol_address,sym] using pc
  have shape : pc126.slice 100 = some (0x40712b,0x407130) := by decide +kernel
  obtain ⟨r,st,callee,save,run⟩ := ordinary_call (p := siteCode) (k := 0) pcmap_mem sym shape
    hi op rfl rfl xi rs m s hp mapped
  -- Saved RA itself follows from the exact source step returned by the direct-call rule.
  have ra : r .RA = .Vptr b (siteOffset 101) := by
    rw [save,hp]
    rfl
  refine ⟨r,st,by simpa only [Genv.symbol_address,sym] using ra,?_⟩
  refine eventually_weaken _ _ _ _ ?_ run
  rintro t ⟨target,data,code,load⟩
  have calleePC : r .PC = Genv.symbol_address targetEnv (posOfNatDirect (linkedEntry nautyFrame).caller)
      Ptrofs.zero := by simpa only [calleeId] using callee
  have frame := enter_with_saved_pc nautyFrame xi r m t.data calleePC code load (data ▸ linkMapped)
  refine ⟨target,load,?_⟩
  obtain ⟨r',μ,fresh,st',rsp,slot,code',prologue⟩ := frame
  refine ⟨r',μ,fresh,st',rsp,slot,code',?_⟩
  cases t with
  | mk d loc =>
    change loc = 0x4053a0 at target
    subst loc
    exact prologue

end NautyVerified.Hybrid.PcReturnAddress
