import ExternalProgram
import NautyVerified.Statement.Harness

namespace NautyVerified.Hybrid

open CompCert4Lean
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

/-- All direct symbol calls to the replaced function, in the order of the
    compiled program definitions. Offsets count CompCert instructions. -/
def callsToLeaf (p : X86.Asm.program) : List (Nat × Nat) :=
  p.prog_defs.flatMap fun (name, gd) =>
    match gd with
    | .Gfun (.Internal f) => f.fn_code.zipIdx.filterMap fun (op, pc) =>
        match op with
        | .Pcall_s id _ =>
          if id = Source.dense.id.nextelement then some (posToNat name, pc) else none
        | _ => none
    | _ => []

/-- CompCert's direct CALL records the abstract continuation in RA, enters
    the replacement's symbol, and leaves the abstract memory unchanged. -/
theorem abstract_call_step (ge : X86.Asm.genv) (f : X86.Asm.function)
    (block : Common.Values.block) (ofs : Lib.Integers.ptrofs)
    (rs : X86.Asm.regset) (m : Common.Memory.mem) (sg : Common.AST.signature)
    (hpc : rs .PC = .Vptr block ofs)
    (hfn : Common.Globalenvs.Genv.find_funct_ptr ge block = some (.Internal f))
    (hop : X86.Asm.find_instr (Lib.Integers.Ptrofs.unsigned ofs) f.fn_code =
      some (.Pcall_s Source.dense.id.nextelement sg))
    (xi : Common.ExternalCalls.ExternalCalls := Statement.xi) :
    X86.Asm.step Build.config xi ge (.State rs m) Common.Events.E0
      (.State (X86.Asm.Pregmap.set .RA (Common.Values.Val.offset_ptr (rs .PC) Lib.Integers.Ptrofs.one)
        (X86.Asm.Pregmap.set .PC
          (Common.Globalenvs.Genv.symbol_address ge Source.dense.id.nextelement Lib.Integers.Ptrofs.zero)
          rs)) m) := by
  exact .exec_step_internal _ _ _ _ _ _ _ _ hpc hfn hop rfl

abbrev denseEnv := Common.Globalenvs.Genv.globalenv Build.denseAsm.program

def siteOffset (index : Nat) := Lib.Integers.Ptrofs.repr (zOfInt (index : Int))

def checkedCall (ge : X86.Asm.genv) (caller index : Nat) : Bool := Id.run do
  let some b := Common.Globalenvs.Genv.find_symbol ge (posOfNatDirect caller) | return false
  let some (.Internal fn) := Common.Globalenvs.Genv.find_funct_ptr ge b | return false
  let some (.Pcall_s dest sg) := X86.Asm.find_instr (Lib.Integers.Ptrofs.unsigned (siteOffset index))
    fn.fn_code | return false
  return decide (dest = Source.dense.id.nextelement) && decide (sg = leafSignature)

/-- Execute a checked site of the fixed compiled program from its symbol and instruction offset. -/
theorem checked_call_steps (ge : X86.Asm.genv) {caller index} (checked : checkedCall ge caller index = true)
    (rs : X86.Asm.regset) (m : Common.Memory.mem)
    (pc : rs .PC = Common.Globalenvs.Genv.symbol_address ge (posOfNatDirect caller)
      (siteOffset index))
    (xi : Common.ExternalCalls.ExternalCalls := Statement.xi) :
    X86.Asm.step Build.config xi ge (.State rs m) Common.Events.E0
      (.State (X86.Asm.Pregmap.set .RA (Common.Values.Val.offset_ptr (rs .PC) Lib.Integers.Ptrofs.one)
        (X86.Asm.Pregmap.set .PC (Common.Globalenvs.Genv.symbol_address ge Source.dense.id.nextelement
            Lib.Integers.Ptrofs.zero) rs)) m) := by
  unfold checkedCall at checked
  simp only [Id.run, pure] at checked
  split at checked <;> try contradiction
  rename_i b hb
  split at checked <;> try contradiction
  rename_i fn hf
  split at checked <;> try contradiction
  rename_i dest sg hi
  obtain ⟨rfl, rfl⟩ := (by simpa using checked : dest = Source.dense.id.nextelement ∧ sg = leafSignature)
  apply abstract_call_step ge fn b (siteOffset index) rs m leafSignature _ hf hi xi
  simpa [Common.Globalenvs.Genv.symbol_address, hb] using pc

/-- The compiler-selected argument locations for this signature are exactly
    the three SysV integer registers read by the leaf. -/
theorem arguments_at_call (rs : X86.Asm.regset) (m : Common.Memory.mem) :
    X86.Asm.extcall_arguments Build.config rs m leafSignature
      [rs (.IR .RDI), rs (.IR .RSI), rs (.IR .RDX)] := by
  repeat' constructor

end NautyVerified.Hybrid
