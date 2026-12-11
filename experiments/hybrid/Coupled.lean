import Injection
import CompiledCalls

namespace NautyVerified.Hybrid

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common.Events
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Program NautyVerified.Logic
open NautyVerified.Proofs.Nextelement

/-- One actual source call, its CompCert CALL, and the linked CALL/assembly/RET.
    The next abstract PC is saved in RA; the concrete return pops the physical
    continuation placed on the stack by this very CALL. -/
theorem coupled_call (caller index : Nat) (checked : checkedCall denseEnv caller index = true)
    (before after : _root_.Program)
    [Kraken.WellFormedLayout ((before ++ KrakenPilot.leaf) ++ after)]
    (closedPrefix : (before ++ KrakenPilot.leaf).usedLabels ⊆ Kraken.Program.labels (before ++ KrakenPilot.leaf))
    (site : Nat) (code : ((before ++ KrakenPilot.leaf) ++ after)[site]? = some directCall)
    (b : block) (ofs : ptrofs) (n : Nat) (pos : _root_.Int) (ws : Nat → Lib.Integers.int64)
    (args : List val) (source target : mem) (pre : (nextSpec b ofs n pos ws).pre args source)
    (k : cont) (hk : is_call_cont k) (s : MachineData) (place : block → BitVec 64)
    (f : Val.meminj) (inj : Common.Memory.Mem.inject f source target)
    (rs : X86.Asm.regset) (pc : rs .PC = Common.Globalenvs.Genv.symbol_address denseEnv
      (posOfNatDirect caller) (siteOffset index))
    (injected : Val.inject_list f args [rs (.IR .RDI), rs (.IR .RSI), rs (.IR .RDX)])
    (regs : ArgImage place s [rs (.IR .RDI), rs (.IR .RSI), rs (.IR .RDX)])
    (image : ∀ tb delta, f b = some (tb, delta) → BlockImage target tb (place tb) s.dmem)
    (separate : ∀ tb delta, f b = some (tb, delta) → StackSeparate target tb (place tb) (s.regs.rsp.toBitVec - 8))
    (mapped : (_root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome) :
    let exe := ((before ++ KrakenPilot.leaf) ++ after).toExecutable
    let ra := exe.addrOf (site + 1)
    X86.Asm.step Build.config Statement.xi denseEnv (.State rs target) E0
        (.State (X86.Asm.Pregmap.set .RA (Val.offset_ptr (rs .PC) Ptrofs.one)
          (X86.Asm.Pregmap.set .PC (Common.Globalenvs.Genv.symbol_address denseEnv
            Source.dense.id.nextelement Ptrofs.zero) rs)) target) ∧
    X86.Asm.extcall_arguments Build.config rs target leafSignature
        [rs (.IR .RDI), rs (.IR .RSI), rs (.IR .RDX)] ∧
    ∃ r : _root_.Int, Steps Statement.xi Program.ge (.Callstate (.Internal Source.dense.fn.nextelement)
        args k source) E0 (.Returnstate (.Vint (ir r)) k source) ∧
      Eventually (step1 exe) (fun st => st.pc = ra ∧ KrakenPilot.Returns (pushedCall s ra) st.data r ∧
          st.data.regs.rsp = s.regs.rsp) ⟨s, exe.addrOf site⟩ :=
  ⟨checked_call_steps _ checked rs target pc, arguments_at_call rs target,
    injected_call_matches_clight before after closedPrefix site code Statement.xi b ofs n pos ws args
      source target pre k hk s place f inj _ injected regs image separate mapped⟩

end NautyVerified.Hybrid
