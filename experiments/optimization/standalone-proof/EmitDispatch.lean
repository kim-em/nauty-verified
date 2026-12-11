import Kraken.Tactics
import Kraken.X64.Parser
import LinkedSearch
import SweepDispatch

namespace NautyVerified.Standalone.Emission
open Kraken.X64.Parser LinkedSearch
set_option maxRecDepth 100000

structure Arguments where
  count : BitVec 32
  perm : BitVec 64
  orbits : BitVec 64
  numorbits : BitVec 32
  stabvertex : BitVec 32
  n : BitVec 32

structure AtCall (s : MachineData) (a : Arguments) : Prop where
  count : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 140#64) 4 = some (a.count.toNat : Int)
  perm : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 40#64) 8 = some (a.perm.toNat : Int)
  orbits : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 48#64) 8 = some (a.orbits.toNat : Int)
  numorbits : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 136#64) 4 = some (a.numorbits.toNat : Int)
  stabvertex : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 160#64) 4 = some (a.stabvertex.toNat : Int)
  n : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 64#64) 4 = some (a.n.toNat : Int)

local macro "load_arg" h:Lean.Parser.Tactic.rwRule : tactic => `(tactic|
  (simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
       BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, Int64.reduceToInt,
       BitVec.ofInt_ofNat, show BitVec.ofInt 64 0 = 0#64 by rfl, BitVec.add_zero, MachineData.load, Kraken.Effects.All_require_read_access]
   rw [$h]
   simp only [Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat]))

/-- Actual tail dispatch from the linked policy to the generator callback.
    All six arguments and the original return slot are observable at entry. -/
theorem linked_arguments (s : MachineData) (a : Arguments) (args : AtCall s a) :
    Eventually (step1 executable) (fun t => t.pc = Int64.ofBitVec s.regs.rax.toBitVec ∧
      t.data.regs.rdi.toNat = a.count.toNat ∧ t.data.regs.rsi.toBitVec = a.perm ∧
      t.data.regs.rdx.toBitVec = a.orbits ∧ t.data.regs.rcx.toNat = a.numorbits.toNat ∧
      t.data.regs.r8.toNat = a.stabvertex.toNat ∧ t.data.regs.r9.toNat = a.n.toNat ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.dmem = s.dmem)
      ⟨s, executable.addrOf 354⟩ := by
  letI : Kraken.WellFormedLayout search := layout
  have c0 : search[354]? = some ⸨dir| movl 140(%r14), %edi ⸩ := rfl
  have r0 := args.count
  have c1 : search[355]? = some ⸨dir| movq 40(%r14), %rsi ⸩ := rfl
  have r1 := args.perm
  have c2 : search[356]? = some ⸨dir| movq 48(%r12), %rdx ⸩ := rfl
  have r2 := args.orbits
  have c3 : search[357]? = some ⸨dir| movl 136(%r14), %ecx ⸩ := rfl
  have r3 := args.numorbits
  have c4 : search[358]? = some ⸨dir| movl 160(%r14), %r8d ⸩ := rfl
  have r4 := args.stabvertex
  have c5 : search[359]? = some ⸨dir| movl 64(%r12), %r9d ⸩ := rfl
  have r5 := args.n
  have tail : search[360]? = some ⸨dir| jmpq %rax ⸩ := rfl
  apply step_at c0
  sym => kstep 0; tactic =>
    load_arg r0
    apply step_at c1
    sym => kstep 0; tactic =>
      load_arg r1
      apply step_at c2
      sym => kstep 0; tactic =>
        load_arg r2
        apply step_at c3
        sym => kstep 0; tactic =>
          load_arg r3
          apply step_at c4
          sym => kstep 0; tactic =>
            load_arg r4
            apply step_at c5
            sym => kstep 0; tactic =>
              load_arg r5
              apply step_at tail
              sym => kstep 0; tactic =>
                apply Eventually.done
                simp (config := {zetaDelta := true})
                have small (v : BitVec 32) : v.toNat < 18446744073709551616 :=
                  Nat.lt_trans v.isLt (by decide)
                exact ⟨small _, small _, small _, small _⟩

/-- The non-null callback field in the policy selects the actual callback PC.
    Argument loads preserve its return address and the permutation buffer. -/
theorem linked_dispatch (s : MachineData) (a : Arguments) (args : AtCall s a)
    (callback : BitVec 64) (present : callback ≠ 0#64)
    (pointer : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 88#64) 8 =
      some (callback.toNat : Int)) :
    Eventually (step1 executable) (fun t => t.pc = Int64.ofBitVec callback ∧
      t.data.regs.rdi.toNat = a.count.toNat ∧ t.data.regs.rsi.toBitVec = a.perm ∧
      t.data.regs.rdx.toBitVec = a.orbits ∧ t.data.regs.rcx.toNat = a.numorbits.toNat ∧
      t.data.regs.r8.toNat = a.stabvertex.toNat ∧ t.data.regs.r9.toNat = a.n.toNat ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.dmem = s.dmem)
      ⟨s, executable.addrOf 351⟩ := by
  letI : Kraken.WellFormedLayout search := layout
  have load : search[351]? = some ⸨dir| movq 88(%r14), %rax ⸩ := rfl
  have test : search[352]? = some ⸨dir| testq %rax, %rax ⸩ := rfl
  have jump : search[353]? = some (.instr (.regular .W64 .W64
    (.jcc .e (Sweep.labelAt search 361)))) := rfl
  have dest : search.findIdx? (·.isLabel (Sweep.labelAt search 361)) = some 361 := by decide +kernel
  apply step_at load
  sym => kstep 0; tactic =>
    load_arg pointer
    apply step_at test
    sym => kstep 0; tactic =>
      apply Sweep.branch _ jump dest
      simp (config := {zetaDelta := true}) [CondCode.interp, present]
      generalize hs : (MachineData.mk _ _ _ _ _) = entered
      have frame : AtCall entered a := by
        subst entered
        exact ⟨args.count, args.perm, args.orbits, args.numorbits, args.stabvertex, args.n⟩
      have reaches := linked_arguments entered a frame
      subst entered
      exact reaches

end NautyVerified.Standalone.Emission
