import Marshal
import NautyVerified.Proofs.Nextelement.Input
import NautyVerified.Logic.Triple
import NautyVerified.Word.Repr

namespace NautyVerified.Hybrid

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Logic NautyVerified.Proofs.Nextelement

/-! The leaf's placement in a linked ELF is a parameter. Each artifact
supplies its checked layout (for dense, `linkedLeafLayout` from `Programs.lean`)
and the fact that address 0, the return sentinel used by `marshal`, holds no
leaf instruction. -/
variable [Kraken.WellFormedLayout KrakenPilot.leaf]

abbrev leafExe : Executable := KrakenPilot.leaf.toExecutable

/-- No leaf instruction sits at address 0. -/
class SentinelFree [Kraken.WellFormedLayout KrakenPilot.leaf] : Prop where
  outside : leafExe.directivesAtAddress 0 = []

variable [SentinelFree]

/-- Execute concrete machine steps up to the first RET to the sentinel.
    The oracle chooses values for architecturally unspecified flags. -/
inductive Run (oracle : MachineState → UInt64) : MachineState → MachineState → Prop
  | stop (s : MachineState) (pc : s.pc = 0) : Run oracle s s
  | tick {s next last : MachineState} (pc : s.pc ≠ 0)
      (step : (leafExe.step s .done).run (oracle s) = .ok next)
      (rest : Run oracle next last) : Run oracle s last

omit [SentinelFree] in
theorem Run.unique {oracle s t u} (left : Run oracle s t) (right : Run oracle s u) : t = u := by
  induction left with
  | stop s h => cases right <;> simp_all
  | tick pc step _ ih =>
    cases right with
    | stop _ h => contradiction
    | tick _ step' rest => cases step.symm.trans step'; exact ih rest

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem all_run {P : MachineState → Prop} (e : Effects) (h : e.All P) (seed : UInt64) :
    ∃ next, e.run seed = .ok next ∧ P next := by
  induction e with
  | done s => exact ⟨s, rfl, h⟩
  | undefined _ ih => exact ih _ (h _)
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () h
  | _ => exact False.elim h

theorem run_of_eventually (oracle : MachineState → UInt64) {s : MachineState} {P : MachineState → Prop}
    (run : Eventually (step1 leafExe) (fun last => last.pc = 0 ∧ P last) s) :
    ∃ last, Run oracle s last ∧ P last := by
  induction run with
  | done s ok => exact ⟨s, .stop s ok.1, ok.2⟩
  | step s mid step _ ih =>
    obtain ⟨next, tick, good⟩ := all_run _ step (oracle s)
    obtain ⟨last, rest, result⟩ := ih next good
    by_cases zero : s.pc = 0
    · obtain ⟨data, addr⟩ := s
      change addr = 0 at zero
      subst addr
      have fixed : (leafExe.step ⟨data, 0⟩ .done).run (oracle ⟨data, 0⟩) = .ok ⟨data, 0⟩ := by
        have outside : leafExe.directivesAtAddress 0 = [] := SentinelFree.outside
        simp only [Executable.step, outside, Directives.interp, Kraken.Effects.run]
      cases tick.symm.trans fixed
      exact ⟨last, rest, result⟩
    · exact ⟨last, .tick zero tick rest, result⟩

def readWord (m : mem) (b : block) (ofs : ptrofs) (i : Nat) : Option (BitVec 64) :=
  match Common.Memory.Mem.load .Mint64 m b
      (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr (zOfInt (8 * (i : _root_.Int)))))) with
  | some (.Vlong word) => some (bv64 word)
  | _ => none

/-- The operational rule obtains its answer by executing the ELF instructions.
    Other Clight steps use their ordinary transitions; the replaced C body has no entry rule. -/
inductive mixedStep (oracle : MachineState → UInt64) (xi : ExternalCalls) (ge : genv) :
    state → trace → state → Prop
  | ordinary {s t s'} (ok : Ordinary s) (step : Step xi ge s t s') : mixedStep oracle xi ge s t s'
  | foreign (b ofs count position k m last)
      (readable : ∀ i < (bv32 count).toNat, (readWord m b ofs i).isSome)
      (run : Run oracle
        ⟨marshal (fun i => (readWord m b ofs i).getD 0) (bv32 count).toNat (bv32 position).toInt,
          leafExe.addrOf 0⟩ last) :
      mixedStep oracle xi ge
        (.Callstate (.Internal Source.dense.fn.nextelement) [.Vptr b ofs, .Vint count, .Vint position] k m)
        E0 (.Returnstate (.Vint (ir (last.data.regs.rax.toBitVec.setWidth 32).toInt)) k m)

theorem mixedStep_of_leaf (oracle : MachineState → UInt64) (xi : ExternalCalls) {ge args m r}
    (cert : LeafResult ge args m r) (k : cont) :
    mixedStep oracle xi ge (.Callstate (.Internal Source.dense.fn.nextelement) args k m) E0
      (.Returnstate (.Vint (ir r)) k m) := by
  obtain ⟨_, b, ofs, n, pos, ws, rfl, lo, hi, positive, bound, words, _, spec⟩ := cert
  let snap := fun i => (readWord m b ofs i).getD 0
  have same (i : Nat) (h : i < n) : readWord m b ofs i = some (bv64 (ws i)) := by
    simp [readWord, words i h]
  have inputEq : marshal snap n pos = marshal (fun j => bv64 (ws j)) n pos := by
    exact marshal_congr _ fun i h => by simp [snap, same i h]
  let s := marshal (fun j => bv64 (ws j)) n pos
  have domain := marshal_inputs (fun j => bv64 (ws j)) n pos bound lo hi
  have machine := KrakenPilot.nextelement_correct 0 (fun j => bv64 (ws j)) n pos positive bound lo hi
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl] at machine
  obtain ⟨last, run, x, found, ret⟩ := run_of_eventually oracle (machine s domain)
  obtain rfl := found.unique spec
  have bits : ir (last.data.regs.rax.toBitVec.setWidth 32).toInt = ir x := by
    apply bv32_inj.mp
    simp only [bv32_ir, ret.value, BitVec.ofInt_toInt]
  rw [← bits]
  apply mixedStep.foreign
  · rw [toNat_ir (by omega) (by omega)]
    intro i h
    simp [same i h]
  · rw [toNat_ir (by omega) (by omega), toInt_ir (by unfold InInt; omega)]
    rw [show (fun i => (readWord m b ofs i).getD 0) = snap by rfl, Int.toNat_natCast, inputEq]
    exact run

theorem mixedStar (oracle : MachineState → UInt64) {xi ge s t s'} (steps : Steps xi ge s t s') :
    Common.Smallstep.star (mixedStep oracle xi) ge s t s' := by
  induction steps with
  | refl => exact .star_refl _
  | step ok h _ ih => exact .star_step _ _ _ _ _ _ (.ordinary ok h) ih rfl
  | leaf cert _ _ ih => exact .star_step _ _ _ _ _ _ (mixedStep_of_leaf oracle _ cert _) ih rfl
  | recorded mem => exact absurd mem (by simp [Logic.recordedFunctions])

end NautyVerified.Hybrid
