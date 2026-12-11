import ExternalTarget

namespace NautyVerified.Hybrid

open CompCert4Lean Common.Events Common.Values CompCert4Lean.Lib.Integers
open NautyVerified.Word NautyVerified.Proofs.Nextelement

local instance : Kraken.WellFormedLayout KrakenPilot.leaf := linkedLeafLayout

def MatchesEntry (ws : Nat → BitVec 64) (n : Nat) (pos : _root_.Int)
    (s : MachineData) (ra : _root_.Int64) : Prop :=
  s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧ (s.regs.rdx.toBitVec.setWidth 32).toInt = pos ∧
  (∀ i < n, _root_.Mem.loadInt s.dmem (s.regs.rdi.toBitVec + BitVec.ofNat 64 i * 8) 8 =
    some ((ws i).toNat : _root_.Int)) ∧
  _root_.Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int)

/-- The external call's result must be delivered through RET with the SysV
    frame restored on every flat-memory realization of the argument row. -/
inductive FrameExternal : extcall_sem where
  | exec (ge b ofs count pos m ws v)
      (row : WordsAt m b ofs ws (bv32 count).toNat)
      (domain : scanDomain count pos)
      (frames : ∀ s ra, MatchesEntry (fun i => bv64 (ws i)) (bv32 count).toNat (bv32 pos).toInt s ra →
        Eventually (step1 leafExe)
          (fun st => st.pc = ra ∧ ∃ r : _root_.Int, v = .Vint (ir r) ∧ KrakenPilot.Returns s st.data r)
          ⟨s, leafExe.addrOf 0⟩) :
      FrameExternal ge [.Vptr b ofs, .Vint count, .Vint pos] m E0 v m

theorem frameExternal_eq (oracle : MachineState → UInt64) : FrameExternal = LeafExternal oracle := by
  funext ge args m t v m'
  apply propext
  constructor
  · intro h
    cases h with
    | exec _ b ofs count pos _ ws v row dom frames =>
      have ⟨_, bound, lo, hi⟩ := dom
      obtain ⟨last, run, r, rfl, ret⟩ :=
        run_of_eventually oracle (frames _ 0 (marshal_inputs _ _ _ bound lo hi))
      have value : ir (last.data.regs.rax.toBitVec.setWidth 32).toInt = ir r := by
        apply bv32_inj.mp
        simp only [bv32_ir, ret.value, BitVec.ofInt_toInt]
      rw [← value]
      exact .exec _ _ _ _ _ _ ws last row run dom
  · intro h
    cases h with
    | exec _ _ _ count pos _ ws last row run dom =>
      obtain ⟨positive, bound, lo, hi⟩ := dom
      let words := fun i => bv64 (ws i)
      have correct (ra : _root_.Int64) (s : MachineData)
          (entry : MatchesEntry words (bv32 count).toNat (bv32 pos).toInt s ra) :
          Eventually (step1 leafExe) (fun st => st.pc = ra ∧ ∃ r,
            NextSpec words (bv32 count).toNat (bv32 pos).toInt r ∧ KrakenPilot.Returns s st.data r)
            ⟨s, leafExe.addrOf 0⟩ := by
        have calcLeaf := KrakenPilot.nextelement_correct ra words _ _ positive bound lo hi
        rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl] at calcLeaf
        exact calcLeaf _ entry
      obtain ⟨_, canonical, r, spec, ret⟩ :=
        run_of_eventually oracle (correct 0 _ (marshal_inputs words _ _ bound lo hi))
      cases run.unique canonical
      refine .exec _ _ _ _ _ _ ws _ row ⟨positive, bound, lo, hi⟩ ?_
      intro s ra entry
      refine eventually_weaken _ _ _ _ ?_ (correct ra s entry)
      rintro st ⟨pc, answer, good, frame⟩
      obtain rfl := good.unique spec
      refine ⟨pc, answer, congrArg val.Vint ?_, frame⟩
      apply bv32_inj.mp
      simp only [bv32_ir, ret.value, BitVec.ofInt_toInt]

/-- Every modeled external transition can be realized at an arbitrary matching
    SysV leaf entry in flat memory. The concrete return address and initial
    registers are supplied by the caller. The target event supplies the domain
    and the reference result, without a separate Clight call certificate. -/
theorem external_frame_correct {oracle ge b ofs count pos m t v m'}
    (call : LeafExternal oracle ge [.Vptr b ofs, .Vint count, .Vint pos] m t v m')
    (s : MachineData) (ra : _root_.Int64) (base : BitVec 64)
    (image : BlockImage m b base s.dmem) (ptr : s.regs.rdi.toBitVec = base + bvp ofs)
    (argc : s.regs.rsi.toBitVec.setWidth 32 = bv32 count)
    (argp : s.regs.rdx.toBitVec.setWidth 32 = bv32 pos)
    (slot : _root_.Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int)) :
    t = E0 ∧ m' = m ∧ Eventually (step1 leafExe)
      (fun st => st.pc = ra ∧ ∃ r : _root_.Int, v = .Vint (ir r) ∧
        KrakenPilot.Returns s st.data r ∧ BlockImage m b base st.data.dmem)
      ⟨s, leafExe.addrOf 0⟩ := by
  rw [← frameExternal_eq oracle] at call
  cases call with
  | exec _ _ _ _ _ _ ws _ row _ frames =>
    refine ⟨rfl, rfl, eventually_weaken _ _ _ _ ?_ (frames s ra ⟨?_, congrArg BitVec.toInt argp, ?_, slot⟩)⟩
    · rintro st ⟨pc, r, value, frame⟩
      exact ⟨pc, r, value, frame, frame.mem ▸ image⟩
    · simpa using argc
    · intro i h
      simpa [ptr, bvp_add, bvp_repr, Foundation.Numbers.Rocq.Coq.intOfZ_zOfInt,
        BitVec.add_assoc, BitVec.ofInt_mul, BitVec.mul_comm] using image _ _ (row i h)

end NautyVerified.Hybrid
