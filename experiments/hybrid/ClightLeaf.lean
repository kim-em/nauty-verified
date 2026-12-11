import Leaf
import NautyVerified.Proofs.Nextelement.Satisfies

namespace NautyVerified.Hybrid

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Program NautyVerified.Logic
open NautyVerified.Proofs.Nextelement

/-- Interpretation of the set's CompCert block in the flat data memory at leaf entry. -/
def BlockImage (m : mem) (b : block) (base : BitVec 64) (flat : DataMem) : Prop :=
  ∀ (ofs : ptrofs) (w : Lib.Integers.int64),
    Common.Memory.Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some (.Vlong w) →
      _root_.Mem.loadInt flat (base + bvp ofs) 8 = some ((bv64 w).toNat : _root_.Int)

/-- The original Clight call takes silent steps to a return value. From a matching
    SysV entry the instructions at the linked address return that same C integer,
    restore the ABI state and preserve the memory image. -/
theorem linked_leaf_matches_clight [Kraken.WellFormedLayout KrakenPilot.leaf] {ge : genv} [NautyEnv ge] (xi : ExternalCalls)
    (b : block) (ofs : ptrofs) (n : Nat) (pos : _root_.Int) (ws : Nat → Lib.Integers.int64)
    (args : List val) (m : mem) (pre : (nextSpec b ofs n pos ws).pre args m)
    (k : cont) (hk : is_call_cont k) (base : BitVec 64) (ra : _root_.Int64)
    (s : MachineData) (image : BlockImage m b base s.dmem)
    (ptr : s.regs.rdi.toBitVec = base + bvp ofs)
    (count : s.regs.rsi.toBitVec.setWidth 32 = bv32 (ir n))
    (position : s.regs.rdx.toBitVec.setWidth 32 = bv32 (ir pos))
    (slot : _root_.Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int)) :
    ∃ r : _root_.Int,
      Steps xi ge (.Callstate (.Internal Source.dense.fn.nextelement) args k m) E0
        (.Returnstate (.Vint (ir r)) k m) ∧
      Eventually (step1 KrakenPilot.leaf.toExecutable)
        (fun st => st.pc = ra ∧ KrakenPilot.Returns s st.data r ∧ BlockImage m b base st.data.dmem)
        ⟨s, KrakenPilot.leaf.toExecutable.addrOf 0⟩ := by
  obtain ⟨t, v, m', steps, ht, hm', r, hr, spec⟩ :=
    nextelement_satisfies (xi := xi) b ofs n pos ws args m pre k hk
  subst t m' v
  refine ⟨r, steps, ?_⟩
  obtain ⟨_, lo, hi, hn, bound, words, _⟩ := pre
  have machine := KrakenPilot.nextelement_correct ra (fun j => bv64 (ws j)) n pos hn bound lo hi
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl] at machine
  have reads (j : Nat) (hj : j < n) :
      _root_.Mem.loadInt s.dmem (s.regs.rdi.toBitVec + BitVec.ofNat 64 j * 8) 8 =
        some ((bv64 (ws j)).toNat : _root_.Int) := by
    have h := image _ _ (words j hj)
    simpa [ptr, bvp_add, bvp_repr, intOfZ_zOfInt, BitVec.add_assoc, BitVec.ofInt_mul, BitVec.mul_comm] using h
  refine eventually_weaken _ _ _ _ ?_ (machine s ⟨?_, ?_, reads, slot⟩)
  · rintro st ⟨pc, x, hx, ret⟩
    obtain rfl := hx.unique spec
    exact ⟨pc, ret, ret.mem ▸ image⟩
  · rw [count, bv32_ir]
    rfl
  · rw [position, toInt_ir]
    unfold InInt
    omega

end NautyVerified.Hybrid
