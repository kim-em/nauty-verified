import ClightLeaf
import StackSlot

namespace NautyVerified.Hybrid

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Program NautyVerified.Logic
open NautyVerified.Proofs.Nextelement

/-- The eight bytes pushed by CALL are separate from each readable long in the input block. -/
def StackSeparate (m : mem) (b : block) (base slot : BitVec 64) : Prop :=
  ∀ (ofs : ptrofs) (w : Lib.Integers.int64),
    Common.Memory.Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some (.Vlong w) →
    ∀ i < 8, ∀ j < 8, base + bvp ofs + BitVec.ofNat 64 i ≠ slot + BitVec.ofNat 64 j

private theorem blockImage_push {m b base flat slot} (ra : _root_.Int64)
    (image : BlockImage m b base flat) (disjoint : StackSeparate m b base slot) :
    BlockImage m b base (_root_.Mem.storeInt flat slot 8 ra.toBitVec.toInt) := by
  intro ofs w load
  rw [← image ofs w load]
  unfold _root_.Mem.loadInt _root_.Mem.loadBytes
  congr 2
  apply List.map_congr_left
  intro i hi
  have separate := disjoint ofs w load i (List.mem_range.mp hi)
  let bytes := Int.toBytes 8 ra.toBitVec.toInt
  have outside : base + bvp ofs + BitVec.ofNat 64 i ∉ bytes.At slot := by
    intro inside
    obtain ⟨j, hj, eq⟩ := (mem_At_iff ..).mp inside
    exact separate j (by simpa [bytes, Int.toBytes_length] using hj) eq
  simp only [_root_.Mem.storeInt, _root_.Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?]
  change (flat ∪ bytes.At slot)[_]? = flat[_]?
  rw [Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_eq_none outside]
  rfl

abbrev directCall : Directive := .instr (.regular .W64 .W64 (.call (.rel (.sub (.label "nextelement") .after_current_instruction))))

def pushedCall (s : MachineData) (ra : _root_.Int64) : MachineData :=
  {s with regs := {s.regs with rsp := s.regs.rsp - 8},
          dmem := _root_.Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8) 8 ra.toBitVec.toInt}

/-- Execute the actual CALL instruction, all steps of the linked leaf and its RET.
    The C call uses the same continuation and returns the same result silently. -/
theorem direct_call_matches_clight (before after : _root_.Program)
    [layout : Kraken.WellFormedLayout ((before ++ KrakenPilot.leaf) ++ after)]
    (closedPrefix : (before ++ KrakenPilot.leaf).usedLabels ⊆ Kraken.Program.labels (before ++ KrakenPilot.leaf))
    (site : Nat) (code : ((before ++ KrakenPilot.leaf) ++ after)[site]? = some directCall)
    {ge : genv} [NautyEnv ge] (xi : ExternalCalls) (b : block) (ofs : ptrofs)
    (n : Nat) (pos : _root_.Int) (ws : Nat → Lib.Integers.int64) (args : List val)
    (m : mem) (pre : (nextSpec b ofs n pos ws).pre args m) (k : cont) (hk : is_call_cont k)
    (base : BitVec 64) (s : MachineData) (image : BlockImage m b base s.dmem)
    (ptr : s.regs.rdi.toBitVec = base + bvp ofs)
    (count : s.regs.rsi.toBitVec.setWidth 32 = bv32 (ir n))
    (position : s.regs.rdx.toBitVec.setWidth 32 = bv32 (ir pos))
    (mapped : (_root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome)
    (separate : StackSeparate m b base (s.regs.rsp.toBitVec - 8)) :
    let exe := ((before ++ KrakenPilot.leaf) ++ after).toExecutable
    let ra := exe.addrOf (site + 1)
    ∃ r : _root_.Int, Steps xi ge (.Callstate (.Internal Source.dense.fn.nextelement) args k m) E0
        (.Returnstate (.Vint (ir r)) k m) ∧
      Eventually (step1 exe)
        (fun st => st.pc = ra ∧ KrakenPilot.Returns (pushedCall s ra) st.data r ∧
          st.data.regs.rsp = s.regs.rsp ∧ BlockImage m b base st.data.dmem)
        ⟨s, exe.addrOf site⟩ := by
  let exe := ((before ++ KrakenPilot.leaf) ++ after).toExecutable
  let ra := exe.addrOf (site + 1)
  letI mid := layout.take (before ++ KrakenPilot.leaf)
  letI := mid.drop before
  let entry := pushedCall s ra
  have slot := KrakenPilot.loadStoredReturn s.dmem (s.regs.rsp.toBitVec - 8) ra
  obtain ⟨r, steps, run⟩ := linked_leaf_matches_clight xi b ofs n pos ws args m pre k hk base ra
    entry (blockImage_push ra image separate) ptr count position slot
  refine ⟨r, steps, ?_⟩
  apply step_at code
  letI := exe.labels
  have small := Kraken.label?_eq_some_addrOf (p := KrakenPilot.leaf) (k := 0) (lbl := "nextelement") rfl
  have into := Kraken.labels_append_right_subset before KrakenPilot.leaf _ _ small
  have all := Kraken.labels_append_left_subset (before ++ KrakenPilot.leaf) after _ _ into
  have dest := Kraken.Labels.label!_of_label? all
  obtain ⟨_, old⟩ := Option.isSome_iff_exists.mp mapped
  change (Kraken.require_access .require_write_access _ 8 _).All _
  rw [Kraken.Effects.All_require_write_access]
  change _root_.Mem.loadInt s.dmem (s.regs.get64 .rsp - Width.W64.bytesv) Width.W64.bytes = _ at old
  rw [old]
  simp only [Kraken.Effects.All, ConstExpr.interp!, dest, Int64.add_sub_cancel_left, Int64.ofBitVec_toBitVec]
  apply Eventually.append_left _ _ closedPrefix
  apply Eventually.append_right
  · decide +kernel
  · apply eventually_weaken _ _ _ _ _ run
    rintro st ⟨pc, ret, memory⟩
    exact ⟨pc, ret, by simpa [entry, pushedCall] using ret.sp, memory⟩

end NautyVerified.Hybrid
