import Call

namespace NautyVerified.Hybrid

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Program NautyVerified.Logic
open NautyVerified.Proofs.Nextelement

theorem load_injected_long {f : Val.meminj} {source target : mem}
    (inj : Common.Memory.Mem.inject f source target) {b tb delta} (atBlock : f b = some (tb, delta))
    {ofs w} (read : Common.Memory.Mem.load .Mint64 source b (Ptrofs.unsigned ofs) = some (.Vlong w)) :
    Common.Memory.Mem.load .Mint64 target tb
      (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = some (.Vlong w) := by
  have pointer : Val.inject f (.Vptr b ofs) (.Vptr tb (Ptrofs.add ofs (Ptrofs.repr delta))) :=
    .inject_ptr _ _ _ _ _ atBlock rfl
  obtain ⟨v, got, eq⟩ := Common.Memory.Mem.loadv_inject f source target .Mint64 (.Vptr b ofs) (.Vptr tb (Ptrofs.add ofs (Ptrofs.repr delta))) (.Vlong w)
    inj read pointer
  cases eq
  exact got

private theorem placedOffset (base : BitVec 64) (ofs : ptrofs) (delta : Z) :
    base + bvp (Ptrofs.add ofs (Ptrofs.repr delta)) = base + bvp (Ptrofs.repr delta) + bvp ofs := by
  rw [bvp_add, BitVec.add_comm (bvp ofs), BitVec.add_assoc]

/-- Transport the memory image and stack separation through the compiler's
    block injection. The source block can be relocated inside a target block. -/
theorem inject_image {f : Val.meminj} {source target : mem}
    (inj : Common.Memory.Mem.inject f source target) {b tb delta} (atBlock : f b = some (tb, delta))
    {base flat slot} (img : BlockImage target tb base flat)
    (sep : StackSeparate target tb base slot) :
    BlockImage source b (base + bvp (Ptrofs.repr delta)) flat ∧
      StackSeparate source b (base + bvp (Ptrofs.repr delta)) slot := by
  constructor
  · intro ofs w h
    simpa only [placedOffset] using
      img _ _ (load_injected_long inj atBlock h)
  · intro ofs w h
    simpa only [placedOffset] using
      sep _ _ (load_injected_long inj atBlock h)

/-- Relate the three physical argument registers to their typed CompCert values. -/
def ArgImage (place : block → BitVec 64) (s : MachineData) : List val → Prop
  | [.Vptr b ofs, .Vint n, .Vint pos] =>
      s.regs.rdi.toBitVec = place b + bvp ofs ∧ s.regs.rsi.toBitVec.setWidth 32 = bv32 n ∧
        s.regs.rdx.toBitVec.setWidth 32 = bv32 pos
  | _ => False

/-- Use the compiler's argument and memory injection to supply the concrete leaf's
    word, position, return-slot disjointness and argument-register requirements. -/
theorem injected_call_matches_clight (before after : _root_.Program)
    [layout : Kraken.WellFormedLayout ((before ++ KrakenPilot.leaf) ++ after)]
    (closedPrefix : (before ++ KrakenPilot.leaf).usedLabels ⊆ Kraken.Program.labels (before ++ KrakenPilot.leaf))
    (site : Nat) (code : ((before ++ KrakenPilot.leaf) ++ after)[site]? = some directCall)
    {ge : genv} [NautyEnv ge] (xi : ExternalCalls) (b : block) (ofs : ptrofs)
    (n : Nat) (pos : _root_.Int) (ws : Nat → Lib.Integers.int64) (args : List val)
    (source target : mem) (pre : (nextSpec b ofs n pos ws).pre args source)
    (k : cont) (hk : is_call_cont k) (s : MachineData) (place : block → BitVec 64)
    (f : Val.meminj) (inj : Common.Memory.Mem.inject f source target) (targs : List val)
    (injected : Val.inject_list f args targs) (regs : ArgImage place s targs)
    (image : ∀ tb delta, f b = some (tb, delta) → BlockImage target tb (place tb) s.dmem)
    (separate : ∀ tb delta, f b = some (tb, delta) → StackSeparate target tb (place tb) (s.regs.rsp.toBitVec - 8))
    (mapped : (_root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome) :
    let exe := ((before ++ KrakenPilot.leaf) ++ after).toExecutable
    let ra := exe.addrOf (site + 1)
    ∃ r : _root_.Int, Steps xi ge (.Callstate (.Internal Source.dense.fn.nextelement) args k source) E0
        (.Returnstate (.Vint (ir r)) k source) ∧
      Eventually (step1 exe) (fun st => st.pc = ra ∧ KrakenPilot.Returns (pushedCall s ra) st.data r ∧
        st.data.regs.rsp = s.regs.rsp) ⟨s, exe.addrOf site⟩ := by
  have argsEq := pre.1
  subst args
  cases injected with
  | inject_list_cons _ _ _ _ hp tail =>
    cases hp with
    | inject_ptr _ _ tb _ delta atBlock hoff =>
      subst_vars
      cases tail with
      | inject_list_cons _ _ _ _ hi tail =>
        cases hi
        cases tail with
        | inject_list_cons _ _ _ _ hp tail =>
          cases hp
          cases tail
          obtain ⟨ptr, count, position⟩ := regs
          obtain ⟨img, sep⟩ := inject_image inj atBlock (image tb delta atBlock) (separate tb delta atBlock)
          obtain ⟨r, hr, run⟩ := direct_call_matches_clight before after closedPrefix site code xi b ofs n
            pos ws _ source pre k hk _ s img (by
              simpa only [placedOffset] using ptr)
              count position mapped sep
          exact ⟨r, hr, eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) run⟩

end NautyVerified.Hybrid
