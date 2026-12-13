import Track4.Fn.T3Refine.Guard
import Track4.Fn.T3Refine.Plumb
import Track4.Dense.All

/-!
# `t3_refine`'s entry guard in the dense image, and the contract from the fast path (Tier C)

`chunk054` is `t3_refine` (`chunk054_eq`). `dense_guard`: from `RefineContract`'s precondition
at `0x4098c0`, the guard (`guard_spec`) reaches the old `refine` at `0x407d10` or the fast path
at `0x4098f8` (the first `push`) with `GuardMem`. `t3_contract_of_fast`: `RefineContract` at
`0x4098c0` from the old one and the fast path's `FastContract` (`contract_of_guard`; both
branches of the size checks).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 Track4.Dense Track4.NautyState Track4.RefineC
open Std.ExtHashMap
open Hex.GraphIso.Nauty (VSet)

set_option maxRecDepth 100000

/-- The bridge from the generated chunk to the literal program the block proofs are about. -/
theorem chunk054_eq : chunk054 = t3Prog := by decide

/-! ## Addresses -/

theorem t3_entry : (letI := chunk054_layout; chunk054.toExecutable.addrOf 0) =
    Int64.ofInt 0x4098c0 := by
  letI := chunk054_layout; decide
set_option maxHeartbeats 0 in
theorem t3_old : (letI := chunk054_layout; chunk054.toExecutable.addrOf 533 + -8940) =
    Int64.ofInt oldRefineA := by
  letI := chunk054_layout; decide +kernel
theorem t3_fast : (letI := chunk054_layout; chunk054.toExecutable.addrOf 9) =
    Int64.ofInt 0x4098f8 := by
  letI := chunk054_layout; decide

/-! ## The guard in the dense image, and the contract -/

section
variable (d : Nat) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64)
  (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
  (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
  (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)

/-- **The guard at `0x4098c0`**: from `RefineContract`'s precondition it reaches the old
`refine` or the fast path (`0x4098f8`) with `GuardMem`, changing only `rax`, `r10`, `r11` and
the flags. -/
theorem dense_guard (t : MachineData)
    (hpre : RefPre d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn
      R ra t) :
    Eventually (step1 denseImage.exe)
      (fun st => Agree t st.data ∧ (st.pc = Int64.ofInt oldRefineA ∨
        (st.pc = Int64.ofInt 0x4098f8 ∧ GuardMem n M st.data.dmem)))
      ⟨t, Int64.ofInt 0x4098c0⟩ := by
  obtain ⟨⟨-, -, hm⟩, -, -, -, -, -, -, -, -, hP⟩ := hpre
  obtain ⟨vn, vM, nb, hvn, hvM, bw, bb, bs, ⟨F1, h1⟩, ⟨F2, h2⟩, ⟨F3, h3⟩⟩ :=
    guard_cells d ctx g gw M pl pp pnc pcnt pact pcode _ dnSz dn _ ra t.regs.rsp.toBitVec t.dmem hm
  have hw := naugraphR.load h3 .workpermSz
  have hb := naugraphR.load h3 .bucketSz
  have hs := naugraphR.load h3 .worksetSz
  rw [show naugraphR.width .workpermSz = 8 from rfl,
    show naugraphR.addr .workpermSz = workpermSzA by decide, ← toBytes8_ofInt] at hw
  rw [show naugraphR.width .bucketSz = 8 from rfl,
    show naugraphR.addr .bucketSz = bucketSzA by decide, ← toBytes8_ofInt] at hb
  rw [show naugraphR.width .worksetSz = 8 from rfl,
    show naugraphR.addr .worksetSz = worksetSzA by decide, ← toBytes8_ofInt] at hs
  have hn : n < 2 ^ 30 := by have := hP.nlt; omega
  have hM : M < 2 ^ 25 := by have := hP.Mlt; omega
  have key : ∀ q : Program, q = t3Prog → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable) (fun st => Agree t st.data ∧
        (st.pc = q.toExecutable.addrOf 533 + -8940 ∨
         (st.pc = q.toExecutable.addrOf 9 ∧
          (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤
            (BitVec.ofInt 64 (nb .workpermSz)).toNat ∧
          (BitVec.signExtend 64 (vn.setWidth 32) + 2#64).toNat ≤
            (BitVec.ofInt 64 (nb .bucketSz)).toNat ∧
          (BitVec.signExtend 64 (vM.setWidth 32)).toNat ≤
            (BitVec.ofInt 64 (nb .worksetSz)).toNat)))
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact guard_spec t vn vM _ _ _ h1 h2 hw hb hs
  rw [denseImage_exe, ← t3_entry]
  refine eventually_weaken _ _ _ _ ?_
    (chunk054_eventually' (@key chunk054 chunk054_eq chunk054_layout))
  rintro ⟨s, pc⟩ ⟨ha, hpc | ⟨hpc, c1, c2, c3⟩⟩
  · exact ⟨ha, Or.inl (hpc.trans t3_old)⟩
  · refine ⟨ha, Or.inr ⟨hpc.trans t3_fast, ?_⟩⟩
    have e1 := sx_toNat n (by omega) vn hvn
    have e3 := sx_toNat M (by omega) vM hvM
    rw [BitVec.toNat_add, e1, show (2#64).toNat = 2 from rfl] at c2
    rw [e1] at c1
    rw [e3] at c3
    show GuardMem n M s.dmem
    rw [ha.dmem]
    refine ⟨(BitVec.ofInt 64 (nb .workpermSz)).toNat, (BitVec.ofInt 64 (nb .bucketSz)).toNat,
      (BitVec.ofInt 64 (nb .worksetSz)).toNat, load8 hw, load8 hb, load8 hs, c1, ?_, c3⟩
    have : (n + 2) % 2 ^ 64 = n + 2 := Nat.mod_eq_of_lt (by omega)
    omega

/-- **`t3_refine` meets `RefineContract` at its entry `0x4098c0`**, given the old `refine`'s
contract at `0x407d10` and the fast path's contract at `0x4098f8`. -/
theorem t3_contract_of_fast
    (hold : RefineContract (Int64.ofInt oldRefineA) d ctx g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra)
    (hfast : FastContract d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells
      dnSz dn R ra (Int64.ofInt 0x4098f8)) :
    RefineContract (Int64.ofInt 0x4098c0) d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra :=
  contract_of_guard _ (Int64.ofInt 0x4098f8)
    (dense_guard d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra)
    hold hfast

end

end Track3.Refine
