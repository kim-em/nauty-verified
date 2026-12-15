import Track4.Fn.T3Targetcell.PlumbGuard
import Track4.Fn.T3Targetcell.Plumb
import Track4.Dense.All

/-!
# `t3_targetcell`'s entry guard in the dense image (Tier C)

Needs the L0 of the ELF `a61af7e2…` (chunk056 = `t3_targetcell` at `0x40a140`).
`chunk056_eq`: the generated chunk is the literal program `t3tcProg`. `dense_tguard`: from the
contract's precondition at `0x40a140`, the guard (`seg_guard`) reaches the old `targetcell` at
`0x4091b0` or the fast path at `0x40a178` with `GuardMem` and `FastRegs`.
`t3tc_contract_of_fast`: `targetcellContractAt` at `0x40a140` from the old contract and the fast
path's `FastContract` (`contract_of_guard`; both branches of the size checks).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 Track4.Dense Track4.NautyState
open Track3.Refine (Agree GuardMem workpermSzA bucketSzA worksetSzA toBytes8_ofInt sx_toNat load8)
open Std.ExtHashMap
open Hex.GraphIso.Nauty (VSet)

set_option maxRecDepth 100000

/-- The bridge from the generated chunk to the literal program the block proofs are about. -/
theorem chunk056_eq : chunk056 = t3tcProg := by decide

/-! ## Addresses -/

theorem t3tc_entry : (letI := chunk056_layout; chunk056.toExecutable.addrOf 0) =
    Int64.ofInt 0x40a140 := by
  letI := chunk056_layout; decide
set_option maxHeartbeats 0 in
theorem t3tc_old : (letI := chunk056_layout; chunk056.toExecutable.addrOf 239 + -4749) =
    Int64.ofInt oldTargetcellA := by
  letI := chunk056_layout; decide +kernel
theorem t3tc_fast : (letI := chunk056_layout; chunk056.toExecutable.addrOf 9) =
    Int64.ofInt 0x40a178 := by
  letI := chunk056_layout; decide

theorem sx_ofNat (n : Nat) (hn : n < 2 ^ 31) (v : BitVec 64)
    (hv : v.setWidth 32 = BitVec.ofInt 32 (n : Int)) :
    BitVec.signExtend 64 (v.setWidth 32) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [sx_toNat n hn v hv, BitVec.toNat_ofNat]; omega

/-! ## The guard in the dense image, and the contract -/

section
variable {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
  (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
  (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)

/-- **The guard at `0x40a140`**: from the contract's precondition it reaches the old
`targetcell` or the fast path (`0x40a178`) with `GuardMem` and `FastRegs`, changing only `rax`,
`r10`, `r11` and the flags. -/
theorem dense_tguard (t : MachineData)
    (hpre : TPre rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra t) :
    Eventually (step1 denseImage.exe)
      (fun st => Agree t st.data ∧ (st.pc = Int64.ofInt oldTargetcellA ∨
        (st.pc = Int64.ofInt 0x40a178 ∧ GuardMem n M st.data.dmem ∧ FastRegs n M st.data)))
      ⟨t, Int64.ofInt 0x40a140⟩ := by
  obtain ⟨⟨-, -, hm⟩, -, -, -, -, -, -, -, hP⟩ := hpre
  obtain ⟨vn, vM, nb, hvn, hvM, -, -, bw, bb, bs, ⟨F1, h1⟩, ⟨F2, h2⟩, ⟨F3, h3⟩⟩ :=
    tguard_cells rows g gw lab ptn labv ptnv level hint M dnSz dn R ra t.regs.rsp.toBitVec t.dmem hm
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
  have key : ∀ q : Program, q = t3tcProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable) (fun st => Agree t st.data ∧
        (st.pc = q.toExecutable.addrOf 239 + -4749 ∨
         (st.pc = q.toExecutable.addrOf 9 ∧
          st.data.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32) ∧
          st.data.regs.r10.toBitVec = BitVec.signExtend 64 (vM.setWidth 32) ∧
          (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤
            (BitVec.ofInt 64 (nb .workpermSz)).toNat ∧
          (BitVec.signExtend 64 (vn.setWidth 32) + 2#64).toNat ≤
            (BitVec.ofInt 64 (nb .bucketSz)).toNat ∧
          (BitVec.signExtend 64 (vM.setWidth 32)).toNat ≤
            (BitVec.ofInt 64 (nb .worksetSz)).toNat)))
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact seg_guard t vn vM _ _ _ F1 F2 _ _ _ h1 h2 hw hb hs
  rw [denseImage_exe, ← t3tc_entry]
  refine eventually_weaken _ _ _ _ ?_
    (chunk056_eventually' (@key chunk056 chunk056_eq chunk056_layout))
  rintro ⟨s, pc⟩ ⟨ha, hpc | ⟨hpc, hrax, hr10, c1, c2, c3⟩⟩
  · exact ⟨ha, Or.inl (hpc.trans t3tc_old)⟩
  · refine ⟨ha, Or.inr ⟨hpc.trans t3tc_fast, ?_, ?_⟩⟩
    · have e1 := sx_toNat n (by omega) vn hvn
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
    · exact ⟨hrax.trans (sx_ofNat n (by omega) vn hvn), hr10.trans (sx_ofNat M (by omega) vM hvM)⟩

/-- **`t3_targetcell` meets `targetcellContractAt` at its entry `0x40a140`**, given the old
`targetcell`'s contract at `0x4091b0` and the fast path's contract at `0x40a178`. -/
theorem t3tc_contract_of_fast
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows g gw lab ptn labv ptnv level
      tcLevel hint M dnSz dn R ra)
    (hfast : FastContract rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra
      (Int64.ofInt 0x40a178)) :
    targetcellContractAt (Int64.ofInt 0x40a140) rows g gw lab ptn labv ptnv level tcLevel hint M
      dnSz dn R ra :=
  contract_of_guard _ (Int64.ofInt 0x40a178)
    (dense_tguard rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra)
    hold hfast

end

end Track3.Targetcell
