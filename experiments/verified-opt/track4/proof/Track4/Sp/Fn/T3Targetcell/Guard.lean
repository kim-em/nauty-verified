import Track4.Sp.Fn.T3Targetcell.Plumb
import Track4.Sp.Fn.T3Targetcell.SegG
import Track4.Sparse.Chunks
import Track4.Sparse.Whole
import Track4.Shared.Fn.T3Refine.Plumb

/-!
# `t3s_targetcell`'s guard in the sparse image (composition, agent SC)

`chunk070_eq`: the generated chunk is the literal program `t3sProg`. `t3s_guard`: from
`TargetcellSgC`'s precondition at `0x40d730`, the guard (`SegG`) reaches the old `targetcell_sg`
at `0x409610` or the fast path `t3sFast` (H) with `GuardMemS` and `FastRegs`, `Agree`ing with the
entry. `t3s_contract_of_fast`: `TargetcellSgC` at `0x40d730` from the old contract and
`FastContract` at `t3sFast` (`contract_of_guard`).
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 Track4.Sparse Track4.NautyState Track4.SparseDispatch
open Track3.Refine (Agree pr_foc' dyn_cap load8 sx_toNat toBytes8_ofInt)

set_option maxRecDepth 100000

/-- The bridge from the generated chunk to the literal program the segment proofs are about. -/
theorem chunk070_eq : chunk070 = t3sProg := by decide

theorem t3s_entry : (letI := chunk070_layout; chunk070.toExecutable.addrOf 0) =
    Int64.ofInt targetcellSgA := by
  letI := chunk070_layout; decide

set_option maxHeartbeats 0 in
theorem t3s_old : (letI := chunk070_layout; chunk070.toExecutable.addrOf kNop + -17275) =
    Int64.ofInt oldTargetcellSgA := by
  letI := chunk070_layout; decide +kernel

/-- H, the fast path's entry (after the guard), in the sparse image. -/
noncomputable abbrev t3sFast : Int64 := (letI := chunk070_layout; chunk070.toExecutable.addrOf kH)

/-- The cells the guard reads, from the precondition's memory. -/
theorem sc_guard_cells {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat)
    (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64) (r : BitVec 64) (m : Mem 64)
    (h : m =⋆ RetCell ra r ⋆ (Reserve targetcellSgD r ⋆
      TArgsS r G sg L lab ptn labv ptnv level hint M snSz sn R)) :
    ∃ (vn : BitVec 64) (b : NausparseF → Int),
      vn.setWidth 32 = BitVec.ofInt 32 (n : Int) ∧
      (0 ≤ b .work1Sz ∧ b .work1Sz < 2 ^ 64) ∧ (0 ≤ b .work2Sz ∧ b .work2Sz < 2 ^ 64) ∧
      (0 ≤ b .work3Sz ∧ b .work3Sz < 2 ^ 64) ∧ (0 ≤ b .work4Sz ∧ b .work4Sz < 2 ^ 64) ∧
      (∃ F, m =⋆ Eq ((Int.toBytes 8 vn.toInt).At (r + 24#64)) ⋆ F) ∧
      (∃ F, m =⋆ nausparseR.At b ⋆ F) := by
  unfold TArgsS at h
  refine pr_foc' (C := ArgInt (r + 24) n) (by ecancel) fun h1 => ?_
  obtain ⟨m1, m2, hu, hdj, ⟨vn, hvn, h3⟩, h4⟩ := h1
  have hn : m =⋆ Eq ((Int.toBytes 8 vn.toInt).At (r + 24#64)) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pr_foc' (C := NausparseAt snSz sn) (by ecancel) fun h1 => ?_
  obtain ⟨m1, m2, hu, hdj, ⟨b, -, -, h3⟩, h4⟩ := h1
  have h3' := h3
  obtain ⟨_, _, -, -, ⟨_, _, -, -, ⟨_, _, -, -, ⟨_, _, -, -, -, hd1⟩, hd2⟩, hh3⟩, hd4⟩ := h3'
  have hW : m =⋆ (nausparseR.At b ⋆ MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆
      DynBlock 4 (b .work2Sz) (b .work2) ⋆ HitsAt (b .work3Sz) (b .work3) ⋆
      DynBlock16 4 (b .work4Sz) (b .work4)) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  have c3 : 0 ≤ b .work3Sz ∧ b .work3Sz < 2 ^ 64 := by
    obtain ⟨T, -, h0, h1, -⟩ := hh3
    refine ⟨h0, ?_⟩
    rcases h1 with h1 | h1 <;> omega
  exact ⟨vn, b, hvn, dyn_cap hd1 (by decide), dyn_cap hd2 (by decide), c3,
    dyn_cap hd4.dyn (by decide), ⟨_, hn⟩, ⟨_, by ecancel⟩⟩

theorem sc_sx_ofNat (n : Nat) (hn : n < 2 ^ 31) (v : BitVec 64)
    (hv : v.setWidth 32 = BitVec.ofInt 32 (n : Int)) :
    BitVec.signExtend 64 (v.setWidth 32) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [sx_toNat n hn v hv, BitVec.toNat_ofNat]; omega

section
variable {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64)
  (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (snSz sn : Int)
  (R : Mem 64 → Prop) (ra : Int64)

/-- **The guard at `0x40d730`** in the sparse image: to the old `targetcell_sg` or to H
(`t3sFast`) with `GuardMemS` and `FastRegs`, changing only `rax` and the flags. -/
theorem t3s_guard (t : MachineData)
    (hpre : TPre G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra t) :
    Eventually (step1 sparseImage.exe)
      (fun st => Agree t st.data ∧ (st.pc = Int64.ofInt oldTargetcellSgA ∨
        (st.pc = t3sFast ∧ GuardMemS n st.data.dmem ∧ FastRegs n st.data)))
      ⟨t, Int64.ofInt targetcellSgA⟩ := by
  obtain ⟨⟨-, -, hm⟩, -, -, -, -, -, hP⟩ := hpre
  obtain ⟨vn, b, hvn, -, -, -, -, ⟨F0, h0⟩, ⟨F, hF⟩⟩ :=
    sc_guard_cells G sg L lab ptn labv ptnv level hint M snSz sn R ra t.regs.rsp.toBitVec t.dmem hm
  have hw1 := nausparseR.load hF .work1Sz
  have hw2 := nausparseR.load hF .work2Sz
  have hw3 := nausparseR.load hF .work3Sz
  have hw4 := nausparseR.load hF .work4Sz
  rw [show nausparseR.width .work1Sz = 8 from rfl,
    show nausparseR.addr .work1Sz = work1SzA by decide, ← toBytes8_ofInt] at hw1
  rw [show nausparseR.width .work2Sz = 8 from rfl,
    show nausparseR.addr .work2Sz = work2SzA by decide, ← toBytes8_ofInt] at hw2
  rw [show nausparseR.width .work3Sz = 8 from rfl,
    show nausparseR.addr .work3Sz = work3SzA by decide, ← toBytes8_ofInt] at hw3
  rw [show nausparseR.width .work4Sz = 8 from rfl,
    show nausparseR.addr .work4Sz = work4SzA by decide, ← toBytes8_ofInt] at hw4
  have hn : n < 2 ^ 30 := by have := hP.nlt; omega
  have key : ∀ q : Program, q = t3sProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable) (fun st => Agree t st.data ∧
        (st.pc = q.toExecutable.addrOf kNop + -17275 ∨
         (st.pc = q.toExecutable.addrOf kH ∧
          st.data.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32) ∧
          (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤
            (BitVec.ofInt 64 (b .work1Sz)).toNat ∧
          (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤
            (BitVec.ofInt 64 (b .work2Sz)).toNat ∧
          (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤
            (BitVec.ofInt 64 (b .work3Sz)).toNat ∧
          (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤
            (BitVec.ofInt 64 (b .work4Sz)).toNat)))
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact segG_ok t vn _ _ _ _ F0 _ _ _ _ h0 hw1 hw2 hw3 hw4
  rw [sparseImage_exe, ← t3s_entry]
  refine eventually_weaken _ _ _ _ ?_
    (chunk070_eventually' (@key chunk070 chunk070_eq chunk070_layout))
  rintro ⟨s, pc⟩ ⟨ha, hpc | ⟨hpc, hrax, c1, c2, c3, c4⟩⟩
  · exact ⟨ha, Or.inl (hpc.trans t3s_old)⟩
  · have e1 := sx_toNat n (by omega) vn hvn
    rw [e1] at c1 c2 c3 c4
    refine ⟨ha, Or.inr ⟨hpc, ?_, hrax.trans (sc_sx_ofNat n (by omega) vn hvn)⟩⟩
    show GuardMemS n s.dmem
    rw [ha.dmem]
    exact ⟨_, _, _, _, load8 hw1, load8 hw2, load8 hw3, load8 hw4, c1, c2, c3, c4⟩

/-- **`t3s_targetcell` meets `TargetcellSgC` at `0x40d730`**, given the old `targetcell_sg`'s
contract at `0x409610` and the fast path's contract at `t3sFast`. -/
theorem t3s_contract_of_fast
    (hold : TargetcellSgC (Int64.ofInt oldTargetcellSgA) G sg L lab ptn labv ptnv level tcLevel
      hint M snSz sn R ra)
    (hfast : FastContract G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra t3sFast) :
    TargetcellSgC (Int64.ofInt targetcellSgA) G sg L lab ptn labv ptnv level tcLevel hint M snSz
      sn R ra :=
  contract_of_guard _ t3sFast (t3s_guard G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra)
    hold hfast

end

end Track3.SpTargetcell
