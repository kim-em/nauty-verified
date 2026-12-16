import Track4.Sp.Fn.T3Isautom.Chk

/-!
# `t3s_isautom`: the two back edges and `.Lia_next`

`mback` (69..71: `add $16, %rcx; cmp %rbp, %rcx; jne .Liam_s0`): `MarkS 4 j` goes on to `MarkS 0 j`
(`j < d`) or to the checking loop's entry `ChkE` (72, `j = d`). `cback` (104..106): `ChkS 4 j` to
`ChkS 0 j` or, the whole row checked, to `Next` (row `c` passes). `next_spec` (107..110): `Next c`
to `Head (c + 1)`, or (`c + 1 = n`) to the `true` exit (111).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 100000

namespace Track3.SpIsautom

open Track4 (CellsAt cell cellAddr arrInt)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg

section
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)
variable [WellFormedLayout iaProg]


set_option maxHeartbeats 4000000 in
theorem mback (v0 c j : Nat) (sd : MachineData)
    (h : MarkS t ra G sg L pp perm Z b v0 c 4 j ⟨sd, iaProg.toExecutable.addrOf (mI 4)⟩) :
    Eventually (step1 iaProg.toExecutable)
      (fun st => MarkS t ra G sg L pp perm Z b v0 c 0 j st ∨ ChkE t ra G sg L pp perm Z b v0 c st)
      ⟨sd, iaProg.toExecutable.addrOf (mI 4)⟩ := by
  obtain ⟨-, vs, stn, mk, hK, hX, hR, hF, hrax, hrcx, hrbp, hs4, hjd, -, hpar, hs1, hs2, hmk,
    hd0, hmem⟩ := h
  have hnl := hK.nlt
  have hdc := deg_le G hF.cn
  have hod := off_deg G hF.cn
  have hle := G.offset_le (show c + 1 ≤ n by have := hF.cn; omega)
  have hnde := hK.bnd.ndeLt
  have heb := hK.bnd.eLt
  show Eventually _ _ (⟨sd, iaProg.toExecutable.addrOf 69⟩ : MachineState)
  sym =>
  kstep 2
  tactic =>
  rename_i va _ vc _
  have hva : va = cellAddr 4 L.e (G.offsets[c]! + j) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rw [← hrcx, BitVec.add_comm]
  clear_value va
  subst hva
  have hz : (vc == BitVec.zero 64) = decide (4 * (G.offsets[c]! + j) =
      4 * (G.offsets[c]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rw [hrbp]; simp only [cellAddr]; exact cell_sub_beq _ (by omega) (by omega)
  clear_value vc
  simp (config := { zetaDelta := true }) only [hz]
  by_cases hj1 : j = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c
  · have hd : decide (4 * (G.offsets[c]! + j) =
        4 * (G.offsets[c]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)) = true := by
      simp only [decide_eq_true_eq]; omega
    simp only [hd, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    exact .done _ (Or.inr ⟨rfl, vs, stn, mk, hK, fxOf hX, rrOf hR, hF, hrax, hs1, hs2, hj1 ▸ hmk, hd0, hmem⟩)
  · have hd : decide (4 * (G.offsets[c]! + j) =
        4 * (G.offsets[c]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp only [hd, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    exact .done _ (Or.inl ⟨rfl, vs, stn, mk, hK, fxOf hX, rrOf hR, hF, hrax, by simp, hrbp, by omega,
      hjd, fun _ => by omega, by omega, hs1, hs2, hmk, hd0, hmem⟩)

set_option maxHeartbeats 4000000 in
theorem cback (v0 c j : Nat) (sd : MachineData)
    (h : ChkS t ra G sg L pp perm Z b v0 c 4 j ⟨sd, iaProg.toExecutable.addrOf (cI 4)⟩) :
    Eventually (step1 iaProg.toExecutable)
      (fun st => ChkS t ra G sg L pp perm Z b v0 c 0 j st ∨ Next t ra G sg L pp perm Z b v0 c st)
      ⟨sd, iaProg.toExecutable.addrOf (cI 4)⟩ := by
  obtain ⟨-, vs, stn, mk, hK, hX, hR, hF, hrcx, hrbp, hs4, hjd, -, hpar, hs1, hs2, hinv, hchk,
    hmem⟩ := h
  have hnl := hK.nlt
  have hvn := hK.vn
  have hpc := hK.perm c hF.cn
  have hcn := hF.cn
  have hdc := deg_le G hF.cn
  have hop := off_deg G hpc
  have hdeg := hF.deg
  have hle := G.offset_le (show perm[c]! + 1 ≤ n by omega)
  have hnde := hK.bnd.ndeLt
  have hcap := hK.ncap
  show Eventually _ _ (⟨sd, iaProg.toExecutable.addrOf 104⟩ : MachineState)
  sym =>
  kstep 2
  tactic =>
  rename_i va _ vc _
  have hva : va = cellAddr 4 L.e (G.offsets[perm[c]!]! + j) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rw [← hrcx, BitVec.add_comm]
  clear_value va
  subst hva
  have hz : (vc == BitVec.zero 64) = decide (4 * (G.offsets[perm[c]!]! + j) =
      4 * (G.offsets[perm[c]!]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rw [hrbp]; simp only [cellAddr]; exact cell_sub_beq _ (by omega) (by omega)
  clear_value vc
  simp (config := { zetaDelta := true }) only [hz]
  by_cases hj1 : j = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c
  · have hd : decide (4 * (G.offsets[perm[c]!]! + j) =
        4 * (G.offsets[perm[c]!]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)) =
        true := by
      simp only [decide_eq_true_eq]; omega
    simp only [hd, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    exact .done _ (Or.inr ⟨rfl, vs, stn, mk, hK, fxOf hX, hR.r12, hR.rdx,
      ⟨hs1, by omega, fun x hx => ⟨(hinv x hx).1, (hinv x hx).2.1⟩⟩, by omega, hF.cn,
      rows_succ G perm hF.ok (rowok_of_chk G perm b hF hpc hcap hinv (hj1 ▸ hchk)), hmem⟩)
  · have hd : decide (4 * (G.offsets[perm[c]!]! + j) =
        4 * (G.offsets[perm[c]!]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)) =
        false := by
      simp only [decide_eq_false_iff_not]; omega
    simp only [hd, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    exact .done _ (Or.inl ⟨rfl, vs, stn, mk, hK, fxOf hX, rrOf hR, hF, by simp, hrbp, by omega,
      hjd, fun _ => by omega, by omega, hs1, hs2, hinv, hchk, hmem⟩)

set_option maxHeartbeats 4000000 in
theorem next_spec (v0 c : Nat) (sd : MachineData)
    (h : Next t ra G sg L pp perm Z b v0 c ⟨sd, iaProg.toExecutable.addrOf 107⟩) :
    Eventually (step1 iaProg.toExecutable)
      (fun st => Head t ra G sg L pp perm Z b v0 (c + 1) st ∨
        ExitAt t ra G sg L pp perm Z b v0 111 true st)
      ⟨sd, iaProg.toExecutable.addrOf 107⟩ := by
  obtain ⟨-, vs, stp, mk, hK, hX, hr12, hrdx, hM, hsv, hcn, hok, hmem⟩ := h
  have hnl := hK.nlt
  sym =>
  kstep 3
  tactic =>
  rename_i v1 _ v2 _
  have hv1 : v1 = BitVec.ofNat 64 (c + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rw [hr12, BitVec.ofNat_add, BitVec.add_comm]
  have hz : (v2 == BitVec.zero 64) = decide (c + 1 = n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rw [hX.r14, hr12, BitVec.add_comm, ← BitVec.ofNat_add]
    exact sub64_beq_zero (by omega) (by omega)
  clear_value v2 v1
  subst hv1
  simp (config := { zetaDelta := true }) only [hz]
  by_cases hc1 : c + 1 = n
  · simp only [hc1, decide_true, Bool.not_true]
    simp only [Bool.false_eq_true, ite_false]
    exact .done _ (Or.inr ⟨rfl, vs, stp, mk, hK, fxOf hX, hrdx, hM,
      ((Hex.GraphIso.Nauty.Sparse.isautom_rows G perm hK.perm).2
        fun i hi hne => hok i (by omega) hne).symm, hmem⟩)
  · simp only [hc1, decide_false, Bool.not_false]
    simp only [ite_true]
    exact .done _ (Or.inl ⟨rfl, vs, stp, mk, hK, fxOf hX, rfl, hrdx, hM, hsv, by omega, hok, hmem⟩)

end

end Track3.SpIsautom
