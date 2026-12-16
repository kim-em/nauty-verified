import Track4.Sp.Fn.T3Isautom.Defs

/-!
# `t3s_isautom`: one marking slot, for every slot `s < 4`

`mslot`: from `MarkS s j` (`j < d`): `r8 = e[v + j]` at `4 s(%rcx)`, `r8 = p[r8]`,
`MARK1(r8)`: on to `MarkS (s + 1) (j + 1)` (the next slot's label, or the back edge at 69 for
`s = 3`). Proved once for all `s` (fetch by `ia_mBlk`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 100000

namespace Track3.SpIsautom

open Track4 (CellsAt cell cellAddr arrInt)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg

set_option hygiene false in
/-- `mS i`: step directive `i` of marking slot `s` (`hs : s < 4` in scope). -/
macro "mS" i:num : tactic => `(tactic| (refine step_at (k := mI s + $i) (ia_mBlk s $i hs (by omega)) ?_; simp only [mBlk, List.getElem_cons_zero, List.getElem_cons_succ]))

section
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)
variable [WellFormedLayout iaProg]

set_option maxHeartbeats 8000000 in
theorem mslot (v0 c s j : Nat) (hs : s < 4) (sd : MachineData)
    (h : MarkS t ra G sg L pp perm Z b v0 c s j ⟨sd, iaProg.toExecutable.addrOf (mI s)⟩) :
    Eventually (step1 iaProg.toExecutable) (MarkS t ra G sg L pp perm Z b v0 c (s + 1) (j + 1))
      ⟨sd, iaProg.toExecutable.addrOf (mI s)⟩ := by
  obtain ⟨-, vs, stn, mk, hK, hX, hR, hF, hrax, hrcx, hrbp, hs4, hjd, hjl, hpar, hs1, hs2, hmk,
    hd0, hmem⟩ := h
  have hj := hjl hs
  have hcn := hF.cn
  have hnl := hK.nlt
  have hvn := hK.vn
  have hdc := deg_le G hF.cn
  have hod := off_deg G hF.cn
  have hle := G.offset_le (show c + 1 ≤ n by have := hF.cn; omega)
  have hnde := hK.bnd.ndeLt
  have hk : G.offsets[c]! + j < G.neighbors.size := by omega
  have hw := nbr_lt G hk
  have hp := hK.perm _ hw
  have hcap := hK.ncap
  obtain ⟨F1, h1⟩ := e_load hmem hk
  obtain ⟨F2, h2⟩ := p_load hmem hw
  obtain ⟨F3, h3⟩ := mk_load hmem (i := perm[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[c]! + j)]!) (by omega)
  mS 0
  sym =>
  kstep 0
  tactic =>
  mS 1
  sym =>
  kstep 0
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h1 (by saddr; rw [Track4.Unroll.disp_ofNat, hrcx]; rfl)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    sx4 (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (G.offsets[c]! + j) < 2 ^ 31
      by omega)]
  mS 2
  sym =>
  kstep 0
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h2 (by saddr; rw [hX.rsi, mulc])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, arrInt,
    sx4 (show perm[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[c]! + j)]! < 2 ^ 31 by omega)]
  mS 3
  sym =>
  kstep 0
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h3 (by saddr; rw [hX.rdi, mulc])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hV : Mem.storeInt _ _ _ _ = dm
  have hm := mk_store_gen ra G sg L pp perm Z b hmem
    (i := perm[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (G.offsets[c]! + j)]!)
    (by omega) hV (by saddr; rw [hX.rdi, mulc]) (w' := stn)
    (by rw [← UInt64.toNat_toBitVec, hR.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      toInt16 (by omega)])
  clear hV h1 F1 h2 F2 h3 F3 hmem
  have hinv := mark_inv_step G perm b hmk (stn := stn) (by omega)
  refine .done _ ⟨pc_mI s,
    vs, stn, _, hK, fxOf hX, rrOf hR, hF, hrax, ?_, hrbp, by omega, by omega, fun h4 => ?_, by omega, hs1,
    hs2, hinv, hd0, hm⟩
  · rw [show BitVec.ofNat 64 (4 * (s + 1)) = BitVec.ofNat 64 (4 * s) + 4#64 by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega, ← BitVec.add_assoc, hrcx]
    simp only [cellAddr]
    bv_omega
  · rcases Nat.lt_or_ge (j + 1) ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) with h | h
    · exact h
    · exfalso
      have hd : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c - j = 1 := by omega
      rw [hd] at hpar
      omega

end

end Track3.SpIsautom
