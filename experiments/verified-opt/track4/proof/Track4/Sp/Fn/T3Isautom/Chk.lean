import Track4.Sp.Fn.T3Isautom.Mark

/-!
# `t3s_isautom`: one checking slot, for every slot `s < 4`

`cslot`: from `ChkS s j` (`j < d`): `r8 = e[vpi + j]` at `4 s(%rcx)`; marked: on to
`ChkS (s + 1) (j + 1)`; not marked: row `c` fails, so `isautom` is false (`ExitAt 113 false`).
Proved once for all `s` (fetch by `ia_cBlk`).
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
/-- `cS i`: step directive `i` of checking slot `s` (`hs : s < 4` in scope). -/
macro "cS" i:num : tactic => `(tactic| (refine step_at (k := cI s + $i) (ia_cBlk s $i hs (by omega)) ?_; simp only [cBlk, List.getElem_cons_zero, List.getElem_cons_succ]))

section
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)
variable [WellFormedLayout iaProg]

theorem cmp16_beq' {x : Int} {st : Nat} (h0 : 0 ≤ x) (h1 : x ≤ st) (h2 : st < 2 ^ 15) :
    (BitVec.ofInt 16 x - BitVec.ofNat 16 st == BitVec.zero 16) = decide (x = st) := by
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [BitVec.ofInt_natCast]
  have hy : y ≤ st := by omega
  by_cases h : y = st
  · subst h; simp
  · have hne : (BitVec.ofNat 16 y - BitVec.ofNat 16 st == BitVec.zero 16) = false := by
      rw [beq_eq_false_iff_ne]; intro he; apply h
      have := congrArg BitVec.toNat he
      simp [BitVec.toNat_sub] at this; omega
    rw [hne, eq_comm, decide_eq_false_iff_not]; omega

set_option maxHeartbeats 8000000 in
theorem cslot (v0 c s j : Nat) (hs : s < 4) (sd : MachineData)
    (h : ChkS t ra G sg L pp perm Z b v0 c s j ⟨sd, iaProg.toExecutable.addrOf (cI s)⟩) :
    Eventually (step1 iaProg.toExecutable)
      (fun st => ChkS t ra G sg L pp perm Z b v0 c (s + 1) (j + 1) st ∨
        ExitAt t ra G sg L pp perm Z b v0 113 false st)
      ⟨sd, iaProg.toExecutable.addrOf (cI s)⟩ := by
  obtain ⟨-, vs, stn, mk, hK, hX, hR, hF, hrcx, hrbp, hs4, hjd, hjl, hpar, hs1, hs2, hinv, hchk,
    hmem⟩ := h
  have hj := hjl hs
  have hcn := hF.cn
  have hnl := hK.nlt
  have hvn := hK.vn
  have hpc := hK.perm c hF.cn
  have hdc := deg_le G hF.cn
  have hop := off_deg G hpc
  have hdeg := hF.deg
  have hle := G.offset_le (show perm[c]! + 1 ≤ n by omega)
  have hnde := hK.bnd.ndeLt
  have hk : G.offsets[perm[c]!]! + j < G.neighbors.size := by omega
  have hw := nbr_lt G hk
  have hcap := hK.ncap
  obtain ⟨F1, h1⟩ := e_load hmem hk
  obtain ⟨F3, h3⟩ := mk_load hmem (i := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[perm[c]!]! + j)) (by omega)
  have hb := hinv _ (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[perm[c]!]! + j) < (b .vmark1Sz).toNat by omega)
  have hM : MOk (b .vmark1Sz).toNat stn mk :=
    ⟨hs1, by omega, fun x hx => ⟨(hinv x hx).1, (hinv x hx).2.1⟩⟩
  cS 0
  sym =>
  kstep 0
  tactic =>
  cS 1
  sym =>
  kstep 0
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h1 (by saddr; rw [Track4.Unroll.disp_ofNat, hrcx]; rfl)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    sx4 (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[perm[c]!]! + j) < 2 ^ 31 by omega)]
  cS 2
  sym =>
  kstep 0
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h3 (by saddr; rw [hX.rdi, mulc])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine Track4.gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hz : sf.zf = decide (mk ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[perm[c]!]! + j)) = stn) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      Track4.ofInt_ofBytes_toBytes 16 2 rfl]
    rw [← UInt64.toNat_toBitVec, hR.rdx, ofNatW_of64 16 (by omega)]
    exact cmp16_beq' hb.1 hb.2.1 (by omega)
  cS 3
  sym =>
  kstep 0
  tactic =>
  by_cases hmw : mk ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[perm[c]!]! + j)) = stn
  · simp only [hz, decide_eq_true hmw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hchk' : ∀ j' < j + 1, mk ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
        (G.offsets[perm[c]!]! + j')) = stn := fun j' hj' => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | hj'
      · exact hchk j' hj'
      · subst hj'; exact hmw
    have hs4' : s + 1 ≤ 4 := by omega
    have hjd' : j + 1 ≤ (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c := by omega
    have hpar' : (s + 1 + ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c - (j + 1))) % 4 = 0 := by
      omega
    refine .done _ (Or.inl ⟨pc_cI s,
      vs, stn, mk, hK, fxOf hX, rrOf hR, hF, ?_, hrbp, hs4', hjd', fun h4 => ?_, hpar', hs1,
      hs2, hinv, hchk', hmem⟩)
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
  · simp only [hz, decide_eq_false hmw, Bool.not_false, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, vs, stn, mk, hK, fxOf hX, hR.rdx, hM,
      (res_false G perm hF.cn hF.ne (not_rowok G perm b hF hpc hcap hj hinv hmw) hK.perm).symm,
      hmem⟩)

end

end Track3.SpIsautom
