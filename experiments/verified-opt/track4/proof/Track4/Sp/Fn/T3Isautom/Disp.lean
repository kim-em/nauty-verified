import Track4.Sp.Fn.T3Isautom.Defs

/-!
# `t3s_isautom`: the entries of the two x4 loops

`mdisp` (35..52): `rcx = &e[v[i]]`, `rax = v[pi]`, `rbp = rcx + 4 d`; by `r = d & 3`: `r = 0` into
slot 0, else `rcx -= 4 (4 - r)` and into slot `4 - r` (`MarkS s 0` with `(s + d) % 4 = 0`).
`cdisp` (72..87): the same for `rcx = &e[v[pi]]` (`ChkS s 0`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 100000

namespace Track3.SpIsautom

open Track4 (CellsAt cell cellAddr arrInt)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg

theorem and3 (d : Nat) : BitVec.ofNat 32 d &&& 3#32 = BitVec.ofNat 32 (d % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 3 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem cf32 (x c : Nat) (hx : x < 2^32) (hc : c < 2^32) :
    ((BitVec.ofNat 32 x - BitVec.ofNat 32 c).unsigned !=
        (BitVec.ofNat 32 x).unsigned - (BitVec.ofNat 32 c).unsigned) = decide (x < c) := by
  by_cases h : x < c
  · simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat, h, decide_true,
      bne_iff_ne, ne_eq]; omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub,
      BitVec.toNat_ofNat]; omega

theorem beq0_32 {r : Nat} (h : r < 2 ^ 32) :
    (BitVec.ofNat 32 r == BitVec.zero 32) = decide (r = 0) := by
  by_cases h0 : r = 0
  · subst h0; rfl
  · rw [beq_eq_false_iff_ne.mpr, decide_eq_false h0]
    intro he; apply h0
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
    exact this

/-- The address goals of the dispatch: unfold the `lea`s and the loads. -/
macro "atac" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [address_size,
  ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64,
  ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, Track4.ofInt_ofBytes_toBytes 64 8 rfl,
  BitVec.ofInt_natCast, cellAddr]))

section
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)
variable [WellFormedLayout iaProg]

set_option maxHeartbeats 8000000 in
theorem mdisp (v0 c : Nat) (sd : MachineData)
    (h : DoS t ra G sg L pp perm Z b v0 c ⟨sd, iaProg.toExecutable.addrOf 35⟩) :
    Eventually (step1 iaProg.toExecutable)
      (fun st => ∃ s, MarkS t ra G sg L pp perm Z b v0 c s 0 st)
      ⟨sd, iaProg.toExecutable.addrOf 35⟩ := by
  obtain ⟨-, vs, stn, mk, hK, hX, hR, hF, hrax, hd0, hs1, hs2, hlt, hmem⟩ := h
  have hpc := hK.perm c hF.cn
  have hnl := hK.nlt
  have hdc := deg_le G hF.cn
  have hod := off_deg G hF.cn
  have hle := G.offset_le (show c + 1 ≤ n by have := hF.cn; omega)
  have hnde := hK.bnd.ndeLt
  obtain ⟨F4, h4⟩ := v_load hmem hF.cn
  obtain ⟨F5, h5⟩ := v_load hmem hpc
  have hinv : MarkInv G perm b c 0 stn mk := fun x hx =>
    ⟨(hlt x hx).1, Int.le_of_lt (hlt x hx).2, ⟨fun he => absurd he (Int.ne_of_lt (hlt x hx).2),
      fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h4 (by saddr; rw [hX.r9, hR.r12, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h5 (by saddr; rw [hX.r9, hrax, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 5
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rw [← UInt64.toNat_toBitVec, hR.rbx, ofNat32_of64, ← and3]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  clear_value va
  subst hva
  rw [beq0_32 (by omega)]
  have hrax' : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (G.offsets[perm[c]!]! : Int))) =
      BitVec.ofNat 64 G.offsets[perm[c]!]! := by
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  rcases (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 0 ∨
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 1 ∨
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 2 ∨
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 3 by omega) with h | h | h | h
  · simp only [h, decide_true, ↓reduceIte]
    refine .done _ ⟨0, rfl, vs, stn, mk, hK, fxOf hX, rrOf hR, hF, hrax', ?_, ?_, by omega,
      by omega, fun _ => hd0, by omega, hs1, hs2, hinv, hd0, hmem⟩
    · atac
      rw [hX.r11]
      bv_omega
    · atac
      rw [hX.r11, hR.rbx]
      bv_omega
  · rw [decide_eq_false (show ¬ ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 0) by
      omega)]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ ⟨3, rfl, vs, stn, mk, hK, fxOf hX, rrOf hR, hF, hrax', ?_, ?_, by omega,
      by omega, fun _ => hd0, by omega, hs1, hs2, hinv, hd0, hmem⟩
    · atac
      rw [hX.r11]
      bv_omega
    · atac
      rw [hX.r11, hR.rbx]
      bv_omega
  · rw [decide_eq_false (show ¬ ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 0) by
      omega)]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ ⟨2, rfl, vs, stn, mk, hK, fxOf hX, rrOf hR, hF, hrax', ?_, ?_, by omega,
      by omega, fun _ => hd0, by omega, hs1, hs2, hinv, hd0, hmem⟩
    · atac
      rw [hX.r11]
      bv_omega
    · atac
      rw [hX.r11, hR.rbx]
      bv_omega
  · rw [decide_eq_false (show ¬ ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 0) by
      omega)]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ ⟨1, rfl, vs, stn, mk, hK, fxOf hX, rrOf hR, hF, hrax', ?_, ?_, by omega,
      by omega, fun _ => hd0, by omega, hs1, hs2, hinv, hd0, hmem⟩
    · atac
      rw [hX.r11]
      bv_omega
    · atac
      rw [hX.r11, hR.rbx]
      bv_omega

set_option maxHeartbeats 8000000 in
theorem cdisp (v0 c : Nat) (sd : MachineData)
    (h : ChkE t ra G sg L pp perm Z b v0 c ⟨sd, iaProg.toExecutable.addrOf 72⟩) :
    Eventually (step1 iaProg.toExecutable)
      (fun st => ∃ s, ChkS t ra G sg L pp perm Z b v0 c s 0 st)
      ⟨sd, iaProg.toExecutable.addrOf 72⟩ := by
  obtain ⟨-, vs, stn, mk, hK, hX, hR, hF, hrax, hs1, hs2, hinv, hd0, hmem⟩ := h
  have hpc := hK.perm c hF.cn
  have hnl := hK.nlt
  have hdc := deg_le G hF.cn
  have hdp := deg_le G hpc
  have hop := off_deg G hpc
  have hle := G.offset_le (show perm[c]! + 1 ≤ n by omega)
  have hnde := hK.bnd.ndeLt
  have hdeg := hF.deg
  sym =>
  kstep 5
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rw [← UInt64.toNat_toBitVec, hR.rbx, ofNat32_of64, ← and3]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  clear_value va
  subst hva
  rw [beq0_32 (by omega)]
  rcases (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 0 ∨
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 1 ∨
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 2 ∨
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 3 by omega) with h | h | h | h
  · simp only [h, decide_true, ↓reduceIte]
    refine .done _ ⟨0, rfl, vs, stn, mk, hK, fxOf hX, rrOf hR, hF, ?_, ?_, by omega,
      by omega, fun _ => hd0, by omega, hs1, hs2, hinv, fun _ h => absurd h (Nat.not_lt_zero _),
      hmem⟩
    · atac
      rw [hX.r11, hrax]
      bv_omega
    · atac
      rw [hX.r11, hrax, hR.rbx]
      bv_omega
  · rw [decide_eq_false (show ¬ ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 0) by
      omega)]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ ⟨3, rfl, vs, stn, mk, hK, fxOf hX, rrOf hR, hF, ?_, ?_, by omega,
      by omega, fun _ => hd0, by omega, hs1, hs2, hinv, fun _ h => absurd h (Nat.not_lt_zero _),
      hmem⟩
    · atac
      rw [hX.r11, hrax]
      bv_omega
    · atac
      rw [hX.r11, hrax, hR.rbx]
      bv_omega
  · rw [decide_eq_false (show ¬ ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 0) by
      omega)]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ ⟨2, rfl, vs, stn, mk, hK, fxOf hX, rrOf hR, hF, ?_, ?_, by omega,
      by omega, fun _ => hd0, by omega, hs1, hs2, hinv, fun _ h => absurd h (Nat.not_lt_zero _),
      hmem⟩
    · atac
      rw [hX.r11, hrax]
      bv_omega
    · atac
      rw [hX.r11, hrax, hR.rbx]
      bv_omega
  · rw [decide_eq_false (show ¬ ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c % 4 = 0) by
      omega)]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ ⟨1, rfl, vs, stn, mk, hK, fxOf hX, rrOf hR, hF, ?_, ?_, by omega,
      by omega, fun _ => hd0, by omega, hs1, hs2, hinv, fun _ h => absurd h (Nat.not_lt_zero _),
      hmem⟩
    · atac
      rw [hX.r11, hrax]
      bv_omega
    · atac
      rw [hX.r11, hrax, hR.rbx]
      bv_omega

end

end Track3.SpIsautom
