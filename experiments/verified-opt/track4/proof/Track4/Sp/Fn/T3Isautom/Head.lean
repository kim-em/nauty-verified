import Track4.Sp.Fn.T3Isautom.Defs

/-!
# `t3s_isautom`: the row head `.Lia_i` (22..34)

`pi = p[i]`; `pi = i` (digraph = 0): row passes (`Next`). Otherwise `d[pi] ≠ d[i]`: the answer
is false (`ExitAt 113`); else the stamp moves (`RESETMARKS1`, no wrap: `stp + 1 ≤ v0 + n ≤ 32000`);
`d = 0`: row passes; else on to the marking loop's entry (`DoS`, 35).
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

/-- `.Lia_do` (28): row `c` with `p[c] ≠ c`, `rax = p[c]`. -/
def H28 (v0 c : Nat) (st : MachineState) : Prop :=
  st.pc = iaProg.toExecutable.addrOf 28 ∧ ∃ (vs : Nat → Int) (stp : Nat) (mk : Nat → Int),
    Gk t G sg L perm b v0 vs ∧ Fx t L pp b n st.data ∧
    st.data.regs.r12.toBitVec = BitVec.ofNat 64 c ∧
    st.data.regs.rdx.toBitVec = BitVec.ofNat 64 stp ∧
    MOk (b .vmark1Sz).toNat stp mk ∧ stp ≤ v0 + c ∧ c < n ∧ RowsOk G perm c ∧ perm[c]! ≠ c ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 perm[c]! ∧
    st.data.dmem =⋆ BM t ra G sg L pp perm Z b vs v0 mk

set_option maxHeartbeats 8000000 in
theorem head_a (v0 c : Nat) (sd : MachineData)
    (h : Head t ra G sg L pp perm Z b v0 c ⟨sd, iaProg.toExecutable.addrOf 22⟩) :
    Eventually (step1 iaProg.toExecutable)
      (fun st => Next t ra G sg L pp perm Z b v0 c st ∨ H28 t ra G sg L pp perm Z b v0 c st)
      ⟨sd, iaProg.toExecutable.addrOf 22⟩ := by
  obtain ⟨-, vs, stp, mk, hK, hX, hr12, hrdx, hM, hsv, hcn, hok, hmem⟩ := h
  obtain ⟨F1, h1⟩ := p_load hmem hcn
  have hpc := hK.perm c hcn
  have hnl := hK.nlt
  have hvn := hK.vn
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h1 (by saddr; rw [hX.rsi, hr12, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i v32 _
  have hv32 : v32 = BitVec.ofNat 32 perm[c]! - BitVec.ofNat 32 c := by
    simp (config := { zetaDelta := true }) only [arrInt, sx4 (show perm[c]! < 2 ^ 31 by omega),
      Nat.shiftRight_zero, ofNat_toNat_bv, ofNat32_of64]
    rw [hr12, ofNat32_of64]
  have hz32 : (v32 == BitVec.zero 32) = decide (perm[c]! = c) := by
    rw [hv32]; exact sub_beq_zero (by omega) (by omega)
  clear_value v32
  simp (config := { zetaDelta := true }) only [hz32]
  by_cases hpe : perm[c]! = c
  · simp only [hpe, decide_true, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 1
    tactic =>
    rename_i v15 _
    have hz15 : (v15 == BitVec.zero 32) = true := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        BitVec.and_self, ofNat_toNat_u64]
      rw [BitVec.ofNat_toNat, hX.r15]; rfl
    clear_value v15
    simp (config := { zetaDelta := true }) only [hz15]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    exact .done _ (Or.inl ⟨rfl, vs, stp, mk, hK, fxOf hX, hr12, hrdx, hM, by omega, hcn,
      fun v hv hne => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
        · exact hok v hv hne
        · subst hv; exact absurd hpe hne, hmem⟩)
  · rw [decide_eq_false hpe]
    try simp only [Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    try simp only [ite_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, vs, stp, mk, hK, fxOf hX, hr12, hrdx, hM, hsv, hcn, hok, hpe,
      by simp only [arrInt, sx4 (show perm[c]! < 2 ^ 31 by omega)], hmem⟩)

set_option maxHeartbeats 8000000 in
theorem head_b (v0 c : Nat) (sd : MachineData)
    (h : H28 t ra G sg L pp perm Z b v0 c ⟨sd, iaProg.toExecutable.addrOf 28⟩) :
    Eventually (step1 iaProg.toExecutable)
      (fun st => Next t ra G sg L pp perm Z b v0 c st ∨
        ExitAt t ra G sg L pp perm Z b v0 113 false st ∨ DoS t ra G sg L pp perm Z b v0 c st)
      ⟨sd, iaProg.toExecutable.addrOf 28⟩ := by
  obtain ⟨-, vs, stp, mk, hK, hX, hr12, hrdx, hM, hsv, hcn, hok, hpe, hrax, hmem⟩ := h
  have hpc := hK.perm c hcn
  have hnl := hK.nlt
  have hvn := hK.vn
  obtain ⟨F2, h2⟩ := d_load hmem hcn
  obtain ⟨F3, h3⟩ := d_load hmem hpc
  have hdc := deg_le G hcn
  have hdp := deg_le G hpc
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h2 (by saddr; rw [hX.r10, hr12, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sx4 (v := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h3 (by saddr; rw [hX.r10, hrax, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vd sd'
  have hvd : vd = BitVec.ofNat 32 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree perm[c]!) -
      BitVec.ofNat 32 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) := by
    simp (config := { zetaDelta := true }) only [Track4.ofInt_ofBytes_toBytes 32 4 rfl,
      BitVec.ofInt_natCast, UInt64.toNat_ofBitVec, ofNat32_of64]
  have hzd := hvd ▸ sub_beq_zero (a := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree perm[c]!)
    (c := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) (by omega) (by omega)
  clear_value vd
  simp (config := { zetaDelta := true }) only [hzd]
  by_cases hde : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree perm[c]! =
    (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c
  · simp only [hde, decide_true, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 3
    tactic =>
    rename_i va _ vt _
    have hva : va.toNat = stp + 1 := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
      rw [hrdx, ofNatW_of64 32 (by omega)]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hzt : (vt == BitVec.zero 64) =
        decide ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c = 0) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        ofNat_toNat_u64, BitVec.and_self]
      exact beq_zero_ofNat (by omega)
    have hrdx' : BitVec.setWidth 64 va = BitVec.ofNat 64 (stp + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, hva, BitVec.toNat_ofNat]
    clear_value vt
    simp (config := { zetaDelta := true }) only [hzt]
    have hM' : ∀ x < (b .vmark1Sz).toNat, 0 ≤ mk x ∧ mk x < stp + 1 :=
      fun x hx => ⟨(hM.bd x hx).1, by have := (hM.bd x hx).2; omega⟩
    by_cases hd0 : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c = 0
    · simp only [hd0, decide_true, ↓reduceIte]
      have hod := off_deg G hpc
      rw [hde, hd0] at hod
      exact .done _ (Or.inl ⟨rfl, vs, stp + 1, mk, hK, fxOf hX, hr12, hrdx',
        ⟨by omega, by omega, fun x hx => ⟨(hM' x hx).1, Int.le_of_lt (hM' x hx).2⟩⟩, by omega,
        hcn, rows_succ G perm hok ⟨hde, fun e h1 h2 => by
          exfalso
          have h1' : G.offsets[perm[c]!]! ≤ e := h1
          have h2' : e < G.offsets[perm[c]! + 1]! := h2
          omega⟩, hmem⟩)
    · simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact .done _ (Or.inr (Or.inr ⟨rfl, vs, stp + 1, mk, hK, fxOf hX, ⟨hr12, hrdx', rfl⟩,
        ⟨hcn, hpe, hde, hok⟩, hrax, by omega, by omega, by omega, hM', hmem⟩))
  · simp only [hde, decide_false, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    exact .done _ (Or.inr (Or.inl ⟨rfl, vs, stp, mk, hK, fxOf hX, hrdx, hM,
      (res_false G perm hcn hpe (fun h => hde h.1) hK.perm).symm, hmem⟩))

end

end Track3.SpIsautom
