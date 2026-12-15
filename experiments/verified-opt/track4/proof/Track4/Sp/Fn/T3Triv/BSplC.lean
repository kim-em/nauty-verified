import Track4.Sp.Fn.T3Triv.BSplB

/-!
# TPMC half B: the split's head (136-144)

`bq_136`: `r10 = MASH(r10, |hits|)`; no hits -> `.Ltp_n` (206); `v2 = first` (every vertex
hit) -> `.Ltp_rr` (217); else -> `.Ltp_r` (145), both in `TPR 0`.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

theorem bq_tz (h : Nat) (hh : h < 2 ^ 64) :
    (BitVec.ofNat 64 h &&& BitVec.ofNat 64 h == BitVec.zero 64) = decide (h = 0) := by
  rw [BitVec.and_self]
  by_cases e : h = 0
  · subst e; rfl
  · rw [decide_eq_false e, beq_eq_false_iff_ne]
    intro h0
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    have hz : (BitVec.zero 64).toNat = 0 := rfl
    omega

theorem bq_zeq (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x - BitVec.ofNat 64 y == BitVec.zero 64) = decide (x = y) := by
  by_cases e : x = y
  · subst e; simp
  · rw [decide_eq_false e, beq_eq_false_iff_ne]
    intro h0
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    have hz : (BitVec.zero 64).toNat = 0 := rfl
    omega

theorem bq_tlrg0 {n : Nat} (u : RefineSt n) (v2 : Nat) (hit lab0 : Array Nat) :
    tlrg u v2 hit lab0 0 = { u with lab := lab0 } := rfl

set_option maxHeartbeats 8000000 in
/-- **136-144**: the code, then the two tests. -/
theorem bq_136 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (L : Array Nat) (u : RefineSt P.n) (v2 : Nat) (hit lab0 : Array Nat) (first c0 : Nat)
    (V : BV) (s : MachineData) (hF : Fixed t P) (hC : TPC t P st L { u with lab := lab0 } V s)
    (hw3 : TLW3 V.w3 hit) (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 v2)
    (hdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 first)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 hit.size)
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 c0) (hc0 : c0 < 32768)
    (hvn : v2 + hit.size ≤ P.n) (hfn : first < P.n) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.rdi = s.regs.rdi ∧
      m.data.regs.r10.toBitVec = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash c0 hit.size) ∧
      ((m.pc = tA 206 ∧ hit.size = 0 ∧ TPC t P st L { u with lab := lab0 } V m.data) ∨
       (m.pc = tA 217 ∧ 0 < hit.size ∧ v2 = first ∧ TPR t P st L u v2 hit lab0 0 V m.data) ∨
       (m.pc = tA 145 ∧ 0 < hit.size ∧ v2 ≠ first ∧ TPR t P st L u v2 hit lab0 0 V m.data)))
      ⟨s, tA 136⟩ := by
  have hn1 := hF.nm.nlt
  sym =>
  kstep 1
  tactic =>
  rename_i vx fa
  have hvx : vx = BitVec.ofNat 64 (c0 ^^^ 0x6b1d) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rw [h10]; exact tb_xor _ hc0
  clear_value vx
  subst hvx
  sym =>
  kstep 3
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hz : sf.zf = decide (hit.size = 0) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, h8]
    exact bq_tz _ (by omega)
  refine pk_ckpt fun s1 hs1 => ?_
  have h101 : s1.regs.r10.toBitVec =
      BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash c0 hit.size) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, h8]
    exact bb_mash _ _
  have g1 : BS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g2 : s1.dmem = s.dmem ∧ s1.regs.rbx = s.regs.rbx ∧ s1.regs.rdi = s.regs.rdi ∧
      s1.regs.rcx = s.regs.rcx ∧ s1.regs.r8 = s.regs.r8 ∧ s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := g2
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, g7, hz]
  by_cases e0 : hit.size = 0
  · simp only [decide_eq_true e0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨g3, g4, h101, Or.inl ⟨rfl, e0, hC.cs g2 g1⟩⟩
  · simp only [decide_eq_false e0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hz2 : sf2.zf = decide (v2 = first) := by
      rw [← hsf2]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        ofNat_toNat_u64, g5, g4, hcx, hdi]
      exact bq_zeq _ _ (by omega) (by omega)
    refine pk_ckpt fun s2 hs2 => ?_
    have k1 : BS s2 s1 := by
      subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have k2 : s2.dmem = s1.dmem ∧ s2.regs.rbx = s1.regs.rbx ∧ s2.regs.rdi = s1.regs.rdi ∧
        s2.regs.rcx = s1.regs.rcx ∧ s2.regs.r8 = s1.regs.r8 ∧ s2.regs.r10 = s1.regs.r10 ∧
        s2.regs.rax = s1.regs.rcx ∧ s2.status = sf2 := by
      subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear hs2
    obtain ⟨k2, k3, k4, k5, k6, k7, k8, k9⟩ := k2
    have hC2 : TPC t P st L (tlrg u v2 hit lab0 0) V s2 := (hC.cs g2 g1).cs k2 k1
    have hR : TPR t P st L u v2 hit lab0 0 V s2 :=
      ⟨hC2, hw3, by rw [k5, g5]; exact hcx, by rw [k8, g5, hcx, Nat.add_zero],
        by rw [k6, g6, h8, Nat.sub_zero], by omega⟩
    sym =>
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All, k9, hz2]
    by_cases e1 : v2 = first
    · simp only [decide_eq_true e1, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte]
      exact .done _ ⟨k3.trans g3, k4.trans g4, by rw [k7]; exact h101,
        Or.inr (Or.inl ⟨rfl, by omega, e1, hR⟩)⟩
    · simp only [decide_eq_false e1, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte]
      exact .done _ ⟨k3.trans g3, k4.trans g4, by rw [k7]; exact h101,
        Or.inr (Or.inr ⟨rfl, by omega, e1, hR⟩)⟩

end Track4.Sp.Fn.T3Triv
