import Track4.Sp.Fn.RefineSg.TrivLRC

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the split test (900-905)

`tl_900`, `tl_901` (one instruction each): `eax = v3 = v2 + h`, `ecx = v3 - 1`. `tl_902`: `v3 = v2`
(never) or `v2 = first` -> 954 (no split, `fixRes` is the identity), else 906.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem tl_mul1 (x : BitVec 64) : BitVec.ofInt 64 (x.toInt * ((1 : Nat) : Int)) = x := by
  rw [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, BitVec.ofInt_toInt]

theorem tl_m1 : BitVec.ofInt 64 (Int64.toInt (-1)) = 18446744073709551615#64 := rfl

/-- `TLQ` after a change of `rax`, `rcx`, `rsi`, `rdi` or the flags. -/
theorem TLQ.mv {t : MachineData} {P : RP} {L : Array Nat} {q : Nat} {w : RefineSt P.n}
    {first v2 h : Nat} {V : BV} {s s' : MachineData} (hS : TLQ t P L q w first v2 h V s)
    (hmem : s'.dmem = s.dmem) (e : TLS s' s) (hbx : s'.regs.rbx = s.regs.rbx)
    (hdx : s'.regs.rdx = s.regs.rdx) (h8 : s'.regs.r8 = s.regs.r8)
    (h10 : s'.regs.r10 = s.regs.r10) : TLQ t P L q w first v2 h V s' :=
  ⟨hS.c.cs hmem e, hS.s08, hS.lc, hS.s28, hS.s18, hS.s40, by rw [hbx]; exact hS.rbx,
    by rw [hdx]; exact hS.rdx, by rw [h8]; exact hS.r8, by rw [h10]; exact hS.r10⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 1000000 in
/-- **900** alone: `eax = v2 + h`. -/
theorem tl_900 {Q : MachineState → Prop} (s : MachineData) (v2 h : Nat)
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v2)
    (h8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 h) (hv : v2 + h < 2 ^ 31)
    (hK : ∀ a : UInt64, a.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + h) →
      Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rax := a } }, refineSgProg.toExecutable.addrOf 901⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 900⟩ := by
  have a1 := congrArg BitVec.toNat hdx
  have a2 := congrArg BitVec.toNat h8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at a1 a2
  sym =>
  kstep 1
  tactic =>
  refine hK _ ?_
  simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
    ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
    ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt,
    Track4.Fn.RefineP.pk_sw3264, tl_mul1]
  bv_omega

set_option maxHeartbeats 1000000 in
/-- **901** alone: `ecx = v3 - 1`. -/
theorem tl_901 {Q : MachineState → Prop} (s : MachineData) (v3 : Nat)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v3) (hv : 1 ≤ v3) (hv3 : v3 < 2 ^ 31)
    (hK : ∀ c : UInt64, c.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 - 1) →
      Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rcx := c } }, refineSgProg.toExecutable.addrOf 902⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 901⟩ := by
  have a1 := congrArg BitVec.toNat hax
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at a1
  sym =>
  kstep 1
  tactic =>
  refine hK _ ?_
  simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
    ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
    ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt, tl_m1,
    Track4.Fn.RefineP.pk_sw3264]
  bv_omega

set_option maxHeartbeats 8000000 in
/-- **902-905**: `v3 = v2`? `v2 = first`? -/
theorem tl_902 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 h : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hS : TLQ t P L q w first v2 h V s)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + h))
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + h - 1))
    (hpos : 0 < h) (hv : v2 + h < 2 ^ 31) (hf : first < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 954 1555) ∧
        ∃ V', TLH t P L q (fixRes P.level first v2 (v2 + h) w) V' m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf 906 ∧ v2 ≠ first ∧
        TLQ t P L q w first v2 h V m.data ∧
        m.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + h - 1)))
      ⟨s, refineSgProg.toExecutable.addrOf 902⟩ := by
  have hdx := hS.rdx
  have hbx32 : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 first := by
    rw [hS.rbx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hz : sf.zf = false := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_lo32, hax, hdx]
    exact tc_sub_ne _ _ (by omega) (by omega) (by omega)
  refine pk_ckpt fun s1 hs1 => ?_
  have hS1 : TLQ t P L q w first v2 h V s1 := by
    subst hs1; exact hS.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  have g1 : s1.status = sf ∧ s1.regs.rbx = s.regs.rbx ∧ s1.regs.rdx = s.regs.rdx ∧
      s1.regs.rcx = s.regs.rcx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g1, g2, g3, g4⟩ := g1
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, g1, hz, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf2 hsf2 => ?_
  simp only at hsf2 ⊢
  have hz2 : sf2.zf = decide (v2 = first) := by
    rw [← hsf2]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_lo32, g2, g3, hbx32, hdx, cond_z32]
    by_cases e : v2 = first
    · simp [e]
    · rw [decide_eq_false e, decide_eq_false]
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      omega
  refine pk_ckpt fun s2 hs2 => ?_
  have hS2 : TLQ t P L q w first v2 h V s2 := by
    subst hs2; exact hS1.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  have k1 : s2.status = sf2 ∧ s2.regs.rcx = s.regs.rcx := by
    subst hs2; exact ⟨rfl, g4⟩
  clear hs2
  obtain ⟨k1, k2⟩ := k1
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, k1, hz2]
  by_cases e : v2 = first
  · simp only [decide_eq_true e, ↓reduceIte]
    have hfx : fixRes P.level first v2 (v2 + h) w = w := by
      unfold fixRes; rw [if_neg (by simp [e])]
    rw [hfx]
    exact .done _ (Or.inl ⟨rfl, V, hS2.c, hS2.s08, hS2.lc⟩)
  · simp only [decide_eq_false e, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, e, hS2, by rw [k2]; exact hcx⟩)

end

end Track4.Sp.Fn.RefineSg
