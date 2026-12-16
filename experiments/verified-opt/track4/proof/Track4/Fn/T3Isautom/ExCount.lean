import Track4.Fn.T3Isautom.ExExit

/-!
# `t3_iaex`: the moved-point count (indices 0..16) (Tier A, any layout)

`r9 = n; r10 = i = 0; r11 = c = n >> 2`; `.Lex_cnt` (4): `cmp %r9, %r10; jae .Lex_cntd` (17);
`rax = perm[i]; rdx = (rax != i); c -= rdx; js .Lex_old` (15, `jmp .Lia_orig` at 16);
`++i; jmp .Lex_cnt`. Only the registers the old body reads and the callee-saved ones matter
(`Ent`); the budget's value only decides which exit is taken.
-/

namespace Track3.Isautom.Ex

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr)
open Track3.Isautom (IRest Done Hid shr0_bv jb_cond sx_nat addr_mul inc_ofNat ofNat_succ cond_z64)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- What the count loop keeps of the entry state `t`. -/
structure Ent (t s : MachineData) : Prop where
  rdi : s.regs.rdi = t.regs.rdi
  rsi : s.regs.rsi = t.regs.rsi
  rcx : s.regs.rcx = t.regs.rcx
  r8 : s.regs.r8 = t.regs.r8
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  rsp : s.regs.rsp = t.regs.rsp
  df : s.df = t.df
  dmem : s.dmem = t.dmem

section
variable [WellFormedLayout iaexProg]

set_option maxHeartbeats 4000000 in
theorem cnt_step (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 96 t.regs.rsp.toBitVec ⋆ IRest R n M g gw pp perm))
    (hrsi : t.regs.rsi.toBitVec = pp)
    (hn : n < 2 ^ 31) (hperm : ∀ x < n, perm[x]! < n)
    (Q : MachineState → Prop) (i c : Nat) (hi : i ≤ n) (hc : c ≤ n)
    (s : MachineData) (he : Ent t s) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 n)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 i)
    (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 c)
    (hD : Hid <| ∀ s', Ent t s' → Eventually (step1 iaexProg.toExecutable) Q
      ⟨s', iaexProg.toExecutable.addrOf 17⟩)
    (hO : Hid <| ∀ s', Ent t s' → Q ⟨s', iaexProg.toExecutable.addrOf 17 + -4264⟩)
    (hL : Hid <| ∀ s' c', i < n → c' ≤ n → Ent t s' → s'.regs.r9.toBitVec = BitVec.ofNat 64 n →
      s'.regs.r10.toBitVec = BitVec.ofNat 64 (i + 1) →
      s'.regs.r11.toBitVec = BitVec.ofNat 64 c' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 4⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 4⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v0 st0
  have hcf : st0.cf = decide (i < n) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hr10, hr9, jb_cond,
      BitVec.toNat_ofNat]
    congr 1; apply propext; constructor <;> intro h <;> omega
  clear_value v0 st0
  sym =>
  kstep 1
  tactic =>
  by_cases hin : n ≤ i
  · have hc : st0.cf = false := by rw [hcf]; simp; omega
    simp only [hc, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hD.out _ ⟨he.rdi, he.rsi, he.rcx, he.r8, he.rbx, he.rbp, he.r12, he.r13, he.r14,
      he.r15, he.rsp, he.df, he.dmem⟩
  have hc : st0.cf = true := by rw [hcf]; simp; omega
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hin' : i < n := by omega
  obtain ⟨Fp, hp⟩ := ld_p0 hmem hin'
  rw [← he.dmem] at hp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hp ?_
    kaddr
    rw [he.rsi, hrsi, hr10, addr_mul]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hpi : perm[i]! < n := hperm i hin'
  simp only [sx_nat (show perm[i]! < 2 ^ 31 by omega)]
  sym =>
  kstep 4
  tactic =>
  rename_i v3 _ v1 _ v st
  let dd : Nat := if perm[i]! = i then 0 else 1
  have hdd : dd ≤ 1 := by simp only [dd]; split <;> omega
  have hv : v = BitVec.ofNat 64 c - BitVec.ofNat 64 dd := by
    simp (config := { zetaDelta := true }) only [shr0_bv, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, BitVec.xor_self, hr10, hr11, cond_z64]
    congr 1
    by_cases h : perm[i]! = i
    · simp only [h, decide_true, Bool.not_true, dd, ↓reduceIte]; decide
    · have h' : ¬ BitVec.ofNat 64 perm[i]! = BitVec.ofNat 64 i := by
        intro e; apply h
        have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
      simp only [h', h, decide_false, Bool.not_false, dd, ↓reduceIte]; decide
  have hsf : st.sf = v.msb := rfl
  rw [hv, BitVec.msb_eq_decide] at hsf
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hsf
  replace hsf : st.sf = decide (c < dd) := by
    rw [hsf]; congr 1; apply propext; constructor <;> intro h <;> omega
  clear_value v3 v1 v st
  subst hv
  sym =>
  kstep 1
  tactic =>
  by_cases hcd : c < dd
  · simp only [hsf, hcd, decide_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine .done _ ?_
    exact hO.out _ ⟨he.rdi, he.rsi, he.rcx, he.r8, he.rbx, he.rbp, he.r12, he.r13, he.r14,
      he.r15, he.rsp, he.df, he.dmem⟩
  simp only [hsf, hcd, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 2; tactic =>
  refine hL.out _ (c - dd) hin' (by omega) ⟨he.rdi, he.rsi, he.rcx, he.r8, he.rbx, he.rbp, he.r12,
    he.r13, he.r14, he.r15, he.rsp, he.df, he.dmem⟩ hr9 ?_ ?_
  · simp (config := { zetaDelta := true }) only [hr10, shr0_bv, ofNat_succ, inc_ofNat]
  · simp (config := { zetaDelta := true }) only [shr0_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem cnt_loop (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 96 t.regs.rsp.toBitVec ⋆ IRest R n M g gw pp perm))
    (hrsi : t.regs.rsi.toBitVec = pp)
    (hn : n < 2 ^ 31) (hperm : ∀ x < n, perm[x]! < n)
    (Q : MachineState → Prop)
    (hD : Hid <| ∀ s', Ent t s' → Eventually (step1 iaexProg.toExecutable) Q
      ⟨s', iaexProg.toExecutable.addrOf 17⟩)
    (hO : Hid <| ∀ s', Ent t s' → Q ⟨s', iaexProg.toExecutable.addrOf 17 + -4264⟩) :
    ∀ k i c s, n - i = k → i ≤ n → c ≤ n → Ent t s →
      s.regs.r9.toBitVec = BitVec.ofNat 64 n → s.regs.r10.toBitVec = BitVec.ofNat 64 i →
      s.regs.r11.toBitVec = BitVec.ofNat 64 c →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 4⟩ := by
  intro k
  induction k with
  | zero =>
    intro i c s hk hi hc he h9 h10 h11
    exact cnt_step t ra R n M g gw pp perm hmem hrsi hn hperm Q i c hi hc s he h9 h10 h11 hD hO
      ⟨fun _ _ hin => absurd hin (by omega)⟩
  | succ k ih =>
    intro i c s hk hi hc he h9 h10 h11
    exact cnt_step t ra R n M g gw pp perm hmem hrsi hn hperm Q i c hi hc s he h9 h10 h11 hD hO
      ⟨fun s' c' hin hc' he' h9' h10' h11' =>
        ih (i + 1) c' s' (by omega) (by omega) hc' he' h9' h10' h11'⟩

theorem zx32' (x : UInt64) (k : Nat) (hk : k < 2 ^ 32)
    (h : x.toBitVec.setWidth 32 = BitVec.ofNat 32 k) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x.toNat) = BitVec.ofNat 64 k := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
/-- The count (0..16): on to `.Lex_cntd` (17) or back to `.Lia_orig`, the entry registers kept. -/
theorem cnt_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 96 t.regs.rsp.toBitVec ⋆ IRest R n M g gw pp perm))
    (hrsi : t.regs.rsi.toBitVec = pp)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 31) (hperm : ∀ x < n, perm[x]! < n)
    (Q : MachineState → Prop)
    (hD : Hid <| ∀ s', Ent t s' → Eventually (step1 iaexProg.toExecutable) Q
      ⟨s', iaexProg.toExecutable.addrOf 17⟩)
    (hO : Hid <| ∀ s', Ent t s' → Q ⟨s', iaexProg.toExecutable.addrOf 17 + -4264⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨t, iaexProg.toExecutable.addrOf 0⟩ := by
  have h9 := zx32' _ n (by omega) hr8
  sym =>
  kstep 4
  tactic =>
  rename_i v1 _ cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  have hv1 : v1 = 0#32 := by simp (config := { zetaDelta := true })
  clear_value cnt v1; subst hcnt hv1
  simp only [show ((2 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [show (2 : Nat) < 64 from by decide, show ((2 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  refine cnt_loop t ra R n M g gw pp perm hmem hrsi hn hperm Q hD hO (n - 0) 0 (n / 4) _ rfl
    (Nat.zero_le _) (Nat.div_le_self _ _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩ h9 rfl ?_
  apply BitVec.eq_of_toNat_eq
  simp (config := { zetaDelta := true }) only [BitVec.toNat_ofNat, h9, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, UInt64.toNat_toBitVec]
  rw [show (BitVec.ofNat 64 (n % 2 ^ 64 % 2 ^ 64 % 2 ^ 64 % 2 ^ 64)).ushiftRight 2 =
    BitVec.ofNat 64 (n % 2 ^ 64 % 2 ^ 64 % 2 ^ 64 % 2 ^ 64) >>> 2 from rfl,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

end

end Track3.Isautom.Ex