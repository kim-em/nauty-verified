import Track4.Fn.T3Isautom.ExPro

/-!
# `t3_isautom`: the row head `.Lia_row` (indices 7..24) (Tier A)

`cmp %r8, %r12; jae .Lia_true; pgp = g + 8 m perm[i]; w = i >> 6; pw = perm + (w << 8);
k = w - m; x = (0x7fff… >> (i & 63)) & pgend[k]; test x; jz .Lia_word` (else on to `.Lia_bits`).
-/

namespace Track3.Isautom.Ex

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

section
variable [WellFormedLayout iaexProg]

set_option maxHeartbeats 2000000 in
/-- `test %rax, %rax; jz .Lia_word` (23..24), on to `.Lia_bits` (25) if `x ≠ 0`. -/
theorem xtest_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (i pi w : Nat) (x : BitVec 64)
    (Q : MachineState → Prop) (s : MachineData) (hs : MapB t ra Rest n M g pp i pi w x s)
    (hZ : Hid <| x = 0#64 → ∀ s', MapB t ra Rest n M g pp i pi w x s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 65⟩)
    (hN : Hid <| x ≠ 0#64 → ∀ s', MapB t ra Rest n M g pp i pi w x s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 49⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 47⟩ := by
  obtain ⟨hfx, hrdi, hrsi, hr8, hr9, hr12, hrbp, hr10, hrbx, hr11, hrax⟩ := hs
  sym =>
  kstep 1
  tactic =>
  rename_i v0 _
  have hzf : (v0 == BitVec.zero 64) = decide (x = 0#64) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hrax, BitVec.and_self]
    by_cases h : x = 0#64 <;> simp [h, BitVec.zero]
  clear_value v0
  sym =>
  kstep 1
  tactic =>
  by_cases hx : x = 0#64
  · simp only [hzf, hx, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hZ.out hx _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8,
      hr9, hr12, hrbp, hr10, hrbx, hr11, hrax⟩
  simp only [hzf, hx, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact hN.out hx _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8,
    hr9, hr12, hrbp, hr10, hrbx, hr11, hrax⟩


set_option maxHeartbeats 2000000 in
/-- `andq (%rbp,%rbx,8), %rax` (index 22), then `xtest_spec`. -/
theorem and_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (Q : MachineState → Prop) (i : Nat) (hin : i < n) (s : MachineData)
    (hfx : Fix t ra (IRest R n M g gw pp perm) s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i)
    (hrbp : s.regs.rbp.toBitVec = cellAddr 8 g (M * (i + 1)))
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 g (M * perm[i]!))
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (i / 64) - BitVec.ofNat 64 M)
    (hr11 : s.regs.r11.toBitVec = cellAddr 4 pp (64 * (i / 64)))
    (hrax : s.regs.rax.toBitVec = after i)
    (hZ : Hid <| first (par n M gw perm) i = 0#64 → ∀ s', MapB t ra (IRest R n M g gw pp perm) n M
      g pp i perm[i]! (i / 64) (first (par n M gw perm) i) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 65⟩)
    (hN : Hid <| first (par n M gw perm) i ≠ 0#64 → ∀ s', MapB t ra (IRest R n M g gw pp perm) n M
      g pp i perm[i]! (i / 64) (first (par n M gw perm) i) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 49⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 46⟩ := by
  have hw : i / 64 < M := by unfold Bnd at hb; omega
  have hk : M * i + i / 64 < M * n := load_lt hin hw
  obtain ⟨Fg, hg⟩ := ld_g hfx.mem hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hg ?_
    kaddr
    rw [hrbp, hrbx, addr_k]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vx _
  have hvx : vx = first (par n M gw perm) i := by
    simp (config := { zetaDelta := true }) only [hrax, BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      first, par, BitVec.and_comm]
  clear_value vx
  subst hvx
  exact xtest_spec t ra _ n M g pp i perm[i]! (i / 64) _ Q _
    ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8, hr9, hr12, hrbp, hr10,
      hrbx, hr11, rfl⟩ hZ hN


set_option maxHeartbeats 2000000 in
/-- `mov %r12d, %ecx; movabs $0x7fff…, %rax; shr %cl, %rax` (19..21), then `and_spec`. -/
theorem shr_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (Q : MachineState → Prop) (i : Nat) (hin : i < n) (s : MachineData)
    (hfx : Fix t ra (IRest R n M g gw pp perm) s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i)
    (hrbp : s.regs.rbp.toBitVec = cellAddr 8 g (M * (i + 1)))
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 g (M * perm[i]!))
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (i / 64) - BitVec.ofNat 64 M)
    (hr11 : s.regs.r11.toBitVec = cellAddr 4 pp (64 * (i / 64)))
    (hZ : Hid <| first (par n M gw perm) i = 0#64 → ∀ s', MapB t ra (IRest R n M g gw pp perm) n M
      g pp i perm[i]! (i / 64) (first (par n M gw perm) i) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 65⟩)
    (hN : Hid <| first (par n M gw perm) i ≠ 0#64 → ∀ s', MapB t ra (IRest R n M g gw pp perm) n M
      g pp i perm[i]! (i / 64) (first (par n M gw perm) i) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 49⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 43⟩ := by
  have hn31 : n < 2 ^ 31 := by unfold Bnd at hb; omega
  have hr12n : s.regs.r12.toNat = i := by
    rw [← UInt64.toNat_toBitVec, hr12, BitVec.toNat_ofNat]; omega
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = i % 64 := by
    simp (config := { zetaDelta := true }) only [hr12n, Nat.shiftRight_zero, BitVec.toNat_ofNat,
      BitVec.toNat_setWidth]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  clear_value cnt; subst hcnt
  have hfx' := hfx
  obtain ⟨hrsp, hdf, hmem, h13, h14, h15⟩ := hfx'
  by_cases h0 : i % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact and_spec t ra R n M g gw pp perm hb Q i hin _ ⟨hrsp, hdf, hmem, h13, h14, h15⟩ hrdi hrsi
      hr8 hr9 hr12 hrbp hr10 hrbx hr11 (by simp [after, h0]) hZ hN
  · have h1 : (i % 64 == 0) = false := by simp [h0]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, show i % 64 < 64 from Nat.mod_lt _ (by omega)]
    sym => kstep 0; tactic =>
    split
    · sym => kstep 0; tactic =>
      exact and_spec t ra R n M g gw pp perm hb Q i hin _ ⟨hrsp, hdf, hmem, h13, h14, h15⟩ hrdi
        hrsi hr8 hr9 hr12 hrbp hr10 hrbx hr11 rfl hZ hN
    · sym => kstep 0; tactic =>
      exact and_spec t ra R n M g gw pp perm hb Q i hin _ ⟨hrsp, hdf, hmem, h13, h14, h15⟩ hrdi
        hrsi hr8 hr9 hr12 hrbp hr10 hrbx hr11 rfl hZ hN

omit [WellFormedLayout iaexProg] in
theorem pw_val (pp : BitVec 64) (w : Nat) :
    pp + (BitVec.ofNat 64 w <<< 8) = cellAddr 4 pp (64 * w) := by
  unfold cellAddr
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxHeartbeats 2000000 in
/-- `mov %rbx, %r11; shl $8, %r11; add %rsi, %r11; sub %r9, %rbx` (15..18), then `shr_spec`. -/
theorem pw_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (Q : MachineState → Prop) (i : Nat) (hin : i < n) (s : MachineData)
    (hfx : Fix t ra (IRest R n M g gw pp perm) s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i)
    (hrbp : s.regs.rbp.toBitVec = cellAddr 8 g (M * (i + 1)))
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 g (M * perm[i]!))
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (i / 64))
    (hZ : Hid <| first (par n M gw perm) i = 0#64 → ∀ s', MapB t ra (IRest R n M g gw pp perm) n M
      g pp i perm[i]! (i / 64) (first (par n M gw perm) i) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 65⟩)
    (hN : Hid <| first (par n M gw perm) i ≠ 0#64 → ∀ s', MapB t ra (IRest R n M g gw pp perm) n M
      g pp i perm[i]! (i / 64) (first (par n M gw perm) i) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 49⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 39⟩ := by
  have hn31 : n < 2 ^ 31 := by unfold Bnd at hb; omega
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 8 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((8 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [show (8 : Nat) < 64 from by decide, show ((8 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  sym =>
  kstep 2
  tactic =>
  exact shr_spec t ra R n M g gw pp perm hb Q i hin _
    ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩ hrdi hrsi hr8 hr9 hr12 hrbp hr10
    (by simp (config := { zetaDelta := true }) only [hrbx, hr9, shr0_bv])
    (by
      simp (config := { zetaDelta := true }) only [hrbx, hrsi, shr0_bv]
      exact pw_val pp (i / 64))
    hZ hN

set_option maxHeartbeats 2000000 in
/-- `.Lia_row: cmp %r8, %r12; jae .Lia_true; movslq (%rsi,%r12,4), %rax; imul %r9, %rax;
lea (%rdi,%rax,8), %r10; mov %r12, %rbx; shr $6, %rbx` (7..14), then `pw_spec`. -/
theorem row_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n)
    (Q : MachineState → Prop) (i : Nat) (hi : i ≤ n) (s : MachineData)
    (hs : MapR t ra (IRest R n M g gw pp perm) n M g pp i s)
    (hT : n ≤ i → ∀ s', Fix t ra (IRest R n M g gw pp perm) s' → s'.regs.rdi.toBitVec = g →
      s'.regs.rsi.toBitVec = pp → s'.regs.r8.toBitVec = BitVec.ofNat 64 n →
      s'.regs.r9.toBitVec = BitVec.ofNat 64 M →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 77⟩)
    (hS : i < n → perm[i]! = i → ∀ s', MapR t ra (IRest R n M g gw pp perm) n M g pp i s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 73⟩)
    (hZ : i < n → perm[i]! ≠ i → first (par n M gw perm) i = 0#64 → ∀ s', MapB t ra (IRest R n M g gw pp perm)
      n M g pp i perm[i]! (i / 64) (first (par n M gw perm) i) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 65⟩)
    (hN : i < n → perm[i]! ≠ i → first (par n M gw perm) i ≠ 0#64 → ∀ s', MapB t ra
      (IRest R n M g gw pp perm) n M g pp i perm[i]! (i / 64) (first (par n M gw perm) i) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 49⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 29⟩ := by
  obtain ⟨hfx, hrdi, hrsi, hr8, hr9, hr12, hrbp⟩ := hs
  have hn31 : n < 2 ^ 31 := by unfold Bnd at hb; omega
  sym =>
  kstep 1
  tactic =>
  rename_i v0 st0
  have hcf : st0.cf = decide (i < n) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hr12, hr8, jb_cond,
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
    exact hT hin _ ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩ hrdi hrsi hr8 hr9
  have hc : st0.cf = true := by rw [hcf]; simp; omega
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hin' : i < n := by omega
  obtain ⟨Fp, hp⟩ := ld_p hfx.mem hin'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hp ?_
    kaddr
    rw [hrsi, hr12, addr_mul]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hpi : perm[i]! < n := hperm i hin'
  simp only [sx_nat (show perm[i]! < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i vq stq
  have hzf : stq.zf = decide (perm[i]! = i) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hr12, cond_z64, StatusFlags.from_result]
    congr 1; apply propext; constructor
    · intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    · intro e; rw [e]
  clear_value vq stq
  sym =>
  kstep 1
  tactic =>
  by_cases hfix : perm[i]! = i
  · simp only [hzf, hfix, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hS hin' hfix _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8,
      hr9, hr12, hrbp⟩
  simp only [hzf, hfix, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 4
  tactic =>
  rename_i vm cfm b1 b2 b3 b4 cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  have hvm : vm = BitVec.ofNat 64 (M * perm[i]!) := by
    simp (config := { zetaDelta := true }) only [hr9, shr0_bv]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  clear_value vm cnt; subst hcnt hvm
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [show (6 : Nat) < 64 from by decide, show ((6 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact pw_spec t ra R n M g gw pp perm hb Q i hin' _
    ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩ hrdi hrsi hr8 hr9 hr12 hrbp
    (by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_toInt_mul, Track4.Fn.ofInt_zero64,
        Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hrdi]
      rw [addr_mul])
    (by
      simp (config := { zetaDelta := true }) only [hr12]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega)
    ⟨hZ hin' hfix⟩ ⟨hN hin' hfix⟩

end

end Track3.Isautom.Ex
