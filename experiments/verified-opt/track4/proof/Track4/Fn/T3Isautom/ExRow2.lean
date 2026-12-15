import Track4.Fn.T3Isautom.ExBitB

/-!
# `t3_iaex`: phase 2's row heads and latches (indices 111..142, 160..163) (Tier A, any layout)

* `.Lex_iA` (111): `i ≥ 64 w` (the slot `(%rsp)`) → `.Lex_iB`; else `x = g[i][w] & M`,
  `x ≠ 0` → `.Lex_hA` (139), else `.Lex_nA` (117: `rbp += 8 m; ++i`, back to 111);
* `.Lex_iB` (121): `i ≥ lim` → `.Lex_wnext` (135); else `x = (after i & g[i][w]) & M`,
  `x ≠ 0` → `.Lex_hB` (160), else `.Lex_nB` (131: back to 121);
* `.Lex_hA`/`.Lex_hB`: `r10 = &g[perm[i]][0]`, on to the bit loops (143 / 164);
* `.Lex_wnext` (135): `++w; pw += 256`, back to `.Lex_w` (81).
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

set_option maxHeartbeats 4000000 in
/-- `.Lex_iA` (111..116). -/
theorem iA_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (w lim : Nat) (Mw : BitVec 64) (i : Nat) (hwM : w < M) (hwn : 64 * w < n)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s) (hi : i ≤ 64 * w)
    (hB : Hid <| 64 * w ≤ i → ∀ s', MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 121⟩)
    (hZ : Hid <| i < 64 * w → gw (M * i + w) &&& Mw = 0#64 → ∀ s',
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 117⟩)
    (hN : Hid <| i < 64 * w → gw (M * i + w) &&& Mw ≠ 0#64 → ∀ s',
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      s'.regs.rax.toBitVec = gw (M * i + w) &&& Mw →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 139⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 111⟩ := by
  obtain ⟨⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩ := hs
  have hn : n < 2 ^ 31 := by unfold Bnd at hb; omega
  obtain ⟨Fs, hsl⟩ := ld_slot hfx.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hsl ?_
    kaddr
    rw [hfx.rsp]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v0 st0
  have hcf : st0.cf = decide (i < 64 * w) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hrbx,
      BitVec.ofInt_ofBytes_toBytes 64 8 rfl, jb_cond, BitVec.toNat_ofNat]
    congr 1; apply propext; constructor <;> intro h <;> omega
  clear_value v0 st0
  sym =>
  kstep 1
  tactic =>
  by_cases hB' : 64 * w ≤ i
  · have hc : st0.cf = false := by rw [hcf]; simp; omega
    simp only [hc, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hB.out hB' _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12,
      hr14⟩, hr13, hr15, hrbx, hrbp⟩
  have hc : st0.cf = true := by rw [hcf]; simp; omega
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hiw : i < 64 * w := by omega
  have hin : i < n := by omega
  have hk : M * i + w < M * n := load_lt hin hwM
  obtain ⟨Fg, hg⟩ := ld_g hfx.mem hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hg ?_
    kaddr
    rw [hrbp]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i vx _
  have hvx : vx = gw (M * i + w) &&& Mw := by
    simp (config := { zetaDelta := true }) only [hr13, BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      shr0_bv, Track4.Fn.ofNat_toNat_bv]
  have hzf : (vx == BitVec.zero 64) = decide (gw (M * i + w) &&& Mw = 0#64) := by
    rw [hvx]; by_cases h : gw (M * i + w) &&& Mw = 0#64 <;> simp [h, BitVec.zero]
  clear_value vx
  sym =>
  kstep 1
  tactic =>
  by_cases hx : gw (M * i + w) &&& Mw = 0#64
  · simp only [hzf, hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hZ.out hiw hx _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12,
      hr14⟩, hr13, hr15, hrbx, hrbp⟩
  simp only [hzf, hx, decide_false, Bool.not_false, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact hN.out hiw hx _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12,
    hr14⟩, hr13, hr15, hrbx, hrbp⟩ hvx

set_option maxHeartbeats 2000000 in
/-- `.Lex_nA: add %r11, %rbp; inc %rbx; jmp .Lex_iA` (117..120). -/
theorem nA_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (w lim : Nat) (Mw : BitVec 64) (i : Nat)
    (Q : MachineState → Prop) (s : MachineData) (hs : MapI t ra Rest n M g pp w lim Mw i s)
    (hK : Hid <| ∀ s', MapI t ra Rest n M g pp w lim Mw (i + 1) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 111⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 117⟩ := by
  obtain ⟨⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩ := hs
  sym =>
  kstep 3
  tactic =>
  refine hK.out _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩,
    hr13, hr15, ?_, ?_⟩
  · simp (config := { zetaDelta := true }) only [hrbx, shr0_bv, ofNat_succ, inc_ofNat]
  · simp (config := { zetaDelta := true }) only [hrbp, hr11, shr0_bv]
    rw [BitVec.add_comm]; exact cell_step g M i w

set_option maxHeartbeats 2000000 in
/-- `.Lex_nB: add %r11, %rbp; inc %rbx; jmp .Lex_iB` (131..134). -/
theorem nB_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (w lim : Nat) (Mw : BitVec 64) (i : Nat)
    (Q : MachineState → Prop) (s : MachineData) (hs : MapI t ra Rest n M g pp w lim Mw i s)
    (hK : Hid <| ∀ s', MapI t ra Rest n M g pp w lim Mw (i + 1) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 121⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 131⟩ := by
  obtain ⟨⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩ := hs
  sym =>
  kstep 3
  tactic =>
  refine hK.out _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩,
    hr13, hr15, ?_, ?_⟩
  · simp (config := { zetaDelta := true }) only [hrbx, shr0_bv, ofNat_succ, inc_ofNat]
  · simp (config := { zetaDelta := true }) only [hrbp, hr11, shr0_bv]
    rw [BitVec.add_comm]; exact cell_step g M i w

set_option maxHeartbeats 2000000 in
/-- `.Lex_hA: movslq (%rsi,%rbx,4), %rdx; imul %r9, %rdx; lea (%rdi,%rdx,8), %r10` (139..142). -/
theorem hA_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n) (w lim : Nat) (Mw : BitVec 64) (i : Nat)
    (hin : i < n) (x : BitVec 64)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s)
    (hrax : s.regs.rax.toBitVec = x)
    (hK : Hid <| ∀ s', MapX t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i perm[i]! x s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 143⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 139⟩ := by
  obtain ⟨⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩ := hs
  have hn31 : n < 2 ^ 31 := by unfold Bnd at hb; omega
  obtain ⟨Fp, hp⟩ := ld_p hfx.mem hin
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hp ?_
    kaddr
    rw [hrsi, hrbx, addr_mul]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hpi : perm[i]! < n := hperm i hin
  simp only [sx_nat (show perm[i]! < 2 ^ 31 by omega)]
  sym =>
  kstep 2
  tactic =>
  refine hK.out _ ⟨⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩,
    hr13, hr15, hrbx, hrbp⟩, ?_, hrax⟩
  simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
    BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_toInt_mul, Track4.Fn.ofInt_zero64,
    Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hrdi, hr9, shr0_bv]
  rw [← BitVec.ofNat_mul, Nat.mul_comm, addr_mul]

set_option maxHeartbeats 2000000 in
/-- `.Lex_hB` (160..163), as `.Lex_hA`. -/
theorem hB_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n) (w lim : Nat) (Mw : BitVec 64) (i : Nat)
    (hin : i < n) (x : BitVec 64)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s)
    (hrax : s.regs.rax.toBitVec = x)
    (hK : Hid <| ∀ s', MapX t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i perm[i]! x s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 164⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 160⟩ := by
  obtain ⟨⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩ := hs
  have hn31 : n < 2 ^ 31 := by unfold Bnd at hb; omega
  obtain ⟨Fp, hp⟩ := ld_p hfx.mem hin
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hp ?_
    kaddr
    rw [hrsi, hrbx, addr_mul]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hpi : perm[i]! < n := hperm i hin
  simp only [sx_nat (show perm[i]! < 2 ^ 31 by omega)]
  sym =>
  kstep 2
  tactic =>
  refine hK.out _ ⟨⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩,
    hr13, hr15, hrbx, hrbp⟩, ?_, hrax⟩
  simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
    BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_toInt_mul, Track4.Fn.ofInt_zero64,
    Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hrdi, hr9, shr0_bv]
  rw [← BitVec.ofNat_mul, Nat.mul_comm, addr_mul]

set_option maxHeartbeats 4000000 in
/-- `mov (%rbp), %rdx; and %rdx, %rax; and %r13, %rax; jnz .Lex_hB` (127..130), `rax = after i`. -/
theorem iBand_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (w lim : Nat) (Mw : BitVec 64) (i : Nat) (hwM : w < M) (hin : i < n)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s)
    (hrax : s.regs.rax.toBitVec = after i)
    (hZ : Hid <| (after i &&& gw (M * i + w)) &&& Mw = 0#64 → ∀ s',
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 131⟩)
    (hN : Hid <| (after i &&& gw (M * i + w)) &&& Mw ≠ 0#64 → ∀ s',
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      s'.regs.rax.toBitVec = (after i &&& gw (M * i + w)) &&& Mw →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 160⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 127⟩ := by
  obtain ⟨⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩ := hs
  have hk : M * i + w < M * n := load_lt hin hwM
  obtain ⟨Fg, hg⟩ := ld_g hfx.mem hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hg ?_
    kaddr
    rw [hrbp]
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i vx _
  have hvx : vx = (after i &&& gw (M * i + w)) &&& Mw := by
    simp (config := { zetaDelta := true }) only [hr13, hrax, BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      shr0_bv, Track4.Fn.ofNat_toNat_bv]
  have hzf : (vx == BitVec.zero 64) = decide ((after i &&& gw (M * i + w)) &&& Mw = 0#64) := by
    rw [hvx]; by_cases h : (after i &&& gw (M * i + w)) &&& Mw = 0#64 <;> simp [h, BitVec.zero]
  clear_value vx
  sym =>
  kstep 1
  tactic =>
  by_cases hx : (after i &&& gw (M * i + w)) &&& Mw = 0#64
  · simp only [hzf, hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hZ.out hx _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12,
      hr14⟩, hr13, hr15, hrbx, hrbp⟩
  simp only [hzf, hx, decide_false, Bool.not_false, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact hN.out hx _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12,
    hr14⟩, hr13, hr15, hrbx, hrbp⟩ hvx

set_option maxHeartbeats 4000000 in
/-- `.Lex_iB: cmp %r15, %rbx; jae .Lex_wnext; mov %ebx, %ecx; movabs $0x7fff…, %rax;
shr %cl, %rax` (121..126), then `iBand_spec`. -/
theorem iB_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (w lim : Nat) (Mw : BitVec 64) (i : Nat) (hwM : w < M) (hlim : lim ≤ n)
    (hi : i ≤ lim)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s)
    (hE : Hid <| lim ≤ i → ∀ s', MapW t ra (IRest R n M g gw pp perm) (Sl t w) n M g pp w s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 135⟩)
    (hZ : Hid <| i < lim → (after i &&& gw (M * i + w)) &&& Mw = 0#64 → ∀ s',
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 131⟩)
    (hN : Hid <| i < lim → (after i &&& gw (M * i + w)) &&& Mw ≠ 0#64 → ∀ s',
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      s'.regs.rax.toBitVec = (after i &&& gw (M * i + w)) &&& Mw →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 160⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 121⟩ := by
  obtain ⟨⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩ := hs
  have hn31 : n < 2 ^ 31 := by unfold Bnd at hb; omega
  sym =>
  kstep 1
  tactic =>
  rename_i v0 st0
  have hcf : st0.cf = decide (i < lim) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hrbx, hr15, jb_cond,
      BitVec.toNat_ofNat]
    congr 1; apply propext; constructor <;> intro h <;> omega
  clear_value v0 st0
  sym =>
  kstep 1
  tactic =>
  by_cases hl : lim ≤ i
  · have hc : st0.cf = false := by rw [hcf]; simp; omega
    simp only [hc, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hE.out hl _ ⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩
  have hc : st0.cf = true := by rw [hcf]; simp; omega
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hil : i < lim := by omega
  have hin : i < n := by omega
  have hrbxn : s.regs.rbx.toNat = i := by
    rw [← UInt64.toNat_toBitVec, hrbx, BitVec.toNat_ofNat]; omega
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = i % 64 := by
    simp (config := { zetaDelta := true }) only [hrbxn, Nat.shiftRight_zero, BitVec.toNat_ofNat,
      BitVec.toNat_setWidth]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  clear_value cnt; subst hcnt
  have hZ' : Hid <| (after i &&& gw (M * i + w)) &&& Mw = 0#64 → ∀ s',
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 131⟩ :=
    ⟨hZ.out hil⟩
  have hN' : Hid <| (after i &&& gw (M * i + w)) &&& Mw ≠ 0#64 → ∀ s',
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      s'.regs.rax.toBitVec = (after i &&& gw (M * i + w)) &&& Mw →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 160⟩ :=
    ⟨hN.out hil⟩
  clear hZ hN hE
  by_cases h0 : i % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact iBand_spec t ra R n M g gw pp perm w lim Mw i hwM hin Q _
      ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15,
        hrbx, hrbp⟩ (by simp [after, h0]) hZ' hN'
  · have h1 : (i % 64 == 0) = false := by simp [h0]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, show i % 64 < 64 from Nat.mod_lt _ (by omega)]
    sym => kstep 0; tactic =>
    split
    · sym => kstep 0; tactic =>
      exact iBand_spec t ra R n M g gw pp perm w lim Mw i hwM hin Q _
        ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15,
          hrbx, hrbp⟩ rfl hZ' hN'
    · sym => kstep 0; tactic =>
      exact iBand_spec t ra R n M g gw pp perm w lim Mw i hwM hin Q _
        ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15,
          hrbx, hrbp⟩ rfl hZ' hN'

set_option maxHeartbeats 2000000 in
/-- `.Lex_wnext: inc %r12; add $256, %r14; jmp .Lex_w` (135..138). -/
theorem wnext_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (S : Mem 64 → Prop)
    (n M : Nat) (g pp : BitVec 64) (w : Nat)
    (Q : MachineState → Prop) (s : MachineData) (hs : MapW t ra Rest S n M g pp w s)
    (hK : Hid <| ∀ s', MapW t ra Rest S n M g pp (w + 1) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 81⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 135⟩ := by
  obtain ⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩ := hs
  sym =>
  kstep 3
  tactic =>
  refine hK.out _ ⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, ?_, ?_⟩
  · simp (config := { zetaDelta := true }) only [hr12, shr0_bv, ofNat_succ, inc_ofNat]
  · simp (config := { zetaDelta := true }) only [hr14, shr0_bv]
    first
      | exact pw_succ pp w
      | (rw [BitVec.add_comm]; exact pw_succ pp w)

end

end Track3.Isautom.Ex
