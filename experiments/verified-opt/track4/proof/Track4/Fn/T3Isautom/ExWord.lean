import Track4.Fn.T3Isautom.ExRow

/-!
# `t3_isautom`: `.Lia_word` and `.Lia_next` (Tier A)

`.Lia_word: inc %rbx; jz .Lia_next; add $256, %r11; mov (%rbp,%rbx,8), %rax; test %rax, %rax;
jz .Lia_word; jmp .Lia_bits` (41..48) and `.Lia_next: inc %r12; lea (%rbp,%r9,8), %rbp;
jmp .Lia_row` (49..52).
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
/-- `.Lia_next: inc %r12; lea (%rbp,%r9,8), %rbp; jmp .Lia_row` (49..52). -/
theorem next_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (i : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hfx : Fix t ra Rest s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i)
    (hrbp : s.regs.rbp.toBitVec = cellAddr 8 g (M * (i + 1)))
    (hK : Hid <| ∀ s', MapR t ra Rest n M g pp (i + 1) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 29⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 73⟩ := by
  sym =>
  kstep 3
  tactic =>
  apply hK.out
  refine ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8, hr9, ?_, ?_⟩
  · simp (config := { zetaDelta := true }) only [hr12, shr0_bv, ofNat_succ, inc_ofNat]
  · simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_toInt_mul, Track4.Fn.ofInt_zero64,
      Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hrbp, hr9]
    rw [addr_mul, cellAddr_add, show M * (i + 1 + 1) = M * (i + 1) + M from Nat.mul_succ _ _]

set_option maxHeartbeats 2000000 in
/-- `.Lia_word` (41..48): `++k`; at `k = 0` (`w + 1 = M`) on to `.Lia_next`, else `pw += 256`,
`x = pgend[k]`, and back to `.Lia_word` (`x = 0`) or `.Lia_bits`. -/
theorem word_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (i pi w : Nat) (x : BitVec 64) (hin : i < n) (hw : w < M) (hb : Bnd n M)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapB t ra (IRest R n M g gw pp perm) n M g pp i pi w x s)
    (hK1 : Hid <| w + 1 = M → ∀ s', MapR t ra (IRest R n M g gw pp perm) n M g pp (i + 1) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 29⟩)
    (hZ : Hid <| w + 1 ≠ M → gw (M * i + (w + 1)) = 0#64 → ∀ s',
      MapB t ra (IRest R n M g gw pp perm) n M g pp i pi (w + 1) (gw (M * i + (w + 1))) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 65⟩)
    (hN : Hid <| w + 1 ≠ M → gw (M * i + (w + 1)) ≠ 0#64 → ∀ s',
      MapB t ra (IRest R n M g gw pp perm) n M g pp i pi (w + 1) (gw (M * i + (w + 1))) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 49⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 65⟩ := by
  obtain ⟨hfx, hrdi, hrsi, hr8, hr9, hr12, hrbp, hr10, hrbx, hr11, hrax⟩ := hs
  have hM : M < 2 ^ 26 := by unfold Bnd at hb; omega
  sym =>
  kstep 1
  tactic =>
  rename_i v0 st0
  have hv0 : v0 = BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 M := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hrbx, k_succ]
  have hzf : st0.zf = decide (w + 1 = M) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hrbx, k_succ]
    exact k_beq hw (by omega)
  clear_value v0 st0
  subst hv0
  sym =>
  kstep 1
  tactic =>
  by_cases hwm : w + 1 = M
  · simp only [hzf, hwm, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact next_spec t ra _ n M g pp i _ Q ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩
      hrdi hrsi hr8 hr9 hr12 hrbp (Hid.mk (hK1.out hwm))
  simp only [hzf, hwm, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hk : M * i + (w + 1) < M * n := load_lt hin (by omega)
  obtain ⟨Fg, hg⟩ := ld_g hfx.mem hk
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hg ?_
    kaddr
    simp only [shr0_bv, hrbp]
    rw [addr_k]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 _
  have hv1 : v1 = cellAddr 4 pp (64 * (w + 1)) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hr11]
    rw [BitVec.add_comm]; exact pw_succ pp w
  clear_value v1
  subst hv1
  sym =>
  kstep 1
  tactic =>
  rename_i v3 _
  have hzf3 : (v3 == BitVec.zero 64) = decide (gw (M * i + (w + 1)) = 0#64) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, BitVec.and_self,
      BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    by_cases h : gw (M * i + (w + 1)) = 0#64 <;> simp [h, BitVec.zero]
  clear_value v3
  sym =>
  kstep 1
  tactic =>
  by_cases hx : gw (M * i + (w + 1)) = 0#64
  · simp only [hzf3, hx, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hZ.out hwm hx _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8,
      hr9, hr12, hrbp, hr10, rfl, rfl, by rw [hx]; exact ofBytes_zero⟩
  simp only [hzf3, hx, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 1; tactic =>
  exact hN.out hwm hx _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8,
    hr9, hr12, hrbp, hr10, rfl, rfl, by simp only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]⟩

end

end Track3.Isautom.Ex
