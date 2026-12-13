import Track4.Fn.T3Isautom.Row

/-!
# `t3_isautom`: the bit-loop head's test, `.Lia_word` and `.Lia_next` (Tier A)
-/

namespace Track3.Isautom

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

section
variable [WellFormedLayout iaProg]

set_option maxHeartbeats 2000000 in
/-- `.Lia_next: inc %r10; lea (%r11,%r9,8), %r11; jmp .Lia_row` (45..48). -/
theorem next_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (i pi w : Nat) (x : BitVec 64) (hin : i < n) (hb : Bnd n M)
    (Q : MachineState → Prop) (s : MachineData) (hs : MapB t ra Rest n M g pp i pi w x s)
    (hK : Hid <| ∀ s', MapR t ra Rest n M g pp (i + 1) s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 7⟩) :
    Eventually (step1 iaProg.toExecutable) Q ⟨s, iaProg.toExecutable.addrOf 45⟩ := by
  obtain ⟨hfx, hrdi, hrsi, hr8, hr9, hr10, hr11, _, _, _⟩ := hs
  sym =>
  kstep 3
  tactic =>
  exact hK.out _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8, hr9,
    by simp (config := { zetaDelta := true }) only [hr10, shr0_bv, ofNat_succ, inc_ofNat],
    by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_toInt_mul, Track4.Fn.ofInt_zero64,
        Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hr11, hr9]
      rw [addr_mul, cellAddr_add, Nat.mul_succ]⟩

set_option maxHeartbeats 2000000 in
/-- `.Lia_word: inc %rbp; cmp %r9, %rbp; je .Lia_next; mov (%r11,%rbp,8), %r12; jmp .Lia_bits`
(39..44). -/
theorem word_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (i pi w : Nat) (x : BitVec 64) (hin : i < n) (hw : w < M) (hb : Bnd n M)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapB t ra (IRest R n M g gw pp perm) n M g pp i pi w x s)
    (hK1 : Hid <| w + 1 = M → ∀ s', MapR t ra (IRest R n M g gw pp perm) n M g pp (i + 1) s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 7⟩)
    (hK2 : Hid <| w + 1 ≠ M → ∀ s', MapB t ra (IRest R n M g gw pp perm) n M g pp i pi (w + 1)
      (gw (M * i + (w + 1))) s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 19⟩) :
    Eventually (step1 iaProg.toExecutable) Q ⟨s, iaProg.toExecutable.addrOf 39⟩ := by
  obtain ⟨hfx, hrdi, hrsi, hr8, hr9, hr10, hr11, hrbx, hrbp, hr12⟩ := hs
  have hM : M < 2 ^ 26 := by unfold Bnd at hb; omega
  sym =>
  kstep 2
  tactic =>
  rename_i v0 st0
  have hzf : st0.zf = decide (w + 1 = M) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hrbp, hr9, cond_z64, inc_ofNat, ofNat_succ]
    congr 1; apply propext; constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value v0 st0
  sym =>
  kstep 1
  tactic =>
  by_cases hwm : w + 1 = M
  · simp only [hzf, hwm, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact next_spec t ra _ n M g pp i pi (w + 1) x hin hb Q _
      ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8, hr9, hr10, hr11,
        hrbx, by simp (config := { zetaDelta := true }) only [shr0_bv, hrbp, inc_ofNat, ofNat_succ],
        hr12⟩ (Hid.mk (hK1.out hwm))
  simp only [hzf, hwm, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hk : M * i + (w + 1) < M * n := load_lt hin (by omega)
  obtain ⟨Fg, hg⟩ := ld_g hfx.mem hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hg ?_
    kaddr
    simp only [shr0_bv, hr11, hrbp, inc_ofNat, ofNat_succ]
    rw [addr_mul, cellAddr_add]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  exact hK2.out hwm _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8, hr9,
    hr10, hr11, hrbx, by simp (config := { zetaDelta := true }) only [shr0_bv, hrbp, inc_ofNat, ofNat_succ],
    by simp only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]⟩

set_option maxHeartbeats 2000000 in
/-- `.Lia_bits: test %r12, %r12; je .Lia_word` (19..21). -/
theorem head_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (i pi w : Nat) (x : BitVec 64)
    (Q : MachineState → Prop) (s : MachineData) (hs : MapB t ra Rest n M g pp i pi w x s)
    (hZ : Hid <| x = 0#64 → ∀ s', MapB t ra Rest n M g pp i pi w x s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 39⟩)
    (hN : Hid <| x ≠ 0#64 → ∀ s', MapB t ra Rest n M g pp i pi w x s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 22⟩) :
    Eventually (step1 iaProg.toExecutable) Q ⟨s, iaProg.toExecutable.addrOf 19⟩ := by
  obtain ⟨hfx, hrdi, hrsi, hr8, hr9, hr10, hr11, hrbx, hrbp, hr12⟩ := hs
  sym =>
  kstep 1
  tactic =>
  rename_i v0 _
  have hzf : (v0 == BitVec.zero 64) = decide (x = 0#64) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hr12, BitVec.and_self]
    by_cases h : x = 0#64 <;> simp [h, BitVec.zero]
  clear_value v0
  sym =>
  kstep 1
  tactic =>
  by_cases hx : x = 0#64
  · simp only [hzf, hx, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hZ.out hx _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8, hr9,
      hr10, hr11, hrbx, hrbp, hr12⟩
  simp only [hzf, hx, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact hN.out hx _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8, hr9,
    hr10, hr11, hrbx, hrbp, hr12⟩

end

end Track3.Isautom
