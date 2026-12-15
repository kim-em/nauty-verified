import Track4.Fn.T3Isautom.Word

/-!
# `t3_isautom`: one bit step of `.Lia_bits` (indices 25..40) (Tier A)

`mov %rax, %rdx; neg %rdx; xor %rax, %rdx; popcnt %rdx, %rcx` is `b = lo x = popcnt(x ^ -x)`
(nauty's index of the lowest set bit, the largest pending element); `lea -1(%rax), %rdx;
and %rdx, %rax` is `x &= x - 1` (that bit cleared); `pj = pw[b] = perm[64 w + b]`;
`pgp[pj >> 6] << (pj & 63)` has bit `pj` of row `perm[i]` as its sign: `jns .Lia_false`; then
`test %rax, %rax; jnz .Lia_bits`, else on to `.Lia_word`.
-/

namespace Track3.Isautom

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- Generalise the status flags (`kstep` then sees an opaque `st.sf`). -/
theorem gen_st {q : Program} [WellFormedLayout q] {P : MachineState → Prop}
    (d : MachineData) (pc : Int64)
    (h : ∀ st : StatusFlags, d.status = st →
      Eventually (step1 q.toExecutable) P ⟨{ d with status := st }, pc⟩) :
    Eventually (step1 q.toExecutable) P ⟨d, pc⟩ := h _ rfl

section
variable [WellFormedLayout iaProg]

set_option maxHeartbeats 2000000 in
/-- `test %rdx, %rdx; jns .Lia_false; test %rax, %rax; jnz .Lia_bits` (37..40), else on to
`.Lia_word` (41). -/
theorem tst_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (i pi w : Nat) (x : BitVec 64) (d : BitVec 64) (c : Nat) (hc : c < 64)
    (Q : MachineState → Prop) (s : MachineData) (hfx : Fix t ra Rest s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i)
    (hrbp : s.regs.rbp.toBitVec = cellAddr 8 g (M * (i + 1)))
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 g (M * pi))
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 w - BitVec.ofNat 64 M)
    (hr11 : s.regs.r11.toBitVec = cellAddr 4 pp (64 * w))
    (hrax : s.regs.rax.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = d <<< c)
    (hZ : Hid <| d.getMsbD c = true → x = 0#64 → ∀ s', MapB t ra Rest n M g pp i pi w x s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 41⟩)
    (hN : Hid <| d.getMsbD c = true → x ≠ 0#64 → ∀ s', MapB t ra Rest n M g pp i pi w x s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 25⟩)
    (hF : Hid <| d.getMsbD c = false → ∀ st, Done t Rest ra false st → Q st) :
    Eventually (step1 iaProg.toExecutable) Q ⟨s, iaProg.toExecutable.addrOf 37⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine gen_st _ _ fun st hst => ?_
  have hsf : st.sf = d.getMsbD c := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [shr0_bv, hrdx, BitVec.and_self]
    exact msb_shl d hc
  sym =>
  kstep 1
  tactic =>
  by_cases hm : d.getMsbD c = true
  · simp only [hsf, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i v1 _
    have hzf : (v1 == BitVec.zero 64) = decide (x = 0#64) := by
      simp (config := { zetaDelta := true }) only [shr0_bv, hrax, BitVec.and_self]
      by_cases h : x = 0#64 <;> simp [h, BitVec.zero]
    clear_value v1
    sym =>
    kstep 1
    tactic =>
    by_cases hx : x = 0#64
    · simp only [hzf, hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact hZ.out hm hx _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi,
        hr8, hr9, hr12, hrbp, hr10, hrbx, hr11, hrax⟩
    simp only [hzf, hx, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hN.out hm hx _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi,
      hr8, hr9, hr12, hrbp, hr10, hrbx, hr11, hrax⟩
  have hm' : d.getMsbD c = false := by simpa using hm
  simp only [hsf, hm', Bool.not_false, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact eventually_trans _ _ _ _ (false_spec t ra Rest _ ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13,
    hfx.r14, hfx.r15⟩) fun st hst => .done _ (hF.out hm' st hst)


set_option maxHeartbeats 2000000 in
/-- `mov (%r10,%rdx,8), %rdx; shl %cl, %rdx` (35..36): `pgp[pj >> 6] << (pj & 63)`, then
`tst_spec`. -/
theorem pgp_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (i pi w : Nat) (x : BitVec 64) (pj : Nat) (hpi : pi < n) (hpj : pj < n)
    (Q : MachineState → Prop) (s : MachineData) (hfx : Fix t ra (IRest R n M g gw pp perm) s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i)
    (hrbp : s.regs.rbp.toBitVec = cellAddr 8 g (M * (i + 1)))
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 g (M * pi))
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 w - BitVec.ofNat 64 M)
    (hr11 : s.regs.r11.toBitVec = cellAddr 4 pp (64 * w))
    (hrax : s.regs.rax.toBitVec = x)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 pj)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (pj / 64))
    (hZ : Hid <| (gw (M * pi + pj / 64) &&& bit pj != 0#64) = true → x = 0#64 → ∀ s',
      MapB t ra (IRest R n M g gw pp perm) n M g pp i pi w (x) s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 41⟩)
    (hN : Hid <| (gw (M * pi + pj / 64) &&& bit pj != 0#64) = true → x ≠ 0#64 → ∀ s',
      MapB t ra (IRest R n M g gw pp perm) n M g pp i pi w (x) s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 25⟩)
    (hF : Hid <| (gw (M * pi + pj / 64) &&& bit pj != 0#64) = false →
      ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) :
    Eventually (step1 iaProg.toExecutable) Q ⟨s, iaProg.toExecutable.addrOf 35⟩ := by
  have hn31 : n < 2 ^ 31 := by unfold Bnd at hb; omega
  have hk : M * pi + pj / 64 < M * n := load_lt hpi (by unfold Bnd at hb; omega)
  obtain ⟨Fg, hg⟩ := ld_g hfx.mem hk
  have hrcxn : s.regs.rcx.toNat = pj := by
    rw [← UInt64.toNat_toBitVec, hrcx, BitVec.toNat_ofNat]; omega
  have hc : pj % 64 < 64 := Nat.mod_lt _ (by omega)
  have hcond : ∀ hb' : Bool, ((gw (M * pi + pj / 64) &&& bit pj != 0#64) = hb') =
      ((gw (M * pi + pj / 64)).getMsbD (pj % 64) = hb') := by
    intro hb'; rw [and_bit_ne]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hg ?_
    kaddr
    rw [hr10, hrdx, addr_mul, cellAddr_add]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = pj % 64 := by
    simp (config := { zetaDelta := true }) only [hrcxn, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hrcx,
      BitVec.toNat_ofNat]
    omega
  clear_value cnt; subst hcnt
  have hd : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (gw (M * pi + pj / 64)).toInt)) =
      gw (M * pi + pj / 64) := BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  have hZ' : Hid <| (gw (M * pi + pj / 64)).getMsbD (pj % 64) = true → x = 0#64 → ∀ s',
      MapB t ra (IRest R n M g gw pp perm) n M g pp i pi w x s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 41⟩ :=
    ⟨fun h => hZ.out (by rw [hcond]; exact h)⟩
  have hN' : Hid <| (gw (M * pi + pj / 64)).getMsbD (pj % 64) = true → x ≠ 0#64 → ∀ s',
      MapB t ra (IRest R n M g gw pp perm) n M g pp i pi w x s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 25⟩ :=
    ⟨fun h => hN.out (by rw [hcond]; exact h)⟩
  have hF' : Hid <| (gw (M * pi + pj / 64)).getMsbD (pj % 64) = false →
      ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st :=
    ⟨fun h => hF.out (by rw [hcond]; exact h)⟩
  clear hZ hN hF
  by_cases h0 : pj % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tst_spec t ra _ n M g pp i pi w x _ (pj % 64) hc Q _ ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩ hrdi hrsi hr8 hr9
      hr12 hrbp hr10 hrbx hr11 hrax ?_ hZ' hN' hF'
    simp only [h0, BitVec.shiftLeft_zero, Track4.Fn.ofNat_toNat_bv, hd]
  · have h1 : (pj % 64 == 0) = false := by simp [h0]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, hc]
    sym => kstep 0; tactic =>
    split
    · sym => kstep 0; tactic =>
      exact tst_spec t ra _ n M g pp i pi w x _ (pj % 64) hc Q _ ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩ hrdi hrsi hr8 hr9
        hr12 hrbp hr10 hrbx hr11 hrax (by simp only [hd, Track4.Fn.ofNat_toNat_bv]) hZ' hN' hF'
    · sym => kstep 0; tactic =>
      exact tst_spec t ra _ n M g pp i pi w x _ (pj % 64) hc Q _ ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩ hrdi hrsi hr8 hr9
        hr12 hrbp hr10 hrbx hr11 hrax (by simp only [hd, Track4.Fn.ofNat_toNat_bv]) hZ' hN' hF'

end

end Track3.Isautom
