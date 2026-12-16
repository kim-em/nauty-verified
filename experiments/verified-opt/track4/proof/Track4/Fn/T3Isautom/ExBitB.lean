import Track4.Fn.T3Isautom.ExBitA

/-!
# `t3_iaex`: one bit step of phase 2's `.Lex_bB` (indices 164..180) (Tier A, any layout)

As phase 1's bit step (`ExBit`), with `pw` in `r14`: `b = lo x`, `x &= x - 1`,
`pj = pw[b] = perm[64 w + b]`, the sign of `pgp[pj >> 6] << (pj & 63)`: `jns .Lex_false`;
then `test %rax, %rax; jnz .Lex_bB`, else `jmp .Lex_nB` (131).
Generated from `ExBitA` (`.Lex_bA`, 143..159) by `sed` on the indices.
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
/-- `test %rdx, %rdx; jns .Lex_false; test %rax, %rax; jnz .Lex_bB; jmp .Lex_nB` (176..180). -/
theorem tstB_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (w lim : Nat) (Mw : BitVec 64) (i pi : Nat) (x : BitVec 64)
    (d : BitVec 64) (c : Nat) (hc : c < 64)
    (Q : MachineState → Prop) (s : MachineData) (hs : MapI t ra Rest n M g pp w lim Mw i s)
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 g (M * pi))
    (hrax : s.regs.rax.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = d <<< c)
    (hZ : Hid <| d.getMsbD c = true → x = 0#64 → ∀ s', MapI t ra Rest n M g pp w lim Mw i s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 131⟩)
    (hN : Hid <| d.getMsbD c = true → x ≠ 0#64 → ∀ s', MapX t ra Rest n M g pp w lim Mw i pi x s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 164⟩)
    (hF : Hid <| d.getMsbD c = false → ∀ st, Done t Rest ra false st → Q st) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 176⟩ := by
  obtain ⟨⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩ := hs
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
      sym => kstep 1; tactic =>
      exact hZ.out hm hx _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12,
        hr14⟩, hr13, hr15, hrbx, hrbp⟩
    simp only [hzf, hx, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hN.out hm hx _ ⟨⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12,
      hr14⟩, hr13, hr15, hrbx, hrbp⟩, hr10, hrax⟩
  have hm' : d.getMsbD c = false := by simpa using hm
  simp only [hsf, hm', Bool.not_false, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact eventually_trans _ _ _ _ (false_spec t ra Rest _ _ ⟨hfx.rsp, hfx.df, hfx.mem⟩ hS)
    fun st hst => .done _ (hF.out hm' st hst)

set_option maxHeartbeats 2000000 in
/-- `mov (%r10,%rdx,8), %rdx; shl %cl, %rdx` (174..175): `pgp[pj >> 6] << (pj & 63)`, then
`tstB_spec`. -/
theorem pgpB_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (w lim : Nat) (Mw : BitVec 64) (i pi : Nat) (x : BitVec 64) (pj : Nat)
    (hpi : pi < n) (hpj : pj < n)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s)
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 g (M * pi))
    (hrax : s.regs.rax.toBitVec = x)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 pj)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (pj / 64))
    (hZ : Hid <| (gw (M * pi + pj / 64) &&& bit pj != 0#64) = true → x = 0#64 → ∀ s',
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 131⟩)
    (hN : Hid <| (gw (M * pi + pj / 64) &&& bit pj != 0#64) = true → x ≠ 0#64 → ∀ s',
      MapX t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i pi x s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 164⟩)
    (hF : Hid <| (gw (M * pi + pj / 64) &&& bit pj != 0#64) = false →
      ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 174⟩ := by
  have hn31 : n < 2 ^ 31 := by unfold Bnd at hb; omega
  have hk : M * pi + pj / 64 < M * n := load_lt hpi (by unfold Bnd at hb; omega)
  obtain ⟨hmw, hr13, hr15, hrbx, hrbp⟩ := hs
  have hfx := hmw.fx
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
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 131⟩ :=
    ⟨fun h => hZ.out (by rw [hcond]; exact h)⟩
  have hN' : Hid <| (gw (M * pi + pj / 64)).getMsbD (pj % 64) = true → x ≠ 0#64 → ∀ s',
      MapX t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i pi x s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 164⟩ :=
    ⟨fun h => hN.out (by rw [hcond]; exact h)⟩
  have hF' : Hid <| (gw (M * pi + pj / 64)).getMsbD (pj % 64) = false →
      ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st :=
    ⟨fun h => hF.out (by rw [hcond]; exact h)⟩
  clear hZ hN hF
  obtain ⟨⟨hrsp, hdf, hmem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩ := hmw
  by_cases h0 : pj % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tstB_spec t ra _ n M g pp w lim Mw i pi x _ (pj % 64) hc Q _
      ⟨⟨⟨hrsp, hdf, hmem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩
      hr10 hrax ?_ hZ' hN' hF'
    simp only [h0, BitVec.shiftLeft_zero, Track4.Fn.ofNat_toNat_bv, hd]
  · have h1 : (pj % 64 == 0) = false := by simp [h0]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, hc]
    sym => kstep 0; tactic =>
    split
    · sym => kstep 0; tactic =>
      exact tstB_spec t ra _ n M g pp w lim Mw i pi x _ (pj % 64) hc Q _
        ⟨⟨⟨hrsp, hdf, hmem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩
        hr10 hrax (by simp only [hd, Track4.Fn.ofNat_toNat_bv]) hZ' hN' hF'
    · sym => kstep 0; tactic =>
      exact tstB_spec t ra _ n M g pp w lim Mw i pi x _ (pj % 64) hc Q _
        ⟨⟨⟨hrsp, hdf, hmem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩
        hr10 hrax (by simp only [hd, Track4.Fn.ofNat_toNat_bv]) hZ' hN' hF'

set_option maxHeartbeats 2000000 in
/-- `movslq (%r14,%rcx,4), %rdx; mov %edx, %ecx; shr $6, %rdx` (171..173): `pj = pw[b]`,
`cl = pj`, `rdx = pj >> 6`; then `pgpB_spec`. -/
theorem ldB_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n) (w lim : Nat) (Mw : BitVec 64) (i pi : Nat)
    (x : BitVec 64) (b : Nat) (hpi : pi < n) (hq : 64 * w + b < n)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s)
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 g (M * pi))
    (hrax : s.regs.rax.toBitVec = x)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 b)
    (hZ : Hid <| (gw (M * pi + perm[64 * w + b]! / 64) &&& bit perm[64 * w + b]! != 0#64) = true →
      x = 0#64 → ∀ s', MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 131⟩)
    (hN : Hid <| (gw (M * pi + perm[64 * w + b]! / 64) &&& bit perm[64 * w + b]! != 0#64) = true →
      x ≠ 0#64 → ∀ s', MapX t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i pi x s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 164⟩)
    (hF : Hid <| (gw (M * pi + perm[64 * w + b]! / 64) &&& bit perm[64 * w + b]! != 0#64) = false →
      ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 171⟩ := by
  have hn31 : n < 2 ^ 31 := by unfold Bnd at hb; omega
  have hpq : perm[64 * w + b]! < n := hperm _ hq
  obtain ⟨⟨⟨hrsp, hdf, hmem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx,
    hrbp⟩ := hs
  obtain ⟨Fp, hp⟩ := ld_p hmem hq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hp ?_
    kaddr
    rw [hr14, hrcx, addr_mul, cellAddr_add]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx_nat (show perm[64 * w + b]! < 2 ^ 31 by omega)]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [show (6 : Nat) < 64 from by decide, show ((6 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact pgpB_spec t ra R n M g gw pp perm hb w lim Mw i pi x perm[64 * w + b]! hpi hpq Q _
    ⟨⟨⟨hrsp, hdf, hmem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩
    hr10 hrax
    (by
      apply BitVec.eq_of_toNat_eq
      simp (config := { zetaDelta := true }) [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega)
    (by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega)
    hZ hN hF

set_option maxHeartbeats 2000000 in
/-- `.Lex_bB: mov %rax, %rdx; neg %rdx; xor %rax, %rdx; popcnt %rdx, %rcx; lea -1(%rax), %rdx;
and %rdx, %rax` (164..170): `rcx = b = lo x`, `rax = x & (x - 1)`; then `ldB_spec`. -/
theorem pcB_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n) (w lim : Nat) (Mw : BitVec 64) (i pi : Nat)
    (x : BitVec 64) (hpi : pi < n) (hq : 64 * w + lo x < n)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapX t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i pi x s)
    (hZ : Hid <| (gw (M * pi + perm[64 * w + lo x]! / 64) &&& bit perm[64 * w + lo x]! != 0#64) =
      true → x &&& (x - 1#64) = 0#64 → ∀ s',
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 131⟩)
    (hN : Hid <| (gw (M * pi + perm[64 * w + lo x]! / 64) &&& bit perm[64 * w + lo x]! != 0#64) =
      true → x &&& (x - 1#64) ≠ 0#64 → ∀ s',
      MapX t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i pi (x &&& (x - 1#64)) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 164⟩)
    (hF : Hid <| (gw (M * pi + perm[64 * w + lo x]! / 64) &&& bit perm[64 * w + lo x]! != 0#64) =
      false → ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 164⟩ := by
  obtain ⟨⟨⟨⟨hrsp, hdf, hmem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx,
    hrbp⟩, hr10, hrax⟩ := hs
  sym =>
  kstep 6
  tactic =>
  rename_i vn _ vx _ vc _ va _
  have hvc : vc = BitVec.ofNat 64 (lo x) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hrax, lo, Track4.Fn.ofNat_toNat_bv]
    rw [BitVec.xor_comm]
  have hva : va = x &&& (x - 1#64) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hrax, address_size,
      Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_zero64,
      Track4.Fn.ofNat_toNat_bv, BitVec.add_zero, lea_m1]
  clear_value vn vx vc va
  subst hvc hva
  exact ldB_spec t ra R n M g gw pp perm hb hperm w lim Mw i pi (x &&& (x - 1#64)) (lo x) hpi hq Q _
    ⟨⟨⟨hrsp, hdf, hmem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩, hr13, hr15, hrbx, hrbp⟩
    hr10 rfl rfl hZ hN hF

end

end Track3.Isautom.Ex
