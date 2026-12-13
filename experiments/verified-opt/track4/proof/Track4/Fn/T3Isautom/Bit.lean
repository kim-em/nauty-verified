import Track4.Fn.T3Isautom.Word

/-!
# `t3_isautom`: one bit step of `.Lia_bits` (indices 22..38) (Tier A)

`bsr %r12, %rcx; mov $1, %eax; shl %cl, %rax; xor %rax, %r12` clears the leading bit
`b = clz x`; `64 w + 63 - rcx` is the vertex `q = 64 w + b`; `pj = perm[q]`;
`test (MIN >> pj), pgp[pj >> 6]; je .Lia_false; jmp .Lia_bits`.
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
/-- `test %rax, %rdx; je .Lia_false; jmp .Lia_bits` (36..38). -/
theorem tst_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (i pi w : Nat) (x : BitVec 64) (d m : BitVec 64)
    (Q : MachineState → Prop) (s : MachineData) (hfx : Fix t ra Rest s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 i)
    (hr11 : s.regs.r11.toBitVec = cellAddr 8 g (M * i))
    (hrbx : s.regs.rbx.toBitVec = cellAddr 8 g (M * pi))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 w) (hr12 : s.regs.r12.toBitVec = x)
    (hrdx : s.regs.rdx.toBitVec = d) (hrax : s.regs.rax.toBitVec = m)
    (hY : Hid <| (d &&& m != 0#64) = true → ∀ s', MapB t ra Rest n M g pp i pi w x s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 19⟩)
    (hF : Hid <| (d &&& m != 0#64) = false → ∀ st, Done t Rest ra false st → Q st) :
    Eventually (step1 iaProg.toExecutable) Q ⟨s, iaProg.toExecutable.addrOf 36⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v0 _
  have hzf : (v0 == BitVec.zero 64) = !(d &&& m != 0#64) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hrdx, hrax]
    by_cases h : d &&& m = 0#64 <;> simp [h, BitVec.zero, bne]
  clear_value v0
  sym =>
  kstep 1
  tactic =>
  by_cases hc : (d &&& m != 0#64) = true
  · simp only [hzf, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    exact hY.out hc _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi, hr8, hr9,
      hr10, hr11, hrbx, hrbp, hr12⟩
  have hc' : (d &&& m != 0#64) = false := by simpa using hc
  simp only [hzf, hc', Bool.not_false, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact eventually_trans _ _ _ _ (false_spec t ra Rest _ ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13,
    hfx.r14, hfx.r15⟩) fun st hst => .done _ (hF.out hc' st hst)

set_option maxHeartbeats 2000000 in
/-- `mov %rcx, %rdx; shr $6, %rdx; mov (%rbx,%rdx,8), %rdx; movabs $MIN, %rax; shr %cl, %rax`
(31..35), then `tst_spec`. -/
theorem pgp_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (i pi w : Nat) (x : BitVec 64) (pj : Nat) (hpi : pi < n) (hpj : pj < n)
    (Q : MachineState → Prop) (s : MachineData) (hfx : Fix t ra (IRest R n M g gw pp perm) s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 i)
    (hr11 : s.regs.r11.toBitVec = cellAddr 8 g (M * i))
    (hrbx : s.regs.rbx.toBitVec = cellAddr 8 g (M * pi))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 w) (hr12 : s.regs.r12.toBitVec = x)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 pj)
    (hY : Hid <| (gw (M * pi + pj / 64) &&& bit pj != 0#64) = true → ∀ s',
      MapB t ra (IRest R n M g gw pp perm) n M g pp i pi w x s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 19⟩)
    (hF : Hid <| (gw (M * pi + pj / 64) &&& bit pj != 0#64) = false → ∀ st,
      Done t (IRest R n M g gw pp perm) ra false st → Q st) :
    Eventually (step1 iaProg.toExecutable) Q ⟨s, iaProg.toExecutable.addrOf 31⟩ := by
  have hn31 : n < 2 ^ 31 := by unfold Bnd at hb; omega
  have hk : M * pi + pj / 64 < M * n := load_lt hpi (by unfold Bnd at hb; omega)
  obtain ⟨Fg, hg⟩ := ld_g hfx.mem hk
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
  have hsh : s.regs.rcx.toBitVec.ushiftRight 6 = BitVec.ofNat 64 (pj / 64) := by
    rw [hrcx]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  simp only [hsh]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hg ?_
    kaddr
    rw [hrbx, addr_mul, cellAddr_add]
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = pj % 64 := by
    simp (config := { zetaDelta := true }) only [hrcx, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  clear_value cnt; subst hcnt
  have hd : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (gw (M * pi + pj / 64)).toInt)) =
      gw (M * pi + pj / 64) := BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  by_cases h0 : pj % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tst_spec t ra _ n M g pp i pi w x _ _ Q _ ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14,
      hfx.r15⟩ hrdi hrsi hr8 hr9 hr10 hr11 hrbx hrbp hr12 hd
      (by simp only [bit, h0]; rfl) hY hF
  · have h1 : (pj % 64 == 0) = false := by simp [h0]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, show pj % 64 < 64 from Nat.mod_lt _ (by omega)]
    sym => kstep 0; tactic =>
    split
    · sym => kstep 0; tactic =>
      exact tst_spec t ra _ n M g pp i pi w x _ _ Q _ ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14,
        hfx.r15⟩ hrdi hrsi hr8 hr9 hr10 hr11 hrbx hrbp hr12 hd rfl hY hF
    · sym => kstep 0; tactic =>
      exact tst_spec t ra _ n M g pp i pi w x _ _ Q _ ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14,
        hfx.r15⟩ hrdi hrsi hr8 hr9 hr10 hr11 hrbx hrbp hr12 hd rfl hY hF

set_option maxHeartbeats 2000000 in
/-- `xor %rax, %r12; mov %rbp, %rax; shl $6, %rax; add $63, %rax; sub %rcx, %rax;
movslq (%rsi,%rax,4), %rcx` (25..30), then `pgp_spec`. -/
theorem idx_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n) (i pi w : Nat) (x m1 : BitVec 64) (b : Nat)
    (hpi : pi < n) (hw : w < M) (hb64 : b < 64) (hq : 64 * w + b < n)
    (Q : MachineState → Prop) (s : MachineData) (hfx : Fix t ra (IRest R n M g gw pp perm) s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 i)
    (hr11 : s.regs.r11.toBitVec = cellAddr 8 g (M * i))
    (hrbx : s.regs.rbx.toBitVec = cellAddr 8 g (M * pi))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 w) (hr12 : s.regs.r12.toBitVec = x)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (63 - b)) (hrax : s.regs.rax.toBitVec = m1)
    (hY : Hid <| (gw (M * pi + perm[64 * w + b]! / 64) &&& bit perm[64 * w + b]! != 0#64) = true →
      ∀ s', MapB t ra (IRest R n M g gw pp perm) n M g pp i pi w (x ^^^ m1) s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 19⟩)
    (hF : Hid <| (gw (M * pi + perm[64 * w + b]! / 64) &&& bit perm[64 * w + b]! != 0#64) = false →
      ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) :
    Eventually (step1 iaProg.toExecutable) Q ⟨s, iaProg.toExecutable.addrOf 25⟩ := by
  have hM : M < 2 ^ 26 := by unfold Bnd at hb; omega
  have hn31 : n < 2 ^ 31 := by unfold Bnd at hb; omega
  have hpq : perm[64 * w + b]! < n := hperm _ hq
  obtain ⟨Fp, hp⟩ := ld_p hfx.mem hq
  sym =>
  kstep 3
  tactic =>
  rename_i vx _ cnt
  have hvx : vx = x ^^^ m1 := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hr12, hrax]
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value vx cnt; subst hvx hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [show (6 : Nat) < 64 from by decide, show ((6 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hp ?_
    kaddr
    rw [hrsi]
    refine (addr_val _ _ _ _ ?_).symm
    simp only [shr0_bv, hrbp, hrcx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_zero]
    omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  exact pgp_spec t ra R n M g gw pp perm hb i pi w (x ^^^ m1) perm[64 * w + b]! hpi hpq Q _
    ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩ hrdi hrsi hr8 hr9 hr10 hr11 hrbx hrbp rfl
    (sx_nat (by omega)) hY hF

set_option maxHeartbeats 2000000 in
/-- `bsr %r12, %rcx; mov $1, %eax; shl %cl, %rax` (22..24), then `idx_spec`. -/
theorem bsr_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n) (i pi w : Nat) (x : BitVec 64)
    (hpi : pi < n) (hw : w < M) (hx : x ≠ 0#64) (hq : 64 * w + x.clz.toNat < n)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapB t ra (IRest R n M g gw pp perm) n M g pp i pi w x s)
    (hY : Hid <| (gw (M * pi + perm[64 * w + x.clz.toNat]! / 64) &&&
        bit perm[64 * w + x.clz.toNat]! != 0#64) = true →
      ∀ s', MapB t ra (IRest R n M g gw pp perm) n M g pp i pi w
        (x ^^^ (1#64 <<< (63 - x.clz.toNat))) s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 19⟩)
    (hF : Hid <| (gw (M * pi + perm[64 * w + x.clz.toNat]! / 64) &&&
        bit perm[64 * w + x.clz.toNat]! != 0#64) = false →
      ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) :
    Eventually (step1 iaProg.toExecutable) Q ⟨s, iaProg.toExecutable.addrOf 22⟩ := by
  obtain ⟨hfx, hrdi, hrsi, hr8, hr9, hr10, hr11, hrbx, hrbp, hr12⟩ := hs
  have hb64 := clz_toNat_lt hx
  sym =>
  kstep 1
  tactic =>
  rename_i vf zf s1
  have hx0 : (x == 0) = false := by simpa using hx
  have hs1 : s1 = { s with regs := { s.regs with rcx := { toBitVec := 63#64 - x.clz } } } := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hr12, hx0, Bool.false_eq_true,
      ↓reduceIte]
  clear_value s1; subst hs1
  have hc : (63#64 - x.clz) = BitVec.ofNat 64 (63 - x.clz.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [bsr_toNat hx, BitVec.toNat_ofNat]; omega
  simp only [hc]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 63 - x.clz.toNat := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  clear_value cnt; subst hcnt
  have hfx' : Fix t ra (IRest R n M g gw pp perm) s := hfx
  have hq' : 64 * w + x.clz.toNat < n := hq
  by_cases h0 : 63 - x.clz.toNat = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact idx_spec t ra R n M g gw pp perm hb hperm i pi w x (1#64 <<< (63 - x.clz.toNat))
      x.clz.toNat hpi hw hb64 hq' Q _ ⟨hfx'.rsp, hfx'.df, hfx'.mem, hfx'.r13, hfx'.r14, hfx'.r15⟩
      hrdi hrsi hr8 hr9 hr10 hr11 hrbx hrbp hr12 (by rw [h0]) (by rw [h0]; rfl) hY hF
  · have h1 : (63 - x.clz.toNat == 0) = false := by simp [h0]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, show 63 - x.clz.toNat < 64 by omega]
    sym => kstep 0; tactic =>
    split
    · sym => kstep 0; tactic =>
      exact idx_spec t ra R n M g gw pp perm hb hperm i pi w x (1#64 <<< (63 - x.clz.toNat))
        x.clz.toNat hpi hw hb64 hq' Q _ ⟨hfx'.rsp, hfx'.df, hfx'.mem, hfx'.r13, hfx'.r14, hfx'.r15⟩
        hrdi hrsi hr8 hr9 hr10 hr11 hrbx hrbp hr12 rfl rfl hY hF
    · sym => kstep 0; tactic =>
      exact idx_spec t ra R n M g gw pp perm hb hperm i pi w x (1#64 <<< (63 - x.clz.toNat))
        x.clz.toNat hpi hw hb64 hq' Q _ ⟨hfx'.rsp, hfx'.df, hfx'.mem, hfx'.r13, hfx'.r14, hfx'.r15⟩
        hrdi hrsi hr8 hr9 hr10 hr11 hrbx hrbp hr12 rfl rfl hY hF

end

end Track3.Isautom
