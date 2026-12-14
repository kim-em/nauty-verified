import Track4.Sp.Fn.T3Sortints.Ew

/-!
# `t3s_sortints`: the bit loop (60..68) (any layout)

* `b_store` (60..65): `bsrq %r9, %rcx; leaq (%rsi,%rcx), %r10; subq $1, %r11;
  movl %r10d, (%rdi,%r11,4); movl $1, %r10d`, to `SC … 1` at 66;
* `b_shl` (66): `shlq %cl, %r10`, to `SC … (1 << b)` at 67;
* `b_next` (67..68): `xorq %r10, %r9; jnz .Lsi_b`, to `SB` at 60 or `SX` at 69.
-/

namespace Track3.SpSortints

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr arrInt)
open Track4.SparseDispatch (sortD)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
open Track4.Fn (ofNat32_toNat ofNat_toNat_u64 ofInt_toInt_mul ofInt_zero64 ofNat_toNat_bv ofInt_disp_zero)

/-- After the store (66, `t = 1`) and after the shift (67, `t = 1 << b`); `xv` is the array with
the new value, at index `i - 1`. -/
structure SC (P : Par) (base W : Nat) (B : Nat → BitVec 64) (d i c : Nat) (word t : BitVec 64)
    (Bv xv : Nat → Int) (s : MachineData) : Prop where
  fix : Fix P s
  mem : s.dmem =⋆ Body P Bv xv
  words : ∀ j, j < W → Bv j = (B j).toInt
  wr : Wr P base W B (i - 1) xv
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 base
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 d
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 (i - 1)
  rsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (base + 64 * (d - 1))
  r9 : s.regs.r9.toBitVec = word
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (63 - word.clz.toNat)
  r10 : s.regs.r10.toBitVec = t
  d1 : 1 ≤ d
  dw : d ≤ W
  c64 : c ≤ 64
  hw : ∀ r < 64, word.getLsbD r = (decide (r < c) && (B (d - 1)).getLsbD r)
  hi : i = (offs B (64 * (d - 1) + c)).length
  nz : word ≠ 0#64

/-- The bit loop's pure step: `b` the top bit, the new length and the written value. -/
theorem bit_facts (P : Par) (hB : Base P) {base W : Nat} (hW : Win P base W) {B : Nat → BitVec 64}
    (hF : Final P base W B) {d i c : Nat} {word : BitVec 64} (hd1 : 1 ≤ d) (hdw : d ≤ W)
    (hc : c ≤ 64) (hw : ∀ r < 64, word.getLsbD r = (decide (r < c) && (B (d - 1)).getLsbD r))
    (hi : i = (offs B (64 * (d - 1) + c)).length) (hnz : word ≠ 0#64) :
    63 - word.clz.toNat < c ∧
    offs B (64 * (d - 1) + c) = offs B (64 * (d - 1) + (63 - word.clz.toNat)) ++
      [64 * (d - 1) + (63 - word.clz.toNat)] ∧
    1 ≤ i ∧ i ≤ P.len ∧
    (offs B (64 * W))[i - 1]! = 64 * (d - 1) + (63 - word.clz.toNat) ∧
    base + (64 * (d - 1) + (63 - word.clz.toNat)) < 2 ^ 31 := by
  have hl := Track3.Isautom.clz_toNat_lt hnz
  obtain ⟨hset, htop⟩ := top_bit hnz
  obtain ⟨hbc, he⟩ := offs_bit B (d - 1) c _ word hc hw (by omega) hset htop
  have hin : ∀ v ∈ xs P, base ≤ v ∧ v < base + 64 * W := by
    intro v hv
    simp only [xs, List.mem_map, List.mem_range] at hv
    obtain ⟨q, hq, rfl⟩ := hv; exact hW.inw q hq
  have hlenW := offs_length (xs P) base W B hF.nd hin hF.rep
  have hxl : (xs P).length = P.len := by simp [xs]
  have hle : 64 * (d - 1) + c ≤ 64 * W := by omega
  have hmono := offs_len_mono B hle
  have hi1 : 1 ≤ i := by rw [hi, he, List.length_append]; simp
  have hget : (offs B (64 * W))[i - 1]! = 64 * (d - 1) + (63 - word.clz.toNat) := by
    rw [offs_getElem_prefix B hle (by omega), he]
    have : i - 1 = (offs B (64 * (d - 1) + (63 - word.clz.toNat))).length := by
      rw [hi, he, List.length_append]; simp
    rw [this]; simp
  have hmem : 64 * (d - 1) + (63 - word.clz.toNat) ∈ offs B (64 * W) := by
    rw [mem_offs]
    refine ⟨by omega, ?_⟩
    rw [show (64 * (d - 1) + (63 - word.clz.toNat)) / 64 = d - 1 by omega,
      show (64 * (d - 1) + (63 - word.clz.toNat)) % 64 = 63 - word.clz.toNat by omega]
    have := hw (63 - word.clz.toNat) (by omega); rw [hset] at this
    exact (Bool.and_eq_true_iff.1 this.symm).2
  exact ⟨hbc, he, hi1, by omega, hget, off_val P hB hF hmem⟩

theorem lea1 (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b * BitVec.ofInt 64 ((1 : Nat) : Int) = BitVec.ofNat 64 (a + b) := by
  rw [idx_addr, Nat.one_mul, ← BitVec.ofNat_add]

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 2000000 in
theorem b_store (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (hF : Final P base W B) (d i c : Nat) (word : BitVec 64) (Bv xv : Nat → Int) (s : MachineData)
    (hs : SB P base W B d i c word Bv xv s) (hnz : word ≠ 0#64) (Q : MachineState → Prop)
    (K : Hid <| ∀ s', SC P base W B d i c word 1#64 Bv
      (Track4.upd xv (P.start + (i - 1)) ((base + (64 * (d - 1) + (63 - word.clz.toNat)) : Nat) : Int)) s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 66⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 60⟩ := by
  obtain ⟨hfx, hm, hwords, hwr, hrax, hrdx, hr11, hrsi, hr9, hd1, hdw, hc64, hw, hi⟩ := hs
  obtain ⟨hbc, he, hi1, hil, hget, hv31⟩ := bit_facts P hB hW hF hd1 hdw hc64 hw hi hnz
  have hl := Track3.Isautom.clz_toNat_lt hnz
  have hb := hB.hb
  obtain ⟨F0, h0⟩ := ld_x hm (i := P.start + (i - 1)) (by omega)
  sym =>
  kstep 1
  tactic =>
  rename_i vf zf s1
  have hx0 : (word == 0) = false := by simpa using hnz
  have hs1 : s1 = { s with regs := { s.regs with rcx := { toBitVec := 63#64 - word.clz } } } := by
    simp (config := { zetaDelta := true }) only [Track3.Isautom.shr0_bv, hr9, hx0,
      Bool.false_eq_true, ↓reduceIte]
  clear_value s1; subst hs1
  have hc : (63#64 - word.clz) = BitVec.ofNat 64 (63 - word.clz.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [Track3.Isautom.bsr_toNat hnz, BitVec.toNat_ofNat]; omega
  simp only [hc]
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq,
    ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, hrsi]
  rw [lea1]
  sym =>
  kstep 1
  tactic =>
  rename_i vi st2
  have hvi : vi = BitVec.ofNat 64 (i - 1) := by
    simp (config := { zetaDelta := true }) only [hr11, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := hB.hl
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i - 1 < 2 ^ 64 by omega),
      show 2 ^ 64 - 1 % 2 ^ 64 + i = (i - 1) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i - 1 < 2 ^ 64 by omega)]
  clear_value vi st2
  subst hvi
  have hrdi : s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start) := by
    rw [hfx.rdi]; exact hB.hrdi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hrdi, idx_addr]; exact (x_addr _ _ _).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P Bv (Track4.upd xv (P.start + (i - 1))
      ((base + (64 * (d - 1) + (63 - word.clz.toNat)) : Nat) : Int)) := by
    rw [← hdm, val32 (by omega), ← Nat.add_assoc]
    refine store_eq' (st_x hm (by omega) _) ?_
    kaddr
    rw [hrdi, idx_addr]; exact x_addr _ _ _
  clear hdm
  have hwr' : Wr P base W B (i - 1) (Track4.upd xv (P.start + (i - 1))
      ((base + (64 * (d - 1) + (63 - word.clz.toNat)) : Nat) : Int)) := by
    refine ⟨fun q hq => ?_, fun q h1 h2 => ?_⟩
    · simp only [Track4.upd]; rw [if_neg (by omega)]; exact hwr.out q hq
    · by_cases hq : q = i - 1
      · subst hq; simp only [Track4.upd, if_true]; rw [hget]
      · simp only [Track4.upd]; rw [if_neg (by omega)]; exact hwr.seg q (by omega) h2
  sym =>
  kstep 1
  tactic =>
  exact K.out _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
    hfx.r15⟩, hm1, hwords, hwr', hrax, hrdx, rfl, hrsi, hr9, rfl, by simp, hd1, hdw, hc64, hw, hi, hnz⟩

set_option maxHeartbeats 2000000 in
theorem b_shl (P : Par) (base W : Nat) (B : Nat → BitVec 64) (d i c : Nat) (word : BitVec 64)
    (Bv xv : Nat → Int) (s : MachineData) (hs : SC P base W B d i c word 1#64 Bv xv s)
    (Q : MachineState → Prop)
    (K : Hid <| ∀ s', SC P base W B d i c word (1#64 <<< (63 - word.clz.toNat)) Bv xv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 67⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 66⟩ := by
  obtain ⟨hfx, hm, hwords, hwr, hrax, hrdx, hr11, hrsi, hr9, hrcx, hr10, hd1, hdw, hc64, hw, hi,
    hnz⟩ := hs
  have hl := Track3.Isautom.clz_toNat_lt hnz
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 63 - word.clz.toNat := by
    simp (config := { zetaDelta := true }) only [hrcx, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  clear_value cnt; subst hcnt
  by_cases h0 : 63 - word.clz.toNat = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
        hfx.r15⟩, hm, hwords, hwr, hrax, hrdx, hr11, hrsi, hr9, hrcx, by rw [hr10, h0]; rfl, hd1, hdw, hc64, hw, hi, hnz⟩
  · have h1 : (63 - word.clz.toNat == 0) = false := by simp [h0]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, show 63 - word.clz.toNat < 64 by omega]
    sym => kstep 0; tactic =>
    split
    · sym => kstep 0; tactic =>
      exact K.out _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
        hfx.r15⟩, hm, hwords, hwr, hrax, hrdx, hr11, hrsi, hr9, hrcx, by rw [hr10], hd1, hdw, hc64, hw, hi, hnz⟩
    · sym => kstep 0; tactic =>
      exact K.out _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
        hfx.r15⟩, hm, hwords, hwr, hrax, hrdx, hr11, hrsi, hr9, hrcx, by rw [hr10], hd1, hdw, hc64, hw, hi, hnz⟩

set_option maxHeartbeats 2000000 in
theorem b_next (P : Par) (base W : Nat) (B : Nat → BitVec 64) (d i c : Nat) (word : BitVec 64)
    (Bv xv : Nat → Int) (s : MachineData)
    (hs : SC P base W B d i c word (1#64 <<< (63 - word.clz.toNat)) Bv xv s)
    (Q : MachineState → Prop)
    (K1 : Hid <| word ^^^ (1#64 <<< (63 - word.clz.toNat)) ≠ 0#64 → ∀ s',
      SB P base W B d (i - 1) (63 - word.clz.toNat) (word ^^^ (1#64 <<< (63 - word.clz.toNat)))
        Bv xv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 60⟩)
    (K2 : Hid <| i - 1 = (offs B (64 * (d - 1))).length → ∀ s', SX P base W B d (i - 1) Bv xv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 69⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 67⟩ := by
  obtain ⟨hfx, hm, hwords, hwr, hrax, hrdx, hr11, hrsi, hr9, hrcx, hr10, hd1, hdw, hc64, hw, hi,
    hnz⟩ := hs
  have hl := Track3.Isautom.clz_toNat_lt hnz
  obtain ⟨hset, htop⟩ := top_bit hnz
  obtain ⟨hbc, he⟩ := offs_bit B (d - 1) c _ word hc64 hw (by omega) hset htop
  have hw' := word_clear B (d - 1) c _ word hw (by omega) hset htop
  have hi' : i - 1 = (offs B (64 * (d - 1) + (63 - word.clz.toNat))).length := by
    rw [hi, he, List.length_append]; simp
  sym =>
  kstep 1
  tactic =>
  rename_i vx afx
  have hvx : vx = word ^^^ (1#64 <<< (63 - word.clz.toNat)) := by
    simp (config := { zetaDelta := true }) only [hr9, hr10, Track3.Isautom.shr0_bv]
  clear_value vx; subst hvx
  sym =>
  kstep 1
  tactic =>
  by_cases hz : word ^^^ (1#64 <<< (63 - word.clz.toNat)) = 0#64
  · have hzf : (word ^^^ (1#64 <<< (63 - word.clz.toNat)) == BitVec.zero 64) = true := by
      rw [hz]; rfl
    simp only [hzf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine K2.out ?_ _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hm, hwords, hwr, hrax, hrdx, hr11, hd1, hdw⟩
    rw [hi', offs_gap]
    intro o h1 h2
    have := hw' (o % 64) (Nat.mod_lt _ (by omega))
    rw [hz] at this
    rw [show o / 64 = d - 1 by omega]
    have hlt : o % 64 < 63 - word.clz.toNat := by omega
    simpa [hlt] using this.symm
  · have hzf : (word ^^^ (1#64 <<< (63 - word.clz.toNat)) == BitVec.zero 64) = false := by
      simpa [BitVec.zero] using hz
    simp only [hzf, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K1.out hz _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hm, hwords, hwr, hrax, hrdx, hr11, hrsi, rfl, hd1, hdw, by omega, hw', hi'⟩

end

end Track3.SpSortints
