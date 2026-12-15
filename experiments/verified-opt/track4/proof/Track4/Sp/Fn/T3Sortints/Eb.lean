import Track4.Sp.Fn.T3Sortints.Ew

/-!
# `t3s_sortints`: the bit loop (60..69) (any layout)

The lowest set bit `b` of `r9 = word` (`LB word b`) is `popcnt (word ^ (word - 1)) - 1`.
* `b_pre` (60..65): `leaq -1(%r9), %rcx; movq %r9, %r10; xorq %rcx, %r10; popcntq %r10, %r10;
  addq %rsi, %r10`, to `SC` at 66 (`r10 = base + 64 d + b`, `rcx = word - 1`);
* `b_post` (66..69): `movl %r10d, (%rdi,%r11,4); addq $1, %r11; andq %rcx, %r9; jne .Lsi_b`,
  to `SB (c := b + 1)` at 60 or `SX` at 70.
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

/-- Before the store (66): `r10 = base + 64 d + b`, `rcx = word - 1`. -/
structure SC (P : Par) (base W : Nat) (B : Nat → BitVec 64) (d i c : Nat) (word : BitVec 64)
    (b : Nat) (Bv xv : Nat → Int) (s : MachineData) : Prop where
  fix : Fix P s
  mem : s.dmem =⋆ Body P Bv xv
  words : ∀ j, j < W → Bv j = (B j).toInt
  wr : Wr P base W B i xv
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 base
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 d
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 i
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 W
  rsi : s.regs.rsi.toBitVec + 1#64 = BitVec.ofNat 64 (base + 64 * d)
  r9 : s.regs.r9.toBitVec = word
  rcx : s.regs.rcx.toBitVec = word - 1#64
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (base + (64 * d + b))
  dw : d < W
  c64 : c ≤ 64
  hw : ∀ r < 64, word.getLsbD r = (decide (c ≤ r) && (B d).getLsbD r)
  hi : i = (offs B (64 * d + c)).length
  lb : LB word b

/-- The bit loop's pure step: the new length, the written value and its bound, the new word. -/
theorem bit_facts (P : Par) (hB : Base P) {base W : Nat} (hW : Win P base W) {B : Nat → BitVec 64}
    (hF : Final P base W B) {d i c b : Nat} {word : BitVec 64} (hdw : d < W)
    (hw : ∀ r < 64, word.getLsbD r = (decide (c ≤ r) && (B d).getLsbD r))
    (hi : i = (offs B (64 * d + c)).length) (hL : LB word b) :
    i + 1 = (offs B (64 * d + (b + 1))).length ∧ i < P.len ∧
    (offs B (64 * W))[i]! = 64 * d + b ∧ base + (64 * d + b) < 2 ^ 31 ∧
    ∀ r < 64, (word &&& (word - 1#64)).getLsbD r = (decide (b + 1 ≤ r) && (B d).getLsbD r) := by
  obtain ⟨hcb, he⟩ := bit_step B d c b word hw hL.b64 hL.set hL.low
  have hin : ∀ v ∈ xs P, base ≤ v ∧ v < base + 64 * W := by
    intro v hv
    simp only [xs, List.mem_map, List.mem_range] at hv
    obtain ⟨q, hq, rfl⟩ := hv; exact hW.inw q hq
  have hlenW := offs_length (xs P) base W B hF.nd hin hF.rep
  have hxl : (xs P).length = P.len := by simp [xs]
  have hb := hL.b64
  have hle : 64 * d + (b + 1) ≤ 64 * W := by omega
  have hmono := offs_len_mono B hle
  have hi1 : i + 1 = (offs B (64 * d + (b + 1))).length := by
    rw [hi, he, List.length_append]; simp
  have hget : (offs B (64 * W))[i]! = 64 * d + b := by
    rw [offs_getElem_prefix B hle (by omega), he, hi]; simp
  have hmem : 64 * d + b ∈ offs B (64 * W) := by
    rw [mem_offs]
    refine ⟨by omega, ?_⟩
    rw [show (64 * d + b) / 64 = d by omega, show (64 * d + b) % 64 = b by omega]
    have := hw b hb; rw [hL.set] at this
    exact (Bool.and_eq_true_iff.1 this.symm).2
  refine ⟨hi1, by omega, hget, off_val P hB hF hmem, fun r hr => ?_⟩
  rw [hL.cl r hr, hw r hr]
  by_cases h : b < r
  · simp [h, show c ≤ r by omega, show b + 1 ≤ r by omega]
  · simp [h, show ¬ b + 1 ≤ r by omega]

/-- **Every access of the readout is in bounds**: the bitmap word read (`d`) is one of the 64
words of the frame, the array write (`start + i`) is inside `X` (indeed inside the segment), and
the written value fits the `int` store. -/
theorem readout_in_bounds (P : Par) (hB : Base P) {base W : Nat} (hW : Win P base W)
    {B : Nat → BitVec 64} (hF : Final P base W B) {d i c b : Nat} {word : BitVec 64} (hdw : d < W)
    (hw : ∀ r < 64, word.getLsbD r = (decide (c ≤ r) && (B d).getLsbD r))
    (hi : i = (offs B (64 * d + c)).length) (hL : LB word b) :
    d < 64 ∧ i < P.len ∧ P.start + i < P.X.size ∧ base + (64 * d + b) < 2 ^ 31 := by
  obtain ⟨-, hil, -, hv, -⟩ := bit_facts P hB hW hF hdw hw hi hL
  have := hW.w64; have := hB.hb
  exact ⟨by omega, hil, by omega, hv⟩

theorem addm1 (w : BitVec 64) : w + BitVec.ofInt 64 (Int64.toInt (-1)) = w - 1#64 := by
  rw [show BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 from rfl, BitVec.sub_eq_add_neg]

theorem add_rsi {x : BitVec 64} {n : Nat} (b : Nat) (h : x + 1#64 = BitVec.ofNat 64 n) :
    BitVec.ofNat 64 (b + 1) + x = BitVec.ofNat 64 (n + b) := by
  rw [BitVec.ofNat_add n b, ← h, BitVec.ofNat_add b 1]
  ac_rfl

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 4000000 in
theorem b_pre (P : Par) (base W : Nat) (B : Nat → BitVec 64) (d i c : Nat) (word : BitVec 64)
    (b : Nat) (hL : LB word b) (Bv xv : Nat → Int) (s : MachineData)
    (hs : SB P base W B d i c word Bv xv s) (Q : MachineState → Prop)
    (K : Hid <| ∀ s', SC P base W B d i c word b Bv xv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 66⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 60⟩ := by
  obtain ⟨hfx, hm, hwords, hwr, hrax, hrdx, hr11, hr8, hrsi, hr9, hdw, hc64, hw, hi⟩ := hs
  sym =>
  kstep 0
  kstep 1
  tactic =>
  generalize hA : BitVec.setWidth 64 _ = A
  have eA : A = word - 1#64 := by
    rw [← hA]
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq,
      ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, hr9, addm1]
  clear hA
  sym =>
  kstep 1
  kstep 1
  tactic =>
  rename_i vx afx
  have hvx : vx = word ^^^ A := by
    simp (config := { zetaDelta := true }) only [hr9, Track3.Isautom.shr0_bv]
  clear_value vx; try clear_value afx
  sym =>
  kstep 1
  tactic =>
  rename_i vp zp
  have hvp : vp = BitVec.ofNat 64 (b + 1) := by
    simp (config := { zetaDelta := true }) only [hvx, eA, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hL.pc]
  clear_value vp; try clear_value zp
  sym =>
  kstep 1
  tactic =>
  rename_i va sa
  have hva : va = BitVec.ofNat 64 (base + (64 * d + b)) := by
    simp (config := { zetaDelta := true }) only [hvp, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofNat_toNat_bv, ofNat_toNat_u64]
    rw [BitVec.add_comm, add_rsi b hrsi, Nat.add_assoc]
  clear_value va; try clear_value sa
  exact K.out _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
    hfx.r15⟩, hm, hwords, hwr, hrax, hrdx, hr11, hr8, hrsi, hr9, eA, hva, hdw, hc64, hw, hi, hL⟩

set_option maxHeartbeats 4000000 in
theorem b_post (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (hF : Final P base W B) (d i c : Nat) (word : BitVec 64) (b : Nat) (Bv xv : Nat → Int)
    (s : MachineData) (hs : SC P base W B d i c word b Bv xv s) (Q : MachineState → Prop)
    (K1 : Hid <| word &&& (word - 1#64) ≠ 0#64 → ∀ s',
      SB P base W B d (i + 1) (b + 1) (word &&& (word - 1#64)) Bv
        (Track4.upd xv (P.start + i) ((base + (64 * d + b) : Nat) : Int)) s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 60⟩)
    (K2 : Hid <| i + 1 = (offs B (64 * (d + 1))).length → ∀ s', SX P base W B d (i + 1) Bv
        (Track4.upd xv (P.start + i) ((base + (64 * d + b) : Nat) : Int)) s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 70⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 66⟩ := by
  obtain ⟨hfx, hm, hwords, hwr, hrax, hrdx, hr11, hr8, hrsi, hr9, hrcx, hr10, hdw, hc64, hw, hi,
    hL⟩ := hs
  obtain ⟨hi1, hil, hget, hv31, hw'⟩ := bit_facts P hB hW hF hdw hw hi hL
  have hb := hB.hb
  obtain ⟨F0, h0⟩ := ld_x hm (i := P.start + i) (by omega)
  have hrdi : s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start) := by
    rw [hfx.rdi]; exact hB.hrdi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hrdi, hr11, idx_addr]; exact (x_addr _ _ _).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P Bv (Track4.upd xv (P.start + i) ((base + (64 * d + b) : Nat) : Int)) := by
    have hr10n : s.regs.r10.toNat = base + (64 * d + b) := by
      rw [show s.regs.r10.toNat = s.regs.r10.toBitVec.toNat from rfl, hr10, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hv : (BitVec.ofNat 32 (base + (64 * d + b))).toInt = ((base + (64 * d + b) : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_ofNat]
      rw [if_pos (by omega)]; omega
    rw [← hdm, hr10n, hv]
    refine store_eq' (st_x hm (by omega) _) ?_
    kaddr
    rw [hrdi, hr11, idx_addr]; exact x_addr _ _ _
  clear hdm
  have hwr' : Wr P base W B (i + 1) (Track4.upd xv (P.start + i) ((base + (64 * d + b) : Nat) : Int)) := by
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · simp only [Track4.upd]; rw [if_neg (by omega)]; exact hwr.out q hq
    · by_cases hqi : q = i
      · subst hqi; simp only [Track4.upd, if_true]; rw [hget]
      · simp only [Track4.upd]; rw [if_neg (by omega)]; exact hwr.seg q (by omega)
  sym =>
  kstep 1
  tactic =>
  rename_i vi st2
  have hvi : vi = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [hr11, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact inc64 i
  clear_value vi st2
  subst hvi
  sym =>
  kstep 1
  tactic =>
  rename_i vx afx
  have hvx : vx = word &&& (word - 1#64) := by
    simp (config := { zetaDelta := true }) only [hr9, hrcx, Track3.Isautom.shr0_bv]
  clear_value vx; subst hvx
  sym =>
  kstep 1
  tactic =>
  by_cases hz : word &&& (word - 1#64) = 0#64
  · have hzf : (word &&& (word - 1#64) == BitVec.zero 64) = true := by rw [hz]; rfl
    simp only [hzf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine K2.out ?_ _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hm1, hwords, hwr', hrax, hrdx, rfl, hr8, hrsi, hdw⟩
    rw [hi1, word_done B d (b + 1) _ (by have := hL.b64; omega) hw' hz]
  · have hzf : (word &&& (word - 1#64) == BitVec.zero 64) = false := by
      simpa [BitVec.zero] using hz
    simp only [hzf, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K1.out hz _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hm1, hwords, hwr', hrax, hrdx, rfl, hr8, hrsi, rfl, hdw,
      by have := hL.b64; omega, hw', hi1⟩

end

end Track3.SpSortints
