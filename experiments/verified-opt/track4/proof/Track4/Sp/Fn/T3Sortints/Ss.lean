import Track4.Sp.Fn.T3Sortints.Zs

/-!
# `t3s_sortints`: the set loop's load and test (38..47) (any layout)

* `s_load` (38..44): `movl (%rdi,%r11,4), %ecx; subq %rax, %rcx; movq %rcx, %rdx; shrq $6, %rdx;
  movl $1, %r9d; shlq %cl, %r9`, to `SL` at 45 (`rdx = w`, `r9 = 1 << r`, `v - base = 64 w + r`);
* `s_lea` (45): `leaq -512(%rsp,%rdx,8), %rcx`, to `ST` at 46 (`rcx` = the word's address);
* `s_test` (46..47): `testq %r9, (%rcx); jne .Lsi_old`, to `SOld` at 73, or `ST` at 48 with the
  bit clear. The update (48..52) is `s_or` in `So.lean`.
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

/-- At 45, after the offset's split into word and bit. -/
structure SL (P : Par) (base W : Nat) (B : Nat → BitVec 64) (i : Nat) (Bv : Nat → Int)
    (s : MachineData) : Prop extends SS P base W B i Bv s where
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 ((x P i - base) / 64)
  r9 : s.regs.r9.toBitVec = 1#64 <<< ((x P i - base) % 64)

/-- At 46, after `leaq -512(%rsp,%rdx,8), %rcx`: `rcx` is the word's address. -/
structure ST (P : Par) (base W : Nat) (B : Nat → BitVec 64) (i : Nat) (Bv : Nat → Int)
    (s : MachineData) : Prop extends SL P base W B i Bv s where
  rcx : s.regs.rcx.toBitVec = cellAddr 8 (P.r - 512#64) ((x P i - base) / 64)

theorem xs_take_succ (P : Par) {i : Nat} (hi : i < P.len) :
    (xs P).take (i + 1) = (xs P).take i ++ [x P i] := by
  have hl : i < (xs P).length := by simp [xs, hi]
  rw [List.take_succ, List.getElem?_eq_getElem hl]
  simp [xs]

theorem nodup_snoc {l : List Nat} {v : Nat} (h : l.Nodup) (hv : v ∉ l) : (l ++ [v]).Nodup := by
  rw [List.nodup_append]
  refine ⟨h, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
  intro a ha b hb
  simp at hb; subst hb; intro e; subst e; exact hv ha

theorem xs_take_len (P : Par) : (xs P).take P.len = xs P := by
  apply List.take_of_length_le; simp [xs]

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 2000000 in
theorem s_load (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (i : Nat) (Bv : Nat → Int) (s : MachineData) (hs : SS P base W B i Bv s)
    (Q : MachineState → Prop)
    (K : Hid <| ∀ s', SL P base W B i Bv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 45⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 38⟩ := by
  obtain ⟨hfx, hrsi, hm, hwords, hrep, hnd, hr8, hr11, hrax, hr10, hil⟩ := hs
  have hxi : P.X[P.start + i]! < 2 ^ 31 := hB.hx i hil
  have hwin := hW.inw i hil
  simp only [x] at hwin
  obtain ⟨F0, h0⟩ := ld_x hm (i := P.start + i) (by have := hB.hb; omega)
  have hrdi : s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start) := by
    rw [hfx.rdi]; exact hB.hrdi
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hrdi, hr11, idx_addr]; exact (x_addr _ _ _).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [show arrInt P.X (P.start + i) = ((P.X[P.start + i]! : Nat) : Int) from rfl,
    zx_nat (show P.X[P.start + i]! < 2 ^ 32 by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i vo st1
  have hvo : vo = BitVec.ofNat 64 (P.X[P.start + i]! - base) := by
    apply BitVec.eq_of_toNat_eq
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  clear_value vo st1
  subst hvo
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
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsh : (BitVec.ofNat 64 (P.X[P.start + i]! - base)).ushiftRight 6 =
      BitVec.ofNat 64 ((P.X[P.start + i]! - base) / 64) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  simp only [hsh]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = (P.X[P.start + i]! - base) % 64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  clear_value cnt; subst hcnt
  by_cases h0 : (P.X[P.start + i]! - base) % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
        hfx.r15⟩, hrsi, hm, hwords, hrep, hnd, hr8, hr11, hrax, hr10, hil⟩, rfl, by simp only [x, h0]; rfl⟩
  · have h1 : ((P.X[P.start + i]! - base) % 64 == 0) = false := by simp [h0]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, show (P.X[P.start + i]! - base) % 64 < 64 by omega]
    sym => kstep 0; tactic =>
    split
    · sym => kstep 0; tactic =>
      exact K.out _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
        hfx.r15⟩, hrsi, hm, hwords, hrep, hnd, hr8, hr11, hrax, hr10, hil⟩, rfl, rfl⟩
    · sym => kstep 0; tactic =>
      exact K.out _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
        hfx.r15⟩, hrsi, hm, hwords, hrep, hnd, hr8, hr11, hrax, hr10, hil⟩, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
theorem s_lea (P : Par) (base W : Nat) (B : Nat → BitVec 64)
    (i : Nat) (Bv : Nat → Int) (s : MachineData) (hs : SL P base W B i Bv s)
    (Q : MachineState → Prop)
    (K : Hid <| ∀ s', ST P base W B i Bv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 46⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 45⟩ := by
  obtain ⟨⟨hfx, hrsi, hm, hwords, hrep, hnd, hr8, hr11, hrax, hr10, hil⟩, hrdx, hr9⟩ := hs
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq,
    ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, hfx.rsp,
    hrdx, w_addr]
  exact K.out _ ⟨⟨⟨⟨rfl, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
    hfx.r15⟩, hrsi, hm, hwords, hrep, hnd, hr8, hr11, hrax, hr10, hil⟩, hrdx, hr9⟩, rfl⟩

set_option maxHeartbeats 2000000 in
theorem s_test (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (i : Nat) (Bv : Nat → Int) (s : MachineData) (hs : ST P base W B i Bv s)
    (Q : MachineState → Prop)
    (K0 : Hid <| ∀ s', SOld P s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 73⟩)
    (K1 : Hid <| (B ((x P i - base) / 64)).getLsbD ((x P i - base) % 64) = false → ∀ s',
      ST P base W B i Bv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 48⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 46⟩ := by
  obtain ⟨⟨⟨hfx, hrsi, hm, hwords, hrep, hnd, hr8, hr11, hrax, hr10, hil⟩, hrdx, hr9⟩, hrcx⟩ := hs
  have hwin := hW.inw i hil
  have hwW : (x P i - base) / 64 < W := by
    have := Nat.div_add_mod (x P i - base) 64; omega
  have hw64 : (x P i - base) / 64 < 64 := by have := hW.w64; omega
  have hr64 : (x P i - base) % 64 < 64 := Nat.mod_lt _ (by omega)
  obtain ⟨F0, h0⟩ := ld_w hm hw64
  have hBw : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Bv ((x P i - base) / 64)))) =
      B ((x P i - base) / 64) := by
    rw [hwords _ hwW]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hrcx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro af
  simp only [hBw, hr9]
  generalize hbw : B ((P.X[P.start + i]! - base) / 64) &&& 1#64 <<< ((P.X[P.start + i]! - base) % 64) = bw
  by_cases hz : bw = 0#64
  · have hbit := (and_shl_eq_zero _ hr64).1 (hbw.trans hz)
    have hzf : (bw == BitVec.zero 64) = true := by rw [hz]; rfl
    sym =>
    kstep 1
    tactic =>
    simp only [hzf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K1.out hbit _ ⟨⟨⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hrsi, hm, hwords, hrep, hnd, hr8, hr11, hrax, hr10, hil⟩, hrdx, hr9⟩, hrcx⟩
  · have hzf : (bw == BitVec.zero 64) = false := by simpa [BitVec.zero] using hz
    sym =>
    kstep 1
    tactic =>
    simp only [hzf, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K0.out _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hrsi, ⟨Bv, hm⟩⟩

end
end Track3.SpSortints
