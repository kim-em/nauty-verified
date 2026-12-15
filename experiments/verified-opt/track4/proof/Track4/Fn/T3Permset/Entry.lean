import Track4.Fn.T3Permset.Frame

/-!
# `t3_permset`: the entry and `EMPTYSET(set2, m)` (indices 0..12) (Tier A)
-/

namespace Track3.Permset

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr words arrInt)
open Track4.Fn (ofNat_toNat_shr0' ofNat_toNat_bv)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

section
variable [WellFormedLayout pmProg]

set_option maxHeartbeats 2000000 in
/-- `test %edx, %edx; jle .Lpm_old` (not taken: `m > 0`); `movslq %edx, %r9; lea (%rsi,%r9,8),
%r8; mov %rsi, %rdx`. -/
theorem entry_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 : Nat → BitVec 64) (vs2 : Nat → Int) (perm : Array Nat) (M n : Nat)
    (Q : MachineState → Prop) (hfx : Fx t R ra p1 p2 pp w1 vs2 perm M n t)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (hM : 0 < M)
    (hM2 : M < 33554432)
    (hk : ∀ s, Fx t R ra p1 p2 pp w1 vs2 perm M n s → s.regs.rdi = t.regs.rdi →
      s.regs.rcx = t.regs.rcx → s.regs.r9.toBitVec = BitVec.ofNat 64 M →
      s.regs.r8.toBitVec = p2 + BitVec.ofNat 64 (8 * M) → s.regs.rdx.toBitVec = p2 →
      Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 5⟩) :
    Eventually (step1 pmProg.toExecutable) Q ⟨t, pmProg.toExecutable.addrOf 0⟩ := by
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 M := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self]
    rw [Nat.shiftRight_zero, BitVec.ofNat_toNat, hrdx]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 32 M == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hs : (BitVec.ofNat 32 M).msb = false := Track4.Fn.msb_ofNat32 (by omega)
  simp only [hz, hs]
  sym => kstep 1; tactic =>
  simp only [Track4.Fn.ite_False']
  sym => kstep 3; tactic =>
  have h9 : BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.rdx.toNat) = BitVec.ofNat 64 M := by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hrdx]
    exact Track4.signExtend_ofNat32' (by omega)
  refine hk _ (hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl h9 ?_ hfx.rsi
  kaddr
  rw [h9, hfx.rsi]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul]
  rw [Nat.mul_comm]

omit [WellFormedLayout pmProg] in
/-- The carry of `cmp b, a` (`a - b`): `a < b`, unsigned. -/
theorem cf_lt (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_sub]; omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub]; omega

/-- A label takes no space: its address is the next directive's. -/
theorem label_addr (k : Nat) (l : String) (h : pmProg[k]? = some (.label l)) :
    pmProg.toExecutable.addrOf k = pmProg.toExecutable.addrOf (k + 1) := by
  have hc : pmProg.toExecutable.program[k]? = some ⟨.label l, 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, h, Option.map_some]
    congr
    simp only [Kraken.Layout.size, h]
  rw [Kraken.Executable.addrOf_succ _ hc]
  simp

set_option maxHeartbeats 2000000 in
/-- One step of `.Lpm_zero`: `movq $0, (%rdx); add $8, %rdx; cmp %r8, %rdx; jb .Lpm_zero`. -/
theorem zero_step (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 : Nat → BitVec 64) (vs2 : Nat → Int) (perm : Array Nat) (M n : Nat) (j : Nat)
    (Q : MachineState → Prop) (s : MachineData) (hfx : Fx t R ra p1 p2 pp w1 vs2 perm M n s)
    (hj : j < M) (hp2 : p2.toNat + 8 * M < 2 ^ 64)
    (hrdx : s.regs.rdx.toBitVec = p2 + BitVec.ofNat 64 (8 * j))
    (hr8 : s.regs.r8.toBitVec = p2 + BitVec.ofNat 64 (8 * M))
    (hmore : j + 1 < M → ∀ s', Fx t R ra p1 p2 pp w1 (Track4.upd vs2 j 0) perm M n s' →
      s'.regs.rdi = s.regs.rdi → s'.regs.rcx = s.regs.rcx → s'.regs.r9 = s.regs.r9 →
      s'.regs.r8 = s.regs.r8 → s'.regs.rdx.toBitVec = p2 + BitVec.ofNat 64 (8 * (j + 1)) →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 5⟩)
    (hdone : j + 1 = M → ∀ s', Fx t R ra p1 p2 pp w1 (Track4.upd vs2 j 0) perm M n s' →
      s'.regs.rdi = s.regs.rdi → s'.regs.rcx = s.regs.rcx → s'.regs.r9 = s.regs.r9 →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 10⟩) :
    Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 5⟩ := by
  have hsp := p2_split hfx.mem
  obtain ⟨F, hF⟩ := CellsAt.load hsp hj
  rw [label_addr 5 "L40a90e" (by decide)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hF ?_
    kaddr
    rw [hrdx, cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [hrdx, show p2 + BitVec.ofNat 64 (8 * j) = cellAddr 8 p2 j from rfl]
  have hm1 := p2_join (CellsAt.store hsp hj 0)
  generalize Mem.storeInt s.dmem (cellAddr 8 p2 j) 8 0 = dm1 at hm1 ⊢
  sym => kstep 2; tactic =>
  rename_i vd _ vc st
  have hvd : vd = p2 + BitVec.ofNat 64 (8 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrdx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hcf : st.cf = decide (j + 1 < M) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hvd, hr8]
    rw [cf_lt]
    apply decide_eq_decide.2
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := 8 * (j + 1)) (by omega), Nat.mod_eq_of_lt (a := 8 * M) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  clear_value st vc vd
  subst hvd
  have hfx1 : Fx t R ra p1 p2 pp w1 (Track4.upd vs2 j 0) perm M n
      { s with dmem := dm1 } := ⟨hfx.rsp, hfx.df, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
        hfx.r15, hfx.rom, hfx.rsi, hm1⟩
  sym => kstep 1; tactic =>
  by_cases hj1 : j + 1 < M
  · simp only [hcf, hj1, decide_true, ↓reduceIte]
    exact hmore hj1 _ (hfx1.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl rfl
  · simp only [hcf, hj1, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact hdone (by omega) _ (hfx1.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl

/-- `.Lpm_zero`, by induction on the cells left: `set2`'s `m` cells become `0`. -/
theorem zero_loop (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (Q : MachineState → Prop)
    (hp2 : p2.toNat + 8 * M < 2 ^ 64)
    (hk : ∀ vs2 s, Fx t R ra p1 p2 pp w1 vs2 perm M n s → (∀ i < M, vs2 i = 0) →
      s.regs.rdi = t.regs.rdi → s.regs.rcx = t.regs.rcx →
      s.regs.r9.toBitVec = BitVec.ofNat 64 M →
      Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 10⟩) :
    ∀ d j vs2 s, M - j = d → j < M → Fx t R ra p1 p2 pp w1 vs2 perm M n s →
      (∀ i < j, vs2 i = 0) → s.regs.rdx.toBitVec = p2 + BitVec.ofNat 64 (8 * j) →
      s.regs.r8.toBitVec = p2 + BitVec.ofNat 64 (8 * M) →
      s.regs.rdi = t.regs.rdi → s.regs.rcx = t.regs.rcx →
      s.regs.r9.toBitVec = BitVec.ofNat 64 M →
      Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 5⟩ := by
  intro d
  induction d with
  | zero => intro j _ _ h hj; omega
  | succ d ih =>
  intro j vs2 s hd hj hfx hz hrdx hr8 hrdi hrcx hr9
  have hz' : ∀ i < j + 1, Track4.upd vs2 j 0 i = 0 := by
    intro i hi
    by_cases e : i = j
    · simp [Track4.upd, e]
    · simp only [Track4.upd, e, ↓reduceIte]; exact hz i (by omega)
  refine zero_step t R ra p1 p2 pp w1 vs2 perm M n j Q s hfx hj hp2 hrdx hr8
    (fun hj1 s' hfx' e1 e2 e3 e4 hrdx' => ih (j + 1) _ s' (by omega) hj1 hfx' hz' hrdx'
      (e4 ▸ hr8) (e1.trans hrdi) (e2.trans hrcx) (e3 ▸ hr9))
    (fun hj1 s' hfx' e1 e2 e3 => hk _ s' hfx' (fun i hi => hz' i (by omega))
      (e1.trans hrdi) (e2.trans hrcx) (e3 ▸ hr9))

omit [WellFormedLayout pmProg] in
theorem Fx.congr {t : MachineData} {R : Mem 64 → Prop} {ra : Int64} {p1 p2 pp : BitVec 64}
    {w1 : Nat → BitVec 64} {vs2 vs2' : Nat → Int} {perm : Array Nat} {M n : Nat}
    {s : MachineData} (h : Fx t R ra p1 p2 pp w1 vs2 perm M n s)
    (he : ∀ i < M, vs2 i = vs2' i) : Fx t R ra p1 p2 pp w1 vs2' perm M n s := by
  refine ⟨h.rsp, h.df, h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15, h.rom, h.rsi, ?_⟩
  have e : CellsAt 8 p2 vs2 M = CellsAt 8 p2 vs2' M := CellsAt.congr he
  have hm := h.mem
  unfold RestV at hm ⊢
  rw [e] at hm; exact hm

end

/-- In the word loop, at word `wi` of `m`: `set2`'s words `w2`, `rdi = set1 + m`,
`r9 = wi - m`, `r11 = perm + 64 wi`. -/
structure WL (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n wi : Nat) (s : MachineData) : Prop where
  fx : Fx t R ra p1 p2 pp w1 (words w2) perm M n s
  rdi : s.regs.rdi.toBitVec = p1 + BitVec.ofNat 64 (8 * M)
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 wi - BitVec.ofNat 64 M
  r11 : s.regs.r11.toBitVec = pp + BitVec.ofNat 64 (256 * wi)

section
variable [WellFormedLayout pmProg]

set_option maxHeartbeats 2000000 in
/-- `lea (%rdi,%r9,8), %rdi; neg %r9; mov %rcx, %r11`: into the word loop at `wi = 0`. -/
theorem setup_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (Q : MachineState → Prop)
    (s : MachineData) (hfx : Fx t R ra p1 p2 pp w1 (words w2) perm M n s)
    (hrdi : s.regs.rdi.toBitVec = p1) (hrcx : s.regs.rcx.toBitVec = pp)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M)
    (hk : ∀ s', WL t R ra p1 p2 pp w1 w2 perm M n 0 s' →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 13⟩) :
    Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 10⟩ := by
  sym => kstep 3; tactic =>
  rename_i vn _
  have hvn : vn = BitVec.ofNat 64 0 - BitVec.ofNat 64 M := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hr9]
    bv_omega
  clear_value vn; subst hvn
  refine hk _ ⟨hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, rfl, ?_⟩
  rotate_left
  · show s.regs.rcx.toBitVec = _
    rw [hrcx]; simp
  kaddr
  rw [hrdi, hr9]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul]
  rw [Nat.mul_comm]

end

end Track3.Permset
