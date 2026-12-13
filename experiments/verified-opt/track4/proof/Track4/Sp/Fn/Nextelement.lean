import Track4.Sp.Fn.NextelementProg
import Track4.Sparse.Program
import NautyVerified.Proofs.Nextelement.Spec
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `nextelement`

`nextelement(set1, m, pos)` returns the least element `> pos` of the set held in the `m`
64-bit words at `set1` (bit 0 of the set is the most significant bit of word 0), or `-1`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn

open NautyVerified.Proofs.Nextelement Track4.Sparse Track4.Dense

/-! ## Bit-vector facts -/

@[simp] theorem ofNat_toNat_shr0 {n : Nat} (x : BitVec n) (k : Nat) :
    BitVec.ofNat k (x.toNat >>> 0) = x.setWidth k := by
  rw [Nat.shiftRight_zero, BitVec.ofNat_toNat]

theorem toInt_of_toNat_lt {x : BitVec 32} (h : x.toNat < 2^31) : x.toInt = x.toNat :=
  BitVec.toInt_eq_toNat_of_lt (by omega)

theorem xor63 : ∀ k < 64, (63#64 - BitVec.ofNat 64 k) ^^^ 63#64 = BitVec.ofNat 64 k := by decide

theorem xor63' (c : BitVec 64) (hc : c.toNat < 64) : (63#64 - c) ^^^ 63#64 = c := by
  have := xor63 c.toNat hc; simpa using this

/-- `bsr` computes `63 - clz`, so `63 - bsr x` (here: `clz x`) is the leading-bit index. -/
theorem leadBit_clz (x : BitVec 64) (hx : x ≠ 0#64) : LeadBit x x.clz.toNat := by
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hx
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have h3 : x.clz.toNat < 64 := (BitVec.clz_lt_iff_ne_zero (x := x)).2 hx
  exact lead_of_bounds x _ h3 (by simpa using h1) h2

theorem clz_lt (x : BitVec 64) (hx : x ≠ 0#64) : x.clz.toNat < 64 :=
  (BitVec.clz_lt_iff_ne_zero (x := x)).2 hx

/-- The value `add %edi, %eax` leaves after `bsr; xor $63`. -/
theorem tail_value (c a : BitVec 64) (b : Nat) (hc : c.toNat < 64)
    (hb : (a.setWidth 32).toNat = b) (hb' : b + 64 < 2^31) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (((63#64 - c) ^^^ 63#64).setWidth 32 + a.setWidth 32))).toInt
      = b + c.toNat := by
  rw [xor63' c hc]
  have hlt : (c.setWidth 32 + a.setWidth 32).toNat = c.toNat + b := by
    rw [BitVec.toNat_add, hb, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, toInt_of_toNat_lt (by omega),
    hlt]
  omega

theorem ite_True' {α : Sort _} {h : Decidable True} (a b : α) : @ite α True h a b = a :=
  match h with | isTrue _ => rfl | isFalse h => (h trivial).elim

theorem ite_False' {α : Sort _} {h : Decidable False} (a b : α) : @ite α False h a b = b :=
  match h with | isFalse _ => rfl | isTrue h => h.elim

theorem xor63_32 : ∀ k < 64,
    (BitVec.setWidth 32 (63#64 - BitVec.ofNat 64 k) ^^^ 63#32) = BitVec.ofNat 32 k := by decide

/-- The value `bsr %rax, %rax; xor $63, %eax` leaves in `eax`. -/
theorem single_value (c : BitVec 64) (hc : c.toNat < 64) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (63#64 - c) ^^^ 63#32))).toInt
      = c.toNat := by
  have := xor63_32 c.toNat hc
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rw [this, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq,
    toInt_of_toNat_lt (by simp; omega)]
  simp; omega

theorem M_bits : ∀ i < 32, (4294967232 : Nat).testBit i = decide (6 ≤ i) := by decide

theorem and_ffc0 (q : Nat) (hq : q < 2^31) :
    ((BitVec.ofNat 32 q) &&& 4294967232#32).toNat = 64 * (q / 64) := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 64 * (q / 64) = (q >>> 6) <<< 6 by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; simp [Nat.mul_comm]]
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 32
  · rw [M_bits i hi]
    by_cases h6 : 6 ≤ i
    · rw [show 6 + (i - 6) = i by omega]; simp [h6]
    · simp [h6]
  · rw [Nat.testBit_lt_two_pow (show q < 2^i from Nat.lt_of_lt_of_le hq
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [show 6 + (i - 6) = i by omega, Nat.testBit_lt_two_pow (show q < 2^i from Nat.lt_of_lt_of_le hq
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

/-! ## The array of words -/

/-- The `n` words `ws 0, …, ws (n-1)` at `a`, 8-byte little-endian. -/
def WordsAt (a : BitVec 64) (ws : Nat → BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => WordsAt a ws n ⋆ Eq ((Int.toBytes 8 (ws n).toInt).At (a + BitVec.ofNat 64 (8 * n)))

/-- Word `i` of the array, with the rest as a frame. -/
theorem WordsAt.extract (a : BitVec 64) (ws : Nat → BitVec 64) :
    ∀ (n i : Nat), i < n → ∃ F, WordsAt a ws n =
      Eq ((Int.toBytes 8 (ws i).toInt).At (a + BitVec.ofNat 64 (8 * i))) ⋆ F
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    by_cases hi : i = n
    · subst hi; exact ⟨WordsAt a ws i, sep_comm _ _⟩
    · obtain ⟨F, hF⟩ := WordsAt.extract a ws n i (by omega)
      exact ⟨F ⋆ _, by rw [WordsAt, hF, sep_assoc]⟩

/-! ## Block specifications -/

/-- What every block preserves: the stack pointer, the direction flag, the callee-saved
registers and memory. -/
abbrev Frame (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.df = false ∧ SavedRegs t s ∧ s.dmem = t.dmem

/-- The final state: returned to `ra` under the SysV convention, with the specified result in
`eax` and memory unchanged. -/
def Done (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (ws : Nat → BitVec 64) (m : Nat)
    (pos : Int) (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 0 R ra t st.data ∧
  NextSpec ws m pos (st.data.regs.rax.toBitVec.setWidth 32).toInt ∧ st.data.dmem = t.dmem

/-- `Good` at word `j` from "nothing in `(pos, 64 j)`". -/
theorem good_of_below {ws : Nat → BitVec 64} {m : Nat} {pos : Int} {j : Nat}
    (hp : pos < 64 * (j : Int)) (h : ∀ v : Nat, pos < v → v < 64 * j → ¬ InSet ws m v) :
    Good ws m pos j (ws j) := by
  refine ⟨by omega, fun i _ => ?_, h⟩
  have : decide (pos < ((64 * j + i : Nat) : Int)) = true := decide_eq_true (by push_cast; omega)
  rw [this, Bool.and_true]

theorem word_mem {t s : MachineData} {R : Mem 64 → Prop} {ra : Int64} {p : BitVec 64}
    {ws : Nat → BitVec 64} {m : Nat}
    (hcall : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (WordsAt p ws m ⋆ R)))
    (hdm : s.dmem = t.dmem) {i : Nat} (hi : i < m) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 (ws i).toInt).At (p + BitVec.ofNat 64 (8 * i))) ⋆ F := by
  obtain ⟨F, hF⟩ := WordsAt.extract p ws m i hi
  rw [hF] at hcall
  refine ⟨RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ (F ⋆ R)), ?_⟩
  rw [hdm]; ecancel

theorem idx_addr (j : Nat) (hj : j < 2^60) :
    BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * 8) = BitVec.ofNat 64 (8 * j) := by
  have h1 : (BitVec.ofNat 64 j).toInt = (j : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp [Nat.mod_eq_of_lt (show j < 2^64 by omega)]; omega
  rw [h1, show (j : Int) * 8 = ((8 * j : Nat) : Int) by push_cast; exact Int.mul_comm _ _]
  exact BitVec.ofInt_natCast _ _

theorem setWidth32_ofNat (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

theorem msb_ofNat32 {j : Nat} (hj : j < 2^31) : (BitVec.ofNat 32 j).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega

theorem signExtend_ofNat32 {j : Nat} (hj : j < 2^31) :
    (BitVec.ofNat 32 j).signExtend 64 = BitVec.ofNat 64 j := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (msb_ofNat32 hj)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ofNat32_toNat (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

/-- The shift count of `shr %cl`: `cl` masked to six bits. -/
theorem count_eq (x : BitVec 64) : (BitVec.ofNat 8 (x.toNat >>> 0)).toNat &&& 63 = x.toNat % 64 := by
  rw [Nat.shiftRight_zero, BitVec.toNat_ofNat, show (63 : Nat) = 2^6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem rcx_toNat {x : BitVec 64} {q : Nat} (hx : x = (BitVec.ofInt 32 (q : Int)).setWidth 64)
    (hq : q < 2^31) : x.toNat = q := by
  rw [hx, BitVec.ofInt_natCast, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem sar_val {q : Nat} (hq : q < 2^31) :
    (BitVec.ofNat 32 q).sshiftRight 6 = BitVec.ofNat 32 (q / 64) := by
  rw [BitVec.sshiftRight_eq_of_msb_false (msb_ofNat32 hq)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem word_val (w : BitVec 64) : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 w.toInt)) = w :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl w

section Blocks
variable [WellFormedLayout nextelementProg]

section
variable {t : MachineData} {R : Mem 64 → Prop} {ra : Int64} {ws : Nat → BitVec 64} {m : Nat}
  {pos : Int}
  (hcall : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ R))
include hcall

/-- The three `ret`s. -/
theorem ret_spec (k : Nat) (hk : k = 34 ∨ k = 55 ∨ k = 59) (s : MachineData) (hf : Frame t s)
    (hspec : NextSpec ws m pos (s.regs.rax.toBitVec.setWidth 32).toInt) :
    Eventually (step1 nextelementProg.toExecutable) (Done t R ra ws m pos)
      ⟨s, nextelementProg.toExecutable.addrOf k⟩ := by
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  have hm : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ R) := by rw [hdmem, hrsp]; exact hcall
  rcases hk with rfl | rfl | rfl <;>
  · sym =>
    kstep
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, hsaved, ?_⟩, hspec, hdmem⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · exact hdmem ▸ Owned.intro hcall (Int.toBytes_length _ _)

/-- `L405988: mov $-1, %eax; ret`. -/
theorem none_spec (s : MachineData) (hf : Frame t s) (hspec : NextSpec ws m pos (-1)) :
    Eventually (step1 nextelementProg.toExecutable) (Done t R ra ws m pos)
      ⟨s, nextelementProg.toExecutable.addrOf 57⟩ := by
  sym => kstep 1; tactic =>
  refine ret_spec hcall 59 (by simp) _ ?_ ?_
  · obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
    simp (config := { zetaDelta := true }) [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · simp (config := { zetaDelta := true })
    exact hspec

/-- `L40593e: bsr %rdi, %rdi; xor $63, %rdi; add %edi, %eax; ret`, with `eax = b`. -/
theorem tail_spec (s : MachineData) (hf : Frame t s) (hx : s.regs.rdi.toBitVec ≠ 0#64) (b : Nat)
    (hb : (s.regs.rax.toBitVec.setWidth 32).toNat = b) (hb' : b + 64 < 2^31)
    (hspec : ∀ r, LeadBit s.regs.rdi.toBitVec r → NextSpec ws m pos ((b + r : Nat) : Int)) :
    Eventually (step1 nextelementProg.toExecutable) (Done t R ra ws m pos)
      ⟨s, nextelementProg.toExecutable.addrOf 30⟩ := by
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  sym => kstep 3; tactic =>
  rename_i _ zf s1 x1 _ v st
  have hzf : zf = false := by simp (config := { zetaDelta := true }) [hx]
  have hc := clz_lt _ hx
  clear_value zf
  subst hzf
  refine ret_spec hcall 34 (by simp) _ ?_ ?_
  · simp (config := { zetaDelta := true }) [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · have := hspec _ (leadBit_clz _ hx)
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      Bool.false_eq_true, ite_false]
    rw [tail_value _ _ b hc hb hb']
    exact_mod_cast this

end

section
variable {t : MachineData} {R : Mem 64 → Prop} {ra : Int64} {p : BitVec 64} {ws : Nat → BitVec 64}
  {m : Nat} {pos : Int}
  (hcall : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
    (Reserve 0 t.regs.rsp.toBitVec ⋆ (WordsAt p ws m ⋆ R)))
  (hM : 64 * m < 2^31)
include hcall hM

/-- The scan loop, entered at `L405930` with `rdx = j`. -/
theorem loop_spec : ∀ (d j : Nat) (s : MachineData), m - j = d → Frame t s →
    s.regs.r8.toBitVec = p → s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m →
    s.regs.rdx.toBitVec = BitVec.ofNat 64 j → j < m → pos < 64 * (j : Int) →
    (∀ v : Nat, pos < v → v < 64 * j → ¬ InSet ws m v) →
    Eventually (step1 nextelementProg.toExecutable) (Done t (WordsAt p ws m ⋆ R) ra ws m pos)
      ⟨s, nextelementProg.toExecutable.addrOf 24⟩ := by
  intro d
  induction d with
  | zero => intro j s hd _ _ _ _ hjm; omega
  | succ d ih =>
  intro j s hd hf hr8 hrsi hrdx hjm hp hnone
  have hp' : pos < 64 * ((j + 1 : Nat) : Int) := by push_cast; omega
  obtain ⟨F, hF⟩ := word_mem hcall hf.2.2.2 hjm
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size]
    rw [hr8, hrdx, idx_addr j (by omega)]; exact hF
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  rename_i x _
  have hx : x = ws j := by simp (config := { zetaDelta := true }) [word_val]
  clear_value x
  subst hx
  by_cases hz : ws j = 0#64
  · have hc : (ws j == BitVec.zero 64) = true := by simp [hz, BitVec.zero]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; kstep 3; tactic =>
    rename_i x1 _ v _
    have hx1 : x1 = BitVec.ofNat 64 (j + 1) := by
      simp only [x1, ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx]; bv_omega
    have hv : v = BitVec.ofNat 32 m - BitVec.ofNat 32 (j + 1) := by
      simp only [v, ofNat_toNat_shr0, BitVec.setWidth_eq, hx1, hrsi, setWidth32_ofNat]
    have hg : Good ws m pos j 0 := by
      have := good_of_below (ws := ws) (m := m) hp hnone; rwa [hz] at this
    have hnone' := good_zero hg
    clear_value v x1
    subst hv hx1
    obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
    by_cases hm1 : j + 1 = m
    · have hc : (BitVec.ofNat 32 m - BitVec.ofNat 32 (j + 1) == BitVec.zero 32) = true := by
        rw [hm1, BitVec.sub_self]; rfl
      simp only [hc, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine none_spec hcall _ ?_ (spec_none fun v h1 h2 => hnone' v h1 (by omega))
      simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · have hc : (BitVec.ofNat 32 m - BitVec.ofNat 32 (j + 1) == BitVec.zero 32) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
        intro h
        have := congrArg BitVec.toNat h
        simp [BitVec.toNat_sub] at this
        omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine ih (j + 1) _ (by omega) ?_ ?_ ?_ ?_ (by omega) ?_ hnone'
      · simp [hrsp, hdf, hdmem, hsaved]
      · simpa using hr8
      · simpa using hrsi
      · simp
      · exact hp'
  · have hc : (ws j == BitVec.zero 64) = false := by simpa [BitVec.zero] using hz
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i _ cnt
    have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
    clear_value cnt; subst hcnt
    sym => kstep 0; tactic =>
    simp only [ite_False', ite_True']
    sym => kstep 0; tactic =>
    obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
    refine tail_spec hcall _ ?_ ?_ (64 * j) ?_ (by omega) ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simpa only [word_val] using hz
    · simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      rw [Nat.shiftLeft_eq]
      have : s.regs.rdx.toNat = j := by
        rw [← UInt64.toNat_toBitVec, hrdx, BitVec.toNat_ofNat]; omega
      rw [this]; omega
    · intro r hl
      rw [word_val] at hl
      exact spec_found (good_of_below hp hnone) hjm hl

/-- `L405920: movslq %edx, %rdx; jmp L405930`, entering the loop at word `j`. -/
theorem enter_spec (j : Nat) (s : MachineData) (hf : Frame t s)
    (hr8 : s.regs.r8.toBitVec = p) (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 j) (hjm : j < m)
    (hp : pos < 64 * (j : Int)) (hnone : ∀ v : Nat, pos < v → v < 64 * j → ¬ InSet ws m v) :
    Eventually (step1 nextelementProg.toExecutable) (Done t (WordsAt p ws m ⋆ R) ra ws m pos)
      ⟨s, nextelementProg.toExecutable.addrOf 16⟩ := by
  sym => kstep 2; tactic =>
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  refine loop_spec hcall hM _ j _ rfl ?_ (by simpa using hr8) (by simpa using hrsi) ?_ hjm hp hnone
  · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · simp only [ofNat32_toNat, hrdx]
    exact signExtend_ofNat32 (by omega)

omit hM in
/-- `L405977` (the `m = 1` case): `test %rax, %rax; je L405988; bsr %rax, %rax;
xor $63, %eax; ret`, with `rax` the masked word 0. -/
theorem single_tail_spec (hm1 : m = 1) (s : MachineData) (hf : Frame t s)
    (hg : Good ws m pos 0 s.regs.rax.toBitVec) :
    Eventually (step1 nextelementProg.toExecutable) (Done t (WordsAt p ws m ⋆ R) ra ws m pos)
      ⟨s, nextelementProg.toExecutable.addrOf 50⟩ := by
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  sym => kstep 2; tactic =>
  rename_i x _
  have hx : x = s.regs.rax.toBitVec := by simp (config := { zetaDelta := true })
  clear_value x; subst hx
  by_cases hz : s.regs.rax.toBitVec = 0#64
  · have hc : (s.regs.rax.toBitVec == BitVec.zero 64) = true := by simp [hz, BitVec.zero]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine none_spec hcall _ ?_ (spec_none fun v h1 h2 => good_zero (hz ▸ hg) v h1 (by omega))
    simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · have hc : (s.regs.rax.toBitVec == BitVec.zero 64) = false := by simpa [BitVec.zero] using hz
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; kstep 2; tactic =>
    rename_i _ zf s1 v _
    have hzf : zf = false := by simp (config := { zetaDelta := true }) [hz]
    have hcl := clz_lt _ hz
    clear_value zf
    subst hzf
    refine ret_spec hcall 55 (by simp) _ ?_ ?_
    · simp (config := { zetaDelta := true }) [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · have := spec_found hg (by omega) (leadBit_clz _ hz)
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        Bool.false_eq_true, ite_false]
      rw [single_value _ hcl]
      simpa using this

omit hM in
/-- `and %rdx, %rax` in the `m = 1`, `pos ≥ 0` case. -/
theorem single_and_spec (hm1 : m = 1) (q : Nat) (hq : q < 64) (s : MachineData) (hf : Frame t s)
    (hrax : s.regs.rax.toBitVec = ws 0)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofInt 64 9223372036854775807 >>> q) :
    Eventually (step1 nextelementProg.toExecutable)
      (Done t (WordsAt p ws m ⋆ R) ra ws m (q : Int))
      ⟨s, nextelementProg.toExecutable.addrOf 49⟩ := by
  sym => kstep 1; tactic =>
  refine single_tail_spec hcall hm1 _ ?_ ?_
  · obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
    simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · have := good_start (ws := ws) (n := m) q
    rw [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq] at this
    simpa (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax, hrdx]
      using this

/-- `L405960`, the `m = 1` case: load word 0, and mask it unless `pos < 0`. -/
theorem single_spec (hm1 : m = 1) (s : MachineData) (hf : Frame t s)
    (hrdi : s.regs.rdi.toBitVec = p)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 pos)
    (hrcx : s.regs.rcx.toBitVec = (BitVec.ofInt 32 pos).setWidth 64)
    (hpos : -1 ≤ pos) (hpos' : pos < 64 * m) :
    Eventually (step1 nextelementProg.toExecutable) (Done t (WordsAt p ws m ⋆ R) ra ws m pos)
      ⟨s, nextelementProg.toExecutable.addrOf 43⟩ := by
  obtain ⟨F, hF⟩ := word_mem hcall hf.2.2.2 (i := 0) (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero, ← hrdi] at hF
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size]
    exact hF
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofInt 32 pos := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx,
      BitVec.and_self]
  clear_value v; subst hv
  have hw := word_val (ws 0)
  by_cases hneg : pos < 0
  · have hp1 : pos = -1 := by omega
    have hsf : (BitVec.ofInt 32 pos).msb = true := by rw [hp1]; rfl
    simp only [hsf]
    sym => kstep 1; tactic =>
    simp only [ite_True']
    sym => kstep 0; tactic =>
    refine single_tail_spec hcall hm1 _ ?_ ?_
    · obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
      simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simp only [hw, hp1]; exact good_start_neg
  · obtain ⟨q, rfl⟩ : ∃ q : Nat, pos = q := ⟨pos.toNat, by omega⟩
    have hq : q < 64 := by subst hm1; exact_mod_cast hpos'
    have hsf : (BitVec.ofInt 32 (q : Int)).msb = false := by
      rw [BitVec.ofInt_natCast]; exact msb_ofNat32 (by omega)
    simp only [hsf]
    sym => kstep 1; tactic =>
    simp only [ite_False']
    sym => kstep 0; kstep 2; tactic =>
    rename_i cnt
    have hcnt : cnt = q := by
      simp (config := { zetaDelta := true }) only
      rw [count_eq, rcx_toNat hrcx (by omega)]; omega
    clear_value cnt; subst cnt
    have hw0 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ws 0).toInt)) = ws 0 := hw
    by_cases hq0 : q = 0
    · subst hq0
      simp only [beq_self_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine single_and_spec hcall hm1 0 (by omega) _ ?_ (by simpa using hw0) ?_
      · obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
        simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
      · simp
    · have hc : (q == 0) = false := by simpa using hq0
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hq]
      sym => kstep 0; tactic =>
      split <;> (sym => kstep 0; tactic =>
        refine single_and_spec hcall hm1 q hq _ ?_ (by simpa using hw0) ?_
        · obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
          simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
        · simp)

/-- `L405950`, `pos = -1` and `m ≠ 1`: test word 0, then either finish or scan from word 1. -/
theorem neg_spec (hm2 : 2 ≤ m) (s : MachineData) (hf : Frame t s)
    (hrdi : s.regs.rdi.toBitVec = p) (hr8 : s.regs.r8.toBitVec = p)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m) :
    Eventually (step1 nextelementProg.toExecutable) (Done t (WordsAt p ws m ⋆ R) ra ws m (-1))
      ⟨s, nextelementProg.toExecutable.addrOf 36⟩ := by
  obtain ⟨F, hF⟩ := word_mem hcall hf.2.2.2 (i := 0) (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero, ← hrdi] at hF
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size]
    exact hF
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i x _
  have hx : x = ws 0 := by simp (config := { zetaDelta := true }) [word_val]
  clear_value x
  subst hx
  by_cases hz : ws 0 = 0#64
  · have hc : (!(ws 0 == BitVec.zero 64)) = false := by simp [hz, BitVec.zero]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; kstep 2; tactic =>
    have hg : Good ws m (-1) 0 0 := by
      have := good_start_neg (ws := ws) (n := m); rwa [hz] at this
    refine enter_spec hcall hM 1 _ ?_ ?_ ?_ ?_ (by omega) (by omega)
      (fun v h1 h2 => good_zero hg v h1 (by omega))
    · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simpa using hr8
    · simpa using hrsi
    · simp
  · have hc : (!(ws 0 == BitVec.zero 64)) = true := by simpa [BitVec.zero] using hz
    simp only [hc, ↓reduceIte]
    sym => kstep 0; kstep 2; tactic =>
    refine tail_spec hcall _ ?_ ?_ 0 ?_ (by omega) ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simpa [word_val] using hz
    · simp (config := { zetaDelta := true })
    · intro r hl
      simp only [word_val] at hl
      simpa using spec_found (w := 0) good_start_neg (by omega) hl

/-- From `movslq %eax, %rdx` (`m ≠ 1`, `pos = q ≥ 0`): mask word `q / 64`, then either finish
or scan on. -/
theorem main_rest_spec (q : Nat) (hq : q < 64 * m) (s : MachineData) (hf : Frame t s)
    (hr8 : s.regs.r8.toBitVec = p) (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrcx : s.regs.rcx.toBitVec = (BitVec.ofInt 32 (q : Int)).setWidth 64)
    (hrax : s.regs.rax.toBitVec = (BitVec.ofNat 32 (q / 64)).setWidth 64)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 9223372036854775807 >>> (q % 64)) :
    Eventually (step1 nextelementProg.toExecutable)
      (Done t (WordsAt p ws m ⋆ R) ra ws m (q : Int))
      ⟨s, nextelementProg.toExecutable.addrOf 10⟩ := by
  have hwm : q / 64 < m := by omega
  obtain ⟨F, hF⟩ := word_mem hcall hf.2.2.2 hwm
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size]
    rw [ofNat32_toNat, hrax, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq,
      signExtend_ofNat32 (by omega), idx_addr _ (by omega), hr8]
    exact hF
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i x _
  have hg := good_start (ws := ws) (n := m) q
  have hx : x = ws (q / 64) &&& (BitVec.ofInt 64 9223372036854775807 >>> (q % 64)) := by
    simp (config := { zetaDelta := true }) only [hrdi,
      word_val]
    exact BitVec.and_comm _ _
  clear_value x; subst hx
  generalize ws (q / 64) &&& (BitVec.ofInt 64 9223372036854775807 >>> (q % 64)) = sv at hg ⊢
  by_cases hz : sv = 0#64
  · have hc : (!(sv == BitVec.zero 64)) = false := by simp [hz, BitVec.zero]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; kstep 3; tactic =>
    rename_i v _
    have hl : BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rax.toNat).toInt +
        BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (q / 64 + 1) := by
      have h1 : (BitVec.ofNat 64 s.regs.rax.toNat) = (BitVec.ofNat 32 (q / 64)).setWidth 64 := by
        rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq, hrax]
      rw [h1, BitVec.ofInt_toInt, show (Int64.toInt 1) = 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      omega
    have hv : v = BitVec.ofNat 32 m - BitVec.ofNat 32 (q / 64 + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrsi,
        BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), hl]
    have hnone := good_zero (hz ▸ hg)
    clear_value v; subst hv
    by_cases hm1 : q / 64 + 1 = m
    · have hc : (BitVec.ofNat 32 m - BitVec.ofNat 32 (q / 64 + 1) == BitVec.zero 32) = true := by
        rw [hm1, BitVec.sub_self]; rfl
      simp only [hc, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine none_spec hcall _ ?_ (spec_none fun v h1 h2 => hnone v h1 (by omega))
      simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · have hc : (BitVec.ofNat 32 m - BitVec.ofNat 32 (q / 64 + 1) == BitVec.zero 32) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        simp [BitVec.toNat_sub] at this
        omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      have hp' : (q : Int) < 64 * ((q / 64 + 1 : Nat) : Int) := by push_cast; omega
      refine enter_spec hcall hM (q / 64 + 1) _ ?_ (by simpa using hr8) (by simpa using hrsi) ?_
        (by omega) hp' hnone
      · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
      · simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq]
        simpa using hl
  · have hc : (!(sv == BitVec.zero 64)) = true := by simpa [BitVec.zero] using hz
    simp only [hc, ↓reduceIte]
    sym => kstep 0; kstep 3; tactic =>
    refine tail_spec hcall _ ?_ ?_ (64 * (q / 64)) ?_ (by omega) ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simpa (config := { zetaDelta := true }) using hz
    · simp (config := { zetaDelta := true }) only [ofNat32_toNat, BitVec.setWidth_eq, hrcx,
        ofNat_toNat_shr0, BitVec.ofInt_natCast]
      simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq]
      exact and_ffc0 q (by omega)
    · intro r hl
      exact spec_found hg hwm (by simpa (config := { zetaDelta := true }) using hl)

/-- `shr %cl, %rdi` (`m ≠ 1`, `pos = q ≥ 0`): the mask `BITMASK(q % 64)`. -/
theorem main_shr_spec (q : Nat) (hq : q < 64 * m) (s : MachineData) (hf : Frame t s)
    (hr8 : s.regs.r8.toBitVec = p) (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrcx : s.regs.rcx.toBitVec = (BitVec.ofInt 32 (q : Int)).setWidth 64)
    (hrax : s.regs.rax.toBitVec = (BitVec.ofNat 32 (q / 64)).setWidth 64)
    (hrdi : s.regs.rdi.toBitVec = 9223372036854775807#64) :
    Eventually (step1 nextelementProg.toExecutable)
      (Done t (WordsAt p ws m ⋆ R) ra ws m (q : Int))
      ⟨s, nextelementProg.toExecutable.addrOf 9⟩ := by
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = q % 64 := by
    simp (config := { zetaDelta := true }) only
    rw [count_eq, rcx_toNat hrcx (by omega)]
  clear_value cnt; subst hcnt
  by_cases h0 : q % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine main_rest_spec hcall hM q hq _ ?_ (by simpa using hr8) (by simpa using hrsi)
      (by simpa using hrcx) (by simpa using hrax) ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simp [hrdi, h0]
  · have hc : (q % 64 == 0) = false := by simpa using h0
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.mod_lt q (show 64 > 0 by omega)]
    sym => kstep 0; tactic =>
    split <;> (sym => kstep 0; tactic =>
      refine main_rest_spec hcall hM q hq _ ?_ (by simpa using hr8) (by simpa using hrsi)
        (by simpa using hrcx) (by simpa using hrax) ?_
      · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
      · simp [hrdi])

/-- `m ≠ 1`, `pos = q ≥ 0`: build the mask and the word index. -/
theorem main_spec (q : Nat) (hq : q < 64 * m) (s : MachineData) (hf : Frame t s)
    (hr8 : s.regs.r8.toBitVec = p) (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (q : Int))
    (hrcx : s.regs.rcx.toBitVec = (BitVec.ofInt 32 (q : Int)).setWidth 64) :
    Eventually (step1 nextelementProg.toExecutable)
      (Done t (WordsAt p ws m ⋆ R) ra ws m (q : Int))
      ⟨s, nextelementProg.toExecutable.addrOf 6⟩ := by
  sym => kstep 3; tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False']
  sym => kstep 0; tactic =>
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  refine main_shr_spec hcall hM q hq _ ?_ (by simpa using hr8) (by simpa using hrsi)
    (by simpa using hrcx) ?_ (by simp)
  · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · simp only [ofNat32_toNat, BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega),
      BitVec.setWidth_eq, hrdx, BitVec.ofInt_natCast]
    rw [sar_val (by omega)]

end




/-! ## The contract -/

end Blocks

/-- **Functional correctness of gcc's `nextelement`**, for any placement of the code. Called
under the SysV convention with `rdi` pointing at the `m` words `ws 0, …, ws (m-1)`, `esi = m` and
`edx = pos`, it returns to `ra` with the callee-saved registers, stack and memory intact, and
`eax` (as a signed 32-bit integer) is the least element `> pos` of the set, or `-1`. -/
theorem nextelement_spec [WellFormedLayout nextelementProg] (ws : Nat → BitVec 64) (m : Nat)
    (pos : Int) (p : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 0 (WordsAt p ws m ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = p)
    (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 pos)
    (hm : 1 ≤ m) (hM : 64 * m < 2 ^ 31) (hpos : -1 ≤ pos) (hpos' : pos < 64 * m) :
    Eventually (step1 nextelementProg.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0 (WordsAt p ws m ⋆ R) ra t st.data ∧
        NextSpec ws m pos (st.data.regs.rax.toBitVec.setWidth 32).toInt ∧ st.data.dmem = t.dmem)
      ⟨t, nextelementProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  have hf : Frame t t := ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  show Eventually _ (Done t (WordsAt p ws m ⋆ R) ra ws m pos) _
  -- `sym` unfolds `Nat.cast` to `NatCast.natCast` in the context, which `omega` cannot read.
  have hposN : ∀ q : Nat, pos = q → q < 64 * m := by intro q h; omega
  sym => kstep 4; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 m - 1#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrsi]
  clear_value v; subst hv
  by_cases hm1 : m = 1
  · have hc : (BitVec.ofNat 32 m - 1#32 == BitVec.zero 32) = true := by subst hm1; rfl
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine single_spec (p := p) hmem hM hm1 _ ?_ ?_ ?_ ?_ hpos hpos'
    · simp [Frame, SavedRegs, hdf]
    · simpa using hrdi
    · simpa using hrdx
    · simp [ofNat32_toNat, hrdx]
  · have hc : (BitVec.ofNat 32 m - 1#32 == BitVec.zero 32) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub] at this
      omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i v _
    have hv : v = BitVec.ofInt 32 pos := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx,
        BitVec.and_self]
    clear_value v; subst hv
    by_cases hneg : pos < 0
    · have hp1 : pos = -1 := by omega
      subst hp1
      have hsf : (BitVec.ofInt 32 (-1)).msb = true := rfl
      simp only [hsf]
      sym => kstep 1; tactic =>
      simp only [ite_True']
      sym => kstep 0; tactic =>
      refine neg_spec (p := p) hmem hM (by omega) _ ?_ (by simpa using hrdi) (by simpa using hrdi)
        (by simpa using hrsi)
      simp [Frame, SavedRegs, hdf]
    · obtain ⟨q, rfl⟩ : ∃ q : Nat, pos = q := ⟨pos.toNat, by omega⟩
      have hsf : (BitVec.ofInt 32 (q : Int)).msb = false := by
        rw [BitVec.ofInt_natCast]; exact msb_ofNat32 (by have := hposN q rfl; omega)
      simp only [hsf]
      sym => kstep 1; tactic =>
      simp only [ite_False']
      sym => kstep 0; tactic =>
      refine main_spec (p := p) hmem hM q (hposN q rfl) _ ?_ (by simpa using hrdi)
        (by simpa using hrsi) (by simpa using hrdx) ?_
      · simp [Frame, SavedRegs, hdf]
      · simp [ofNat32_toNat, hrdx]

/-- The decoded `nextelement` is the sparse ELF's chunk 27. -/
theorem chunk027_eq : chunk027 = nextelementProg := by decide

/-- `nextelement_spec` for any program equal to `nextelementProg`, under any layout. -/
theorem nextelement_spec_of_eq : ∀ (q : Program), q = nextelementProg → ∀ [WellFormedLayout q] (ws : Nat → BitVec 64) (m : Nat)
    (pos : Int) (p : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    SysV.Call 0 (WordsAt p ws m ⋆ R) ra t →
    t.regs.rdi.toBitVec = p →
    t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m →
    t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 pos →
    1 ≤ m → 64 * m < 2 ^ 31 → -1 ≤ pos → pos < 64 * m →
    Eventually (step1 q.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0 (WordsAt p ws m ⋆ R) ra t st.data ∧
        NextSpec ws m pos (st.data.regs.rax.toBitVec.setWidth 32).toInt ∧ st.data.dmem = t.dmem)
      ⟨t, q.toExecutable.addrOf 0⟩ := by
  intro q hq
  subst hq
  intro _ ws m pos p R ra t h1 h2 h3 h4 h5 h6 h7 h8
  exact nextelement_spec ws m pos p R ra t h1 h2 h3 h4 h5 h6 h7 h8

/-- `nextelement_spec` for the sparse image's own `nextelement` chunk, under any layout. -/
theorem chunk027_spec : ∀ [WellFormedLayout chunk027] (ws : Nat → BitVec 64) (m : Nat)
    (pos : Int) (p : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    SysV.Call 0 (WordsAt p ws m ⋆ R) ra t →
    t.regs.rdi.toBitVec = p →
    t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m →
    t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 pos →
    1 ≤ m → 64 * m < 2 ^ 31 → -1 ≤ pos → pos < 64 * m →
    Eventually (step1 chunk027.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0 (WordsAt p ws m ⋆ R) ra t st.data ∧
        NextSpec ws m pos (st.data.regs.rax.toBitVec.setWidth 32).toInt ∧ st.data.dmem = t.dmem)
      ⟨t, chunk027.toExecutable.addrOf 0⟩ :=
  nextelement_spec_of_eq chunk027 chunk027_eq

end Track4.Sp.Fn
