import Track4.Fn.NvRead

/-!
# `nv_write` in the dense image (work in progress)

`nv_write(x)` (chunk 2, `0x4013c0`): flush `outbuf` with `write(1, …)` if `outlen > OUTCAP - 24`,
write `'-'` if `x < 0`, put the digits of `|x|` least significant first into a 24-byte `tmp` below
`rsp` (red zone, `rsp - 40 + i`), copy them reversed into `outbuf` (a 16-byte `movdqu`/`pshufb`
with the mask at `0x40d020` when there are at least 16, then an unrolled byte loop), then `'\n'`.

Done so far: arithmetic (`div10_magic`, `mulhi_eq`, `ushr3_eq`), the digit lists (`lsd`,
`lsd_reverse`), and the digit loop body `wr_dig` (`L401430`, directives 28 to 44).
Still to do: see /tmp/track4-agent/HANDOFF-io.txt.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Fn
open Track4.Dense Track4.IO

/-! ## Division by ten -/

theorem div10_magic (v : Nat) (hv : v < 2 ^ 64) : v * 14757395258967641293 / 2 ^ 64 / 8 = v / 10 := by
  rw [Nat.div_div_eq_div_mul]
  have h1 := Nat.div_add_mod v 10
  have h2 := Nat.mod_lt v (show 10 > 0 by decide)
  apply Nat.div_eq_of_lt_le
  · omega
  · omega

/-- The high half of `v * r11` (`mul %r11`), `r11` the reciprocal of ten. -/
theorem mulhi_eq (v : Nat) (hv : v < 2 ^ 64) (r : BitVec 64) (hr : r = 14757395258967641293#64) :
    BitVec.ofInt 64 (((BitVec.ofNat 64 v).unsigned * r.unsigned) >>> 64) =
      BitVec.ofNat 64 (v * 14757395258967641293 / 2 ^ 64) := by
  subst hr
  have h1 : (BitVec.ofNat 64 v).unsigned = (v : Int) := by
    simp only [BitVec.unsigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have h2 : (14757395258967641293#64).unsigned = ((14757395258967641293 : Nat) : Int) := rfl
  rw [h1, h2, Int.shiftRight_eq_div_pow, ← Int.natCast_mul, ← Int.natCast_ediv, BitVec.ofInt_natCast]

theorem ushr3_eq {X v : Nat} (hX : X < 2 ^ 64) (h : X / 8 = v / 10) :
    (BitVec.ofNat 64 X).ushiftRight 3 = BitVec.ofNat 64 (v / 10) := by
  apply BitVec.eq_of_toNat_eq
  have : v / 10 < 2 ^ 64 := by omega
  show (BitVec.ofNat 64 X >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX,
    Nat.mod_eq_of_lt this, Nat.shiftRight_eq_div_pow]
  exact h

/-- A byte store's bytes. -/
theorem toBytes1 (x : BitVec 8) : Int.toBytes 1 x.toInt = [UInt8.ofBitVec x] := by
  have h := UInt8.toBytes_ofBytes [UInt8.ofBitVec x] (Nat.le_refl 1)
  have h2 : BitVec.ofInt 8 (Int.ofBytes [UInt8.ofBitVec x]) = x := by rw [ofInt8_byte]
  have h3 : Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes [UInt8.ofBitVec x])).toInt = [UInt8.ofBitVec x] := by
    simpa [UInt8.toBytes, UInt8.ofBytes] using h
  rwa [h2] at h3

/-! ## The digits, least significant first -/

/-- The decimal digits of `v`, least significant first. -/
def lsd (v : Nat) : List UInt8 :=
  (48 + v % 10).toUInt8 :: (if v < 10 then [] else lsd (v / 10))
termination_by v
decreasing_by omega

theorem lsd_eq (v : Nat) : lsd v = (48 + v % 10).toUInt8 :: (if v < 10 then [] else lsd (v / 10)) := by
  rw [lsd]

theorem digitChar_u8 : ∀ d, d < 10 → (Nat.digitChar d).toNat.toUInt8 = (48 + d).toUInt8 := by decide

theorem lsd_reverse (v : Nat) : (lsd v).reverse = digitsOf v := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
  rw [lsd_eq]
  by_cases hv : v < 10
  · simp only [hv, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append, digitsOf,
      Nat.toDigits_of_lt_base hv, List.map_cons, List.map_nil, Nat.mod_eq_of_lt hv, digitChar_u8 v hv]
  · simp only [hv, ↓reduceIte, List.reverse_cons, ih (v / 10) (by omega), digitsOf,
      Nat.toDigits_of_base_le (by decide : 1 < 10) (by omega : 10 ≤ v), List.map_append, List.map_cons,
      List.map_nil, digitChar_u8 (v % 10) (Nat.mod_lt _ (by decide))]

theorem lsd_length_pos (v : Nat) : 0 < (lsd v).length := by rw [lsd_eq]; simp

theorem lsd_length_le (v : Nat) (hv : v < 10 ^ 19) : (lsd v).length ≤ 19 := by
  have key : ∀ n v, v < 10 ^ (n + 1) → (lsd v).length ≤ n + 1 := by
    intro n
    induction n with
    | zero => intro v hv; rw [lsd_eq]; simp [show v < 10 by omega]
    | succ n ih =>
      intro v hv; rw [lsd_eq]
      by_cases h : v < 10
      · simp [h]
      · simp only [h, ↓reduceIte, List.length_cons]
        have := ih (v / 10) (by rw [Nat.pow_succ] at hv; omega); omega
  exact key 18 v hv

theorem cf_sub64 (x k : BitVec 64) :
    ((x - k).unsigned != x.unsigned - k.unsigned) = decide (x.toNat < k.toNat) := by
  have hx := x.isLt; have hk := k.isLt
  by_cases h : x.toNat < k.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_sub]
    omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub]
    omega

theorem zf_sub64 (x k : BitVec 64) :
    (x - k == BitVec.zero 64) = decide (x.toNat = k.toNat) := by
  have hx := x.isLt; have hk := k.isLt
  by_cases h : x.toNat = k.toNat
  · have : x = k := BitVec.eq_of_toNat_eq h
    subst this; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; apply h
    have := congrArg BitVec.toNat he
    simp [BitVec.toNat_sub] at this
    omega

theorem toInt_ofNat_small {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

theorem store_byte {m : Mem 64} {A B : BitVec 64} {x : BitVec 8} {b : UInt8} (hA : A = B)
    (hx : x = b.toBitVec) : Mem.storeInt m A 1 x.toInt = m.storeBytes B [b] := by
  subst hA hx
  unfold Mem.storeInt
  rw [toBytes1]

section wr
attribute [local instance] chunk002_layout

theorem c2a (k : Nat) (a : Int64) (h : chunk002.toExecutable.addrOf k = a := by decide) :
    chunk002.toExecutable.addrOf k = a := h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401430`: one digit: `tmp[i] = '0' + v % 10`, `v /= 10`. -/
theorem wr_dig (s : MachineData) (v i : Nat) (hv : v < 2 ^ 64) (hi : i < 40) (T : List UInt8)
    (hT : T.length = 40) (F : Mem 64 → Prop) (hdf : s.df = false)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 v) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (i + 1))
    (hr11 : s.regs.r11.toBitVec = 0xcccccccccccccccd#64)
    (hm : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => RFr s st.data ∧ st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.r8 = s.regs.r8 ∧
        (st.data.dmem =⋆ Eq ((T.take i ++ [(48 + v % 10).toUInt8] ++ T.drop (i + 1)).At
          (s.regs.rsp.toBitVec - 40#64)) ⋆ F) ∧ SameKeys s.dmem st.data.dmem ∧
        ((10 ≤ v ∧ st.pc = chunk002.toExecutable.addrOf 28 ∧
            st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (v / 10) ∧
            st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (i + 1 + 1)) ∨
          (v < 10 ∧ st.pc = chunk002.toExecutable.addrOf 45 ∧
            st.data.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (i + 1) ∧
            st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (i + 1))))
      ⟨s, chunk002.toExecutable.addrOf 28⟩ := by
  obtain ⟨G, hG⟩ := byte_focus hm i (by omega) (by omega)
  have hq := mulhi_eq v hv _ hr11
  have hd := div10_magic v hv
  have hY := ushr3_eq (X := v * 14757395258967641293 / 18446744073709551616) (by omega) hd
  sym =>
  kstep 5
  tactic =>
  rename_i a vv vn s' _ _ _ _
  have hw : (Width.W64 == Width.W8) = false := rfl
  simp only [s', vn, a, vv, hw, Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, hrdi, hq]
  generalize BitVec.ofNat 64 (v * 14757395258967641293 / 18446744073709551616) = Y at hY ⊢
  sym => kstep 2; tactic =>
  rename_i cnt
  have hc : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hc
  simp only [show (3 == 0) = false from rfl, show (3 == 1) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, show 3 < 64 from by decide, BitVec.ofNat_toNat, BitVec.setWidth_eq, hY]
  sym => kstep 4; tactic =>
  rename_i r0 _ r1 _ r2 _ r3 _
  have hvq := Nat.div_add_mod v 10
  have hm10 := Nat.mod_lt v (show 10 > 0 by decide)
  have h1 : r1 = BitVec.ofNat 64 (10 * (v / 10)) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.shiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    rw [toInt_ofNat_small (by omega)]
    simp [BitVec.toNat_add]
    omega
  clear_value r1; subst h1
  have h2 : r2 = BitVec.ofNat 64 (v % 10) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.shiftRight_zero, hrdi]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]
    omega
  clear_value r2; subst h2
  have h3 : r3 = BitVec.ofNat 32 (48 + v % 10) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.shiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  clear_value r3; subst h3
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG ?_
    kaddr
    rw [hrcx, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt (-41)) = 0xffffffffffffffd7#64 from by decide]
    bv_omega
  case h_len => exact rfl
  kstep 5
  tactic =>
  rename_i rc _ sb st
  have hst := bytes_store hm i [(48 + v % 10).toUInt8] (by simp; omega) (by omega)
  have hsk := bytes_sameKeys hm i [(48 + v % 10).toUInt8] (by simp; omega) (by omega)
  simp only [List.length_singleton] at hst
  have hrc : rc = BitVec.ofNat 64 (i + 1 + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrcx]
    rw [BitVec.add_comm]; exact (BitVec.ofNat_add (i + 1) 1).symm
  clear_value rc; subst hrc
  split
  · rename_i hc
    have h9 : 9 < v := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at hc
      simp only [cf_sub64, zf_sub64, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at hc
      omega
    sym => kstep 0; tactic =>
    refine .done _ ⟨⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl, ?_, ?_, Or.inl ⟨by omega, rfl, ?_, rfl⟩⟩
    · rw [store_byte (B := s.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 i) (b := (48 + v % 10).toUInt8)]
      · exact hst
      · symm; kaddr
        rw [hrcx, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
          show BitVec.ofInt 64 (Int64.toInt (-41)) = 0xffffffffffffffd7#64 from by decide]
        bv_omega
      · apply BitVec.eq_of_toNat_eq
        simp
    · rw [store_byte (B := s.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 i) (b := (48 + v % 10).toUInt8)]
      · exact hsk
      · symm; kaddr
        rw [hrcx, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
          show BitVec.ofInt 64 (Int64.toInt (-41)) = 0xffffffffffffffd7#64 from by decide]
        bv_omega
      · apply BitVec.eq_of_toNat_eq
        simp
    · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rename_i hc
    have h9 : v ≤ 9 := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at hc
      simp only [cf_sub64, zf_sub64, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at hc
      omega
    sym => kstep 0; tactic =>
    refine .done _ ⟨⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl, ?_, ?_, Or.inr ⟨by omega, rfl, ?_, ?_⟩⟩
    · rw [store_byte (B := s.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 i) (b := (48 + v % 10).toUInt8)]
      · exact hst
      · symm; kaddr
        rw [hrcx, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
          show BitVec.ofInt 64 (Int64.toInt (-41)) = 0xffffffffffffffd7#64 from by decide]
        bv_omega
      · apply BitVec.eq_of_toNat_eq
        simp
    · rw [store_byte (B := s.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 i) (b := (48 + v % 10).toUInt8)]
      · exact hsk
      · symm; kaddr
        rw [hrcx, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
          show BitVec.ofInt 64 (Int64.toInt (-41)) = 0xffffffffffffffd7#64 from by decide]
        bv_omega
      · apply BitVec.eq_of_toNat_eq
        simp
    · simp only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]
      rw [← UInt64.toNat_toBitVec, hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), sw3264]
    · simp only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]
      rw [← UInt64.toNat_toBitVec, hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), sw3264]

end wr

end Track4.Fn
