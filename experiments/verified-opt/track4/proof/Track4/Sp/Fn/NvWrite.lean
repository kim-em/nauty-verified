import Track4.Sp.Fn.NvRead
import Track4.Sp.Lib.Nauty

/-!
# `nv_write` in the sparse image

`nv_write(x)` (chunk 2, `0x401410`): flush `outbuf` with `write(1, …)` if `outlen > OUTCAP - 24`,
write `'-'` if `x < 0`, put the digits of `|x|` least significant first into a 24-byte `tmp` below
`rsp` (red zone, `rsp - 40 + i`), copy them reversed into `outbuf` (a 16-byte `movdqu`/`pshufb`
with the mask at `0x411020` when there are at least 16, then an unrolled byte loop), then `'\n'`.

Structure (directive indices of `chunk002`):
* `wr_entry` (0–7): load `outlen`, test against `OUTCAP - 24`.
* `wr_pre_sys`/`wr_post_sys`/`wr_flush` (8–19): the `write` loop, by induction on the bytes left.
  `write` returns `1 ≤ c ≤ n` (`sparse_sys_write`), so the `-EINTR` retry (`0x401444`) and the
  `exit(1)` error path (`L401643`, directives 159–167) are not taken.
* `wr_sign` (20–27, 154–158): `'-'` and negation.
* `wr_dig`/`wr_loop` (28–44): the digit loop.
* `wr_mid` (45–57, 168–170): the SIMD block for 16 or more digits (`rev16`).
* `cp_blk*`/`cp_run*` (58–145): the unrolled reversed copy.
* `wr_tail` (146–152): `'\n'`, the new `outlen`, `ret`.
* `sparse_nv_write_spec`: the process contract.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn
open Track4.Sparse Track4.Dense Track4.Sp.IO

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

theorem toBytes_getElem (n : Nat) (x : Int) (i : Nat) (h : i < n) :
    (Int.toBytes n x)[i]'(by rw [Int.toBytes_length]; exact h) =
      ((x / 256 ^ i) % 256).toNat.toUInt8 := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Int.toBytes, Int.take]
    | succ i =>
      simp only [Int.toBytes, List.getElem_cons_succ]
      rw [ih (x / 256) i (by omega), Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ,
        Int.mul_comm]

theorem ofBytes_byte (bs : List UInt8) (i : Nat) (h : i < bs.length) :
    ((Int.ofBytes bs / 256 ^ i) % 256).toNat = bs[i].toNat := by
  have h1 := toBytes_getElem bs.length (Int.ofBytes bs) i h
  simp only [Int.toBytes_ofBytes_all] at h1
  have h2 : 0 ≤ (Int.ofBytes bs / 256 ^ i) % 256 := Int.emod_nonneg _ (by decide)
  have h3 : (Int.ofBytes bs / 256 ^ i) % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  rw [h1]
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  omega

theorem lane_toNat (v : BitVec 128) (i : Nat) : (v.lane 8 i).toNat = v.toNat / 256 ^ i % 256 := by
  simp only [BitVec.lane, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem toBytes16_getElem (v : BitVec 128) (i : Nat) (h : i < 16) :
    (Int.toBytes 16 v.toInt)[i]'(by rw [Int.toBytes_length]; exact h) = UInt8.ofBitVec (v.lane 8 i) := by
  have e : Int.toBytes 16 v.toInt = Int.toBytes 16 (v.toNat : Int) := by
    rw [← Int.toBytes_emod 16 v.toInt, ← Int.toBytes_emod 16 (v.toNat : Int)]
    congr 1
    simp only [Int.take]
    have := v.isLt
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  simp only [e]
  rw [toBytes_getElem 16 _ i h]
  apply UInt8.toNat_inj.mp
  rw [Nat.toUInt8, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, lane_toNat]
  have hp : (0 : Int) < 256 ^ i := Int.pow_pos (by decide)
  rw [show ((v.toNat : Int) / 256 ^ i % 256) = ((v.toNat / 256 ^ i % 256 : Nat) : Int) by
    rw [Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow]; rfl]
  simp only [Int.toNat_natCast]
  omega

theorem lane_ofBytes (bs : List UInt8) (hl : bs.length = 16) (i : Nat) (h : i < 16) :
    (BitVec.ofInt 128 (Int.ofBytes bs)).lane 8 i = bs[i].toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [lane_toNat]
  have h0 := Int.ofBytes_ge_zero bs
  have h1 := Int.ofBytes_lt bs
  rw [hl] at h1
  have e : (BitVec.ofInt 128 (Int.ofBytes bs)).toNat = (Int.ofBytes bs).toNat := by
    rw [BitVec.toNat_ofInt]
    have : (Int.ofBytes bs) % (2 ^ 128 : Nat) = Int.ofBytes bs := Int.emod_eq_of_lt h0 (by omega)
    rw [this]
  rw [e]
  have := ofBytes_byte bs i (by omega)
  rw [UInt8.toNat_toBitVec, ← this]
  obtain ⟨N, hN⟩ : ∃ N : Nat, Int.ofBytes bs = (N : Int) := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  rw [hN, Int.toNat_natCast, show ((N : Int) / 256 ^ i % 256) = ((N / 256 ^ i % 256 : Nat) : Int) by
    rw [Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow]; rfl, Int.toNat_natCast]

theorem ofLanes_acc (f : Nat → BitVec 8) (n : Nat) (hn : n ≤ 16) (j : Nat) :
    ((List.range n).foldl (fun acc i => acc ||| ((f i).setWidth 128 <<< (8 * i))) 0#128).getLsbD j =
      (decide (j < 8 * n) && (f (j / 8)).getLsbD (j % 8)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
      ih (by omega), BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h1 : j < 8 * n
    · have : j < 8 * (n + 1) := by omega
      simp [h1, this]
    · by_cases h2 : j < 8 * (n + 1)
      · have e : j / 8 = n := by omega
        have e2 : j % 8 = j - 8 * n := by omega
        simp [h1, h2, e, e2, show j < 128 by omega]
        intro _; omega
      · simp only [h1, h2, decide_false, Bool.false_and, Bool.false_or]
        rw [BitVec.getLsbD_of_ge (f n) (j - 8 * n) (by omega)]
        simp

theorem lane_ofLanes (f : Nat → BitVec 8) (i : Nat) (h : i < 16) :
    (BitVec.ofLanes 128 8 f).lane 8 i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    BitVec.ofLanes, show 128 / 8 = 16 from rfl]
  rw [ofLanes_acc f 16 (by omega)]
  have e : (8 * i + k) / 8 = i := by omega
  have e2 : (8 * i + k) % 8 = k := by omega
  simp [e, e2, show 8 * i + k < 128 by omega]

theorem revMask_lane (i : Nat) (h : i < 16) :
    (BitVec.ofInt 128 (Int.ofBytes revMaskBytes)).lane 8 i = BitVec.ofNat 8 (15 - i) := by
  rw [lane_ofBytes revMaskBytes rfl i h]
  apply BitVec.eq_of_toNat_eq
  simp only [UInt8.toNat_toBitVec, BitVec.toNat_ofNat]
  have : ∀ j : Fin 16, (revMaskBytes[j.1]'(by simp [revMaskBytes])).toNat = (15 - j.1) % 2 ^ 8 := by decide
  exact this ⟨i, h⟩

/-- `pshufb` with the reversing mask, on 16 loaded bytes, stored back. -/
theorem rev16 (bs : List UInt8) (hl : bs.length = 16) :
    Int.toBytes 16 ((BitVec.ofInt 128 (Int.ofBytes bs)).shuffleBytes
      (BitVec.ofInt 128 (Int.ofBytes revMaskBytes))).toInt = bs.reverse := by
  apply List.ext_getElem (by simp [Int.toBytes_length, hl])
  intro i h1 h2
  rw [Int.toBytes_length] at h1
  rw [toBytes16_getElem _ i h1, BitVec.shuffleBytes, lane_ofLanes _ i h1]
  simp only [revMask_lane i h1, List.getElem_reverse]
  have hm : (BitVec.ofNat 8 (15 - i)).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [hm, Bool.false_eq_true, ↓reduceIte]
  rw [lane_ofBytes bs hl _ (by simp; omega)]
  have e : 16 * (i / 16) + (BitVec.ofNat 8 (15 - i)).toNat % 16 = bs.length - 1 - i := by
    simp; omega
  simp only [e, UInt8.ofBitVec_toBitVec]

/-- `B` with `D` written at `Q`. -/
def ovw (B : List UInt8) (Q : Nat) (D : List UInt8) : List UInt8 := B.take Q ++ D ++ B.drop (Q + D.length)

theorem ovw_length (B : List UInt8) (Q : Nat) (D : List UInt8) (h : Q + D.length ≤ B.length) :
    (ovw B Q D).length = B.length := by simp [ovw]; omega

theorem ovw_append (B : List UInt8) (Q : Nat) (D E : List UInt8) (h : Q + D.length + E.length ≤ B.length) :
    ovw (ovw B Q D) (Q + D.length) E = ovw B Q (D ++ E) := by
  simp only [ovw, List.length_append]
  have h1 : (B.take Q ++ D ++ B.drop (Q + D.length)).take (Q + D.length) = B.take Q ++ D := by
    rw [List.take_append_of_le_length (by simp; omega)]
    rw [List.take_of_length_le (by simp; omega)]
  have h2 : (B.take Q ++ D ++ B.drop (Q + D.length)).drop (Q + D.length + E.length) =
      B.drop (Q + (D.length + E.length)) := by
    rw [show Q + D.length + E.length = (B.take Q ++ D).length + E.length by simp; omega,
      List.drop_append, List.drop_drop]
    rw [List.drop_eq_nil_of_le (by simp), List.nil_append]; congr 1; simp; omega
  rw [h1, h2]; simp

theorem ovw_take (B : List UInt8) (Q : Nat) (D : List UInt8) (h : Q + D.length ≤ B.length) :
    (ovw B Q D).take (Q + D.length) = B.take Q ++ D := by
  simp only [ovw]
  rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]

theorem nvw_idx32 (r : BitVec 64) (m d : Nat) (c : Int64) (hr : r.setWidth 32 = BitVec.ofNat 32 m)
    (hd : d ≤ m) (hm : m < 2 ^ 31) (hc : c.toInt = -(d : Int)) :
    BitVec.setWidth 32 (r + BitVec.ofInt 64 c.toInt) = BitVec.ofNat 32 (m - d) := by
  have h1 := congrArg BitVec.toNat hr
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hc, BitVec.toNat_ofInt]
  have := r.isLt
  omega

theorem nvw_addr (a : BitVec 64) (j : Nat) (hj : j < 2 ^ 31) (c : Int64) (hc : c.toInt = -40) :
    a + BitVec.signExtend 64 (BitVec.ofNat 32 (BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat) *
      BitVec.ofInt 64 ((1 : Nat) : Int) + BitVec.ofInt 64 c.toInt = a - 40#64 + BitVec.ofNat 64 j := by
  rw [sw64_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), signExtend_ofNat32 hj, hc]
  rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one,
    show BitVec.ofInt 64 (-40) = -40#64 from rfl]
  bv_omega

theorem nvw_sx (j : Nat) (hj : j < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat).toNat) =
      BitVec.ofNat 64 j := by
  rw [sw64_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), signExtend_ofNat32 hj]

theorem nvw_addr1 (a : BitVec 64) (j : Nat) (c : Int64) (hc : c.toInt = -40) :
    a + BitVec.ofNat 64 j * BitVec.ofInt 64 ((1 : Nat) : Int) + BitVec.ofInt 64 c.toInt =
      a - 40#64 + BitVec.ofNat 64 j := by
  rw [hc, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one,
    show BitVec.ofInt 64 (-40) = -40#64 from rfl]
  bv_omega

section cp
attribute [local instance] chunk002_layout

theorem nvw_eqz32 (n : Nat) (h : n < 2 ^ 32) : (BitVec.ofNat 32 n == BitVec.zero 32) = decide (n = 0) := by
  by_cases hn : n = 0
  · subst hn; rfl
  · simp only [hn, decide_false]
    rw [beq_eq_false_iff_ne]; intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this; exact hn this

theorem nvw_byte (b : UInt8) :
    BitVec.ofNat 8 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofInt 8 (Int.ofBytes [b])))).toNat).toNat = b.toBitVec := by
  rw [ofInt8_byte]; apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk1 (s : MachineData) (m Q : Nat) (hm1 : 2 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 1)) [T[m - 2]'(by omega)] ∧
        ((m = 2 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (2 < m ∧ st.pc = chunk002.toExecutable.addrOf 70)))
      ⟨s, chunk002.toExecutable.addrOf 64⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 2) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 1) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 1) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342145) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342145) = 4342145#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 2 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 2) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 2
  · have hc : decide (m - 2 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 2 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk2 (s : MachineData) (m Q : Nat) (hm1 : 3 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 2)) [T[m - 3]'(by omega)] ∧
        ((m = 3 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (3 < m ∧ st.pc = chunk002.toExecutable.addrOf 76)))
      ⟨s, chunk002.toExecutable.addrOf 70⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 3) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 2) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 2) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342146) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342146) = 4342146#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 3 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 3) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 3) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 3
  · have hc : decide (m - 3 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 3 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk3 (s : MachineData) (m Q : Nat) (hm1 : 4 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 3)) [T[m - 4]'(by omega)] ∧
        ((m = 4 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (4 < m ∧ st.pc = chunk002.toExecutable.addrOf 82)))
      ⟨s, chunk002.toExecutable.addrOf 76⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 4) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 3) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 3) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342147) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342147) = 4342147#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 4 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 4) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 4) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 4
  · have hc : decide (m - 4 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 4 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk4 (s : MachineData) (m Q : Nat) (hm1 : 5 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 4)) [T[m - 5]'(by omega)] ∧
        ((m = 5 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (5 < m ∧ st.pc = chunk002.toExecutable.addrOf 88)))
      ⟨s, chunk002.toExecutable.addrOf 82⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 5) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 4) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 4) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342148) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342148) = 4342148#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 5 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 5) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 5) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 5
  · have hc : decide (m - 5 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 5 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk5 (s : MachineData) (m Q : Nat) (hm1 : 6 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 5)) [T[m - 6]'(by omega)] ∧
        ((m = 6 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (6 < m ∧ st.pc = chunk002.toExecutable.addrOf 94)))
      ⟨s, chunk002.toExecutable.addrOf 88⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 6) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 5) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 5) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342149) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342149) = 4342149#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 6 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 6) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 6) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 6
  · have hc : decide (m - 6 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 6 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk6 (s : MachineData) (m Q : Nat) (hm1 : 7 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 6)) [T[m - 7]'(by omega)] ∧
        ((m = 7 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (7 < m ∧ st.pc = chunk002.toExecutable.addrOf 100)))
      ⟨s, chunk002.toExecutable.addrOf 94⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 7) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 6) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 6) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342150) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342150) = 4342150#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 7 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 7) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 7) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 7
  · have hc : decide (m - 7 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 7 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk7 (s : MachineData) (m Q : Nat) (hm1 : 8 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 7)) [T[m - 8]'(by omega)] ∧
        ((m = 8 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (8 < m ∧ st.pc = chunk002.toExecutable.addrOf 106)))
      ⟨s, chunk002.toExecutable.addrOf 100⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 8) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 7) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 7) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342151) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342151) = 4342151#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 8 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 8) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 8) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 8
  · have hc : decide (m - 8 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 8 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk8 (s : MachineData) (m Q : Nat) (hm1 : 9 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 8)) [T[m - 9]'(by omega)] ∧
        ((m = 9 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (9 < m ∧ st.pc = chunk002.toExecutable.addrOf 112)))
      ⟨s, chunk002.toExecutable.addrOf 106⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 9) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 8) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 8) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342152) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342152) = 4342152#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 9 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 9) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 9) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 9
  · have hc : decide (m - 9 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 9 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk9 (s : MachineData) (m Q : Nat) (hm1 : 10 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 9)) [T[m - 10]'(by omega)] ∧
        ((m = 10 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (10 < m ∧ st.pc = chunk002.toExecutable.addrOf 118)))
      ⟨s, chunk002.toExecutable.addrOf 112⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 10) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 9) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 9) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342153) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342153) = 4342153#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 10 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 10) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 10) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 10
  · have hc : decide (m - 10 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 10 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk10 (s : MachineData) (m Q : Nat) (hm1 : 11 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 10)) [T[m - 11]'(by omega)] ∧
        ((m = 11 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (11 < m ∧ st.pc = chunk002.toExecutable.addrOf 124)))
      ⟨s, chunk002.toExecutable.addrOf 118⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 11) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 10) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 10) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342154) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342154) = 4342154#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 11 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 11) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 11) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 11
  · have hc : decide (m - 11 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 11 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk11 (s : MachineData) (m Q : Nat) (hm1 : 12 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 11)) [T[m - 12]'(by omega)] ∧
        ((m = 12 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (12 < m ∧ st.pc = chunk002.toExecutable.addrOf 130)))
      ⟨s, chunk002.toExecutable.addrOf 124⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 12) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 11) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 11) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342155) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342155) = 4342155#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 12 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 12) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 12) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 12
  · have hc : decide (m - 12 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 12 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk12 (s : MachineData) (m Q : Nat) (hm1 : 13 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 12)) [T[m - 13]'(by omega)] ∧
        ((m = 13 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (13 < m ∧ st.pc = chunk002.toExecutable.addrOf 136)))
      ⟨s, chunk002.toExecutable.addrOf 130⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 13) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 12) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 12) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342156) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342156) = 4342156#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 13 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 13) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 13) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 13
  · have hc : decide (m - 13 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 13 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk13 (s : MachineData) (m Q : Nat) (hm1 : 14 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 13)) [T[m - 14]'(by omega)] ∧
        ((m = 14 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (14 < m ∧ st.pc = chunk002.toExecutable.addrOf 142)))
      ⟨s, chunk002.toExecutable.addrOf 136⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 14) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 13) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 13) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342157) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342157) = 4342157#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ m 14 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rw [nvw_sx (m - 14) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 14) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, sw3264]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 14
  · have hc : decide (m - 14 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 14 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem cp_blk0 (s : MachineData) (m Q : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (m - 1))
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 0)) [T[m - 1]'(by omega)] ∧
        ((m = 1 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
          (1 < m ∧ st.pc = chunk002.toExecutable.addrOf 64)))
      ⟨s, chunk002.toExecutable.addrOf 58⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem (m - 1) (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 0) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 0) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342144) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342144) = 4342144#64 from by decide]; bv_omega
  sym =>
  kstep 2
  tactic =>
  rw [toNat_of_toBitVec hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m - 1 < 2 ^ 64 by omega),
    signExtend_ofNat32 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact (nvw_addr1 _ _ _ (by decide)).symm
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (m - 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
    rw [hrax, sw32_ofNat]
  clear_value v; subst hv
  rw [nvw_eqz32 _ (by omega)]
  by_cases hm : m = 1
  · have hc : decide (m - 1 = 0) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)
  · have hc : decide (m - 1 = 0) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inr ⟨by omega, rfl⟩⟩
    exact store_byte ha.symm (nvw_byte _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem cp_blk14 (s : MachineData) (Q : Nat) (hQ : Q + 15 ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 15)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.dmem = s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (Q + 14)) [T[0]'(by omega)] ∧
        st.pc = chunk002.toExecutable.addrOf 146)
      ⟨s, chunk002.toExecutable.addrOf 142⟩ := by
  obtain ⟨G1, hG1⟩ := byte_focus hmem 0 (by omega) (by omega)
  have hmem2 : s.dmem =⋆ Eq (B.At outbufA) ⋆ (Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) := by ecancel
  obtain ⟨G2, hG2⟩ := byte_focus hmem2 (Q + 14) (by omega) (by omega)
  have ha : outbufA + BitVec.ofNat 64 (Q + 14) =
      s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342158) := by
    rw [hrdx, show BitVec.ofInt 64 (Int64.toInt 4342158) = 4342158#64 from by decide]; bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ 15 15 _ hr9 (by omega) (by omega) (by decide)]
  sym => kstep 1; tactic =>
  rename_i a
  have hA : BitVec.signExtend 64 (BitVec.setWidth 32 a) = BitVec.ofNat 64 0 := by
    simp (config := { zetaDelta := true }) only [a, sw3264]
    decide
  rw [hA]
  clear_value a; clear hA a
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    rw [BitVec.zero_mul, BitVec.add_zero, show BitVec.ofInt 64 (Int64.toInt (-40)) = -40#64 from by decide]
    bv_omega
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG2 ?_
    kaddr
    exact ha
  case h_len => exact rfl
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  refine store_byte ?_ (nvw_byte _)
  kaddr; exact ha.symm


end cp

theorem nvw_swap {A B C : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ C)) : m =⋆ B ⋆ (A ⋆ C) := by
  ecancel

theorem cp_mem {m0 : Mem 64} {T B : List UInt8} {F : Mem 64 → Prop} {a : BitVec 64} (m Q j : Nat)
    (hj : j < m) (hm : m ≤ T.length) (hQ : Q + m ≤ B.length) (hB : B.length ≤ 2 ^ 64)
    (hmem : m0 =⋆ Eq (T.At a) ⋆ (Eq ((ovw B Q ((T.take m).reverse.take j)).At outbufA) ⋆ F)) :
    (m0.storeBytes (outbufA + BitVec.ofNat 64 (Q + j)) [T[m - (j + 1)]'(by omega)] =⋆
      Eq (T.At a) ⋆ (Eq ((ovw B Q ((T.take m).reverse.take (j + 1))).At outbufA) ⋆ F)) ∧
    SameKeys m0 (m0.storeBytes (outbufA + BitVec.ofNat 64 (Q + j)) [T[m - (j + 1)]'(by omega)]) := by
  have hD : ((T.take m).reverse).length = m := by simp; omega
  have hDj : ((T.take m).reverse.take j).length = j := by simp; omega
  have hl : (ovw B Q ((T.take m).reverse.take j)).length = B.length := ovw_length _ _ _ (by omega)
  have h2 := nvw_swap hmem
  have hb : T[m - (j + 1)]'(by omega) = ((T.take m).reverse)[j]'(by omega) := by
    rw [List.getElem_reverse, List.getElem_take]; congr 1; simp; omega
  have hs := bytes_store h2 (Q + j) [T[m - (j + 1)]'(by omega)] (by simp; omega) (by omega)
  have hk := bytes_sameKeys h2 (Q + j) [T[m - (j + 1)]'(by omega)] (by simp; omega) (by omega)
  refine ⟨?_, hk⟩
  have e : (ovw B Q ((T.take m).reverse.take j)).take (Q + j) ++ [T[m - (j + 1)]'(by omega)] ++
      (ovw B Q ((T.take m).reverse.take j)).drop (Q + j + [T[m - (j + 1)]'(by omega)].length) =
      ovw B Q ((T.take m).reverse.take (j + 1)) := by
    have := ovw_append B Q ((T.take m).reverse.take j) [T[m - (j + 1)]'(by omega)] (by simp; omega)
    rw [hDj] at this
    rw [List.take_succ_eq_append_getElem (by omega), ← hb, ← this]; rfl
  rw [e] at hs
  exact nvw_swap hs

/-- What the copy blocks keep. -/
def CpFr (s st : MachineData) : Prop :=
  st.regs.rsp = s.regs.rsp ∧ SavedRegs s st ∧ st.df = s.df ∧ st.rom = s.rom ∧
    st.regs.rcx = s.regs.rcx ∧ st.regs.r8 = s.regs.r8

section cp
attribute [local instance] chunk002_layout

set_option maxRecDepth 100000 in
theorem cp_run14 (s : MachineData) (Q : Nat) (hQ : Q + 15 ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 15)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take 15).reverse.take 14)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take 15).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 142⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk14 s Q (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hpc⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) 15 Q 14 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd, Nat.reduceSub] at hs hk
  rw [← h9] at hs hk
  refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
  rwa [List.take_of_length_le (l := (T.take 15).reverse) (by simp; omega)] at hs

set_option maxRecDepth 100000 in
theorem cp_run13 (s : MachineData) (m Q : Nat) (hm1 : 14 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 13)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 136⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk13 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 13 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hm15 : m = 15 := by omega
    subst hm15
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take 15).reverse.take 14)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run14 d Q (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run12 (s : MachineData) (m Q : Nat) (hm1 : 13 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 12)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 130⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk12 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 12 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 13)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run13 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run11 (s : MachineData) (m Q : Nat) (hm1 : 12 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 11)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 124⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk11 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 11 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 12)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run12 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run10 (s : MachineData) (m Q : Nat) (hm1 : 11 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 10)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 118⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk10 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 10 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 11)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run11 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run9 (s : MachineData) (m Q : Nat) (hm1 : 10 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 9)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 112⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk9 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 9 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 10)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run10 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run8 (s : MachineData) (m Q : Nat) (hm1 : 9 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 8)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 106⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk8 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 8 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 9)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run9 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run7 (s : MachineData) (m Q : Nat) (hm1 : 8 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 7)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 100⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk7 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 7 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 8)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run8 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run6 (s : MachineData) (m Q : Nat) (hm1 : 7 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 6)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 94⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk6 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 6 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 7)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run7 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run5 (s : MachineData) (m Q : Nat) (hm1 : 6 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 5)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 88⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk5 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 5 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 6)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run6 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run4 (s : MachineData) (m Q : Nat) (hm1 : 5 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 4)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 82⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk4 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 4 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 5)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run5 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run3 (s : MachineData) (m Q : Nat) (hm1 : 4 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 3)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 76⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk3 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 3 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 4)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run4 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run2 (s : MachineData) (m Q : Nat) (hm1 : 3 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 2)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 70⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk2 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 2 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 3)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run3 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run1 (s : MachineData) (m Q : Nat) (hm1 : 2 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 1)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 64⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk1 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hr9 hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 1 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 2)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run2 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

set_option maxRecDepth 100000 in
theorem cp_run0 (s : MachineData) (m Q : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 15) (hQ : Q + m ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (m - 1))
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 Q)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((ovw B Q ((T.take m).reverse.take 0)).At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => CpFr s st.data ∧ st.pc = chunk002.toExecutable.addrOf 146 ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((ovw B Q (T.take m).reverse).At outbufA) ⋆ F)) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 58⟩ := by
  refine eventually_trans _ _ _ _ (cp_blk0 s m Q (by omega) hm2 (by omega) T _ hT
    (by rw [ovw_length _ _ _ (by simp; omega), hB]) F hrax hrdx hmem) ?_
  rintro st ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨hs, hk⟩ := cp_mem (a := s.regs.rsp.toBitVec - 40#64) m Q 0 (by omega) (by omega)
    (by omega) (by omega) hmem
  simp only [Nat.reduceAdd] at hs hk
  rw [← h9] at hs hk
  rcases h10 with ⟨hm, hpc⟩ | ⟨hm, hpc⟩
  · refine .done _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hpc, ?_, hk⟩
    rwa [List.take_of_length_le (l := (T.take m).reverse) (by simp; omega)] at hs
  · rcases st with ⟨d, pc⟩
    simp only at hpc h1 h2 h3 h4 h5 h6 h7 h8 hs hk ⊢
    subst hpc
    have hs' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B Q ((T.take m).reverse.take 1)).At outbufA) ⋆ F) := by rw [h1]; exact hs
    refine eventually_weaken _ _ _ _ ?_ (cp_run1 d m Q (by omega) hm2 (by omega) T B hT hB F (by rw [h7]; exact hr9)
      (by rw [h8]; exact hrdx) hs')
    rintro st' ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7, g8, g9⟩
    refine ⟨⟨g1.trans h1, saved_trans h2 g2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩, g7,
      ?_, sameKeys_trans hk g9⟩
    rw [h1] at g8; exact g8

end cp

theorem store_byte10 {m : Mem 64} {A B : BitVec 64} (hA : A = B) :
    Mem.storeInt m A 1 10 = m.storeBytes B [10] := by
  subst hA; rfl

theorem nvw_rot3 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ D))) :
    m =⋆ C ⋆ (A ⋆ (B ⋆ D)) := by
  ecancel

theorem sep_store_byte {P : Mem 64 → Prop} {m : Mem 64} {A B : BitVec 64} {x : BitVec 8} {b : UInt8}
    (hA : A = B) (hx : x = b.toBitVec) (h : P (m.storeBytes B [b])) : P (Mem.storeInt m A 1 x.toInt) := by
  rw [store_byte hA hx]; exact h

section tl
attribute [local instance] chunk002_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem wr_tail (s : MachineData) (ra : Int64) (k P len0 : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 20)
    (hP : P + k + 1 ≤ 65536) (B : List UInt8) (hB : B.length = 65536) (G : Mem 64 → Prop)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k - 1))
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 P)
    (hm : s.dmem =⋆ cell 8 outlenA len0 ⋆ (Eq (B.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        SavedRegs s st.data ∧ st.data.df = s.df ∧ st.data.rom = s.rom ∧
        (st.data.dmem =⋆ cell 8 outlenA ((P + k + 1 : Nat) : Int) ⋆
          (Eq ((ovw B (P + k) [10]).At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) ∧
        SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 146⟩ := by
  have h1 := nvw_swap hm
  have hA : outbufA + BitVec.ofNat 64 (P + k) =
      BitVec.ofNat 64 (k - 1) + BitVec.ofNat 64 P + BitVec.ofInt 64 (Int64.toInt 4342145) := by
    rw [show BitVec.ofInt 64 (Int64.toInt 4342145) = 4342145#64 from by decide]; bv_omega
  obtain ⟨G1, hG1⟩ := byte_focus h1 (P + k) (by omega) (by omega)
  have hs1 := bytes_store h1 (P + k) [10] (by simp; omega) (by omega)
  have hk1' := bytes_sameKeys h1 (P + k) [10] (by simp; omega) (by omega)
  have h2 := nvw_swap hs1
  obtain ⟨hs2, hk2'⟩ := cell_store 8 h2 (P + k + 1)
  have hs2' : (cell 8 outlenA ((P + k + 1 : Nat) : Int) ⋆ (Eq ((ovw B (P + k) [10]).At outbufA) ⋆
      (RetCell ra s.regs.rsp.toBitVec ⋆ G)))
      (Mem.storeInt (s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (P + k)) [10]) outlenA 8
        (BitVec.ofNat 64 (P + k + 1)).toInt) := hs2
  have hk2'' : SameKeys s.dmem (Mem.storeInt (s.dmem.storeBytes (outbufA + BitVec.ofNat 64 (P + k)) [10])
      outlenA 8 (BitVec.ofNat 64 (P + k + 1)).toInt) := sameKeys_trans hk1' hk2'
  sym =>
  kstep 2
  tactic =>
  rw [ofNat32_toNat, hrcx, signExtend_ofNat32 (by omega)]
  sym => kstep 2; tactic =>
  rename_i v st0
  have hv : v = BitVec.ofNat 64 (k - 1) + BitVec.ofNat 64 P := by
    simp (config := { zetaDelta := true }) only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8]
    exact BitVec.add_comm _ _
  clear_value v; subst hv
  clear_value st0
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
    ofNat_toNat_bv]
  have hR : BitVec.setWidth 64 (BitVec.ofNat 64 (k - 1) + BitVec.ofNat 64 P + BitVec.ofInt 64 (Int64.toInt 2)) =
      BitVec.ofNat 64 (P + k + 1) := by
    rw [BitVec.setWidth_eq, show BitVec.ofInt 64 (Int64.toInt 2) = 2#64 from by decide]; bv_omega
  rw [hR]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hG1 ?_
    kaddr
    exact hA
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    dsimp only
    rw [store_byte10 (B := outbufA + BitVec.ofNat 64 (P + k)) (by kaddr; exact hA.symm),
      show (Layout.apply chunk002 chunk002_layout.toLayout).addrOf 152 = 0x40167e from c2a 152 0x40167e,
      rip_addr, show ((0x40167e : Int64) + 142050).toBitVec = outlenA from by decide]
    exact h2
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    dsimp only
    rw [store_byte10 (B := outbufA + BitVec.ofNat 64 (P + k)) (by kaddr; exact hA.symm),
      show (Layout.apply chunk002 chunk002_layout.toLayout).addrOf 152 = 0x40167e from c2a 152 0x40167e,
      rip_addr, show ((0x40167e : Int64) + 142050).toBitVec = outlenA from by decide]
    kaddr
    exact nvw_rot3 hs2
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r0
  refine .done _ ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · rfl
  · dsimp only
    rw [store_byte10 (B := outbufA + BitVec.ofNat 64 (P + k)) (by kaddr; exact hA.symm),
      show (Layout.apply chunk002 chunk002_layout.toLayout).addrOf 152 = 0x40167e from c2a 152 0x40167e,
      rip_addr, show ((0x40167e : Int64) + 142050).toBitVec = outlenA from by decide]
    simp only [ofNat_toNat_bv]
    exact hs2'
  · dsimp only
    rw [store_byte10 (B := outbufA + BitVec.ofNat 64 (P + k)) (by kaddr; exact hA.symm),
      show (Layout.apply chunk002 chunk002_layout.toLayout).addrOf 152 = 0x40167e from c2a 152 0x40167e,
      rip_addr, show ((0x40167e : Int64) + 142050).toBitVec = outlenA from by decide]
    simp only [ofNat_toNat_bv]
    exact hk2''

end tl


theorem nvw_z (j : Nat) (hj : j < 2 ^ 32) :
    BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat).toNat = BitVec.ofNat 32 j := by
  rw [sw64_ofNat hj]; congr 1; simp; omega

theorem toInt32_small {n : Nat} (h : n < 2 ^ 31) : (BitVec.ofNat 32 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

theorem nvw_addr56 (a : BitVec 64) (k : Nat) (hk : 16 ≤ k) (hk2 : k < 2 ^ 32) (c : Int64) (hc : c.toInt = -56) :
    a + BitVec.ofNat 64 k * BitVec.ofInt 64 ((1 : Nat) : Int) + BitVec.ofInt 64 c.toInt =
      a - 40#64 + BitVec.ofNat 64 (k - 16) := by
  rw [hc, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one,
    show BitVec.ofInt 64 (-56) = -56#64 from rfl]
  bv_omega

theorem loadAvx_rom (s : MachineData) (addr : BitVec 64) (ret : AvxWidth.W128.type → MachineData → Effects)
    (hal : isAligned 16 addr = true) (hd : addr ∉ s.dmem)
    (hr : Mem.loadBytes s.rom addr 16 = some revMaskBytes) :
    s.loadAvx addr .W128 ret true = Kraken.require_access Kraken.Effects.require_read_access addr
      (UInt64.ofNat 16) (fun _ => ret (.ofInt 128 (Int.ofBytes revMaskBytes)) s) := by
  have h1 : Mem.loadInt s.dmem addr 16 = none := loadInt_none (by decide) hd
  have h2 : Mem.loadInt s.rom addr 16 = some (Int.ofBytes revMaskBytes) := by
    simp [Mem.loadInt, hr]
  simp only [MachineData.loadAvx, show AvxWidth.W128.bytes = 16 from rfl, hal, h1, h2]
  rfl

theorem nvw_swz (old : ZmmValue) (new : BitVec 128) :
    BitVec.setWidth 128 (BitVec.replaceLow (w := 512) old new) = new :=
  setWidth_replaceLow (w := 512) old new (by decide)

theorem nvw_simd_mem {m0 : Mem 64} {T B : List UInt8} {F : Mem 64 → Prop} {rsp : BitVec 64} (k P : Nat)
    (hk1 : 16 ≤ k) (hk2 : k ≤ 20) (hP : P + 16 ≤ 65536) (hT : T.length = 40) (hB : B.length = 65536)
    (hmem : m0 =⋆ Eq (T.At rsp) ⋆ (Eq (B.At outbufA) ⋆ F)) (z : BitVec 512) (addr : BitVec 64)
    (ha : addr = outbufA + BitVec.ofNat 64 P) :
    (Mem.storeInt m0 addr 16 (BitVec.ofNat 128 (BitVec.replaceLow
      (BitVec.replaceLow z (BitVec.ofInt 128 (Int.ofBytes ((T.drop (k - 16)).take 16))))
      ((BitVec.ofInt 128 (Int.ofBytes ((T.drop (k - 16)).take 16))).shuffleBytes
        (BitVec.ofInt 128 (Int.ofBytes revMaskBytes)))).toNat).toInt =⋆
      Eq (T.At rsp) ⋆ (Eq ((ovw B P ((T.drop (k - 16)).take 16).reverse).At outbufA) ⋆ F)) ∧
    SameKeys m0 (Mem.storeInt m0 addr 16 (BitVec.ofNat 128 (BitVec.replaceLow
      (BitVec.replaceLow z (BitVec.ofInt 128 (Int.ofBytes ((T.drop (k - 16)).take 16))))
      ((BitVec.ofInt 128 (Int.ofBytes ((T.drop (k - 16)).take 16))).shuffleBytes
        (BitVec.ofInt 128 (Int.ofBytes revMaskBytes)))).toNat).toInt) := by
  simp only [BitVec.ofNat_toNat, setWidth_replaceLow _ _ (show 128 ≤ 512 by decide)]
  have hD : ((T.drop (k - 16)).take 16).length = 16 := by simp; omega
  unfold Mem.storeInt
  rw [rev16 _ hD]
  subst ha
  have hm2 := nvw_swap hmem
  constructor
  · have := bytes_store hm2 P ((T.drop (k - 16)).take 16).reverse (by simp; omega) (by omega)
    unfold ovw; exact nvw_swap (by simpa using this)
  · exact bytes_sameKeys hm2 P _ (by simp; omega) (by omega)

section md
attribute [local instance] chunk002_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem wr_mid (s : MachineData) (k P : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 20) (hP : P + k + 1 ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (F : Mem 64 → Prop)
    (hr10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 P) (hrom : RomOk s)
    (hmem : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k - 1) ∧ SameKeys s.dmem st.data.dmem ∧
        ((k ≤ 15 ∧ st.pc = chunk002.toExecutable.addrOf 58 ∧
            st.data.regs.rax.toBitVec = BitVec.ofNat 64 (k - 1) ∧
            st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 k ∧
            st.data.regs.rdx.toBitVec = BitVec.ofNat 64 P ∧ st.data.dmem = s.dmem) ∨
          (16 ≤ k ∧ (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
              (Eq ((ovw B P ((T.drop (k - 16)).take 16).reverse).At outbufA) ⋆ F)) ∧
            ((k = 16 ∧ st.pc = chunk002.toExecutable.addrOf 146) ∨
              (17 ≤ k ∧ st.pc = chunk002.toExecutable.addrOf 58 ∧
                st.data.regs.rax.toBitVec = BitVec.ofNat 64 (k - 17) ∧
                st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (k - 16) ∧
                st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (P + 16))))))
      ⟨s, chunk002.toExecutable.addrOf 45⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  rw [nvw_idx32 _ k 1 _ hr10 (by omega) (by omega) (by decide)]
  sym => kstep 3; tactic =>
  rename_i v st0
  simp only [nvw_z _ (show k - 1 < 2 ^ 32 by omega)]
  have hv : v = BitVec.ofNat 32 (k - 1) - BitVec.ofNat 32 14 := by
    simp (config := { zetaDelta := true }) only [v, Nat.shiftRight_zero, nvw_z _ (show k - 1 < 2 ^ 32 by omega)]
  clear_value v st0; subst hv
  have hc0 : ((BitVec.ofNat 32 (k - 1) - 14#32).msb !=
      ((BitVec.ofNat 32 (k - 1) - 14#32).toInt != (BitVec.ofNat 32 (k - 1)).toInt - 14) ||
      BitVec.ofNat 32 (k - 1) - 14#32 == BitVec.zero 32) = decide (k - 1 ≤ 14) := by
    have := cond_le32 (BitVec.ofNat 32 (k - 1)) 14#32
    rw [toInt32_small (by omega)] at this ⊢
    rw [show (14#32).toInt = 14 from rfl] at this
    rw [this]; simp only [decide_eq_decide]; omega
  rw [hc0]
  by_cases hk15 : k ≤ 15
  · have hc : decide (k - 1 ≤ 14) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; kstep 3; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, sw3264 _, sameKeys_refl _,
      Or.inl ⟨hk15, rfl, sw64_ofNat (by omega), hr9, hr8, rfl⟩⟩
  · have hc : decide (k - 1 ≤ 14) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; kstep 3; tactic =>
    rw [ofNat32_toNat, hr10, signExtend_ofNat32 (by omega)]
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
    rename_i v st1
    have hv : v = BitVec.ofNat 32 (k - 16) := by
      simp (config := { zetaDelta := true }) only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hr9]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    clear_value v st1; subst hv
    have hR : BitVec.setWidth 64 (s.regs.r8.toBitVec + BitVec.ofInt 64 (Int64.toInt 16)) =
        BitVec.ofNat 64 (P + 16) := by
      rw [BitVec.setWidth_eq, hr8, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from by decide]; bv_omega
    rw [hR]
    have hG1 := bytes_focus hmem (k - 16) 16 (by omega) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hG1 ?_
      kaddr
      exact (nvw_addr56 _ k (by omega) (by omega) _ (by decide)).symm
    case h_len => tactic =>
      simp only [List.length_take, List.length_drop, hT]; omega
    kstep 1
    tactic =>
    rw [show (Layout.apply chunk002 chunk002_layout.toLayout).addrOf 54 = 0x4014dd from c2a 54 0x4014dd]
    simp only [rip_addr]
    rw [show ((0x4014dd : Int64) + 64323).toBitVec = revMaskA from by decide]
    rw [loadAvx_rom _ _ _ (by decide) (by exact hrom.2) (by exact hrom.1)]
    simp only [BitVec.ofNat_toNat, nvw_swz]
    rw [show (4199645 : Int64) = (Layout.apply chunk002 chunk002_layout.toLayout).addrOf 54 from
      (c2a 54 0x4014dd).symm]
    have hG2 := bytes_focus (nvw_swap hmem) P 16 (by omega) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hG2 ?_
      kaddr
      rw [hr8, show BitVec.ofInt 64 (Int64.toInt 4342144) = 4342144#64 from by decide]; bv_omega
    case h_len => tactic =>
      simp only [List.length_take, List.length_drop, hB]; omega
    kstep 2
    tactic =>
    rename_i v st2
    have hv : v = BitVec.ofNat 32 (k - 16) := by
      simp (config := { zetaDelta := true }) only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hr10]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    simp only [hv]
    rw [nvw_eqz32 _ (by omega)]
    have hSM := nvw_simd_mem (rsp := s.regs.rsp.toBitVec - 40#64) k P (by omega) (by omega) (by omega) hT hB hmem
      s.zmms.zmm0
    have hA : s.regs.r8.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342144) = outbufA + BitVec.ofNat 64 P := by
      rw [hr8, show BitVec.ofInt 64 (Int64.toInt 4342144) = 4342144#64 from by decide]; bv_omega
    by_cases h16 : k = 16
    · have hc : decide (k - 16 = 0) = true := by simp; omega
      simp only [hc, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, sw3264 _, ?_, Or.inr ⟨by omega, ?_, Or.inl ⟨h16, rfl⟩⟩⟩
      · exact (hSM _ hA).2
      · exact (hSM _ hA).1
    · have hc : decide (k - 16 = 0) = false := by simp; omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hr9' : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (k - 16))) = BitVec.ofNat 32 (k - 16) :=
        sw3264 _
      sym => kstep 0; kstep 1; tactic =>
      simp only [address_size, ofNat_toNat_u64, ofNat_toNat_bv, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
      rw [nvw_idx32 _ (k - 16) 1 _ hr9' (by omega) (by omega) (by decide), show k - 16 - 1 = k - 17 by omega,
        sw64_ofNat (show k - 17 < 2 ^ 32 by omega)]
      refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, sw3264 _, ?_, Or.inr ⟨by omega, ?_,
        Or.inr ⟨by omega, rfl, rfl, hr9', rfl⟩⟩⟩
      · exact (hSM _ hA).2
      · exact (hSM _ hA).1

end md

theorem rfr_trans {a b c : MachineData} (h1 : RFr a b) (h2 : RFr b c) : RFr a c :=
  ⟨h2.rsp.trans h1.rsp, h2.df, saved_trans h1.saved h2.saved, h2.rom.trans h1.rom⟩

theorem lsd_ins (T : List UInt8) (i : Nat) (d : UInt8) (L : List UInt8) (hi : i + 1 + L.length ≤ T.length) :
    (T.take i ++ [d] ++ T.drop (i + 1)).take (i + 1) ++ L ++
      (T.take i ++ [d] ++ T.drop (i + 1)).drop (i + 1 + L.length) = T.take i ++ (d :: L) ++ T.drop (i + (d :: L).length) := by
  have h1 : (T.take i ++ [d]).length = i + 1 := by simp; omega
  rw [List.take_left' h1, show i + 1 + L.length = (T.take i ++ [d]).length + L.length by omega,
    List.drop_append, List.drop_drop]
  simp only [List.append_assoc, List.cons_append, List.nil_append, h1, Nat.add_sub_cancel_left]
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append, List.length_cons,
    show i + (L.length + 1) = i + 1 + L.length by omega]

section lp
attribute [local instance] chunk002_layout

theorem wr_loop (v : Nat) : ∀ (i : Nat) (s : MachineData) (T : List UInt8) (F : Mem 64 → Prop),
    v < 2 ^ 64 → i + (lsd v).length ≤ 40 → T.length = 40 → s.df = false →
    s.regs.rdi.toBitVec = BitVec.ofNat 64 v → s.regs.rcx.toBitVec = BitVec.ofNat 64 (i + 1) →
    s.regs.r11.toBitVec = 0xcccccccccccccccd#64 →
    (s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ F) →
    Eventually (step1 chunk002.toExecutable)
      (fun st => RFr s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.pc = chunk002.toExecutable.addrOf 45 ∧
        st.data.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (i + (lsd v).length) ∧
        st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (i + (lsd v).length) ∧
        (st.data.dmem =⋆ Eq ((T.take i ++ lsd v ++ T.drop (i + (lsd v).length)).At
          (s.regs.rsp.toBitVec - 40#64)) ⋆ F) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 28⟩ := by
  refine Nat.strongRecOn v ?_
  intro v ih i s T F hv hi hT hdf hrdi hrcx hr11 hm
  have hl := lsd_eq v
  have hlp := lsd_length_pos v
  refine eventually_trans _ _ _ _ (wr_dig s v i hv (by omega) T hT F hdf hrdi hrcx hr11 hm) ?_
  rintro ⟨d, pc⟩ ⟨h1, h2, h3, h4, h5, h6⟩
  simp only at h1 h2 h3 h4 h5 h6 ⊢
  rcases h6 with ⟨h10, hpc, hdi, hcx⟩ | ⟨h10, hpc, hr10, hr9⟩
  · subst hpc
    have hlv : lsd v = (48 + v % 10).toUInt8 :: lsd (v / 10) := by
      rw [hl]; simp only [show ¬ v < 10 by omega, ↓reduceIte]
    have hi' : i + 1 + (lsd (v / 10)).length ≤ 40 := by rw [hlv] at hi; simp at hi; omega
    have hT' : (T.take i ++ [(48 + v % 10).toUInt8] ++ T.drop (i + 1)).length = 40 := by simp; omega
    rw [← h1.rsp] at h4
    refine eventually_weaken _ _ _ _ ?_ (ih (v / 10) (by omega) (i + 1) d _ F (by omega) hi' hT' h1.df hdi hcx
      (by rw [h2]; exact hr11) h4)
    rintro st ⟨g1, g2, g3, g4, g5, g6, g7⟩
    have hlen : (lsd v).length = (lsd (v / 10)).length + 1 := by rw [hlv]; simp
    refine ⟨rfr_trans h1 g1, g2.trans h3, g3, ?_, ?_, ?_, sameKeys_trans h5 g7⟩
    · rw [g4, hlen, Nat.add_assoc, Nat.add_comm 1]
    · rw [g5, hlen, Nat.add_assoc, Nat.add_comm 1]
    · rw [h1.rsp, lsd_ins T i _ _ (by omega)] at g6; rw [hlv]; exact g6
  · subst hpc
    have hlv : lsd v = [(48 + v % 10).toUInt8] := by rw [hl, if_pos h10]
    refine .done _ ⟨h1, h3, rfl, ?_, ?_, ?_, h5⟩
    · rw [hr10, hlv]; rfl
    · rw [hr9, hlv]; rfl
    · rw [hlv]; exact h4

end lp

theorem ovw_append' (B : List UInt8) (Q Q' : Nat) (D E : List UInt8) (hQ : Q' = Q + D.length)
    (h : Q + D.length + E.length ≤ B.length) : ovw (ovw B Q D) Q' E = ovw B Q (D ++ E) := by
  subst hQ; exact ovw_append B Q D E h

theorem ovw_nil (B : List UInt8) (Q : Nat) : ovw B Q [] = B := by simp [ovw]

theorem rev_split (L : List UInt8) (k : Nat) (hk : 16 ≤ k) :
    ((L.drop (k - 16)).take 16).reverse ++ (L.take (k - 16)).reverse = (L.take k).reverse := by
  rw [← List.reverse_append]
  congr 1
  rw [← List.take_add]; congr 1; omega

theorem romOk_of {s d : MachineData} (h : RomOk s) (hr : d.rom = s.rom) (hk : SameKeys s.dmem d.dmem) :
    RomOk d := by
  refine ⟨by rw [hr]; exact h.1, fun hm => h.2 ((hk _).1 hm)⟩

section dg
attribute [local instance] chunk002_layout

theorem wr_fin (f : MachineData) (ra : Int64) (k P len0 : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 19)
    (hP : P + 20 ≤ 65536) (T B D : List UInt8) (hB : B.length = 65536) (hD : D.length = k) (G : Mem 64 → Prop)
    (rsp : BitVec 64) (hrsp : f.regs.rsp.toBitVec = rsp)
    (hrcx : f.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k - 1))
    (hr8 : f.regs.r8.toBitVec = BitVec.ofNat 64 P)
    (hm : f.dmem =⋆ Eq (T.At (rsp - 40#64)) ⋆ (Eq ((ovw B P D).At outbufA) ⋆
      (cell 8 outlenA len0 ⋆ (RetCell ra rsp ⋆ G)))) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = rsp + 8 ∧
        SavedRegs f st.data ∧ st.data.df = f.df ∧ st.data.rom = f.rom ∧
        (st.data.dmem =⋆ cell 8 outlenA ((P + k + 1 : Nat) : Int) ⋆
          (Eq ((ovw B P (D ++ [10])).At outbufA) ⋆ (RetCell ra rsp ⋆ (Eq (T.At (rsp - 40#64)) ⋆ G)))) ∧
        SameKeys f.dmem st.data.dmem)
      ⟨f, chunk002.toExecutable.addrOf 146⟩ := by
  subst hrsp
  have hm' : f.dmem =⋆ cell 8 outlenA len0 ⋆ (Eq ((ovw B P D).At outbufA) ⋆
      (RetCell ra f.regs.rsp.toBitVec ⋆ (Eq (T.At (f.regs.rsp.toBitVec - 40#64)) ⋆ G))) := by ecancel
  have hW := wr_tail f ra k P len0 hk1 (by omega) (by omega) _
    (by rw [ovw_length _ _ _ (by omega)]; exact hB) _ hrcx hr8 hm'
  refine eventually_weaken _ _ _ _ ?_ hW
  rintro st ⟨t1, t2, t3, t4, t5, t6, t7⟩
  refine ⟨t1, t2, t3, t4, t5, ?_, t7⟩
  subst hD
  rw [ovw_append _ _ _ _ (by simp; omega)] at t6
  exact t6

set_option maxRecDepth 100000 in
theorem wr_digits (s : MachineData) (ra : Int64) (u P len0 : Nat) (hu : u ≤ 2 ^ 63) (hP : P + 20 ≤ 65536)
    (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536) (G : Mem 64 → Prop)
    (hdf : s.df = false) (hrom : RomOk s)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 u) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 1)
    (hr11 : s.regs.r11.toBitVec = 0xcccccccccccccccd#64) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 P)
    (hm : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆
      (cell 8 outlenA len0 ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G)))) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        SavedRegs s st.data ∧ st.data.df = false ∧ st.data.rom = s.rom ∧
        (st.data.dmem =⋆ cell 8 outlenA ((P + (lsd u).length + 1 : Nat) : Int) ⋆
          (Eq ((ovw B P ((lsd u).reverse ++ [10])).At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆
            (Eq ((lsd u ++ T.drop (lsd u).length).At (s.regs.rsp.toBitVec - 40#64)) ⋆ G)))) ∧
        SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 28⟩ := by
  have hk1 := lsd_length_pos u
  have hk2 := lsd_length_le u (by omega)
  generalize hkk : (lsd u).length = k at hk1 hk2 ⊢
  refine eventually_trans _ _ _ _ (wr_loop u 0 s T _ (by omega) (by omega) hT hdf hrdi
    (by simpa using hrcx) hr11 hm) ?_
  rintro ⟨d, pc⟩ ⟨h1, h2, h3, h4, h5, h6, h7⟩
  simp only [hkk, List.take_zero, List.nil_append, Nat.zero_add] at h1 h2 h3 h4 h5 h6 h7 ⊢
  subst h3
  have hT' : (lsd u ++ T.drop k).length = 40 := by simp; omega
  have hTk : (lsd u ++ T.drop k).take k = lsd u := by
    rw [List.take_left' hkk]
  have hd : d.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [h1.rsp]
  have h6' : d.dmem =⋆ Eq ((lsd u ++ T.drop k).At (d.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆
      (cell 8 outlenA len0 ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) := by rw [hd]; exact h6
  refine eventually_trans _ _ _ _ (wr_mid d k P hk1 (by omega) (by omega) _ B hT' hB _ h4 h5
    (by rw [h2]; exact hr8) (romOk_of hrom h1.rom h7) h6') ?_
  rintro ⟨e, pc⟩ ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩
  simp only at g1 g2 g3 g4 g5 g6 g7 g8 ⊢
  have he : e.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [g1, h1.rsp]
  have hDl : ((lsd u ++ T.drop k).take k).reverse.length = k := by simp; omega
  rcases g8 with ⟨hk15, hpc, hrax, hr9e, hrdx, hdm⟩ | ⟨hk16, hmem, (⟨h16, hpc⟩ | ⟨h17, hpc, hrax, hr9e, hrdx⟩)⟩
  · subst hpc
    have hm0 : e.dmem =⋆ Eq ((lsd u ++ T.drop k).At (e.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B P (((lsd u ++ T.drop k).take k).reverse.take 0)).At outbufA) ⋆
          (cell 8 outlenA len0 ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) := by
      rw [List.take_zero, ovw_nil, hdm, g1]; exact h6'
    refine eventually_trans _ _ _ _ (cp_run0 e k P hk1 hk15 (by omega) _ B hT' hB _ hrax hr9e hrdx hm0) ?_
    rintro ⟨f, pc⟩ ⟨⟨c1, c2, c3, c4, c5, c6⟩, hpc, hm3, hk3⟩
    simp only at c1 c2 c3 c4 c5 c6 hpc hm3 hk3 ⊢
    subst hpc
    rw [he] at hm3
    refine eventually_weaken _ _ _ _ ?_ (wr_fin f ra k P len0 hk1 hk2 hP _ B _ hB hDl G _ (by rw [c1, he])
      (by rw [c5]; exact g6) (by rw [c6, g5, h2]; exact hr8) hm3)
    rintro st ⟨t1, t2, t3, t4, t5, t6, t7⟩
    refine ⟨t1, t2, saved_trans h1.saved (saved_trans g2 (saved_trans c2 t3)),
      by rw [t4, c3, g3, h1.df], by rw [t5, c4, g4, h1.rom], ?_,
      sameKeys_trans h7 (sameKeys_trans g7 (sameKeys_trans hk3 t7))⟩
    rw [hTk] at t6; exact t6
  · subst hpc; subst h16
    rw [hd] at hmem
    have hm1 : e.dmem =⋆ Eq ((lsd u ++ T.drop 16).At (s.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw B P ((lsd u ++ T.drop 16).take 16).reverse).At outbufA) ⋆
          (cell 8 outlenA len0 ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) := by
      simpa using hmem
    refine eventually_weaken _ _ _ _ ?_ (wr_fin e ra 16 P len0 hk1 hk2 hP _ B _ hB hDl G _ he
      (by exact g6) (by rw [g5, h2]; exact hr8) hm1)
    rintro st ⟨t1, t2, t3, t4, t5, t6, t7⟩
    refine ⟨t1, t2, saved_trans h1.saved (saved_trans g2 t3),
      by rw [t4, g3, h1.df], by rw [t5, g4, h1.rom], ?_, sameKeys_trans h7 (sameKeys_trans g7 t7)⟩
    rw [hTk] at t6; exact t6
  · subst hpc
    have hm0 : e.dmem =⋆ Eq ((lsd u ++ T.drop k).At (e.regs.rsp.toBitVec - 40#64)) ⋆
        (Eq ((ovw (ovw B P (((lsd u ++ T.drop k).drop (k - 16)).take 16).reverse) (P + 16)
          (((lsd u ++ T.drop k).take (k - 16)).reverse.take 0)).At outbufA) ⋆
          (cell 8 outlenA len0 ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) := by
      rw [hd] at hmem; rw [List.take_zero, ovw_nil, he]; exact hmem
    refine eventually_trans _ _ _ _ (cp_run0 e (k - 16) (P + 16) (by omega) (by omega) (by omega) _ _ hT'
      (by rw [ovw_length _ _ _ (by simp [hB]; omega)]; exact hB) _ hrax hr9e hrdx hm0) ?_
    rintro ⟨f, pc⟩ ⟨⟨c1, c2, c3, c4, c5, c6⟩, hpc, hm3, hk3⟩
    simp only at c1 c2 c3 c4 c5 c6 hpc hm3 hk3 ⊢
    subst hpc
    rw [ovw_append' _ _ _ _ _ (by simp; omega) (by simp [hB]; omega), rev_split _ _ (by omega), he] at hm3
    refine eventually_weaken _ _ _ _ ?_ (wr_fin f ra k P len0 hk1 hk2 hP _ B _ hB hDl G _ (by rw [c1, he])
      (by rw [c5]; exact g6) (by rw [c6, g5, h2]; exact hr8) hm3)
    rintro st ⟨t1, t2, t3, t4, t5, t6, t7⟩
    refine ⟨t1, t2, saved_trans h1.saved (saved_trans g2 (saved_trans c2 t3)),
      by rw [t4, c3, g3, h1.df], by rw [t5, c4, g4, h1.rom], ?_,
      sameKeys_trans h7 (sameKeys_trans g7 (sameKeys_trans hk3 t7))⟩
    rw [hTk] at t6; exact t6

end dg

theorem msb_ofInt64 (x : Int) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).msb = decide (x < 0) := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_ofInt]
  congr 1
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

theorem ofInt_natAbs_pos (x : Int) (h : 0 ≤ x) : BitVec.ofInt 64 x = BitVec.ofNat 64 x.natAbs := by
  rw [show x = (x.natAbs : Int) by omega, BitVec.ofInt_natCast]; simp

theorem ofInt_natAbs_neg (x : Int) (h : x < 0) : -BitVec.ofInt 64 x = BitVec.ofNat 64 x.natAbs := by
  rw [← BitVec.ofInt_neg, show -x = (x.natAbs : Int) by omega, BitVec.ofInt_natCast]

theorem store_byte45 {m : Mem 64} {A B : BitVec 64} (hA : A = B) :
    Mem.storeInt m A 1 45 = m.storeBytes B [45] := by
  subst hA; rfl

section sg
attribute [local instance] chunk002_layout

set_option maxRecDepth 100000 in
theorem wr_sign (s : MachineData) (x : Int) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63) (L : Nat) (hL : L + 1 ≤ 65536)
    (T B : List UInt8) (hB : B.length = 65536) (F : Mem 64 → Prop) (hdf : s.df = false)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofInt 64 x) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 L)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (L + 1))
    (hm : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆ F)) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.pc = chunk002.toExecutable.addrOf 28 ∧ RFr s st.data ∧
        st.data.regs.rdi.toBitVec = BitVec.ofNat 64 x.natAbs ∧ st.data.regs.rcx.toBitVec = BitVec.ofNat 64 1 ∧
        st.data.regs.r11.toBitVec = 0xcccccccccccccccd#64 ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 (L + if x < 0 then 1 else 0) ∧
        (st.data.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆
          (Eq ((if x < 0 then ovw B L [45] else B).At outbufA) ⋆ F)) ∧
        SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 20⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i a af
  have ha : a = BitVec.ofInt 64 x := by
    simp (config := { zetaDelta := true }) only [a, hr9, BitVec.and_self, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value a; subst ha
  rw [msb_ofInt64 x hx1 hx2]
  by_cases hneg : x < 0
  · have hd : decide (x < 0) = true := by simp [hneg]
    rw [hd]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    have hA : s.regs.r8.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342144) = outbufA + BitVec.ofNat 64 L := by
      rw [hr8, show BitVec.ofInt 64 (Int64.toInt 4342144) = 4342144#64 from by decide]; bv_omega
    have hm2 := nvw_swap hm
    obtain ⟨G2, hG2⟩ := byte_focus hm2 L (by omega) (by omega)
    sym =>
    kstep 2
    case h_mem => tactic =>
      refine sep_at_eq hG2 ?_
      kaddr
      exact hA.symm
    case h_len => exact rfl
    kstep 7
    tactic =>
    rename_i nv st3
    refine .done _ ⟨rfl, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · simp (config := { zetaDelta := true }) only [nv, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hr9]
      exact ofInt_natAbs_neg x hneg
    · simp only [hneg, ↓reduceIte]; exact hrax
    · dsimp only
      simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
        BitVec.setWidth_eq]
      rw [store_byte45 hA]
      simp only [hneg, ↓reduceIte]; unfold ovw
      exact nvw_swap (bytes_store hm2 L [45] (by simp; omega) (by omega))
    · dsimp only
      simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
        BitVec.setWidth_eq]
      rw [store_byte45 hA]
      exact bytes_sameKeys hm2 L [45] (by simp; omega) (by omega)
  · have hd : decide (x < 0) = false := by simp [hneg]
    rw [hd]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    sym => kstep 4; tactic =>
    refine .done _ ⟨rfl, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, ?_, rfl, rfl, ?_, ?_, sameKeys_refl _⟩
    · exact hr9.trans (ofInt_natAbs_pos x (by omega))
    · simp only [hneg, ↓reduceIte, Nat.add_zero]; exact hr8
    · simp only [hneg, ↓reduceIte]; exact hm

end sg

section en
attribute [local instance] chunk002_layout

set_option maxRecDepth 100000 in
theorem wr_entry (s : MachineData) (x : Int) (L : Nat) (hL : L ≤ 65536) (F : Mem 64 → Prop)
    (hdf : s.df = false) (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 x)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ F) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => RFr s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.r9.toBitVec = BitVec.ofInt 64 x ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 L ∧
        ((L ≤ 65512 ∧ st.pc = chunk002.toExecutable.addrOf 20 ∧
            st.data.regs.rax.toBitVec = BitVec.ofNat 64 (L + 1)) ∨
          (65512 < L ∧ st.pc = chunk002.toExecutable.addrOf 8 ∧
            st.data.regs.rdi.toBitVec = 1#64 ∧ st.data.regs.rsi.toBitVec = outbufA)))
      ⟨s, chunk002.toExecutable.addrOf 0⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c2a 1 0x401417]
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep 4
  tactic =>
  rename_i v st0
  have hv : v = BitVec.ofNat 64 L - 65512#64 := by
    simp (config := { zetaDelta := true }) only [v, ofInt_cell8, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hc : ((BitVec.ofNat 64 L - 65512#64).unsigned != (BitVec.ofNat 64 L).unsigned - (65512#64).unsigned ||
      BitVec.ofNat 64 L - 65512#64 == BitVec.zero 64) = decide (L ≤ 65512) := by
    rw [cf_sub64, zf_sub64]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega)]
    by_cases h : L ≤ 65512 <;> simp [h] <;> omega
  simp only [hv, ofInt_cell8, ofNat_toNat_bv, hc]
  by_cases hle : L ≤ 65512
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ ⟨⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, hrdi, rfl, Or.inl ⟨trivial, rfl, ?_⟩⟩
    rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from by decide]
    apply BitVec.eq_of_toNat_eq; simp
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 3; tactic =>
    exact .done _ ⟨⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, hrdi, rfl, Or.inr ⟨by omega, rfl, rfl, rfl⟩⟩

end en

structure WrFl (t : MachineData) (x : Int) (len w : Nat) (s : MachineData) (m0 : Mem 64) : Prop where
  fr : RFr t s
  rdi : s.regs.rdi.toBitVec = 1#64
  rsi : s.regs.rsi.toBitVec = outbufA + BitVec.ofNat 64 w
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (len - w)
  r9 : s.regs.r9.toBitVec = BitVec.ofInt 64 x
  dmem : s.dmem = m0

section fl
attribute [local instance] chunk002_layout

set_option maxRecDepth 100000 in
theorem wr_pre_sys (t : MachineData) (x : Int) (m0 : Mem 64) (s : MachineData) (len w : Nat)
    (hinv : WrFl t x len w s m0) :
    Eventually (step1 chunk002.toExecutable)
      (fun st' => st'.pc = chunk002.toExecutable.addrOf 11 ∧ WrFl t x len w st'.data m0 ∧
        st'.data.regs.rax.toNat = 1 ∧ st'.data.regs.rdx.toBitVec = BitVec.ofNat 64 (len - w))
      ⟨s, chunk002.toExecutable.addrOf 8⟩ := by
  obtain ⟨hf, hrdi, hrsi, hr8, hr9, hdm⟩ := hinv
  sym =>
  kstep 3
  tactic =>
  exact .done _ ⟨rfl, ⟨⟨hf.rsp, hf.df, hf.saved, hf.rom⟩, hrdi, hrsi, hr8, hr9, hdm⟩, by simp [hrdi]; rfl, hr8⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem wr_post_sys (t : MachineData) (x : Int) (m0 : Mem 64) (s : MachineData) (len w c : Nat)
    (hinv : WrFl t x len w s m0) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c) (hc : 1 ≤ c)
    (hc' : c ≤ len - w) (hlen : len ≤ 65536) :
    Eventually (step1 chunk002.toExecutable)
      (fun st' => (w + c < len ∧ st'.pc = chunk002.toExecutable.addrOf 8 ∧
          WrFl t x len (w + c) st'.data m0) ∨
        (w + c = len ∧ st'.pc = chunk002.toExecutable.addrOf 20 ∧ RFr t st'.data ∧
          st'.data.regs.r8.toBitVec = BitVec.ofNat 64 0 ∧ st'.data.regs.rax.toBitVec = BitVec.ofNat 64 (0 + 1) ∧
          st'.data.regs.r9.toBitVec = BitVec.ofInt 64 x ∧ st'.data.dmem = m0))
      ⟨s, chunk002.toExecutable.addrOf 12⟩ := by
  obtain ⟨hf, hrdi, hrsi, hr8, hr9, hdm⟩ := hinv
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : (v == BitVec.zero 64) = false := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, beq_eq_false_iff_ne]
    intro h; have := congrArg BitVec.toNat h
    simp [BitVec.toNat_sub] at this; omega
  clear_value v
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  rename_i v2 _
  have hv2 : v2 = BitVec.ofNat 64 c := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value v2; subst hv2
  have h1 : (BitVec.ofNat 64 c == BitVec.zero 64) = false := bv_ne_zero (by simp; omega)
  have h2 : (BitVec.ofNat 64 c).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [h1, h2]
  sym => kstep 1; tactic =>
  simp only [ite_False']
  sym => kstep 0; kstep 3; tactic =>
  rename_i v4 _ v3 _
  have hv3 : v3 = BitVec.ofNat 64 (len - (w + c)) := by
    simp (config := { zetaDelta := true }) only [hrax, hr8, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]; omega
  have hv4 : v4 = outbufA + BitVec.ofNat 64 (w + c) := by
    simp (config := { zetaDelta := true }) only [hrax, hrsi, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.ofNat_add]; bv_omega
  simp only [hv3, hv4]
  by_cases hd : w + c = len
  · have h3 : (BitVec.ofNat 64 (len - (w + c)) == BitVec.zero 64) = true := by
      rw [hd, Nat.sub_self]; rfl
    simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine .done _ (Or.inr ⟨hd, rfl, ⟨hf.rsp, hf.df, hf.saved, hf.rom⟩, by rw [hd, Nat.sub_self], rfl, hr9, hdm⟩)
  · have h3 : (BitVec.ofNat 64 (len - (w + c)) == BitVec.zero 64) = false :=
      bv_ne_zero (by simp; omega)
    simp only [h3, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨by omega, rfl, ⟨⟨hf.rsp, hf.df, hf.saved, hf.rom⟩, hrdi, rfl,
      by simp only, hr9, hdm⟩⟩)

end fl

theorem decimal_lsd (x : Int) : decimal x = (if x < 0 then [45] else []) ++ (lsd x.natAbs).reverse := by
  rw [lsd_reverse]; simp only [decimal, digitsOf]

section rs
attribute [local instance] chunk002_layout

set_option maxRecDepth 100000 in
theorem wr_rest (s : MachineData) (ra : Int64) (x : Int) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (L len0 : Nat) (hL : L ≤ 65512) (T B : List UInt8) (hT : T.length = 40) (hB : B.length = 65536)
    (G : Mem 64 → Prop) (hdf : s.df = false) (hrom : RomOk s)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofInt 64 x) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 L)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (L + 1))
    (hm : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (B.At outbufA) ⋆
      (cell 8 outlenA len0 ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G)))) :
    Eventually (step1 chunk002.toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        SavedRegs s st.data ∧ st.data.df = false ∧ st.data.rom = s.rom ∧
        (∃ T' : List UInt8, T'.length = 40 ∧
          (st.data.dmem =⋆ cell 8 outlenA ((L + (decimal x ++ [10]).length : Nat) : Int) ⋆
            (Eq ((ovw B L (decimal x ++ [10])).At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆
              (Eq (T'.At (s.regs.rsp.toBitVec - 40#64)) ⋆ G))))) ∧
        SameKeys s.dmem st.data.dmem)
      ⟨s, chunk002.toExecutable.addrOf 20⟩ := by
  refine eventually_trans _ _ _ _ (wr_sign s x hx1 hx2 L (by omega) T B hB _ hdf hr9 hr8 hrax hm) ?_
  rintro ⟨d, pc⟩ ⟨hpc, h1, hrdi, hrcx, hr11, hr8', hm', hk⟩
  simp only at hpc h1 hrdi hrcx hr11 hr8' hm' hk ⊢
  subst hpc
  have hd : d.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [h1.rsp]
  have hB' : (if x < 0 then ovw B L [45] else B).length = 65536 := by
    split
    · rw [ovw_length _ _ _ (by simp; omega)]; exact hB
    · exact hB
  have hm'' : d.dmem =⋆ Eq (T.At (d.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq ((if x < 0 then ovw B L [45] else B).At outbufA) ⋆
        (cell 8 outlenA len0 ⋆ (RetCell ra d.regs.rsp.toBitVec ⋆ G))) := by rw [hd]; exact hm'
  have hu : x.natAbs ≤ 2 ^ 63 := by omega
  refine eventually_weaken _ _ _ _ ?_ (wr_digits d ra x.natAbs (L + if x < 0 then 1 else 0) len0 hu
    (by split <;> omega) T _ hT hB' G h1.df (romOk_of hrom h1.rom hk) hrdi hrcx hr11 hr8' hm'')
  rintro st ⟨t1, t2, t3, t4, t5, t6, t7⟩
  refine ⟨t1, by rw [t2, hd], saved_trans h1.saved t3, t4, by rw [t5, h1.rom],
    ⟨lsd x.natAbs ++ T.drop (lsd x.natAbs).length,
      by have := lsd_length_le x.natAbs (by omega); simp; omega, ?_⟩,
    sameKeys_trans hk t7⟩
  rw [hd] at t6
  have hlen : ((L + if x < 0 then 1 else 0) + (lsd x.natAbs).length + 1 : Nat) =
      L + (decimal x ++ [10]).length := by
    rw [decimal_lsd]; split <;> simp <;> omega
  rw [hlen] at t6
  by_cases hneg : x < 0
  · simp only [hneg, ↓reduceIte] at t6
    rw [ovw_append' _ _ _ _ _ (by simp) (by simp [hB, List.length_reverse]; have := lsd_length_le x.natAbs (by omega); omega)] at t6
    have hE : [45] ++ ((lsd x.natAbs).reverse ++ [10]) = decimal x ++ [10] := by
      rw [decimal_lsd]; simp [hneg]
    rw [hE] at t6; exact t6
  · simp only [hneg, ↓reduceIte, Nat.add_zero] at t6
    have hE : (lsd x.natAbs).reverse ++ [10] = decimal x ++ [10] := by
      rw [decimal_lsd]; simp [hneg]
    rw [hE] at t6; exact t6

end rs

section pr
attribute [local instance] chunk002_layout

set_option maxRecDepth 100000 in
theorem wrC_sys : sparseProg[256 + 11]? = some syscallD := by
  have := sparseProg_getElem? 2 (by decide) 11 (by decide)
  rw [chunk002_off] at this
  rw [this]; decide

theorem run002 {P : Proc → Prop} {os : OS} {s : MachineData} {k : Nat} {Q : MachineState → Prop}
    (hk : k ≤ 173)
    (h : Eventually (step1 chunk002.toExecutable) Q ⟨s, chunk002.toExecutable.addrOf k⟩)
    (hQ : ∀ m, Q m → Eventually (Proc.step sparseImage) P ⟨m, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, sparseProg.toExecutable.addrOf (256 + k)⟩, os, none⟩ := by
  rw [← chunk002_addrOf' k hk]
  exact lift (by rw [sparseImage_exe]; exact chunk002_eventually' h) hQ

theorem pc002 {k : Nat} (hk : k ≤ 173) {m : MachineState} (h : m.pc = chunk002.toExecutable.addrOf k) :
    m = ⟨m.data, sparseProg.toExecutable.addrOf (256 + k)⟩ := by
  rw [← chunk002_addrOf' k hk, ← h]

theorem wr_flush (t : MachineData) (x : Int) (m0 : Mem 64) (len : Nat) (buf : List UInt8)
    (F : Mem 64 → Prop) (hbuf : m0 =⋆ Eq (buf.At outbufA) ⋆ F) (hlen : len ≤ buf.length)
    (hlen' : len ≤ 65536) (hbl : buf.length ≤ 2 ^ 64) (O0 I0 : List UInt8) (Q : Proc → Prop)
    (k : ∀ (s : MachineData) (os : OS), os.stdin = I0 → RFr t s → s.regs.r8.toBitVec = BitVec.ofNat 64 0 →
      s.regs.rax.toBitVec = BitVec.ofNat 64 (0 + 1) → s.regs.r9.toBitVec = BitVec.ofInt 64 x →
      s.dmem = m0 → os.out.flatMap (·.2) = O0 ++ buf.take len → (∀ y ∈ os.out, y.1 = 1) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sparseProg.toExecutable.addrOf (256 + 20)⟩, os, none⟩) :
    ∀ (d w : Nat) (s : MachineData) (os : OS), len - w = d → w < len → WrFl t x len w s m0 →
      os.stdin = I0 → os.out.flatMap (·.2) = O0 ++ buf.take w → (∀ y ∈ os.out, y.1 = 1) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sparseProg.toExecutable.addrOf (256 + 8)⟩, os, none⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro w s os hd hw hinv hst hout hfd
  refine run002 (by omega) (wr_pre_sys t x m0 s len w hinv) fun m ⟨hpc, hinv', hrax, hrdx⟩ => ?_
  rw [pc002 (by omega) hpc]
  obtain ⟨hf, hrdi, hrsi, hr8, hr9, hdm⟩ := hinv'
  refine sparse_sys_write wrC_sys (hdm ▸ hbuf) hbl w (len - w) (by omega) (by omega) hrax
    (by rw [toNat_of_toBitVec hrdi]; rfl) hrsi (by rw [toNat_of_toBitVec hrdx, BitVec.toNat_ofNat]; omega)
    fun rcx r11 c hc1 hc2 => ?_
  obtain ⟨hout', hfd'⟩ := out_snoc (c := c) hout hfd
  have hinv2 : WrFl t x len w
      { m.data with regs := sysRegs m.data.regs rcx r11 (BitVec.ofNat 64 c) } m0 := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sysRegs, Reg64s.set64, *]
    all_goals first | exact hf.rsp | exact hf.df | exact hf.rom | exact hf.saved
  refine run002 (k := 12) (by omega)
    (wr_post_sys t x m0 _ len w c hinv2 (by simp [sysRegs, Reg64s.set64]) hc1 hc2 hlen') ?_
  rintro m' (⟨hlt, hpc', hinv3⟩ | ⟨heq, hpc', hf3, hr83, hrax3, hr93, hdm3⟩)
  · rw [pc002 (by omega) hpc']
    exact ih (len - (w + c)) (by omega) (w + c) _ _ rfl hlt hinv3 hst hout' hfd'
  · rw [pc002 (by omega) hpc']
    exact k _ _ hst hf3 hr83 hrax3 hr93 hdm3 (heq ▸ hout') hfd'

end pr

theorem decimal_length_le (x : Int) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63) :
    (decimal x ++ [10]).length ≤ 21 := by
  rw [decimal_lsd]
  have := lsd_length_le x.natAbs (by omega)
  split <;> simp <;> omega

theorem wr_post_mem {m : Mem 64} {rsp : BitVec 64} {ra : Int64} {T' : List UInt8} (hT' : T'.length = 40)
    {out : List (Nat × List UInt8)} {O E buf : List UInt8} {L : Nat} {R : Mem 64 → Prop}
    (hbl : buf.length = 65536) (hLE : L + E.length ≤ 65536) (hfd : ∀ y ∈ out, y.1 = 1)
    (hO : out.flatMap (·.2) ++ buf.take L = O)
    (h : m =⋆ cell 8 outlenA ((L + E.length : Nat) : Int) ⋆ (Eq ((ovw buf L E).At outbufA) ⋆
      (RetCell ra rsp ⋆ (Eq (T'.At (rsp - 40#64)) ⋆ R)))) :
    m =⋆ Owned 8 rsp ⋆ (Reserve 40 rsp ⋆ (OutState out (O ++ E) ⋆ R)) := by
  have q1 : m =⋆ Eq (T'.At (rsp - 40#64)) ⋆ (RetCell ra rsp ⋆
      (cell 8 outlenA ((L + E.length : Nat) : Int) ⋆ Eq ((ovw buf L E).At outbufA) ⋆ R)) := by ecancel
  have q2 := Owned.intro q1 hT'
  have q3 : m =⋆ RetCell ra rsp ⋆ (Owned 40 (rsp - 40#64) ⋆
      (cell 8 outlenA ((L + E.length : Nat) : Int) ⋆ Eq ((ovw buf L E).At outbufA) ⋆ R)) := by ecancel
  have q4 := Owned.intro q3 (Int.toBytes_length _ _)
  have q5 : m =⋆ cell 8 outlenA ((L + E.length : Nat) : Int) ⋆ Eq ((ovw buf L E).At outbufA) ⋆
      (Owned 8 rsp ⋆ (Owned 40 (rsp - 40#64) ⋆ R)) := by ecancel
  have q6 := OutState.intro (out := out) (O := O ++ E) (L + E.length) (ovw buf L E)
    (by rw [ovw_length _ _ _ (by omega)]; exact hbl) (by simp only [bufCap]; omega) hfd
    (by rw [ovw_take _ _ _ (by omega), ← hO, List.append_assoc]) q5
  show m =⋆ Owned 8 rsp ⋆ (Owned 40 (rsp - 40#64) ⋆ (OutState out (O ++ E) ⋆ R))
  ecancel

section top
attribute [local instance] chunk002_layout

noncomputable def sparseNvWrite : Int64 := sparseProg.toExecutable.addrOf 256

theorem sparse_nv_write_spec (x : Int) (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseNvWrite ra
      (fun os t => SysV.Call 40 (OutState os.out O ⋆ R) ra t ∧ RomOk t ∧
        t.regs.rdi.toBitVec = BitVec.ofInt 64 x ∧ -2 ^ 63 ≤ x ∧ x < 2 ^ 63)
      (fun os t os' s => os'.stdin = os.stdin ∧
        SysV.Ret 40 (OutState os'.out (O ++ decimal x ++ [10]) ⋆ R) ra t s ∧ s.rom = t.rom ∧
        SameKeys t.dmem s.dmem) := by
  rintro os t ⟨⟨_, hdf, hm⟩, hrom, hrdi, hx1, hx2⟩
  have h1 : t.dmem =⋆ OutState os.out O ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Owned 40 (t.regs.rsp.toBitVec - 40#64) ⋆ R)) := nvw_rot3 hm
  obtain ⟨len, buf, hbl, hlen, hfd, hO, h2⟩ := OutState.elim h1
  have h2' : t.dmem =⋆ Owned 40 (t.regs.rsp.toBitVec - 40#64) ⋆ (cell 8 outlenA len ⋆
      (Eq (buf.At outbufA) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) := by ecancel
  obtain ⟨T, hT, h3⟩ := Owned.elim h2'
  have h4 : t.dmem =⋆ Eq (T.At (t.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (buf.At outbufA) ⋆
      (cell 8 outlenA len ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) := by ecancel
  have h5 : t.dmem =⋆ cell 8 outlenA len ⋆ (Eq (T.At (t.regs.rsp.toBitVec - 40#64)) ⋆
      (Eq (buf.At outbufA) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) := by ecancel
  have hb : buf.length = 65536 := hbl
  unfold sparseNvWrite
  rw [show sparseProg.toExecutable.addrOf 256 = sparseProg.toExecutable.addrOf (256 + 0) from rfl]
  refine run002 (k := 0) (by omega) (wr_entry t x len (by simp only [bufCap] at hlen; omega) _ hdf hrdi h5) ?_
  rintro m ⟨hf, hdm, hr9, hr8, (⟨hle, hpc, hrax⟩ | ⟨hgt, hpc, hrdi', hrsi⟩)⟩
  · rw [pc002 (by omega) hpc]
    have hd : m.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hf.rsp]
    have hm5 : m.data.dmem =⋆ Eq (T.At (m.data.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (buf.At outbufA) ⋆
        (cell 8 outlenA len ⋆ (RetCell ra m.data.regs.rsp.toBitVec ⋆ R))) := by rw [hdm, hd]; exact h4
    refine run002 (k := 20) (by omega) (wr_rest m.data ra x hx1 hx2 len len hle T buf hT hb R hf.df
      (romOk_of hrom hf.rom (by rw [hdm]; exact sameKeys_refl _)) hr9 hr8 hrax hm5) ?_
    rintro m2 ⟨p1, p2, p3, p4, p5, ⟨T', hT', p6⟩, p7⟩
    refine .done _ ⟨rfl, p1, rfl, ⟨by rw [p2, hd], p4, saved_trans hf.saved p3, ?_⟩, by rw [p5, hf.rom],
      by rw [← hdm]; exact p7⟩
    rw [hd] at p6
    have hE := decimal_length_le x hx1 hx2
    rw [List.append_assoc]
    exact wr_post_mem hT' hb (by omega) hfd hO p6
  · rw [pc002 (by omega) hpc]
    have hinv : WrFl t x len 0 m.data m.data.dmem :=
      ⟨hf, hrdi', by rw [hrsi]; simp, by rw [hr8]; simp, hr9, rfl⟩
    have hbuf : m.data.dmem =⋆ Eq (buf.At outbufA) ⋆ (Eq (T.At (t.regs.rsp.toBitVec - 40#64)) ⋆
        (cell 8 outlenA len ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) := by rw [hdm]; ecancel
    refine wr_flush t x m.data.dmem len buf _ hbuf (by omega) (by simp only [bufCap] at hlen; omega)
      (by omega) (os.out.flatMap (·.2)) os.stdin _ ?_ (len - 0) 0 m.data os rfl (by omega) hinv rfl
      (by simp) hfd
    intro s os' hst hf' hr8' hrax' hr9' hdm' hout' hfd'
    have hd : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hf'.rsp]
    have hm5 : s.dmem =⋆ Eq (T.At (s.regs.rsp.toBitVec - 40#64)) ⋆ (Eq (buf.At outbufA) ⋆
        (cell 8 outlenA len ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ R))) := by rw [hdm', hdm, hd]; exact h4
    refine run002 (k := 20) (by omega) (wr_rest s ra x hx1 hx2 0 len (by omega) T buf hT hb R hf'.df
      (romOk_of hrom hf'.rom (by rw [hdm', hdm]; exact sameKeys_refl _)) hr9' hr8' hrax' hm5) ?_
    rintro m2 ⟨p1, p2, p3, p4, p5, ⟨T', hT', p6⟩, p7⟩
    refine .done _ ⟨rfl, p1, hst, ⟨by rw [p2, hd], p4, saved_trans hf'.saved p3, ?_⟩, by rw [p5, hf'.rom],
      by rw [← hdm, ← hdm']; exact p7⟩
    rw [hd] at p6
    have hE := decimal_length_le x hx1 hx2
    rw [List.append_assoc]
    exact wr_post_mem hT' hb (by omega) hfd' (by rw [hout', ← hO]; simp) p6

end top

end Track4.Sp.Fn
