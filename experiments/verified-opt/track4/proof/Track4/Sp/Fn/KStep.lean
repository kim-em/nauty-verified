import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Track4.Sp.Lib.Heap

/-!
# Support for `kstep`

Kraken's `kstep` does not unfold the SSE part of the semantics. These attributes let it step the
SSE moves gcc emits in `memset`, `memcpy` and `calloc` (`movq` into an xmm register, `movddup`,
`pxor`, and unaligned 16-byte `movups`/`movdqu` loads and stores), and the two `kspec` lemmas
let it discharge a 16-byte access from a separation-logic hypothesis, as Kraken's
`store_sep`/`load_sep` do for general-purpose accesses.
-/

open Kraken (require_access)
open Std Std.ExtHashMap

namespace Track4.Sp.Fn

attribute [kstep] AvxOperation.interp AvxRegOrMem.interp AvxRegOrMem.interpLow
  MachineData.setAvxLegacy MachineData.setAvxLegacyReg RegZmms.setLegacy RegZmms.set512
  RegZmms.get512 RegZmms.get AvxReg.base

/-- An unaligned SSE store into memory the separation-logic hypothesis owns. -/
@[kspec]
theorem storeAvx_sep (s : MachineData) (addr : BitVec 64) (w : AvxWidth) (v : w.type)
    (ret : MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = w.bytes) :
    have mem' := Mem.storeInt s.dmem addr w.bytes v.toInt
    MachineData.storeAvx s addr v ret false =
      require_access require_write_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret { s with dmem := mem' }) := by
  have h_load : Mem.loadInt s.dmem addr w.bytes = some (Int.ofBytes bs) :=
    Mem.loadInt_sep bs addr w.bytes R s.dmem h_mem h_len (by cases w <;> decide)
  simp [MachineData.storeAvx, h_load]

/-- An unaligned SSE load from memory the separation-logic hypothesis owns. -/
@[kspec]
theorem loadAvx_sep (s : MachineData) (addr : BitVec 64) (w : AvxWidth)
    (ret : w.type → MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = w.bytes) :
    MachineData.loadAvx s addr w ret false =
      require_access require_read_access addr (UInt64.ofNat w.bytes)
        (fun _ => ret (.ofInt w.bits (Int.ofBytes bs)) s) := by
  simp [MachineData.loadAvx,
    Mem.loadInt_sep bs addr w.bytes R s.dmem h_mem h_len (by cases w <;> decide)]

/-! ## Normalising addresses and values -/

theorem ofNat_toNat_u64 (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem addr_disp (a : BitVec 64) (i j : Nat) (j' : Int64) (hj : j'.toInt = j) :
    a + BitVec.ofNat 64 i + BitVec.ofInt 64 j'.toInt = a + BitVec.ofNat 64 (i + j) := by
  rw [hj, BitVec.ofInt_natCast, ← ofNat_add_add]

theorem ofInt_toInt_mul (x : BitVec 64) (k : Int) :
    BitVec.ofInt 64 (x.toInt * k) = x * BitVec.ofInt 64 k := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt]

theorem ofNat_toNat_shr0' {k : Nat} (x : BitVec k) :
    BitVec.ofNat k (x.toNat >>> 0) = x := by
  rw [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofNat_add16 (i j : Nat) :
    BitVec.ofNat 64 (i + 16 * j) + 16#64 = BitVec.ofNat 64 (i + 16 * (j + 1)) := by
  rw [show i + 16 * (j + 1) = (i + 16 * j) + 16 by omega, BitVec.ofNat_add (i + 16 * j) 16]

theorem ofNat_toNat_bv {k : Nat} (x : BitVec k) : BitVec.ofNat k x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofInt_zero64 : BitVec.ofInt 64 0 = 0#64 := rfl
theorem ofInt_disp_zero : BitVec.ofInt 64 (Int64.toInt 0) = 0#64 := rfl

/-- The low `n` bits of `old` with its low part replaced by `new` are `new`. -/
theorem setWidth_replaceLow {w n : Nat} (old : BitVec w) (new : BitVec n) (h : n ≤ w) :
    (BitVec.replaceLow old new).setWidth n = new := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [show (old.drop n).append new = old.drop n ++ new from rfl, BitVec.getLsbD_append]
  simp [hi, show i < w by omega]

/-- The value `movq %rdi, %xmm1; movddup %xmm1, %xmm0` leaves in `xmm0`: `rdi` twice. -/
theorem dup_val (z0 z1 : ZmmValue) (w : BitVec 64) :
    (BitVec.ofNat 128 (BitVec.replaceLow z0 (BitVec.ofLanes 128 64 fun _ =>
      BitVec.ofNat 64 (BitVec.ofNat 128
        (BitVec.replaceLow z1 (BitVec.setWidth 128 w)).toNat).toNat)).toNat).toNat
      = w.toNat * 2 ^ 64 + w.toNat := by
  simp only [BitVec.ofNat_toNat]
  have : BitVec.setWidth 128 (BitVec.replaceLow z0 (BitVec.ofLanes 128 64 fun _ =>
      BitVec.setWidth 64 (BitVec.setWidth 128 (BitVec.replaceLow z1 (BitVec.setWidth 128 w))))) =
      w ++ w := by
    rw [setWidth_replaceLow (w := 512) (n := 128) z0 _ (by decide),
      setWidth_replaceLow (w := 512) (n := 128) z1 _ (by decide)]
    simp only [BitVec.ofLanes, List.range, List.range.loop, List.foldl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h : i < 64
    · simp [h, hi]
      rw [BitVec.getElem_append]; simp [h]
    · simp [h, hi, BitVec.getLsbD_of_ge w i (by omega), show i - 64 < 128 by omega]
      rw [BitVec.getElem_append]; simp [h, BitVec.getLsbD_eq_getElem, show i - 64 < 64 by omega]
  rw [this, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt w.isLt, Nat.shiftLeft_eq]

/-- The `jbe` condition after `cmp $k, %x` (carry or zero): `x ≤ k`, unsigned. -/
theorem jbe_cond (x : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) :
    ((x - BitVec.ofNat 64 k).unsigned != x.unsigned - (BitVec.ofNat 64 k).unsigned ||
      x - BitVec.ofNat 64 k == BitVec.zero 64) = decide (x.toNat ≤ k) := by
  have hx := x.isLt
  by_cases h : x.toNat ≤ k
  · simp only [h, decide_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    by_cases he : x.toNat = k
    · right; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    · left; simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · simp only [h, decide_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
      ne_eq]
    refine ⟨?_, ?_⟩
    · simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub] at this; omega

/-- Normalise a `kstep` address. -/
macro "kaddr" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [address_size,
  ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64,
  ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero])

end Track4.Sp.Fn
