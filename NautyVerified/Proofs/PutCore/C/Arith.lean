import NautyVerified.Proofs.PutCore.Model

/-!
# `nv_put_core`'s arithmetic, on naturals

`cv x` is the word the C (and the assembly) computes for `0 ≤ x ≤ 9999`, over `Nat`: no
step wraps or underflows for such `x` (each intermediate value is below `2^40`, and each
subtraction leaves a non-negative value), so it is also the C's `unsigned long` value.
`cv_ok`: its 8 little-endian bytes are `word x`, and `5 - zc x` is the length of `text x`.
It is checked by the kernel on all 10000 values.
-/

namespace NautyVerified.PutCore

/-- The number of leading zero digits, `(w < 1000) + (w < 100) + (w < 10)`. -/
def zc (x : Nat) : Nat :=
  (if x < 1000 then 1 else 0) + (if x < 100 then 1 else 0) + (if x < 10 then 1 else 0)

/-- `hi = (w * 5243) >> 19`. -/
def chi (x : Nat) : Nat := x * 5243 / 2 ^ 19
/-- `m = (w << 16) + hi - hi * 6553600`. -/
def cm (x : Nat) : Nat := x * 65536 + chi x - chi x * 6553600
/-- `t = ((m * 103) >> 10) & 0x000F000F`. -/
def ct (x : Nat) : Nat := Nat.land (cm x * 103 / 1024) 983055
/-- `v = (m << 8) + t - t * 2560`. -/
def cd (x : Nat) : Nat := cm x * 256 + ct x - ct x * 2560
/-- `v = (v + 0x0A30303030) >> z8`. -/
def cv (x : Nat) : Nat := (cd x + 43758137392) / 2 ^ (8 * zc x)

/-- The facts checked for one value. -/
def okAt (x : Nat) : Bool :=
  (List.range 8).all (fun b => cv x / 256 ^ b % 256 == (word x).getD b 0) &&
    (text x).length == 5 - zc x && (word x).length == 8 &&
    x * 65536 + chi x ≥ chi x * 6553600 && cm x * 256 + ct x ≥ ct x * 2560 &&
    cd x + 43758137392 < 2 ^ 40 && x * 65536 + chi x < 2 ^ 40 && cm x * 256 + ct x < 2 ^ 40 &&
    chi x * 6553600 < 2 ^ 40 && ct x * 2560 < 2 ^ 40 && cm x * 103 < 2 ^ 40

set_option maxRecDepth 100000 in
theorem cv_ok : (List.range 10000).all okAt = true := by decide +kernel

theorem okAt_of {x : Nat} (hx : x < 10000) : okAt x = true :=
  List.all_eq_true.1 cv_ok x (List.mem_range.2 hx)

end NautyVerified.PutCore
