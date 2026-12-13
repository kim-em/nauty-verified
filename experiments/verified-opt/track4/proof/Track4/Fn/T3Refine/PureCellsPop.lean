-- Copied from opt-track2 NautyVerified/Proofs/RefineCells/Pop.lean (namespace renamed).
import Track4.Fn.T3Refine.PureCellsHex

/-!
# The SWAR population count

`refine_cells` counts the bits of a word with three mask-and-add stages and a
multiply (`NV_POP`). `swar_cpop` says the result is `BitVec.cpop`. The proof is
`experiments/optimization/Popcount.lean`: it reads each stage's value one byte
lane at a time and checks the byte function on all 256 bytes with
`decide +kernel`.
-/

namespace Track3.Refine.Cells
open Hex.GraphIso.Nauty (popCount)

/-- The bytes of a word split its population count (as `Refine.popCount_bytes`). -/
theorem pop_bytes (x : Nat) (hx : x < 2 ^ 64) :
    popCount (x / 2 ^ 56 % 256) + popCount (x / 2 ^ 48 % 256) + popCount (x / 2 ^ 40 % 256) +
      popCount (x / 2 ^ 32 % 256) + popCount (x / 2 ^ 24 % 256) + popCount (x / 2 ^ 16 % 256) +
      popCount (x / 2 ^ 8 % 256) + popCount (x % 256) = popCount x := by
  have step : ∀ k, popCount (x / 2 ^ k) = popCount (x / 2 ^ k % 256) + popCount (x / 2 ^ (k + 8)) := by
    intro k
    rw [Hex.GraphIso.Nauty.popCount_split_pow 8 (x / 2 ^ k), Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have h0 : popCount (x / 2 ^ 0) = popCount (x / 2 ^ 0 % 256) + popCount (x / 2 ^ 8) := step 0
  have h8 : popCount (x / 2 ^ 8) = popCount (x / 2 ^ 8 % 256) + popCount (x / 2 ^ 16) := step 8
  have h16 : popCount (x / 2 ^ 16) = popCount (x / 2 ^ 16 % 256) + popCount (x / 2 ^ 24) := step 16
  have h24 : popCount (x / 2 ^ 24) = popCount (x / 2 ^ 24 % 256) + popCount (x / 2 ^ 32) := step 24
  have h32 : popCount (x / 2 ^ 32) = popCount (x / 2 ^ 32 % 256) + popCount (x / 2 ^ 40) := step 32
  have h40 : popCount (x / 2 ^ 40) = popCount (x / 2 ^ 40 % 256) + popCount (x / 2 ^ 48) := step 40
  have h48 : popCount (x / 2 ^ 48) = popCount (x / 2 ^ 48 % 256) + popCount (x / 2 ^ 56) := step 48
  have h56 : popCount (x / 2 ^ 56) = popCount (x / 2 ^ 56 % 256) + popCount (x / 2 ^ 64) := step 56
  have h64 : x / 2 ^ 64 = 0 := Nat.div_eq_of_lt hx
  rw [h64, Hex.GraphIso.Nauty.popCount_zero] at h56
  simp only [Nat.pow_zero, Nat.div_one] at h0
  omega

/-- As `Refine.popCount_msb`. -/
theorem pop_msb (x : BitVec 64) :
    popCount x.toNat = (List.range 64).countP fun j => x.getMsbD j := by
  rw [Hex.GraphIso.Nauty.popCount_eq_bitCount 64 _ x.isLt, Hex.GraphIso.Nauty.bitCount]
  have h1 : ((List.range 64).countP fun i => x.toNat.testBit i) =
      (List.range 64).countP ((fun j => x.getMsbD j) ∘ fun i => 0 + 64 - 1 - i) := by
    apply List.countP_congr
    intro i hi
    have hi := List.mem_range.mp hi
    simp only [BitVec.testBit_toNat, BitVec.getLsbD_eq_getMsbD, Function.comp, hi, decide_true,
      Bool.true_and]
  rw [h1, ← List.countP_map, ← List.reverse_range', List.countP_reverse, ← List.range_eq_range']

/-- Parallel bit counts in each byte of the unsigned C word. -/
def lanes (x : BitVec 64) : BitVec 64 :=
  let pairs := x - ((x >>> 1) &&& 0x5555555555555555)
  let nibbles := (pairs &&& 0x3333333333333333) + ((pairs >>> 2) &&& 0x3333333333333333)
  (nibbles + (nibbles >>> 4)) &&& 0x0f0f0f0f0f0f0f0f

def swar (x : BitVec 64) := (lanes x * 0x0101010101010101) >>> 56

private def repeatByte (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => b + 256 * repeatByte b n

private def pairs (n x : Nat) := x - (x/2 &&& repeatByte 85 n)
private def groups (n x : Nat) :=
  (pairs n x &&& repeatByte 51 n) + (pairs n x / 4 &&& repeatByte 51 n)
private def bytes (n x : Nat) := (groups n x + groups n x / 16) &&& repeatByte 15 n

private theorem maskSplit (x hi lo : Nat) (small : lo < 256) :
    x &&& (lo + 256*hi) = (x%256 &&& lo) + 256 * (x/256 &&& hi) := by
  have low := Nat.and_mod_two_pow (a := x) (b := lo + 256*hi) (n := 8)
  have high := Nat.and_div_two_pow (a := x) (b := lo + 256*hi) (n := 8)
  have eq := Nat.mod_add_div (x &&& (lo+256*hi)) 256
  rw [show 2^8 = 256 by decide, show (lo+256*hi)%256 = lo by omega] at low
  rw [show 2^8 = 256 by decide, show (lo+256*hi)/256 = hi by omega] at high
  rw [← low, ← high]
  exact eq.symm

private theorem andLow (a b k : Nat) (h : b < 2^k) : a &&& b = (a % 2^k) &&& b := by
  have eq := Nat.and_mod_two_pow (a := a) (b := b) (n := k)
  rwa [Nat.mod_eq_of_lt (Nat.and_lt_two_pow a h), Nat.mod_eq_of_lt h] at eq

private theorem splitPairs (n lo hi : Nat) (lim : lo < 256) :
    pairs (n+1) (lo+256*hi) = pairs 1 lo + 256 * pairs n hi := by
  unfold pairs
  rw [repeatByte, maskSplit _ _ _ (by decide)]
  have a : (((lo+256*hi)/2)%256 &&& 85) = (lo/2 &&& 85) := by
    rw [andLow _ 85 7 (by decide), show (((lo+256*hi)/2)%256)%(2^7) = lo/2 by omega]
  rw [a, show (lo+256*hi)/2/256 = hi/2 by omega, show repeatByte 85 1 = 85 by decide]
  have h₁ := Nat.and_le_left (n := lo/2) (m := 85)
  have h₂ := Nat.and_le_left (n := hi/2) (m := repeatByte 85 n)
  omega

private theorem splitGroups (n lo hi : Nat) (lim : lo < 256) :
    groups (n+1) (lo+256*hi) = groups 1 lo + 256 * groups n hi := by
  unfold groups
  rw [splitPairs _ _ _ lim, repeatByte, maskSplit _ _ _ (by decide), maskSplit _ _ _ (by decide)]
  have small : pairs 1 lo < 256 := Nat.lt_of_le_of_lt (Nat.sub_le ..) lim
  generalize pairs 1 lo = a at *
  generalize pairs n hi = b
  rw [andLow (((a+256*b)/4)%256) 51 6 (by decide)]
  rw [show (((a+256*b)/4)%256)%(2^6) = a/4 by omega, show (a+256*b)/4/256 = b/4 by omega,
    show (a+256*b)%256 = a by omega, show (a+256*b)/256 = b by omega,
    show repeatByte 51 1 = 51 by decide]
  omega

private theorem byteFacts : ∀ b : Fin 256, groups 1 b.val ≤ 68 ∧ groups 1 b.val % 16 ≤ 4 ∧
    bytes 1 b.val = popCount b.val ∧ bytes 1 b.val ≤ 8 := by decide +kernel

private theorem groupNibble (n x : Nat) : groups n x % 16 ≤ 4 := by
  cases n with
  | zero => simp [groups, repeatByte]
  | succ n =>
    conv => lhs; arg 1; arg 2; rw [← Nat.mod_add_div x 256]
    rw [splitGroups _ _ _ (Nat.mod_lt _ (by decide))]
    have h := (byteFacts ⟨x%256, Nat.mod_lt _ (by decide)⟩).2.1
    change groups 1 (x%256) % 16 ≤ 4 at h
    omega

private theorem splitBytes (n x : Nat) :
    bytes (n+1) x = bytes 1 (x%256) + 256 * bytes n (x/256) := by
  unfold bytes
  conv => lhs; rw [← Nat.mod_add_div x 256]
  rw [splitGroups _ _ _ (Nat.mod_lt _ (by decide)), repeatByte, maskSplit _ _ _ (by decide),
    show repeatByte 15 1 = 15 by decide]
  have a := (byteFacts ⟨x%256,Nat.mod_lt _ (by decide)⟩).1
  have b := groupNibble n (x/256)
  generalize groups 1 (x%256) = lo at *
  generalize groups n (x/256) = hi at *
  simp only [show 15 = 2^4-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [show (lo+256*hi+(lo+256*hi)/16)/256 = hi+hi/16 by omega]
  congr 1
  omega

private theorem lanesNat (x : BitVec 64) : (lanes x).toNat = bytes 8 x.toNat := by
  let a := x - ((x >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333) + ((a >>> 2) &&& 0x3333333333333333)
  have ha : a.toNat = pairs 8 x.toNat := by
    simp only [a, BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change (2^64 - (x.toNat/2 &&& 0x5555555555555555) + x.toNat) % 2^64 =
      x.toNat - (x.toNat/2 &&& 0x5555555555555555)
    have h := Nat.and_le_left (n := x.toNat/2) (m := 0x5555555555555555)
    have bound := x.isLt
    omega
  have hbnd : groups 8 x.toNat ≤ 2*0x3333333333333333 := by
    have h := Nat.add_le_add (Nat.and_le_right (n := pairs 8 x.toNat) (m := repeatByte 51 8))
      (Nat.and_le_right (n := pairs 8 x.toNat / 4) (m := repeatByte 51 8))
    exact h
  have hb : b.toNat = groups 8 x.toNat := by
    simp only [b, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha]
    change groups 8 x.toNat % 2^64 = groups 8 x.toNat
    omega
  change ((b + (b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f).toNat = _
  simp only [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hb]
  change ((groups 8 x.toNat + groups 8 x.toNat/16)%2^64 &&& _) = _
  rw [Nat.mod_eq_of_lt (show groups 8 x.toNat + groups 8 x.toNat / 16 < 2^64 by omega)]
  rfl

private theorem byteBound (x : Nat) : bytes 1 (x%256) ≤ 8 :=
  (byteFacts ⟨_, Nat.mod_lt _ (by decide)⟩).2.2.2

private theorem bytePop (x : Nat) : bytes 1 (x%256) = popCount (x%256) :=
  (byteFacts ⟨_, Nat.mod_lt _ (by decide)⟩).2.2.1

private def pack8 (a b c d e f g h : Nat) :=
  a + 256*(b + 256*(c + 256*(d + 256*(e + 256*(f + 256*(g + 256*h))))))

/-- The high byte of the product is the sum of the eight lanes. All partial
    sums fit in a byte, so none of the lower digits carries into its neighbour. -/
private theorem horizontal (a b c d e f g h : Nat)
    (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8) (he : e ≤ 8)
    (hf : f ≤ 8) (hg : g ≤ 8) (hh : h ≤ 8) :
    (pack8 a b c d e f g h * 0x0101010101010101 % 2^64) / 2^56 = a+b+c+d+e+f+g+h := by
  let low := pack8 a (a+b) (a+b+c) (a+b+c+d) (a+b+c+d+e) (a+b+c+d+e+f) (a+b+c+d+e+f+g) 0
  let total := a+b+c+d+e+f+g+h
  let high := pack8 (b+c+d+e+f+g+h) (c+d+e+f+g+h) (d+e+f+g+h) (e+f+g+h) (f+g+h) (g+h) h 0
  have expand : pack8 a b c d e f g h * 0x0101010101010101 =
      low + 2^56 * total + 2^64 * high := by dsimp [low, total, high, pack8]; omega
  have lowBound : low < 2^56 := by dsimp [low, pack8]; omega
  have topBound : total ≤ 64 := by dsimp [total]; omega
  rw [expand, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show low+2^56*total < 2^64 by omega)]
  change (low+2^56*total)/2^56 = total
  omega

private def packCounts : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, y => popCount (y%256) + 256 * packCounts n (y/256)

private theorem countsEq (n y : Nat) : bytes n y = packCounts n y := by
  induction n generalizing y with
  | zero => simp [bytes, repeatByte, packCounts]
  | succ n ih =>
    calc
      _ = bytes 1 (y%256) + 256 * bytes n (y/256) := splitBytes n y
      _ = packCounts (n+1) y := by
        unfold packCounts
        rw [bytePop y, ih (y/256)]

private theorem finishSum (a b c d e f g h : Nat)
    (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8) (he : e ≤ 8)
    (hf : f ≤ 8) (hg : g ≤ 8) (hh : h ≤ 8) :
    a+b+c+d+e+f+g+h = (h+g+f+e+d+c+b+a) % 2^64 := by omega

private def digit (y k : Nat) := popCount (y / 2^k % 256)

private theorem countWord (y : Nat) :
    packCounts 8 y = pack8 (digit y 0) (digit y 8) (digit y 16) (digit y 24)
      (digit y 32) (digit y 40) (digit y 48) (digit y 56) := by
  simp only [packCounts, digit, pack8, Nat.div_div_eq_div_mul, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.div_one]

private theorem toPacked (x : BitVec 64) :
    (swar x).toNat = (packCounts 8 x.toNat * 0x0101010101010101 % 2^64) / 2^56 := by
  change ((lanes x * (0x0101010101010101 : BitVec 64)) >>> 56).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul]
  exact congrArg (fun z : Nat => (z * 0x0101010101010101 % 2^64) / 2^56)
    ((lanesNat x).trans (countsEq 8 x.toNat))

private theorem numeric (y : Nat) (lim : y < 2^64) :
    (packCounts 8 y * 0x0101010101010101 % 2^64) / 2^56 = popCount y % 2^64 := by
  have small (k : Nat) : digit y k ≤ 8 := by
    unfold digit
    rw [← bytePop (y/2^k)]
    exact byteBound _
  have sum : digit y 56 + digit y 48 + digit y 40 + digit y 32 + digit y 24 + digit y 16 + digit y 8 + digit y 0 = popCount y := by
    simpa only [digit, Nat.pow_zero, Nat.div_one] using pop_bytes y lim
  rw [countWord]
  exact (horizontal _ _ _ _ _ _ _ _ (small 0) (small 8) (small 16) (small 24)
    (small 32) (small 40) (small 48) (small 56)).trans
    ((finishSum _ _ _ _ _ _ _ _ (small 0) (small 8) (small 16) (small 24)
    (small 32) (small 40) (small 48) (small 56)).trans (congrArg (· % 2^64) sum))

/-- The unsigned C word expression returns HexGraphIso's population count for every input. -/
theorem swar_correct (x : BitVec 64) : swar x = BitVec.ofNat 64 (popCount x.toNat) :=
  BitVec.eq_of_toNat_eq ((toPacked x).trans (numeric x.toNat x.isLt))


theorem swar_cpop (x : BitVec 64) : (swar x).toNat = x.cpop.toNat := by
  rw [swar_correct, Track3.Refine.Cells.cpop_msb, ← pop_msb, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  rw [pop_msb]
  exact Nat.lt_of_le_of_lt List.countP_le_length (by simp)

end Track3.Refine.Cells
