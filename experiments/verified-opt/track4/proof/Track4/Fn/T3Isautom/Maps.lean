import Track4.Fn.T3Isautom.Exit

/-!
# `t3_isautom`: the register maps of the two loop heads (Tier A)
-/

namespace Track3.Isautom

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (CellsAt cell cellAddr)

/-- Map R (`.Lia_row`, index 7), row `i`: `r12 = i`, `rbp = pgend = g + 8 M (i + 1)`. -/
structure MapR (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (i : Nat) (s : MachineData) : Prop where
  fx : Fix t ra Rest s
  rdi : s.regs.rdi.toBitVec = g
  rsi : s.regs.rsi.toBitVec = pp
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i
  rbp : s.regs.rbp.toBitVec = cellAddr 8 g (M * (i + 1))

/-- Map B (`.Lia_bits`, index 25, with `x ≠ 0`; and `.Lia_word`, index 41, with `x = 0`):
Map R plus `r10 = pgp = g + 8 M pi`, `rbx = k = w - M` (negative), `r11 = pw = perm + 256 w`,
`rax = x`. -/
structure MapB (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (i pi w : Nat) (x : BitVec 64) (s : MachineData) : Prop where
  fx : Fix t ra Rest s
  rdi : s.regs.rdi.toBitVec = g
  rsi : s.regs.rsi.toBitVec = pp
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i
  rbp : s.regs.rbp.toBitVec = cellAddr 8 g (M * (i + 1))
  r10 : s.regs.r10.toBitVec = cellAddr 8 g (M * pi)
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 w - BitVec.ofNat 64 M
  r11 : s.regs.r11.toBitVec = cellAddr 4 pp (64 * w)
  rax : s.regs.rax.toBitVec = x

/-- A hypothesis `kstep` does not look into (continuations: an `Eventually` hypothesis in the
context makes `kstep` fail). -/
structure Hid (p : Prop) : Prop where
  out : p

/-- The model's parameters. -/
def par (n M : Nat) (gw : Nat → BitVec 64) (perm : Array Nat) : Par :=
  { n := n, m := M, g := gw, perm := fun i => (perm[i]! : Int) }

/-- The size bounds of the contract. -/
def Bnd (n M : Nat) : Prop := n ≤ 64 * M ∧ 64 * M < 2 ^ 31

/-- `jb`/`jae`'s carry after `cmp %b, %a` (`a - b`): `a < b`, unsigned. -/
theorem jb_cond (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_sub]; omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub]; omega

theorem cond_z64 (a b : BitVec 64) : ((a - b) == BitVec.zero 64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [BitVec.zero]
  · have : a - b ≠ 0#64 := fun h' => h (by bv_omega)
    simp only [h, decide_false]
    simpa [BitVec.zero] using this

theorem shr0_bv (x : BitVec 64) : BitVec.ofNat 64 (x.toNat >>> 0) = x := by
  simp

theorem addr_mul (a : BitVec 64) (i k : Nat) :
    a + BitVec.ofNat 64 i * BitVec.ofInt 64 (k : Int) = cellAddr k a i := by
  rw [cellAddr, BitVec.ofInt_natCast, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem ofInt_ofBytes_toBytes' (w k : Nat) (h : w = 8 * k) (v : Int) :
    BitVec.ofInt w (Int.ofBytes (Int.toBytes k v)) = BitVec.ofInt w v := by
  rw [ofBytes_toBytes, Int.take, ← h]
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_ofInt]
  exact_mod_cast Int.emod_bmod v (2 ^ w)

theorem sx_nat {v : Nat} (hv : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int)))) =
      BitVec.ofNat 64 v := by
  rw [ofInt_ofBytes_toBytes' 32 4 rfl, BitVec.ofInt_natCast]
  have hm : (BitVec.ofNat 32 v).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem cellAddr_add (k : Nat) (a : BitVec 64) (i j : Nat) :
    cellAddr k (cellAddr k a i) j = cellAddr k a (i + j) := by
  simp only [cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem ofNat_succ (w : Nat) : BitVec.ofNat 64 w + 1 = BitVec.ofNat 64 (w + 1) := by
  rw [BitVec.ofNat_add]; rfl

theorem inc_ofNat (w : Nat) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 w).toNat >>> 0 + 1) = BitVec.ofNat 64 (w + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

theorem addr_val (a y : BitVec 64) (i k : Nat) (h : y = BitVec.ofNat 64 i) :
    a + y * BitVec.ofInt 64 (k : Int) = cellAddr k a i := by
  subst h; exact addr_mul a i k

/-- The row word `w` through `pgend` and the negative index `k = w - M`. -/
theorem addr_k (g : BitVec 64) (M i w : Nat) :
    cellAddr 8 g (M * (i + 1)) + (BitVec.ofNat 64 w - BitVec.ofNat 64 M) * BitVec.ofInt 64 ((8 : Nat) : Int) =
      cellAddr 8 g (M * i + w) := by
  unfold cellAddr
  rw [Nat.mul_succ]
  generalize M * i = A
  rw [show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl]
  bv_omega

theorem k_succ (w M : Nat) :
    BitVec.ofNat 64 w - BitVec.ofNat 64 M + 1 = BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 M := by
  bv_omega

theorem k_zero {w M : Nat} (hw : w < M) (hM : M < 2 ^ 63) :
    (BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 M = 0#64) ↔ w + 1 = M := by
  constructor
  · intro h; bv_omega
  · intro h; subst h; simp

theorem k_beq {w M : Nat} (hw : w < M) (hM : M < 2 ^ 63) :
    ((BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 M) == BitVec.zero 64) = decide (w + 1 = M) := by
  have h := k_zero hw hM
  by_cases hwm : w + 1 = M
  · simp only [hwm, decide_true]; simp [BitVec.zero]
  · simp only [hwm, decide_false]
    have : BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 M ≠ 0#64 := fun h' => hwm (h.1 h')
    simpa [BitVec.zero] using this

/-- `pw += 256`. -/
theorem pw_succ (pp : BitVec 64) (w : Nat) :
    cellAddr 4 pp (64 * w) + 256#64 = cellAddr 4 pp (64 * (w + 1)) := by
  unfold cellAddr
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `lea -1(%rax), %rdx`. -/
theorem lea_m1 (x : BitVec 64) : x + BitVec.ofInt 64 (Int64.toInt (-1)) = x - 1#64 := by
  rw [show BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 from rfl, ← BitVec.sub_eq_add_neg]

/-- `shl %cl` then the sign: bit `c` (nauty's order) of the word. -/
theorem msb_shl (d : BitVec 64) {c : Nat} (hc : c < 64) : (d <<< c).msb = d.getMsbD c := by
  rw [BitVec.msb_eq_getMsbD_zero, BitVec.getMsbD_shiftLeft]
  simp only [Nat.zero_add]

theorem ofBytes_zero : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 0)) = 0#64 := by
  have h := BitVec.ofInt_ofBytes_toBytes 64 8 rfl (0#64)
  rwa [BitVec.toInt_zero] at h

end Track3.Isautom
