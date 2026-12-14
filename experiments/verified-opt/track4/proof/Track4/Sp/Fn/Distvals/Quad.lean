import Track4.Sp.Fn.Distvals.Frame

/-!
# `distvals`: four `dist` cells as one 16-byte block

For the vectorised fill (`movd %ebp, %xmm1; pshufd $0, %xmm1, %xmm0; movups %xmm0, (%rax)`):
`splat_bytes` says the 16 stored bytes are four copies of the `int` `n`. `quadB`, `cells_quad`,
`store_quad` are copied from the dense `Track4.Fn.Refine1.Place` (not imported).
-/

open Kraken.X64
open Std.ExtHashMap

namespace Track4.Sp.Fn.Distvals

open Track4

/-- Cells `i, …, i + 3` of `4`-byte cells, as bytes. -/
def quadB (vs : Nat → Int) (i : Nat) : List UInt8 :=
  Int.toBytes 4 (vs i) ++ (Int.toBytes 4 (vs (i + 1)) ++ (Int.toBytes 4 (vs (i + 2)) ++
    Int.toBytes 4 (vs (i + 3))))

theorem quadB_length (vs : Nat → Int) (i : Nat) : (quadB vs i).length = 16 := by
  simp [quadB, Int.toBytes_length]

/-- The cells other than `i, …, i + 3`. -/
def quadF (a : BitVec 64) (vs : Nat → Int) (N i : Nat) : Mem 64 → Prop :=
  CellsAt 4 a vs i ⋆ CellsAt 4 (cellAddr 4 a (i + 4)) (fun x => vs (i + 4 + x)) (N - (i + 4))

theorem cells4 (c : BitVec 64) (g : Nat → Int) :
    CellsAt 4 c g 4 = Eq ((quadB g 0).At c) := by
  rw [quadB, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length])]
  simp only [Int.toBytes_length]
  show (((emp ⋆ cell 4 (cellAddr 4 c 0) (g 0)) ⋆ cell 4 (cellAddr 4 c 1) (g 1)) ⋆
    cell 4 (cellAddr 4 c 2) (g 2)) ⋆ cell 4 (cellAddr 4 c 3) (g 3) = _
  have e1 : c + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = cellAddr 4 c 2 := by
    rw [cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e2 : c + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = cellAddr 4 c 3 := by
    rw [cellAddr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  rw [e2, e1, show c + BitVec.ofNat 64 4 = cellAddr 4 c 1 by rw [cellAddr],
    show cellAddr 4 c 0 = c by simp [cellAddr]]
  simp only [Nat.zero_add, cell]
  rw [sep_comm emp, sep_emp, sep_assoc, sep_assoc]

theorem cells_quad (a : BitVec 64) (vs : Nat → Int) {N i : Nat} (h : i + 4 ≤ N) :
    CellsAt 4 a vs N = Eq ((quadB vs i).At (cellAddr 4 a i)) ⋆ quadF a vs N i := by
  obtain ⟨r, rfl⟩ : ∃ r, N = i + (4 + r) := ⟨N - (i + 4), by omega⟩
  rw [CellsAt.append 4 a vs i (4 + r), CellsAt.append 4 (cellAddr 4 a i) _ 4 r, cells4,
    quadF, cellAddr_add, show i + (4 + r) - (i + 4) = r by omega, sep_comm_l]
  simp only [quadB, Nat.add_zero, Nat.add_assoc, Nat.zero_add]

theorem quadF_congr {a : BitVec 64} {vs ws : Nat → Int} {N i : Nat}
    (h : ∀ x, ¬(i ≤ x ∧ x < i + 4) → vs x = ws x) : quadF a vs N i = quadF a ws N i := by
  rw [quadF, quadF, CellsAt.congr (fun x hx => h x (by omega)),
    CellsAt.congr (n := N - (i + 4)) (fun x _ => h (i + 4 + x) (by omega))]

/-- Four cells written at once. -/
theorem store_quad {m : Mem 64} {a : BitVec 64} {vs : Nat → Int} {N i : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt 4 a vs N ⋆ R) (hi : i + 4 ≤ N) (wF : Nat → Int)
    (v : Int) (hv : Int.toBytes 16 v = quadB wF i) :
    m.storeInt (cellAddr 4 a i) 16 v =⋆
      CellsAt 4 a (fun q => if i ≤ q ∧ q < i + 4 then wF q else vs q) N ⋆ R := by
  rw [cells_quad a vs hi, sep_assoc] at h
  have hs := Mem.storeInt_sep _ 16 _ _ m ⟨h, quadB_length vs i⟩ v
  rw [hv] at hs
  rw [cells_quad a _ hi, sep_assoc, quadF_congr (ws := vs) (fun x hx => by simp only [if_neg hx])]
  have e : quadB (fun q => if i ≤ q ∧ q < i + 4 then wF q else vs q) i = quadB wF i := by
    simp only [quadB]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  rw [e]; exact hs

/-! ## The splatted value -/

theorem toBytes_add_len (a b : Nat) : ∀ v : Int,
    Int.toBytes (a + b) v = Int.toBytes a v ++ Int.toBytes b (v / 256 ^ a) := by
  induction a with
  | zero => intro v; simp [Int.toBytes]
  | succ a ih =>
    intro v
    rw [show a + 1 + b = (a + b) + 1 by omega, Int.toBytes, Int.toBytes, ih,
      Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm]
    rfl

theorem toBytes4_add (k m : Int) : Int.toBytes 4 (k + 2 ^ 32 * m) = Int.toBytes 4 k := by
  rw [← Int.toBytes_emod 4 (k + 2 ^ 32 * m), ← Int.toBytes_emod 4 k]
  simp only [Int.take]
  congr 1
  rw [show 8 * 4 = 32 from rfl, Int.add_mul_emod_self_left]

theorem ofLanes_getLsbD (w c : Nat) (f : Nat → BitVec c) (n : Nat) (j : Nat) (hj : j < w) :
    ((List.range n).foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) 0#w).getLsbD j =
      (decide (j < c * n) && (f (j / c)).getLsbD (j % c)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
      ih, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h1 : j < c * n
    · have : j < c * (n + 1) := by rw [Nat.mul_succ]; omega
      simp [h1, this]
    · by_cases h2 : j < c * (n + 1)
      · have h2' : j < c * n + c := by rw [Nat.mul_succ] at h2; exact h2
        have e : j / c = n :=
          Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
        have e2 : j % c = j - c * n := by
          rw [Nat.mod_eq_sub_mul_div, e]
        simp [h1, h2, e, e2, hj, show j - c * n < w by omega]
      · have : (f n).getLsbD (j - c * n) = false :=
          BitVec.getLsbD_of_ge (f n) (j - c * n) (by rw [Nat.mul_succ] at h2; omega)
        simp [h1, h2, this]

/-- `pshufd $0` of a register whose low dword is `x`: `x` four times. -/
theorem splat_eq (z : BitVec 128) (x : BitVec 32) (hz : z.setWidth 32 = x) :
    z.shuffleDwords 0#8 = x ++ (x ++ (x ++ x)) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.shuffleDwords, BitVec.ofLanes, show 128 / 32 = 4 from rfl]
  rw [ofLanes_getLsbD 128 32 _ 4 j hj]
  have hj4 : j / 32 < 4 := by omega
  simp only [show j < 32 * 4 from hj, decide_true, Bool.true_and]
  have e : 4 * (j / 32 / 4) + ((0#8).toNat >>> (2 * (j / 32 % 4))) % 4 = 0 := by
    simp; omega
  rw [e]
  have hl : z.lane 32 0 = x := by
    rw [← hz]; simp only [BitVec.lane]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi]
  rw [hl, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h1 : j < 32
  · rw [if_pos (by omega : j < 96), if_pos (by omega : j < 64), if_pos h1, Nat.mod_eq_of_lt h1]
  · by_cases h2 : j < 64
    · rw [if_pos (by omega : j < 96), if_pos h2, if_neg h1, show j % 32 = j - 32 by omega]
    · by_cases h3 : j < 96
      · rw [if_pos h3, if_neg h2, show j % 32 = j - 64 by omega]
      · rw [if_neg h3, show j % 32 = j - 96 by omega]

theorem toBytes16_eq_nat (v : BitVec 128) : Int.toBytes 16 v.toInt = Int.toBytes 16 (v.toNat : Int) := by
  rw [← Int.toBytes_emod 16 v.toInt, ← Int.toBytes_emod 16 (v.toNat : Int)]
  congr 1
  simp only [Int.take]
  have := v.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem app_toNat {a m : Nat} (x : BitVec a) (y : BitVec m) :
    (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem div_split (k M : Int) (hk : 0 ≤ k) (hk' : k < 4294967296) :
    (k + 4294967296 * M) / 256 ^ 4 = M := by
  rw [show (256 : Int) ^ 4 = 4294967296 from rfl]
  omega

theorem toBytes4_add' (k m : Int) : Int.toBytes 4 (k + 4294967296 * m) = Int.toBytes 4 k :=
  toBytes4_add k m

/-- The 16 bytes of four copies of the `int` `k`. -/
theorem splat_bytes (z : BitVec 128) (k : Nat) (hk : k < 2 ^ 31)
    (hz : z.setWidth 32 = BitVec.ofNat 32 k) :
    Int.toBytes 16 (z.shuffleDwords 0#8).toInt = quadB (fun _ => (k : Int)) 0 := by
  rw [splat_eq z _ hz, toBytes16_eq_nat]
  have hx : (BitVec.ofNat 32 k).toNat = k := by simp; omega
  simp only [app_toNat, hx]
  have hN : k * 2 ^ (32 + (32 + 32)) + (k * 2 ^ (32 + 32) + (k * 2 ^ 32 + k)) =
      k + 4294967296 * (k + 4294967296 * (k + 4294967296 * k)) := by
    simp only [Nat.reducePow, Nat.reduceAdd]; omega
  have hk0 : (0 : Int) ≤ k := by omega
  have hk1 : (k : Int) < 4294967296 := by omega
  rw [hN, show ((k + 4294967296 * (k + 4294967296 * (k + 4294967296 * k)) : Nat) : Int) =
    (k : Int) + 4294967296 * ((k : Int) + 4294967296 * ((k : Int) + 4294967296 * (k : Int))) by
    omega]
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, toBytes_add_len, toBytes_add_len,
    toBytes_add_len, div_split _ _ hk0 hk1, div_split _ _ hk0 hk1, div_split _ _ hk0 hk1,
    toBytes4_add', toBytes4_add', toBytes4_add']
  rfl

end Track4.Sp.Fn.Distvals
