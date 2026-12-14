import Track4.Sp.Fn.Nauty.Lanes
import Track4.Sp.Fn.Search.Spec

/-!
# `nauty()`'s `orbits[i] = i`: read-only constants and byte lemmas

The vectorised loop at `0x4046d0` loads `{0,1,2,3}` from `0x411030` and `{4,4,4,4}` from
`0x411050` (`.rodata`, read through `RomInv sparseImage.romMem nautyRoA 64`), and stores four
cells at a time.
-/

open Kraken.X64
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody

open Track4.Sparse

set_option linter.unusedSimpArgs false

/-- The bytes of `{0,1,2,3}`. -/
def orbRo0 : List UInt8 := [0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0]
/-- The bytes of `{4,4,4,4}`. -/
def orbRo4 : List UInt8 := [4, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0]

theorem orb_bytes0 : (sparsePiece_11000.drop 0x30).take 16 = orbRo0 := by decide +kernel
theorem orb_bytes4 : (sparsePiece_11000.drop 0x50).take 16 = orbRo4 := by decide +kernel

theorem orb_rom (m : Mem 64) (off : Nat) (bs : List UInt8) (hoff : off + 16 ≤ 4096)
    (hb : (sparsePiece_11000.drop off).take 16 = bs) :
    Mem.loadBytes ((m.storeBytes (BitVec.ofNat 64 0x411000)
      (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)))) (BitVec.ofNat 64 (0x411000 + off)) 16 =
      some bs := by
  have hl := sparsePiece_11000_length
  have hbl : bs.length = 16 := by rw [← hb]; simp [hl]; omega
  rw [← hbl]
  refine loadBytes_of_get (bs := bs) fun i hi => ?_
  have hi' : i < 16 := by omega
  have ha : BitVec.ofNat 64 (0x411000 + off) + BitVec.ofNat 64 i =
      BitVec.ofNat 64 0x411000 + BitVec.ofNat 64 (off + i) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add off i, BitVec.add_assoc]
  rw [ha, Mem.storeBytes, get?_eq_getElem?, union_eq, getElem?_union, ← get?_eq_getElem?,
    get?_At_idx _ _ _ (by omega) (by simp [hl, sparsePiece_12000_length, sparsePiece_13000_length])]
  have h1 := congrArg (·[i]?) hb
  simp only [List.getElem?_take, List.getElem?_drop, hi', ↓reduceIte] at h1
  rw [List.getElem?_append_left (by omega), h1, List.getElem?_eq_getElem hi]
  rfl

theorem sparse_orbRo0 : Mem.loadBytes sparseImage.romMem 0x411030#64 16 = some orbRo0 := by
  rw [sparse_romMem]; exact orb_rom _ 0x30 _ (by decide) orb_bytes0

theorem sparse_orbRo4 : Mem.loadBytes sparseImage.romMem 0x411050#64 16 = some orbRo4 := by
  rw [sparse_romMem]; exact orb_rom _ 0x50 _ (by decide) orb_bytes4

/-- An aligned 16-byte load from read-only memory at an address data memory does not hold. -/
theorem orb_loadAvx_rom (s : MachineData) (addr : BitVec 64) (bs : List UInt8)
    (ret : AvxWidth.W128.type → MachineData → Effects)
    (hal : isAligned 16 addr = true) (hd : addr ∉ s.dmem)
    (hr : Mem.loadBytes s.rom addr 16 = some bs) :
    s.loadAvx addr .W128 ret true = Kraken.require_access Kraken.Effects.require_read_access addr
      (UInt64.ofNat 16) (fun _ => ret (.ofInt 128 (Int.ofBytes bs)) s) := by
  have h1 : Mem.loadInt s.dmem addr 16 = none := loadInt_none (by decide) hd
  have h2 : Mem.loadInt s.rom addr 16 = some (Int.ofBytes bs) := by
    simp [Mem.loadInt, hr]
  simp only [MachineData.loadAvx, show AvxWidth.W128.bytes = 16 from rfl, hal, h1, h2]
  rfl

/-- The four lanes `{4j, 4j+1, 4j+2, 4j+3}`. -/
def orbV (j : Nat) : BitVec 128 :=
  BitVec.ofLanes 128 32 fun l => BitVec.ofNat 32 (4 * j + l)

/-- The four lanes `{4, 4, 4, 4}`. -/
def orbV4 : BitVec 128 := BitVec.ofLanes 128 32 fun _ => 4#32

theorem orbV_zero : BitVec.ofInt 128 (Int.ofBytes orbRo0) = orbV 0 := by decide
theorem orbV4_eq : BitVec.ofInt 128 (Int.ofBytes orbRo4) = orbV4 := by decide

theorem orb_ofLanes_congr {f g : Nat → BitVec 32} (h : ∀ l, l < 4 → f l = g l) :
    BitVec.ofLanes 128 32 f = BitVec.ofLanes 128 32 g := by
  simp only [BitVec.ofLanes, show 128 / 32 = 4 from rfl, List.range_succ, List.range_zero,
    List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

theorem orbV_succ (j : Nat) : BitVec.packedBinOp 32 (· + ·) (orbV j) orbV4 = orbV (j + 1) := by
  unfold BitVec.packedBinOp
  apply orb_ofLanes_congr
  intro l hl
  rw [orbV, orbV4, rt_lane_ofLanes _ l hl, rt_lane_ofLanes _ l hl,
    show 4 * (j + 1) + l = (4 * j + l) + 4 by omega, BitVec.ofNat_add (4 * j + l) 4]

theorem orbV_lane (j l : Nat) (hl : l < 4) : (orbV j).lane 32 l = BitVec.ofNat 32 (4 * j + l) :=
  rt_lane_ofLanes _ l hl

/-! ## Bytes of cell arrays -/

theorem orb_cellBytes_add (k : Nat) (vs : Nat → Int) (a : Nat) :
    ∀ b, cellBytes k vs (a + b) = cellBytes k vs a ++ cellBytes k (fun i => vs (a + i)) b
  | 0 => by simp [cellBytes]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega, cellBytes, orb_cellBytes_add k vs a b, cellBytes,
      List.append_assoc]

theorem orb_cellBytes_congr (k : Nat) {vs ws : Nat → Int} :
    ∀ n, (∀ i < n, vs i = ws i) → cellBytes k vs n = cellBytes k ws n
  | 0, _ => rfl
  | n + 1, h => by
    rw [cellBytes, cellBytes, orb_cellBytes_congr k n (fun i hi => h i (by omega)), h n (by omega)]

theorem orb_cellBytes_four (k : Nat) (vs : Nat → Int) :
    cellBytes k vs 4 = Int.toBytes k (vs 0) ++ (Int.toBytes k (vs 1) ++
      (Int.toBytes k (vs 2) ++ Int.toBytes k (vs 3))) := by
  simp [cellBytes]

/-- `orbits` after `j` passes of the vector loop: cells below `4j` hold their index. -/
def orbW (v : Nat → Int) (j : Nat) : Nat → Int := fun i => if i < 4 * j then (i : Int) else v i

theorem orb_toBytes16 (j : Nat) (hj : 4 * j + 4 ≤ 2 ^ 32) :
    Int.toBytes 16 (orbV j).toInt =
      Int.toBytes 4 ((4 * j : Nat) : Int) ++ (Int.toBytes 4 ((4 * j + 1 : Nat) : Int) ++
      (Int.toBytes 4 ((4 * j + 2 : Nat) : Int) ++ Int.toBytes 4 ((4 * j + 3 : Nat) : Int))) := by
  rw [rt_toBytes16, orbV_lane j 0 (by omega), orbV_lane j 1 (by omega), orbV_lane j 2 (by omega),
    orbV_lane j 3 (by omega)]
  simp only [BitVec.toNat_ofNat, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem orb_bytes_step (v : Nat → Int) (n j : Nat) (hj : 4 * j + 4 ≤ n) :
    cellBytes 4 (orbW v (j + 1)) n =
      (cellBytes 4 (orbW v j) n).take (16 * j) ++
        (Int.toBytes 4 ((4 * j : Nat) : Int) ++ (Int.toBytes 4 ((4 * j + 1 : Nat) : Int) ++
        (Int.toBytes 4 ((4 * j + 2 : Nat) : Int) ++ Int.toBytes 4 ((4 * j + 3 : Nat) : Int)))) ++
      (cellBytes 4 (orbW v j) n).drop (16 * j + 16) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = 4 * j + (4 + r) := ⟨n - (4 * j + 4), by omega⟩
  have split : ∀ w : Nat → Int, cellBytes 4 w (4 * j + (4 + r)) =
      cellBytes 4 w (4 * j) ++ (cellBytes 4 (fun i => w (4 * j + i)) 4 ++
        cellBytes 4 (fun i => w (4 * j + (4 + i))) r) := by
    intro w
    rw [orb_cellBytes_add 4 w (4 * j) (4 + r), orb_cellBytes_add 4 _ 4 r]
  have l0 : (cellBytes 4 (orbW v j) (4 * j)).length = 16 * j := by
    rw [cellBytes_length]; omega
  have l4 : (cellBytes 4 (fun i => orbW v j (4 * j + i)) 4).length = 16 := by
    rw [cellBytes_length]
  have ht : (cellBytes 4 (orbW v j) (4 * j + (4 + r))).take (16 * j) =
      cellBytes 4 (orbW v j) (4 * j) := by
    rw [split]; exact List.take_left' l0
  have hd : (cellBytes 4 (orbW v j) (4 * j + (4 + r))).drop (16 * j + 16) =
      cellBytes 4 (fun i => orbW v j (4 * j + (4 + i))) r := by
    rw [split, ← List.append_assoc]
    exact List.drop_left' (by simp only [List.length_append, l0, l4])
  rw [ht, hd, split (orbW v (j + 1)), List.append_assoc]
  have e0 : cellBytes 4 (orbW v (j + 1)) (4 * j) = cellBytes 4 (orbW v j) (4 * j) :=
    orb_cellBytes_congr 4 _ fun i hi => by
      simp only [orbW, show i < 4 * (j + 1) by omega, hi, ↓reduceIte]
  have e1 : cellBytes 4 (fun i => orbW v (j + 1) (4 * j + i)) 4 =
      Int.toBytes 4 ((4 * j : Nat) : Int) ++ (Int.toBytes 4 ((4 * j + 1 : Nat) : Int) ++
        (Int.toBytes 4 ((4 * j + 2 : Nat) : Int) ++ Int.toBytes 4 ((4 * j + 3 : Nat) : Int))) := by
    rw [orb_cellBytes_four]
    simp only [orbW, show 4 * j + 0 < 4 * (j + 1) by omega, show 4 * j + 1 < 4 * (j + 1) by omega,
      show 4 * j + 2 < 4 * (j + 1) by omega, show 4 * j + 3 < 4 * (j + 1) by omega, ↓reduceIte,
      Nat.add_zero, show 4 * j < 4 * (j + 1) by omega]
  have e2 : cellBytes 4 (fun i => orbW v (j + 1) (4 * j + (4 + i))) r =
      cellBytes 4 (fun i => orbW v j (4 * j + (4 + i))) r :=
    orb_cellBytes_congr 4 _ fun i _ => by
      simp only [orbW, show ¬ 4 * j + (4 + i) < 4 * (j + 1) by omega,
        show ¬ 4 * j + (4 + i) < 4 * j by omega, ↓reduceIte]
  rw [e0, e1, e2]

/-- The vector store of pass `j`: four more cells hold their index. -/
theorem orb_store16 {m : Mem 64} {po : BitVec 64} {v : Nat → Int} {F : Mem 64 → Prop} {n j : Nat}
    (hj : 4 * j + 4 ≤ n) (hn : n < 2 ^ 31)
    (hm : m =⋆ Eq ((cellBytes 4 (orbW v j) n).At po) ⋆ F) :
    m.storeInt (po + BitVec.ofNat 64 (16 * j)) 16 (orbV j).toInt =⋆
      Eq ((cellBytes 4 (orbW v (j + 1)) n).At po) ⋆ F := by
  have hl := cellBytes_length 4 (orbW v j) n
  have h := Track4.Sp.IO.bytes_store hm (16 * j) (Int.toBytes 16 (orbV j).toInt)
    (by rw [Int.toBytes_length, hl]; omega) (by rw [hl]; omega)
  rw [Int.toBytes_length, orb_toBytes16 j (by omega), ← orb_bytes_step v n j hj] at h
  simp only [Mem.storeInt]
  rw [orb_toBytes16 j (by omega)]
  exact h

end Track4.Sp.Fn.NautyBody
