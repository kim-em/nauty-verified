import RcLoopMem

/-!
# The inner structs' constant fields, and regions read from memory

`inner_loads`: after `innerMem` the inner structs' constant fields hold the struct's pointers
and `int`s (the callee contracts' `hptr`, `hlv`, `hm`, `hn`). `selfR m shapes`: the regions of
the given shapes with the bytes of `m` itself; a memory holds the view of its own regions
wherever they are mapped (`holds_self`), which is the form of the callee contracts' `himg`.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false

/-- A 4-byte store reads back as the stored `int`. -/
theorem load_store_self32 (m : DataMem) (a : BitVec 64) (x : BitVec 32) :
    Mem.loadInt (Mem.storeInt m a 4 x.toInt) a 4 = some (x.toNat : Int) := by
  rw [loadInt_of_bytes _ _ _ (fun j => (Int.toBytes 4 x.toInt)[j]!)]
  · have hl : (List.range 4).map (fun j => (Int.toBytes 4 x.toInt)[j]!) = Int.toBytes 4 x.toInt := by
      apply List.ext_getElem
      · simp [Int.toBytes_length]
      · intro i h1 h2
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rw [hl, ofBytes_toBytes]
    simp only [Option.some.injEq]
    show x.toInt % 2 ^ 32 = x.toNat
    rw [BitVec.toInt_eq_toNat_cond]
    have := x.isLt
    split <;> omega
  · intro j hj
    rw [getElem?_storeInt _ _ _ _ _ (by decide)]
    have : (a + BitVec.ofNat 64 j - a).toNat = j := by
      rw [show a + BitVec.ofNat 64 j - a = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    rw [this, if_pos hj]

set_option maxRecDepth 20000 in
/-- The inner structs' constant fields after `innerMem`. -/
theorem inner_loads (m : DataMem) (A G LAB PT NC CNT ACT WS BK WP : BitVec 64) (lv mm : BitVec 32) (n : Nat) :
    let m' := innerMem m A G LAB PT NC CNT ACT WS BK WP lv mm n
    -- `struct nv_cells` at `A + 216`
    (Mem.loadInt m' (A + 216#64) 8 = some (G.toNat : Int) ∧ Mem.loadInt m' (A + 224#64) 8 = some (LAB.toNat : Int) ∧
     Mem.loadInt m' (A + 232#64) 8 = some (PT.toNat : Int) ∧ Mem.loadInt m' (A + 240#64) 8 = some (NC.toNat : Int) ∧
     Mem.loadInt m' (A + 248#64) 8 = some (CNT.toNat : Int) ∧ Mem.loadInt m' (A + 256#64) 8 = some (ACT.toNat : Int) ∧
     Mem.loadInt m' (A + 264#64) 8 = some (WS.toNat : Int) ∧ Mem.loadInt m' (A + 272#64) 8 = some (BK.toNat : Int) ∧
     Mem.loadInt m' (A + 280#64) 8 = some (WP.toNat : Int) ∧ Mem.loadInt m' (A + 288#64) 4 = some (lv.toNat : Int) ∧
     Mem.loadInt m' (A + 292#64) 4 = some (mm.toNat : Int) ∧
     Mem.loadInt m' (A + 296#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) ∧
    -- `struct nv_triv` at `A + 328`
    (Mem.loadInt m' (A + 328#64) 8 = some (G.toNat : Int) ∧ Mem.loadInt m' (A + 336#64) 8 = some (LAB.toNat : Int) ∧
     Mem.loadInt m' (A + 344#64) 8 = some (PT.toNat : Int) ∧ Mem.loadInt m' (A + 352#64) 8 = some (NC.toNat : Int) ∧
     Mem.loadInt m' (A + 360#64) 8 = some (CNT.toNat : Int) ∧ Mem.loadInt m' (A + 368#64) 8 = some (ACT.toNat : Int) ∧
     Mem.loadInt m' (A + 376#64) 8 = some (BK.toNat : Int) ∧ Mem.loadInt m' (A + 384#64) 4 = some (lv.toNat : Int) ∧
     Mem.loadInt m' (A + 388#64) 4 = some (mm.toNat : Int) ∧
     Mem.loadInt m' (A + 392#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) := by
  intro m'
  simp only [m', innerMem, in3Mem, in2Mem, in1Mem]
  simp (disch := decide) only [load_store_off, load_store_self, load_store_self32, and_self]

/-! ## Regions read from memory -/

/-- The regions of the given shapes, with the bytes of `m`. -/
def selfR (m : DataMem) (shapes : List (BitVec 64 × Nat)) : List Region :=
  shapes.map fun x => (x.1, x.2, fun j => (m[x.1 + BitVec.ofNat 64 j]?).getD 0)

theorem selfR_shapes (m : DataMem) (shapes : List (BitVec 64 × Nat)) : (selfR m shapes).map sh = shapes := by
  unfold selfR
  induction shapes with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons] at *; rw [ih]; rfl

/-- A memory holds the view of its own mapped regions. -/
theorem holds_self (m : DataMem) : ∀ (shapes : List (BitVec 64 × Nat)), (∀ x ∈ shapes, Mapped m x.1 x.2) →
    Holds m (view (selfR m shapes) (m[·]?))
  | [], _ => fun _ => rfl
  | x :: xs, hm => by
    intro a
    simp only [selfR, List.map_cons, view]
    split
    · rename_i hin
      have hmem := hm x List.mem_cons_self _ hin
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, show x.1 + (a - x.1) = a by bv_omega] at hmem
      rw [Std.ExtHashMap.mem_iff_isSome_getElem?] at hmem
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, show x.1 + (a - x.1) = a by bv_omega]
      cases e : m[a]? with
      | none => rw [e] at hmem; cases hmem
      | some v => rfl
    · exact holds_self m xs (fun y hy => hm y (List.mem_cons_of_mem _ hy)) a

end NautyVerified.Hybrid.RcAsm
