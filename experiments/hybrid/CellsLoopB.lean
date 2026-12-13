import CellsLoopA

/-!
# Reading a cell end from `posp`

The routine reads each listed cell's end, and in the relinking scan each fragment's end,
from `posp = bucket + (n + 2)` (`Ctx.posp`). `load_posp` reads entry `q` from the image;
`sext_posp` is its sign extension once the model's guard `c ≤ posp[c] < n` holds.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

theorem load_posp {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {m : DataMem} (hm : E.Img st m) (q : Nat)
    (hq : q < E.P.n) :
    Mem.loadInt m (E.posp + BitVec.ofNat 64 (4 * q)) 4 = some ((BitVec.ofInt 32 (st.posp q)).toNat : Int) := by
  rw [toNat_ofInt32]
  exact h.load_int hm 8 (by simp [Ctx.regions]) st.posp rfl q (by show 4 * q + 4 ≤ 4 * E.P.n; omega)

theorem sext_posp (x : Int) (c : Nat) (hx : x = (c : Int)) (hc : c < 2 ^ 31) :
    (BitVec.ofInt 32 x).signExtend 64 = BitVec.ofNat 64 c := by
  subst hx; exact sext_ofInt c hc

theorem ofNat_inj64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · intro e; rw [e]

end NautyVerified.Hybrid.CellsAsm
