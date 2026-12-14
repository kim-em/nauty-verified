import Track4.Sp.Fn.Nauty.Frame

/-!
# 4-byte stores into and loads from 8-byte frame slots

`mov %r9d,0x28(%rsp)` writes the low half of the 8-byte slot `l28`: the slot then holds
`lo4 old v` (low 4 bytes `v`, high 4 bytes `old`'s); a 4-byte load reads `v` back.
-/

open Kraken.X64
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState

/-- The 8-byte slot value after a 4-byte store of `v` over `old`. -/
def lo4 (old v : Int) : Int := Int.ofBytes (Int.toBytes 4 v ++ (Int.toBytes 8 old).drop 4)

theorem nb_toBytes_lo4 (old v : Int) :
    Int.toBytes 8 (lo4 old v) = Int.toBytes 4 v ++ (Int.toBytes 8 old).drop 4 := by
  unfold lo4
  rw [Int.toBytes_ofBytes 8 _ (by simp [Int.toBytes_length]), List.take_of_length_le
    (by simp [Int.toBytes_length])]

theorem nb_slot8_split (a : BitVec 64) (w : Int) :
    cell 8 a w = Eq (((Int.toBytes 8 w).take 4).At a) ⋆
      Eq (((Int.toBytes 8 w).drop 4).At (a + 4#64)) := by
  unfold cell
  conv => lhs; rw [← List.take_append_drop 4 (Int.toBytes 8 w)]
  rw [eqAt_append _ _ _ (by simp [Int.toBytes_length])]
  simp [Int.toBytes_length]

theorem slot_st4 {a : BitVec 64} {b : FrF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frR a).At b ⋆ F) (f : FrF) (hw : f.width = 8) {x : BitVec 64} {v : Int}
    {m' : Mem 64} (hm' : m.storeInt x 4 v = m') (hx : x = a + BitVec.ofNat 64 f.off) :
    m' =⋆ (frR a).At (setF b f (lo4 (b f) v)) ⋆ F := by
  subst hm' hx
  rw [(frR a).focus b f, show (frR a).width f = 8 from hw, nb_slot8_split, sep_assoc,
    sep_assoc] at h
  have hs := Mem.storeInt_sep _ 4 _ _ m ⟨h, by simp [Int.toBytes_length]⟩ v
  rw [(frR a).focus _ f, (frR a).rest_update, setF_self, show (frR a).width f = 8 from hw]
  unfold cell
  rw [nb_toBytes_lo4, eqAt_append _ _ _ (by simp [Int.toBytes_length]), sep_assoc, sep_assoc]
  simp only [Int.toBytes_length, List.length_drop, List.length_take] at hs ⊢
  exact hs

/-- The low half of slot `f`, for a 4-byte store. -/
theorem slot_lo4 {a : BitVec 64} {b : FrF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frR a).At b ⋆ F) (f : FrF) (hw : f.width = 8) :
    m =⋆ Eq (((Int.toBytes 8 (b f)).take 4).At (a + BitVec.ofNat 64 f.off)) ⋆
      (Eq (((Int.toBytes 8 (b f)).drop 4).At (a + BitVec.ofNat 64 f.off + 4#64)) ⋆
        ((frR a).rest b f ⋆ F)) := by
  rw [(frR a).focus b f, show (frR a).width f = 8 from hw, nb_slot8_split, sep_assoc,
    sep_assoc] at h
  exact h

theorem nb_take4_len (v : Int) : ((Int.toBytes 8 v).take 4).length = 4 := by
  simp [Int.toBytes_length]

theorem slot_ld4 {a : BitVec 64} {b : FrF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frR a).At b ⋆ F) (f : FrF) (hw : f.width = 8) {o v : Int} (hv : b f = lo4 o v) :
    m =⋆ Eq ((Int.toBytes 4 v).At (a + BitVec.ofNat 64 f.off)) ⋆
      (Eq (((Int.toBytes 8 o).drop 4).At (a + BitVec.ofNat 64 f.off + 4#64)) ⋆
        ((frR a).rest b f ⋆ F)) := by
  rw [(frR a).focus b f, show (frR a).width f = 8 from hw, hv] at h
  unfold cell at h
  rw [nb_toBytes_lo4, eqAt_append _ _ _ (by simp [Int.toBytes_length]), sep_assoc] at h
  simp only [Int.toBytes_length] at h
  rw [sep_assoc] at h
  exact h

end Track4.Sp.Fn.NautyBody
