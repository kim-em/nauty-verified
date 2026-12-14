import Track4.Sp.Fn.Search.Firstpath.RefView

/-!
# `firstpathnode0`: the `doref` argument area

The twelve 8-byte cells `seg_d1c` leaves at `r + 8` (`r` the callee's return-address cell) are
`doref`'s stack arguments (`Fn.Doref.DArgs`) and an 8-byte pad (`area_dargs`); after the call they
are 96 owned bytes again (`dargs_owned`).

* `cell8_congr`: an 8-byte cell depends only on `BitVec.ofInt 64` of its value.
* `doref_target`: the `call` at index 45 reaches `doref`.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.RefineC

theorem toBytes8_congr {x y : Int} (h : BitVec.ofInt 64 x = BitVec.ofInt 64 y) :
    Int.toBytes 8 x = Int.toBytes 8 y := by
  rw [← Int.toBytes_emod 8 x, ← Int.toBytes_emod 8 y]
  congr 1
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofInt] at this
  simp only [Int.take]
  have e1 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
  have e2 : (2 : Int) ^ (8 * 8) = 18446744073709551616 := rfl
  simp only [e1, e2] at this ⊢
  omega

theorem cell8_congr (a : BitVec 64) {x y : Int} (h : BitVec.ofInt 64 x = BitVec.ofInt 64 y) :
    cell 8 a x = cell 8 a y := by
  unfold cell; rw [toBytes8_congr h]

theorem setWidth_ofInt64 (x : Int) : (BitVec.ofInt 64 x).setWidth 32 = BitVec.ofInt 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have e1 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
  have e2 : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
  rw [e1, e2]
  omega

theorem stackInt_of_cell {a : BitVec 64} {x : Int} {m : Mem 64} (h : cell 8 a x m) :
    StackInt a x m :=
  ⟨BitVec.ofInt 64 x, setWidth_ofInt64 x, by
    rw [cell8_congr a (show BitVec.ofInt 64 (BitVec.ofInt 64 x).toInt = BitVec.ofInt 64 x by
      rw [BitVec.ofInt_toInt])]; exact h⟩

theorem stackInt_of_cell' {a : BitVec 64} {c : BitVec 64} {x : Int} {m : Mem 64}
    (hc : c.setWidth 32 = BitVec.ofInt 32 x) (h : cell 8 a c.toInt m) : StackInt a x m :=
  ⟨c, hc, h⟩

theorem owned_of_stackInt {a : BitVec 64} {x : Int} {m : Mem 64} (h : StackInt a x m) :
    Owned 8 a m := by
  obtain ⟨_, _, h⟩ := h; exact owned_of_cell h

theorem own_cons {i j : Nat} {a b : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hb : b = a + BitVec.ofNat 64 i) (hij : i + j ≤ 2 ^ 64) (h : m =⋆ Owned i a ⋆ (Owned j b ⋆ F)) :
    m =⋆ Owned (i + j) a ⋆ F := by
  rw [Owned.split i j a hij, sep_assoc, ← hb]; exact h

theorem addr8 (r : BitVec 64) (i c : Nat) (h : 8 * i + 8 = c) :
    r + 8 + BitVec.ofNat 64 (8 * i) = r + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 (8 * i) = X; bv_omega

/-- The area's twelve cells. -/
theorem area_cells (r : BitVec 64) (vs : Nat → Int) :
    CellsAt 8 (r + 8) vs 12 =
      cell 8 (r + 8) (vs 0) ⋆ (cell 8 (r + 16) (vs 1) ⋆ (cell 8 (r + 24) (vs 2) ⋆
      (cell 8 (r + 32) (vs 3) ⋆ (cell 8 (r + 40) (vs 4) ⋆ (cell 8 (r + 48) (vs 5) ⋆
      (cell 8 (r + 56) (vs 6) ⋆ (cell 8 (r + 64) (vs 7) ⋆ (cell 8 (r + 72) (vs 8) ⋆
      (cell 8 (r + 80) (vs 9) ⋆ (cell 8 (r + 88) (vs 10) ⋆ cell 8 (r + 96) (vs 11))))))))))) := by
  simp only [CellsAt, emp_sep, cellAddr, sep_assoc]
  simp only [addr8 r 0 8 rfl, addr8 r 1 16 rfl, addr8 r 2 24 rfl, addr8 r 3 32 rfl, addr8 r 4 40 rfl,
    addr8 r 5 48 rfl, addr8 r 6 56 rfl, addr8 r 7 64 rfl, addr8 r 8 72 rfl, addr8 r 9 80 rfl,
    addr8 r 10 88 rfl, addr8 r 11 96 rfl]
  rfl

/-- **The area as `doref`'s stack arguments and the pad.** -/
theorem area_dargs {r : BitVec 64} {vs : Nat → Int} {F : Mem 64 → Prop} {m : Mem 64}
    {pcnt pact pcode : BitVec 64} {M n : Nat}
    (h : m =⋆ CellsAt 8 (r + 8) vs 12 ⋆ F)
    (h0 : BitVec.ofInt 64 (vs 0) = BitVec.ofInt 64 (ptr pcnt))
    (h1 : BitVec.ofInt 64 (vs 1) = BitVec.ofInt 64 (ptr pact))
    (h2 : BitVec.ofInt 64 (vs 2) = pcode)
    (h4 : BitVec.ofInt 64 (vs 4) = BitVec.ofInt 64 0)
    (h9 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 M ∧ vs 9 = c.toInt)
    (h10 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ vs 10 = c.toInt) :
    m =⋆ Fn.Doref.DArgs r pcnt pact pcode (vs 3) (vs 5) (vs 6) M n ⋆ (Owned 8 (r + 96) ⋆ F) := by
  rw [area_cells, cell8_congr _ h0, cell8_congr _ h1,
    cell8_congr _ (show BitVec.ofInt 64 (vs 2) = BitVec.ofInt 64 (ptr pcode) by
      rw [h2, ofInt_ptr]),
    cell8_congr _ h4] at h
  obtain ⟨c9, hc9, e9⟩ := h9
  obtain ⟨c10, hc10, e10⟩ := h10
  rw [e9, e10] at h
  simp only [sep_assoc] at h
  unfold Fn.Doref.DArgs
  have o16 : Owned 16 (r + 64) = Owned 8 (r + 64) ⋆ Owned 8 (r + 72) := by
    rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by decide)]
    congr 2; bv_omega
  rw [o16]
  simp only [sep_assoc]
  refine sep_mono (fun _ h => h) (fun _ h => ?_) h
  refine sep_mono (fun _ h => h) (fun _ h => ?_) h
  refine sep_mono (fun _ h => h) (fun _ h => ?_) h
  refine sep_mono (fun _ h => h) (fun _ h => ?_) h
  refine sep_mono (fun _ h => h) (fun _ h => ?_) h
  refine sep_mono (fun _ => stackInt_of_cell) (fun _ h => ?_) h
  refine sep_mono (fun _ => stackInt_of_cell) (fun _ h => ?_) h
  refine sep_mono (fun _ => owned_of_cell) (fun _ h => ?_) h
  refine sep_mono (fun _ => owned_of_cell) (fun _ h => ?_) h
  refine sep_mono (fun _ => stackInt_of_cell' hc9) (fun _ h => ?_) h
  refine sep_mono (fun _ => stackInt_of_cell' hc10) (fun _ h => ?_) h
  exact sep_mono (fun _ => owned_of_cell) (fun _ h => h) h

/-- **After the call**: the arguments and the pad are 96 owned bytes. -/
theorem dargs_owned {r : BitVec 64} {pcnt pact pcode : BitVec 64} {rp mi ma : Int} {M n : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Fn.Doref.DArgs r pcnt pact pcode rp mi ma M n ⋆ (Owned 8 (r + 96) ⋆ F)) :
    m =⋆ Owned 96 (r + 8) ⋆ F := by
  unfold Fn.Doref.DArgs at h
  simp only [sep_assoc] at h
  have h' : m =⋆ Owned 8 (r + 8) ⋆ (Owned 8 (r + 16) ⋆ (Owned 8 (r + 24) ⋆ (Owned 8 (r + 32) ⋆
      (Owned 8 (r + 40) ⋆ (Owned 8 (r + 48) ⋆ (Owned 8 (r + 56) ⋆ (Owned 16 (r + 64) ⋆
      (Owned 8 (r + 80) ⋆ (Owned 8 (r + 88) ⋆ (Owned 8 (r + 96) ⋆ F)))))))))) := by
    refine sep_mono (fun _ => owned_of_cell) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_cell) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_cell) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_cell) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_cell) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_stackInt) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_stackInt) (fun _ h => ?_) h
    refine sep_mono (fun _ h => h) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_stackInt) (fun _ h => ?_) h
    exact sep_mono (fun _ => owned_of_stackInt) (fun _ h => h) h
  have s1 := own_cons (by bv_omega) (by decide) h'
  have s2 := own_cons (by bv_omega) (by decide) s1
  have s3 := own_cons (by bv_omega) (by decide) s2
  have s4 := own_cons (by bv_omega) (by decide) s3
  have s5 := own_cons (by bv_omega) (by decide) s4
  have s6 := own_cons (by bv_omega) (by decide) s5
  have s7 := own_cons (by bv_omega) (by decide) s6
  have s8 := own_cons (by bv_omega) (by decide) s7
  have s9 := own_cons (by bv_omega) (by decide) s8
  exact own_cons (by bv_omega) (by decide) s9

section targets
set_option maxRecDepth 100000

/-- The return address of the `call doref` (index 46). -/
noncomputable abbrev dret : Int64 := (letI := chunk020_layout; chunk020.toExecutable.addrOf 46)

theorem doref_target : dret + 17295 = Fn.sparseDoref := by
  rw [Fn.sparseDoref, ← chunk042_addrOf' 0 (by decide)]
  decide +kernel

end targets

end Track4.Sp.Search.Firstpath
