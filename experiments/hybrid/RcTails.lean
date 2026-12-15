import RcCallImg
import CellsBytes

/-!
# The ends of a main-loop iteration: set-up, call, return to `.Lloop`

`triv_tail`: instructions 223 (a trivial splitting cell) to 138: `blk_triv`, `call refine_trivial`
on region images (`call_triv_img`), `blk_rt`. `cells_tail`: 217 to 138: `blk_cells`,
`call refine_cells` (`call_cells_img`), `blk_rc`. The callee's `hint` region (and `maxpos`) is
written by the set-up, so its image is computed (`img_store4`); the other regions' images are
the caller's. The new `hint` (`maxpos`) is read back from the callee's image (`load_img`).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes le leBytes)
open NautyVerified.Proofs.RefineCells (intBytes_lt le_leBytes)
set_option linter.deprecated false

theorem uint8_toNat_ofNat {a : Nat} (h : a < 256) : (UInt8.ofNat a).toNat = a := by
  first
    | exact UInt8.toNat_ofNat_of_lt (by omega)
    | (simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h])
    | simp [Nat.mod_eq_of_lt h]

/-- A load of a whole image reads its little-endian value. -/
theorem load_img {m : DataMem} {b : BitVec 64} {w : Nat} {bs : List Nat} (h : Img m (b, w) bs)
    (hl : bs.length = w) (hb : ∀ x ∈ bs, x < 256) : Mem.loadInt m b w = some (le bs : Int) := by
  rw [loadInt_of_bytes _ _ _ (fun j => UInt8.ofNat (bs.getD j 0)) h, ← le_ofBytes']
  congr 3
  apply List.ext_getElem (by simp [hl])
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some]
  exact uint8_toNat_ofNat (hb _ (List.getElem_mem h2))

theorem le_intBytes' (x : Int) : (le (intBytes x) : Int) = ((BitVec.ofInt 32 x).toNat : Int) := by
  unfold intBytes
  rw [le_leBytes 4 _ (by have := Int.emod_lt_of_pos x (show (0 : Int) < 2 ^ 32 by decide); omega),
    BitVec.toNat_ofInt]
  rfl

/-- An `int` image loads as its 32-bit pattern. -/
theorem load_img_int {m : DataMem} {b : BitVec 64} {x : Int} (h : Img m (b, 4) (intBytes x)) :
    Mem.loadInt m b 4 = some ((BitVec.ofInt 32 x).toNat : Int) := by
  rw [load_img h (by simp [intBytes, leBytes]) (intBytes_lt x), le_intBytes']

/-- The second half of an image. -/
theorem Img.drop {m : DataMem} {b : BitVec 64} {w v : Nat} {xs ys : List Nat} (h : Img m (b, w + v) (xs ++ ys))
    (hx : xs.length = w) : Img m (b + BitVec.ofNat 64 w, v) ys := by
  intro j hj
  have := h (w + j) (by simp; omega)
  rw [← add_ofNat_ofNat] at this
  rw [this]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show xs.length ≤ w + j by omega), hx,
    Nat.add_sub_cancel_left]

/-- The first half of an image. -/
theorem Img.take {m : DataMem} {b : BitVec 64} {w v : Nat} {xs ys : List Nat} (h : Img m (b, w + v) (xs ++ ys))
    (hx : xs.length = w) : Img m (b, w) xs := by
  intro j hj
  rw [h j (by simp; omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < xs.length by omega)]

theorem intBytes_getD' (v : Int) {j : Nat} (hj : j < 4) :
    (intBytes v).getD j 0 = intByte v j := by
  simp [intBytes, leBytes, intByte, List.getD_eq_getElem?_getD, hj]

/-- A 4-byte store of an `int` is its image. -/
theorem img_store4 (m : DataMem) (b : BitVec 64) (x : Int) :
    Img (Mem.storeInt m b 4 (BitVec.ofInt 32 x).toInt) (b, 4) (intBytes x) := by
  intro j hj
  rw [getElem?_storeInt _ _ _ _ _ (by decide),
    show b + BitVec.ofNat 64 j - b = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by simp at hj; omega), if_pos hj, store4_byte x j hj, intBytes_getD' x hj]

theorem ofNat32_eq_ofInt (h : Nat) : BitVec.ofNat 32 h = BitVec.ofInt 32 (h : Int) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

theorem toInt_ofNat64 (x : Nat) (h : x < 2 ^ 63) : (BitVec.ofNat 64 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- The trivial call's set-up writes only the triv struct's varying fields. -/
theorem frame_trivSet (L : Lay) (m : DataMem) (sp hh : BitVec 32) (lc : BitVec 64) :
    Frame (fun a => Inside (L.A + 396#64) 20 a) m (trivSet m L.A sp hh lc) := by
  unfold trivSet
  kframe
  all_goals exact fun j hj => inside_struct _ 396 20 _ j (by omega) (by omega) (by omega)

/-- The cells call's set-up writes only the cells struct's varying fields. -/
theorem frame_cellsSet (L : Lay) (m : DataMem) (wlo wn hh mp : BitVec 32) (lc : BitVec 64) :
    Frame (fun a => Inside (L.A + 300#64) 28 a) m (cellsSet m L.A wlo wn hh mp lc) := by
  unfold cellsSet
  kframe
  all_goals exact fun j hj => inside_struct _ 300 28 _ j (by omega) (by omega) (by omega)

variable [Kraken.WellFormedLayout rc]

set_option maxHeartbeats 1000000 in
/-- Instructions 223-232 and the trivial call: from a trivial splitting cell `split1 = c` (199)
    back to `.Lloop` (162). The memory holds the images of `refine_trivial`'s encoding of
    `(Pc, st)` but for the `hint` region, which the set-up writes (`st.hint = hint`). -/
theorem triv_tail (L : Lay) (h : L.Ok) (s : MachineData) (P : MachineState → Prop)
    (m1 : DataMem) (lv mm : BitVec 32) (hmm : mm = BitVec.ofNat 32 L.m)
    (hmap : L.Mapd (proMem m1 L lv mm)) (hf : Frame L.LoopV (proMem m1 L lv mm) s.dmem)
    (c hn Lc : Nat) (hc : c < 2 ^ 31) (hh : hn < 2 ^ 31) (hL : Lc < 2 ^ 63)
    (hrbx : s.regs.rbx.toBitVec = L.A) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 hn) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 Lc)
    (hrsp : s.regs.rsp.toBitVec = L.RSP)
    (Pc : RefineTrivial.Par) (st st' : RefineTrivial.St) (hPm : Pc.m = L.m) (hPn : Pc.n = L.n)
    (hlv : lv.toInt = Pc.level) (hsp : Pc.split1 = c) (hlc : st.longcode = Lc) (hhint : st.hint = hn)
    (himg : ∀ k (h1 : k < L.trivSh.length) (h2 : k < (trivIns Pc st).length), k ≠ 6 →
      Img s.dmem L.trivSh[k] (trivIns Pc st)[k])
    (hrun : RefineTrivial.run (trivCutP Pc) (trivNorm Pc st) = some st')
    (h' : Nat) (hh' : h' < 2 ^ 31) (hhint' : st'.hint = h')
    (hk : ∀ d : MachineData, d.regs.rbx = s.regs.rbx → d.regs.rbp.toBitVec = BitVec.ofNat 64 st'.longcode →
      d.regs.r12.toBitVec = BitVec.ofNat 64 h' → d.regs.r13 = s.regs.r13 → d.regs.r14 = s.regs.r14 →
      d.regs.r15 = s.regs.r15 → d.regs.rsp = s.regs.rsp → d.df = s.df →
      (∀ k (h1 : k < L.trivSh.length) (h2 : k < (trivIns Pc st').length),
        Img d.dmem L.trivSh[k] (trivIns Pc st')[k]) →
      Frame L.LoopV (proMem m1 L lv mm) d.dmem → At 162 d P) :
    At 223 s P := by
  have m1' : Mapped s.dmem (L.A + 88#64) 328 := (hmap.frame hf) 1 (by decide) (by decide)
  refine At.seq (blk_triv s L.A c hn Lc (by omega) (by omega) hrbx hrcx hr12 hrbp
    (h.scr_load m1' 396 4 (by decide) (by decide)) (h.scr_load m1' 400 4 (by decide) (by decide))
    (h.scr_load m1' 408 8 (by decide) (by decide))) ?_
  intro d1 hr1 hz1 hm1 hdf1
  refine call_triv_img L h d1 P m1 s.dmem lv mm (BitVec.ofNat 32 c) (BitVec.ofNat 32 hn) (BitVec.ofNat 64 Lc)
    hmm hmap hf (by rw [hm1]; rfl) (by rw [hr1]; show s.regs.rsp.toBitVec + 8#64 = _; rw [hrsp])
    (by rw [hr1]) Pc st st' hPm hPn hlv (by rw [toInt_ofNat32 _ hc, hsp])
    (by rw [toInt_ofNat64 _ hL, hlc]) ?_ hrun ?_
  · intro k h1 h2
    by_cases hk6 : k = 6
    · subst hk6
      show Img d1.dmem (L.A + 400#64, 4) (intBytes st.hint)
      rw [hhint, hm1, ofNat32_eq_ofInt hn]
      refine (img_store4 _ _ _).frame (X := fun a => Inside (L.A + 408#64) 8 a)
        (Frame.store' _ _ _ (by decide) fun j hj => inside_struct _ 408 8 408 j (by omega) (by omega) (by omega))
        (fun a ha => sep_off L.A 400 4 408 8 (by omega) (by omega) (by omega) a ha) (show (4 : Nat) ≤ 2 ^ 64 by decide)
    · have ed : d1.dmem = trivSet s.dmem L.A (BitVec.ofNat 32 c) (BitVec.ofNat 32 hn) (BitVec.ofNat 64 Lc) := by
        rw [hm1]; rfl
      rw [ed]
      have fT := frame_trivSet L s.dmem (BitVec.ofNat 32 c) (BitVec.ofNat 32 hn) (BitVec.ofNat 64 Lc)
      have miss : ∀ i, i ≠ 1 → ∀ a, Inside (L.area i).1 (L.area i).2 a → ¬ Inside (L.A + 396#64) 20 a :=
        fun i hi a ha hin => h.sep' hi a ha (within_scr L 396 20 (by omega) (by omega) a hin)
      have lenA : ∀ i, (L.area i).2 ≤ 2 ^ 64 := fun i => by have := h.len_lt i; omega
      have hk8 : k < 8 := by simpa [Lay.trivSh, trivIdx] using h1
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (himg 0 h1 h2 (by decide)).frame fT (miss 2 (by decide)) (lenA 2)
      · exact (himg 1 h1 h2 (by decide)).frame fT (miss 3 (by decide)) (lenA 3)
      · exact (himg 2 h1 h2 (by decide)).frame fT (miss 4 (by decide)) (lenA 4)
      · exact (himg 3 h1 h2 (by decide)).frame fT (miss 5 (by decide)) (lenA 5)
      · exact (himg 4 h1 h2 (by decide)).frame fT (miss 6 (by decide)) (lenA 6)
      · exact (himg 5 h1 h2 (by decide)).frame fT (miss 7 (by decide)) (lenA 7)
      · exact (himg 7 h1 h2 (by decide)).frame fT (miss 11 (by decide)) (lenA 11)
  · intro d hrax hrsp' hrbx' hrbp' hr12' hr13 hr14 hr15 hdf himg' _ hF
    have i6 : Img d.dmem (L.A + 400#64, 4) (intBytes st'.hint) := himg' 6 (by simp [Lay.trivSh, trivIdx]) (by simp [trivIns])
    have h400 := load_img_int i6
    rw [hhint', ← ofNat32_eq_ofInt] at h400
    refine At.seq (blk_rt d L.A h' hh' (by rw [hrbx', hr1]; exact hrbx) h400) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine hk d2 (by rw [hr2, hrbx', hr1]) (by rw [hr2]; exact hrax) (by rw [hr2])
      (by rw [hr2, hr13, hr1]) (by rw [hr2, hr14, hr1]) (by rw [hr2, hr15, hr1]) ?_
      (hdf2.trans (hdf.trans hdf1)) (by rw [hm2]; exact himg') (by rw [hm2]; exact hF)
    rw [hr2]
    apply uint64_ext
    show d.regs.rsp.toBitVec - 8#64 = _
    rw [hrsp', hr1]
    show s.regs.rsp.toBitVec + 8#64 - 8#64 = _
    bv_omega

omit [Kraken.WellFormedLayout rc] in
/-- Two adjacent `int` images. -/
theorem Img.append4 {m : DataMem} {b : BitVec 64} {xs ys : List Nat} (h1 : Img m (b, 4) xs)
    (h2 : Img m (b + 4#64, 4) ys) (hx : xs.length = 4) : Img m (b, 8) (xs ++ ys) := by
  intro j hj
  by_cases hj4 : j < 4
  · rw [h1 j hj4]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < xs.length by omega)]
  · have := h2 (j - 4) (by simp at hj ⊢; omega)
    rw [show b + 4#64 + BitVec.ofNat 64 (j - 4) = b + BitVec.ofNat 64 j by
      rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
      congr 2; omega] at this
    rw [this]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show xs.length ≤ j by omega), hx]

set_option maxHeartbeats 1000000 in
/-- Instructions 273-293 and the cells call: from the call set-up (249, `wlo = a`, `wn = k`,
    `split1 = c`, `split2 = d`) back to `.Lloop` (162). The memory holds the images of
    `refine_cells`'s encoding of `(Pc, st)` but for the `hint`/`maxpos` region, which the set-up
    writes (`st.hint = hn`, `st.maxpos = mp`). -/
theorem cells_tail (L : Lay) (h : L.Ok) (s : MachineData) (P : MachineState → Prop)
    (m1 : DataMem) (lv mm : BitVec 32) (hmm : mm = BitVec.ofNat 32 L.m)
    (hmap : L.Mapd (proMem m1 L lv mm)) (hf : Frame L.LoopV (proMem m1 L lv mm) s.dmem)
    (a k c d hn mp Lc : Nat) (hak : a ≤ k) (hk : k < 2 ^ 31) (hcd : c ≤ d) (hd : d < 2 ^ 31)
    (hh : hn < 2 ^ 31) (hmp : mp < 2 ^ 31) (hL : Lc < 2 ^ 63)
    (hrbx : s.regs.rbx.toBitVec = L.A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 c) (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 d)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 hn) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 mp)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 Lc) (hrsp : s.regs.rsp.toBitVec = L.RSP)
    (Pc : RefineCells.Par) (st st' : RefineCells.St) (hPm : Pc.m = L.m) (hPn : Pc.n = L.n)
    (hlv : lv.toInt = Pc.level) (hPw : Pc.wlo = a) (hPn' : Pc.wn = k - a)
    (hlc : st.longcode = NautyVerified.RefineCells.mash Lc (d - c + 1)) (hhint : st.hint = hn)
    (hmax : st.maxpos = mp)
    (himg : ∀ k (h1 : k < L.cellsSh.length) (h2 : k < (cellsIns Pc st).length), k ≠ 9 →
      Img s.dmem L.cellsSh[k] (cellsIns Pc st)[k])
    (hrun : RefineCells.run (cellsCutP Pc) (cellsNorm Pc st) = some st')
    (h' mp' : Nat) (hh' : h' < 2 ^ 31) (hmp' : mp' < 2 ^ 31) (hhint' : st'.hint = h') (hmax' : st'.maxpos = mp')
    (hK : ∀ d : MachineData, d.regs.rbx = s.regs.rbx → d.regs.rbp.toBitVec = BitVec.ofNat 64 st'.longcode →
      d.regs.r12.toBitVec = BitVec.ofNat 64 h' → d.regs.r13.toBitVec = BitVec.ofNat 64 mp' →
      d.regs.r14 = s.regs.r14 → d.regs.r15 = s.regs.r15 → d.regs.rsp = s.regs.rsp → d.df = s.df →
      (∀ k (h1 : k < L.cellsSh.length) (h2 : k < (cellsIns Pc st').length),
        Img d.dmem L.cellsSh[k] (cellsIns Pc st')[k]) →
      Frame L.LoopV (proMem m1 L lv mm) d.dmem → At 162 d P) :
    At 273 s P := by
  have m1' : Mapped s.dmem (L.A + 88#64) 328 := (hmap.frame hf) 1 (by decide) (by decide)
  have hml := mash_lt Lc (d - c + 1)
  refine At.seq (blk_cells s L.A a k c d hn mp Lc hak hk hcd hd (by omega) (by omega) hL hrbx hrax hrdx hr10 hr11
    hr12 hr13 hrbp (h.scr_load m1' 300 4 (by decide) (by decide)) (h.scr_load m1' 304 4 (by decide) (by decide))
    (h.scr_load m1' 308 4 (by decide) (by decide)) (h.scr_load m1' 312 4 (by decide) (by decide))
    (h.scr_load m1' 320 8 (by decide) (by decide))) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have ed : d1.dmem = cellsSet s.dmem L.A (BitVec.ofNat 32 a) (BitVec.ofNat 32 (k - a)) (BitVec.ofNat 32 hn)
      (BitVec.ofNat 32 mp) (BitVec.ofNat 64 (NautyVerified.RefineCells.mash Lc (d - c + 1))) := by
    rw [hm1]; rfl
  refine call_cells_img L h d1 P m1 s.dmem lv mm (BitVec.ofNat 32 a) (BitVec.ofNat 32 (k - a)) (BitVec.ofNat 32 hn)
    (BitVec.ofNat 32 mp) (BitVec.ofNat 64 (NautyVerified.RefineCells.mash Lc (d - c + 1)))
    hmm hmap hf ed (by rw [hr1]; show s.regs.rsp.toBitVec + 8#64 = _; rw [hrsp])
    (by rw [hr1]) Pc st st' hPm hPn hlv (by rw [toInt_ofNat32 _ (by omega), hPw])
    (by rw [toInt_ofNat32 _ (by omega), hPn', Int.ofNat_sub hak])
    (by rw [toInt_ofNat64 _ (by omega), hlc]) ?_ hrun ?_
  · intro j h1 h2
    rw [ed]
    by_cases hj9 : j = 9
    · subst hj9
      show Img _ (L.A + 308#64, 8) (intBytes st.hint ++ intBytes st.maxpos)
      rw [hhint, hmax, ofNat32_eq_ofInt hn, ofNat32_eq_ofInt mp]
      unfold cellsSet
      refine Img.append4 ?_ ?_ (by simp [intBytes, leBytes])
      · refine (Img.frame (X := fun a => Inside (L.A + 312#64) 4 a) (img_store4 _ _ _)
          (Frame.store' _ _ _ (by decide) fun j hj => inside_struct _ 312 4 312 j (by omega) (by omega) (by omega))
          (fun a ha => sep_off L.A 308 4 312 4 (by omega) (by omega) (by omega) a ha)
          (show (4 : Nat) ≤ 2 ^ 64 by decide)).frame (X := fun a => Inside (L.A + 320#64) 8 a)
          (Frame.store' _ _ _ (by decide) fun j hj => inside_struct _ 320 8 320 j (by omega) (by omega) (by omega))
          (fun a ha => sep_off L.A 308 4 320 8 (by omega) (by omega) (by omega) a ha)
          (show (4 : Nat) ≤ 2 ^ 64 by decide)
      · rw [show L.A + 308#64 + 4#64 = L.A + 312#64 by bv_omega]
        exact (img_store4 _ _ _).frame (X := fun a => Inside (L.A + 320#64) 8 a)
          (Frame.store' _ _ _ (by decide) fun j hj => inside_struct _ 320 8 320 j (by omega) (by omega) (by omega))
          (fun a ha => sep_off L.A 312 4 320 8 (by omega) (by omega) (by omega) a ha)
          (show (4 : Nat) ≤ 2 ^ 64 by decide)
    · have fT := frame_cellsSet L s.dmem (BitVec.ofNat 32 a) (BitVec.ofNat 32 (k - a)) (BitVec.ofNat 32 hn)
        (BitVec.ofNat 32 mp) (BitVec.ofNat 64 (NautyVerified.RefineCells.mash Lc (d - c + 1)))
      have miss : ∀ i, i ≠ 1 → ∀ a, Inside (L.area i).1 (L.area i).2 a → ¬ Inside (L.A + 300#64) 28 a :=
        fun i hi a ha hin => h.sep' hi a ha (within_scr L 300 28 (by omega) (by omega) a hin)
      have lenA : ∀ i, (L.area i).2 ≤ 2 ^ 64 := fun i => by have := h.len_lt i; omega
      have hj11 : j < 11 := by simpa [Lay.cellsSh, cellsIdx] using h1
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 10) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (himg 0 h1 h2 (by decide)).frame fT (miss 2 (by decide)) (lenA 2)
      · exact (himg 1 h1 h2 (by decide)).frame fT (miss 3 (by decide)) (lenA 3)
      · exact (himg 2 h1 h2 (by decide)).frame fT (miss 4 (by decide)) (lenA 4)
      · exact (himg 3 h1 h2 (by decide)).frame fT (miss 5 (by decide)) (lenA 5)
      · exact (himg 4 h1 h2 (by decide)).frame fT (miss 6 (by decide)) (lenA 6)
      · exact (himg 5 h1 h2 (by decide)).frame fT (miss 7 (by decide)) (lenA 7)
      · exact (himg 6 h1 h2 (by decide)).frame fT (miss 8 (by decide)) (lenA 8)
      · exact (himg 7 h1 h2 (by decide)).frame fT (miss 9 (by decide)) (lenA 9)
      · exact (himg 8 h1 h2 (by decide)).frame fT (miss 10 (by decide)) (lenA 10)
      · exact (himg 10 h1 h2 (by decide)).frame fT (miss 11 (by decide)) (lenA 11)
  · intro d' hrax' hrsp' hrbx' hrbp' hr12' hr13' hr14 hr15 hdf himg' _ hF
    have i9 : Img d'.dmem (L.A + 308#64, 4 + 4) (intBytes st'.hint ++ intBytes st'.maxpos) :=
      himg' 9 (by simp [Lay.cellsSh, cellsIdx]) (by simp [cellsIns])
    have h308 := load_img_int (i9.take (by simp [intBytes, leBytes]))
    have h312 := load_img_int (i9.drop (by simp [intBytes, leBytes]))
    rw [hhint', ← ofNat32_eq_ofInt] at h308
    rw [hmax', ← ofNat32_eq_ofInt, show L.A + 308#64 + BitVec.ofNat 64 4 = L.A + 312#64 by bv_omega] at h312
    refine At.seq (blk_rc d' L.A h' mp' hh' hmp' (by rw [hrbx', hr1]; exact hrbx) h308 h312) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine hK d2 (by rw [hr2, hrbx', hr1]) (by rw [hr2]; exact hrax') (by rw [hr2]) (by rw [hr2])
      (by rw [hr2, hr14, hr1]) (by rw [hr2, hr15, hr1]) ?_
      (hdf2.trans (hdf.trans hdf1)) (by rw [hm2]; exact himg') (by rw [hm2]; exact hF)
    rw [hr2]
    apply uint64_ext
    show d'.regs.rsp.toBitVec - 8#64 = _
    rw [hrsp', hr1]
    show s.regs.rsp.toBitVec + 8#64 - 8#64 = _
    bv_omega

end NautyVerified.Hybrid.RcAsm
