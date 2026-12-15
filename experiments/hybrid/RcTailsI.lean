import RcBlocksI

/-!
# Main-loop pieces for any loop state

`seg_split'` (any `longcode`), `triv_tail'` and `cells_tail'` (the callee's new `hint`/`maxpos`
are any `int`s, read back sign-extended; the cells call's `hint`/`maxpos` registers are any
`int`s), `rc_exit'` (any `longcode`): `RcLoopsB`/`RcTails`/`RcLoopMem` restated on the
blocks of `RcBlocksI`.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes le leBytes bit mash)
open NautyVerified.Proofs.RefineCells (intBytes_lt le_leBytes)
set_option linter.deprecated false

theorem sw_ofInt (x : Int) : (BitVec.ofInt 64 x).setWidth 32 = BitVec.ofInt 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

variable [Kraken.WellFormedLayout rc]

/-- `seg_split` for any `longcode`. -/
theorem seg_split' (d : MachineData) (A ACT PTN u : BitVec 64) (lv : BitVec 32) (p : Nat → BitVec 32)
    (c k L : Nat) (hck : 2 * c + k < 2 ^ 31) (Q : MachineState → Prop)
    (hrbx : d.regs.rbx.toBitVec = A) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr14 : d.regs.r14.toBitVec = ACT) (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 L)
    (hu : Mem.loadInt d.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 = some (u.toNat : Int))
    (h16 : Mem.loadInt (Mem.storeInt d.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 (u &&& ~~~bit c).toInt)
      (A + 16#64) 8 = some (PTN.toNat : Int))
    (h72 : Mem.loadInt (Mem.storeInt d.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 (u &&& ~~~bit c).toInt)
      (A + 72#64) 4 = some (lv.toNat : Int))
    (hp : ∀ i, c ≤ i → i ≤ c + k →
      Mem.loadInt (Mem.storeInt d.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 (u &&& ~~~bit c).toInt)
        (PTN + BitVec.ofNat 64 (4 * i)) 4 = some ((p i).toNat : Int))
    (hend : (p (c + k)).toInt ≤ lv.toInt)
    (hK : ∀ e, c ≤ e → e ≤ c + k → (∀ i, c ≤ i → i < e → lv.toInt < (p i).toInt) → (p e).toInt ≤ lv.toInt →
      ∀ d' : MachineData, d'.regs = { d.regs with
          rdx := .ofBitVec (BitVec.ofNat 64 e), rax := .ofBitVec (BitVec.ofNat 64 (c + e)),
          rbp := .ofBitVec (BitVec.ofNat 64 (mash L (c + e))), rsi := .ofBitVec PTN,
          rdi := .ofBitVec (lv.setWidth 64) } →
        d'.zmms = d.zmms →
        d'.dmem = Mem.storeInt d.dmem (ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 (u &&& ~~~bit c).toInt →
        d'.df = d.df → At (if e = c then 223 else 233) d' Q) :
    At 201 d Q := by
  refine At.seq (blk_del1 d c (by omega) hrcx) ?_
  intro d1 hr1 hz1 hm1 hdf1
  refine At.seq (blk_shr149 d1 9223372036854775808#64 c (by rw [hr1]; exact hrcx) (by rw [hr1])) ?_
  intro d2 hr2 hz2 hm2 hdf2
  refine At.seq (blk_del2 d2 A ACT (ACT + BitVec.ofNat 64 (8 * (c / 64))) (bit c) u PTN lv
    (by rw [hr2, hr1]; exact hrbx) (by rw [hr2, hr1]; exact hr14) (by rw [hr2]; rfl)
    (by rw [hr2, hr1]; exact congrArg _ (ofNat_mul8 _)) (by rw [hm2, hm1]; exact hu)
    (by rw [hm2, hm1]; exact h16) (by rw [hm2, hm1]; exact h72)) ?_
  intro d3 hr3 hz3 hm3 hdf3
  rw [hm2, hm1] at hm3
  refine loop_sp PTN lv p Q k c d3 (by omega) (by rw [hr3]) (by rw [hr3, hr2, hr1]; exact hrcx) (by rw [hr3])
    (fun i h1 h2 => by rw [hm3]; exact hp i h1 h2) hend ?_
  intro e h1 h2 hlt he d4 hr4 hz4 hm4 hdf4
  refine At.seq (blk_mash' d4 c e L (by omega) (by rw [hr4, hr3, hr2, hr1]; exact hrcx) (by rw [hr4])
    (by rw [hr4, hr3, hr2, hr1]; exact hrbp)) ?_
  intro d5 hr5 hz5 hm5 hdf5
  refine hK e h1 h2 hlt he d5 ?_ (hz5.trans (hz4.trans (hz3.trans (hz2.trans hz1))))
    (by rw [hm5, hm4, hm3]) (hdf5.trans (hdf4.trans (hdf3.trans (hdf2.trans hdf1))))
  rw [hr5, hr4, hr3, hr2, hr1]

set_option maxHeartbeats 1000000 in
/-- `triv_tail` with the callee's new `hint` any `int` (`r12` its sign extension). -/
theorem triv_tail' (L : Lay) (h : L.Ok) (s : MachineData) (P : MachineState → Prop)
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
    (hk : ∀ d : MachineData, d.regs.rbx = s.regs.rbx → d.regs.rbp.toBitVec = BitVec.ofNat 64 st'.longcode →
      d.regs.r12.toBitVec = (BitVec.ofInt 32 st'.hint).signExtend 64 → d.regs.r13 = s.regs.r13 → d.regs.r14 = s.regs.r14 →
      d.regs.r15 = s.regs.r15 → d.regs.rsp = s.regs.rsp → d.df = s.df →
      (∀ k (h1 : k < L.trivSh.length) (h2 : k < (trivIns Pc st').length),
        Img d.dmem L.trivSh[k] (trivIns Pc st')[k]) →
      (∀ j, (j = 8 ∨ j = 9 ∨ j = 10) → ∀ bs, Img s.dmem (L.area j) bs → Img d.dmem (L.area j) bs) →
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
  · intro d hrax hrsp' hrbx' hrbp' hr12' hr13 hr14 hr15 hdf himg' hCF hF
    have ers : d1.regs.rsp.toBitVec - 8 = L.RSP := by
      rw [hr1]; show s.regs.rsp.toBitVec + 8#64 - 8 = _; rw [hrsp]; bv_omega
    obtain ⟨v, epm⟩ : ∃ v, (pushed d1 228).dmem = Mem.storeInt d1.dmem L.RSP 8 v :=
      ⟨_, by simp only [pushed]; rw [ers]⟩
    have keep : ∀ j, (j = 8 ∨ j = 9 ∨ j = 10) → ∀ bs, Img s.dmem (L.area j) bs → Img d.dmem (L.area j) bs := by
      intro j hj bs hi
      have len : (L.area j).2 ≤ 2 ^ 64 := by have := h.len_lt j; omega
      have i1 : Img d1.dmem (L.area j) bs := by
        rw [hm1]
        exact hi.frame (frame_trivSet L s.dmem (BitVec.ofNat 32 c) (BitVec.ofNat 32 hn) (BitVec.ofNat 64 Lc))
          (fun a ha hin => h.sep' (i := j) (j := 1) (by omega) a ha (within_scr L 396 20 (by omega) (by omega) a hin)) len
      have i2 : Img (pushed d1 228).dmem (L.area j) bs := by
        rw [epm]
        exact i1.frame (h.frame_slot (S := [12]) (by decide) d1.dmem v)
          (fun a ha => h.notIn (S := [12]) (by simp; omega) ha) len
      refine i2.frame hCF ?_ len
      rintro a ha ⟨x, hx, hin⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hij : j ≠ i := by simp only [trivIdx, List.mem_cons, List.mem_nil_iff, or_false] at hi; omega
      exact h.sepW (within_scr L 400 4 (by omega) (by omega)) hij a (by rw [areaW_ne L _ (by omega)]; exact ha) hin
    have i6 : Img d.dmem (L.A + 400#64, 4) (intBytes st'.hint) := himg' 6 (by simp [Lay.trivSh, trivIdx]) (by simp [trivIns])
    have h400 := load_img_int i6
    refine At.seq (blk_rt' d L.A (BitVec.ofInt 32 st'.hint) (by rw [hrbx', hr1]; exact hrbx) h400) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine hk d2 (by rw [hr2, hrbx', hr1]) (by rw [hr2]; exact hrax) (by rw [hr2])
      (by rw [hr2, hr13, hr1]) (by rw [hr2, hr14, hr1]) (by rw [hr2, hr15, hr1]) ?_
      (hdf2.trans (hdf.trans hdf1)) (by rw [hm2]; exact himg')
      (fun j hj bs hi => by rw [hm2]; exact keep j hj bs hi) (by rw [hm2]; exact hF)
    rw [hr2]
    apply uint64_ext
    show d.regs.rsp.toBitVec - 8#64 = _
    rw [hrsp', hr1]
    show s.regs.rsp.toBitVec + 8#64 - 8#64 = _
    bv_omega

/-- `rc_exit` for any `longcode`. -/
theorem rc_exit' (L : Lay) (h : L.Ok) (s : MachineData) (m0 : DataMem) (ra : _root_.Int64) (r : Reg64s)
    (L' c : Nat) (hc : c < 2 ^ 31)
    (msc : Mapped m0 (L.A + 88#64) 328) (mslot : (Mem.loadInt m0 L.RSP 8).isSome)
    (hf : Frame L.Loop (saveMem m0 L.A ra.toBitVec r) s.dmem)
    (hrsp : s.regs.rsp.toBitVec = L.RSP)
    (hrbx : s.regs.rbx.toBitVec = L.A) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 L')
    (h24 : Mem.loadInt m0 (L.A + 24#64) 8 = some (L.NC.toNat : Int))
    (hnc : Mem.loadInt s.dmem L.NC 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At 294 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rax := .ofBitVec (BitVec.ofNat 64 (mash L' c % 32767)),
            rdi := .ofBitVec L.A, rcx := .ofBitVec 0, rbx := r.rbx, rbp := r.rbp,
            r12 := r.r12, r13 := r.r13, r14 := r.r14, r15 := r.r15,
            rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = scratchZero (Mem.storeInt s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec.toInt) L.A ∧
      u.data.df = s.df) := by
  have fS := h.frame_save (S := [1]) (by decide) m0 ra.toBitVec r
  obtain ⟨s88, s96, s104, s112, s120, s128, s136⟩ := save_loads m0 L.A ra.toBitVec r
  have sv := fun o (h1 : 88 ≤ o) (hw : o + 8 ≤ 216) => h.loop_save hf o 8 h1 hw
  have e := rc_end' s L.A L.NC r.rbx.toBitVec r.rbp.toBitVec r.r12.toBitVec r.r13.toBitVec r.r14.toBitVec
    r.r15.toBitVec ra L' c hc hrbx hrbp
    (by rw [h.loop_struct hf 24 8 (by decide), h.load (j := 0) (by decide) fS (b := L.A) (o := 24) rfl (by simp)]; exact h24) hnc
    (h.scr_load ((msc.frame fS).frame hf) 88 328 (by decide) (by decide))
    (by rw [hrsp]; exact hf.mapped (fS.mapped mslot))
    (by rw [hrsp]; exact h.slot_out)
    (by rw [sv 88 (by decide) (by decide)]; exact s88) (by rw [sv 96 (by decide) (by decide)]; exact s96)
    (by rw [sv 104 (by decide) (by decide)]; exact s104) (by rw [sv 112 (by decide) (by decide)]; exact s112)
    (by rw [sv 120 (by decide) (by decide)]; exact s120) (by rw [sv 128 (by decide) (by decide)]; exact s128)
    (by rw [sv 136 (by decide) (by decide)]; exact s136)
  simpa only [UInt64.ofBitVec_toBitVec] using e

set_option maxHeartbeats 1000000 in
/-- `cells_tail` with `hint`/`maxpos` any `int`s, before (`r12`, `r13`) and after the call
    (sign-extended). -/
theorem cells_tail' (L : Lay) (h : L.Ok) (s : MachineData) (P : MachineState → Prop)
    (m1 : DataMem) (lv mm : BitVec 32) (hmm : mm = BitVec.ofNat 32 L.m)
    (hmap : L.Mapd (proMem m1 L lv mm)) (hf : Frame L.LoopV (proMem m1 L lv mm) s.dmem)
    (a k c d Lc : Nat) (hn mp : Int) (hak : a ≤ k) (hk : k < 2 ^ 31) (hcd : c ≤ d) (hd : d < 2 ^ 31)
    (hL : Lc < 2 ^ 63)
    (hrbx : s.regs.rbx.toBitVec = L.A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 c) (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 d)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofInt 64 hn) (hr13 : s.regs.r13.toBitVec = BitVec.ofInt 64 mp)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 Lc) (hrsp : s.regs.rsp.toBitVec = L.RSP)
    (Pc : RefineCells.Par) (st st' : RefineCells.St) (hPm : Pc.m = L.m) (hPn : Pc.n = L.n)
    (hlv : lv.toInt = Pc.level) (hPw : Pc.wlo = a) (hPn' : Pc.wn = k - a)
    (hlc : st.longcode = NautyVerified.RefineCells.mash Lc (d - c + 1)) (hhint : st.hint = hn)
    (hmax : st.maxpos = mp)
    (himg : ∀ k (h1 : k < L.cellsSh.length) (h2 : k < (cellsIns Pc st).length), k ≠ 9 →
      Img s.dmem L.cellsSh[k] (cellsIns Pc st)[k])
    (hrun : RefineCells.run (cellsCutP Pc) (cellsNorm Pc st) = some st')
    (hK : ∀ d : MachineData, d.regs.rbx = s.regs.rbx → d.regs.rbp.toBitVec = BitVec.ofNat 64 st'.longcode →
      d.regs.r12.toBitVec = (BitVec.ofInt 32 st'.hint).signExtend 64 →
      d.regs.r13.toBitVec = (BitVec.ofInt 32 st'.maxpos).signExtend 64 →
      d.regs.r14 = s.regs.r14 → d.regs.r15 = s.regs.r15 → d.regs.rsp = s.regs.rsp → d.df = s.df →
      (∀ k (h1 : k < L.cellsSh.length) (h2 : k < (cellsIns Pc st').length),
        Img d.dmem L.cellsSh[k] (cellsIns Pc st')[k]) →
      Frame L.LoopV (proMem m1 L lv mm) d.dmem → At 162 d P) :
    At 273 s P := by
  have m1' : Mapped s.dmem (L.A + 88#64) 328 := (hmap.frame hf) 1 (by decide) (by decide)
  have hml := mash_lt Lc (d - c + 1)
  refine At.seq (blk_cells' s L.A (BitVec.ofInt 64 hn) (BitVec.ofInt 64 mp) a k c d Lc hak hk hcd hd hL hrbx hrax hrdx hr10 hr11
    hr12 hr13 hrbp (h.scr_load m1' 300 4 (by decide) (by decide)) (h.scr_load m1' 304 4 (by decide) (by decide))
    (h.scr_load m1' 308 4 (by decide) (by decide)) (h.scr_load m1' 312 4 (by decide) (by decide))
    (h.scr_load m1' 320 8 (by decide) (by decide))) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have ed : d1.dmem = cellsSet s.dmem L.A (BitVec.ofNat 32 a) (BitVec.ofNat 32 (k - a)) (BitVec.ofInt 32 hn)
      (BitVec.ofInt 32 mp) (BitVec.ofNat 64 (NautyVerified.RefineCells.mash Lc (d - c + 1))) := by
    rw [hm1, sw_ofInt, sw_ofInt]; rfl
  refine call_cells_img L h d1 P m1 s.dmem lv mm (BitVec.ofNat 32 a) (BitVec.ofNat 32 (k - a)) (BitVec.ofInt 32 hn)
    (BitVec.ofInt 32 mp) (BitVec.ofNat 64 (NautyVerified.RefineCells.mash Lc (d - c + 1)))
    hmm hmap hf ed (by rw [hr1]; show s.regs.rsp.toBitVec + 8#64 = _; rw [hrsp])
    (by rw [hr1]) Pc st st' hPm hPn hlv (by rw [toInt_ofNat32 _ (by omega), hPw])
    (by rw [toInt_ofNat32 _ (by omega), hPn', Int.ofNat_sub hak])
    (by rw [toInt_ofNat64 _ (by omega), hlc]) ?_ hrun ?_
  · intro j h1 h2
    rw [ed]
    by_cases hj9 : j = 9
    · subst hj9
      show Img _ (L.A + 308#64, 8) (intBytes st.hint ++ intBytes st.maxpos)
      rw [hhint, hmax]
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
    · have fT := frame_cellsSet L s.dmem (BitVec.ofNat 32 a) (BitVec.ofNat 32 (k - a)) (BitVec.ofInt 32 hn)
        (BitVec.ofInt 32 mp) (BitVec.ofNat 64 (NautyVerified.RefineCells.mash Lc (d - c + 1)))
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
    rw [show L.A + 308#64 + BitVec.ofNat 64 4 = L.A + 312#64 by bv_omega] at h312
    refine At.seq (blk_rc' d' L.A (BitVec.ofInt 32 st'.hint) (BitVec.ofInt 32 st'.maxpos) (by rw [hrbx', hr1]; exact hrbx) h308 h312) ?_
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
