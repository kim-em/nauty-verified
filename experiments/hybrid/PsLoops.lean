import PsBlocks
import PsState

/-!
# The loops of `permset_core`

`loop_zero`: from `.L7` (9) at word `j` of the zero loop, the bytes of `set2` below `8 j` zero,
the routine reaches instruction 12 with `set2` the empty set. `loop_bits`: from `.L11` (18) with
a nonzero word `x` of `set1` word `w`, the asm's greatest-first loop `bitsLo` (at most `f` rounds,
the bits below `64 - f` by `getLsbD` clear), the routine reaches `.L10` (31) with `set2` updated.
`loop_words`: from `.L9` (34) at word `w`, the remaining words (the model's `words`, whose `bits`
is `bitsLo` by `bitsLo_eq_bits`), to instruction 37.
-/

namespace NautyVerified.Hybrid.PsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.PermsetCore
open NautyVerified.IsautomCore (bitmask)
open NautyVerified.RefineCells (addElt bit upd)

set_option linter.deprecated false

section
variable {E : Ctx} (h : E.Ok)
include h

theorem Ctx.Ok.mapped_set2 {g : Nat → UInt8} {m : DataMem} (hm : E.Img g m) (k : Nat) (hk : k < E.P.m) :
    (Mem.loadInt m (E.B + BitVec.ofNat 64 (8 * k)) 8).isSome := by
  have hl := h.m_lt
  have := load_region hm (h.apart g) (k := 1) (by simp [Ctx.regions]) (o := 8 * k) (n := 8)
    (by simp [Ctx.regions]; omega) (by simp [Ctx.regions]; omega)
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [this]; rfl

end

theorem wb_zero (j : Nat) : wb (fun _ => 0#64) j = 0 := by
  simp [wb, wordByte]

theorem zero_byte (k : Nat) (hk : k < 8) : (Int.toBytes 8 (0#64).toInt)[k]! = 0 := by
  rw [store8_byte _ _ hk]; simp [wordByte]

variable [Kraken.WellFormedLayout ps]

/-- From `.L7` (9) at word `j`: the zero loop. -/
theorem loop_zero {E : Ctx} (h : E.Ok) (Q : MachineState → Prop) :
    ∀ (k j : Nat) (g : Nat → UInt8) (d : MachineData), j + k = E.P.m →
      (∀ b < 8 * j, g b = 0) → Zr E j d → E.Img g d.dmem →
      (∀ d', Zr E E.P.m d' → E.Img (wb fun _ => 0#64) d'.dmem → At 12 d' Q) →
      At 9 d Q := by
  have hm := h.m_lt
  intro k
  induction k with
  | zero =>
    intro j g d hj hg hZ hI hK
    refine At.seq (blk_zt d j E.P.m (by omega) (by omega) hZ.r8 hZ.fx.rdx) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    obtain rfl : j = E.P.m := by omega
    have hZ1 : Zr E E.P.m d1 := hZ.same hr1 hz1 hdf1
    refine hK d1 hZ1 ?_
    rw [hm1]
    exact Ctx.img_congr hI fun b hb => by rw [hg b (by omega), wb_zero]
  | succ k ih =>
    intro j g d hj hg hZ hI hK
    refine At.seq (blk_zt d j E.P.m (by omega) (by omega) hZ.r8 hZ.fx.rdx) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    have hI1 : E.Img g d1.dmem := by rw [hm1]; exact hI
    refine At.seq (blk_z d1 E.B j (by rw [hr1]; exact hZ.fx.rsi) (by rw [hr1]; exact hZ.r8)
      (by rw [hr1]; exact hZ.rax) (h.mapped_set2 hI1 j (by omega))) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hI2 := h.store_set2 hI1 j (by omega) (0#64).toInt
    rw [← hm2] at hI2
    refine ih (j + 1) _ d2 (by omega) ?_ ?_ hI2 hK
    · intro b hb
      by_cases hb' : 8 * j ≤ b
      · rw [if_pos ⟨hb', by omega⟩, zero_byte _ (by omega)]
      · rw [if_neg (by omega)]; exact hg b (by omega)
    · have hZ1 : Zr E j d1 := hZ.same hr1 hz1 hdf1
      exact ⟨hZ1.fx.of_regs (a := d1.regs.rax) (c := d1.regs.rcx) (f := d1.regs.r9) (t := d1.regs.r10)
        (u := d1.regs.r11) hr2 hz2 hdf2, by rw [hr2], by rw [hr2]; exact hZ1.rax, by rw [hr2]; exact hZ1.r11⟩


/-- From `.Lb` (18) with the nonzero remaining word `x` of `set1` word `w`: the asm's bits loop
(`bitsLo`, greatest element first). -/
theorem loop_bits {E : Ctx} (h : E.Ok) (w : Nat) (hw : w < E.P.m) (Q : MachineState → Prop) :
    ∀ (f : Nat) (x : BitVec 64) (s s'' : Nat → BitVec 64) (d : MachineData),
      x ≠ 0 →
      (∀ j < 64 - f, x.getLsbD j = false) →
      (∀ j < 64, x.getMsbD j = true → (E.P.set1 w).getMsbD j = true) →
      bitsLo E.P w f x s = some s'' →
      Fr E w d → d.regs.r10.toBitVec = x → E.Img (wb s) d.dmem →
      (∀ d', Fr E w d' → E.Img (wb s'') d'.dmem → At 31 d' Q) →
      At 18 d Q := by
  intro f
  induction f with
  | zero =>
    intro x s s'' d hx hz _ _ _ _ _ _
    exact absurd (eq_zero_of_lsb hz) hx
  | succ f ih =>
    intro x s s'' d hx hz hsub hbits hF hr10 hI hK
    have hx0 : ¬ x = 0#64 := hx
    unfold bitsLo at hbits
    rw [if_neg hx0] at hbits
    have hct := ctz_lt' hx
    have hblt : 63 - x.ctz.toNat < 64 := by omega
    have hq := h.elt_lt w (63 - x.ctz.toNat) hw hblt (hsub _ hblt (getMsbD_ctz hx))
    generalize hpdef : (E.P.perm (64 * w + (63 - x.ctz.toNat))).toNat = p at hbits
    have hpn : p < E.P.n := hpdef ▸ h.perm_lt _ hq
    have hnl := h.n_lt
    have hnm := h.n_le
    have hml := h.m_lt
    have hpm : p / 64 < E.P.m := by omega
    refine At.seq (blk_bA d x hx hr10) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have hI1 : E.Img (wb s) d1.dmem := by rw [hm1]; exact hI
    refine At.seq (blk_bB d1 (E.Q + BitVec.ofNat 64 (256 * w)) (63 - x.ctz.toNat) p
      (by omega) (by rw [hr1]) (by rw [hr1]; exact hF.r11) ?lp) ?_
    case lp => rw [addr_perm, h.load_perm hI1 _ hq, hpdef]
    intro d2 hr2 hz2 hm2 hdf2
    refine At.seq (blk_bC d2 p (by rw [hr2])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have hI3 : E.Img (wb s) d3.dmem := by rw [hm3, hm2]; exact hI1
    refine At.seq (blk_bD d3 E.B _ (s (p / 64)) (x &&& (x - 1#64)) (p / 64)
      (by rw [hr3, hr2, hr1]; exact hF.fx.rsi) (by rw [hr3, hr2]) (by rw [hr3])
      (by rw [hr3, hr2, hr1]) (h.load_set2 hI3 _ hpm)) ?_
    intro d4 hr4 hz4 hm4 hdf4
    have hI4 : E.Img (wb (addElt s p)) d4.dmem := by
      have := h.store_set2 hI3 (p / 64) hpm (s (p / 64) ||| 0x8000000000000000#64 >>> (p % 64)).toInt
      rw [wb_store, top_shr_bit] at this
      rw [hm4]; exact this
    have hF4 : Fr E w d4 := by
      have e : d4.regs =
          { d.regs with
              rax := d4.regs.rax, rcx := d4.regs.rcx, r8 := d.regs.r8, r9 := d4.regs.r9, r10 := d4.regs.r10,
              r11 := d.regs.r11 } := by
        rw [hr4, hr3, hr2, hr1]
      refine ⟨hF.fx.of_regs e (by rw [hz4, hz3, hz2, hz1]) (by rw [hdf4, hdf3, hdf2, hdf1]), ?_, ?_⟩
      · rw [hr4, hr3, hr2, hr1]; exact hF.r8
      · rw [hr4, hr3, hr2, hr1]; exact hF.r11
    by_cases hx' : x &&& (x - 1#64) = 0
    · rw [if_pos hx']
      rw [show (1#64) = 1 from rfl] at hx'
      rw [hx', show bitsLo E.P w f 0 (addElt s p) = some (addElt s p) from bitsLo_zero _ _ _ _] at hbits
      cases hbits
      exact hK d4 hF4 hI4
    · rw [if_neg hx']
      exact ih _ _ s'' d4 hx' (bitsLo_step hx hz)
        (fun j hj hb => by
          have hb' : (x &&& (x - 1)).getMsbD j = true := hb
          rw [getMsbD_clear hx j hj] at hb'
          simp only [Bool.and_eq_true] at hb'
          exact hsub j hj hb'.1) hbits hF4
        (by rw [hr4, hr3, hr2, hr1]) hI4 hK


/-- After a word: `.L10` (31), `++w`, `pw += 64`. -/
theorem fr_next {E : Ctx} {w : Nat} {d d1 : MachineData} (hF : Fr E w d)
    (hr1 : d1.regs = { d.regs with
      r8 := .ofBitVec (BitVec.ofNat 64 (w + 1)), r11 := .ofBitVec (E.Q + BitVec.ofNat 64 (256 * w) + 256#64) })
    (hz1 : d1.zmms = d.zmms) (hdf1 : d1.df = d.df) : Fr E (w + 1) d1 :=
  ⟨hF.fx.of_regs (a := d.regs.rax) (c := d.regs.rcx) (f := d.regs.r9) (t := d.regs.r10) hr1 hz1 hdf1,
    by rw [hr1], by rw [hr1]; show _ + _ = _; exact addr_pw ..⟩

/-- From `.L9` (34) at word `w`: the remaining words. -/
theorem loop_words {E : Ctx} (h : E.Ok) (Q : MachineState → Prop) :
    ∀ (k w : Nat) (s s' : Nat → BitVec 64) (d : MachineData), w + k = E.P.m →
      words E.P k w s = some s' → Fr E w d → E.Img (wb s) d.dmem →
      (∀ d', Fx E d' → E.Img (wb s') d'.dmem → At 37 d' Q) →
      At 34 d Q := by
  have hml := h.m_lt
  intro k
  induction k with
  | zero =>
    intro w s s' d hw hr hF hI hK
    cases hr
    refine At.seq (blk_wt d w E.P.m (by omega) (by omega) hF.r8 hF.fx.rdx) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    exact hK d1 (hF.fx.same hr1 hz1 hdf1) (by rw [hm1]; exact hI)
  | succ k ih =>
    intro w s s' d hw hr hF hI hK
    refine At.seq (blk_wt d w E.P.m (by omega) (by omega) hF.r8 hF.fx.rdx) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    have hI1 : E.Img (wb s) d1.dmem := by rw [hm1]; exact hI
    have hF1 : Fr E w d1 := hF.same hr1 hz1 hdf1
    refine At.seq (blk_w d1 E.A w (E.P.set1 w) hF1.fx.rdi hF1.r8 (h.load_set1 hI1 w (by omega))) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hI2 : E.Img (wb s) d2.dmem := by rw [hm2]; exact hI1
    have hF2 : Fr E w d2 :=
      ⟨hF1.fx.of_regs (a := d1.regs.rax) (c := d1.regs.rcx) (e := d1.regs.r8) (f := d1.regs.r9)
        (u := d1.regs.r11) hr2 hz2 hdf2, by rw [hr2]; exact hF1.r8, by rw [hr2]; exact hF1.r11⟩
    unfold words at hr
    rw [← bitsLo_eq_bits] at hr
    generalize hb : bitsLo E.P w 64 (E.P.set1 w) s = o at hr
    rcases o with _ | s1
    · cases hr
    dsimp only at hr
    have next : ∀ d', Fr E w d' → E.Img (wb s1) d'.dmem → At 31 d' Q := by
      intro d' hF' hI'
      refine At.seq (blk_next d' w _ hF'.r8 hF'.r11) ?_
      intro d3 hr3 hz3 hm3 hdf3
      exact ih (w + 1) s1 s' d3 (by omega) hr (fr_next hF' hr3 hz3 hdf3) (by rw [hm3]; exact hI') hK
    by_cases hy : E.P.set1 w = 0
    · rw [if_pos hy]
      rw [hy, show bitsLo E.P w 64 0 s = some s from bitsLo_zero _ _ _ _] at hb
      cases hb
      exact next d2 hF2 hI2
    · rw [if_neg hy]
      exact loop_bits h w (by omega) Q 64 _ s s1 d2 hy (fun j hj => absurd hj (by omega)) (fun _ _ b => b) hb hF2
        (by rw [hr2]) hI2 next

end NautyVerified.Hybrid.PsAsm
