import RcCells

/-!
# A nontrivial splitting cell: 177 to the `refine_cells` call (217)

`rc_mid`: from the invariant at `R29` (201) with `split1 = c ≤ split2 = e` in `rcx`, `rdx`,
`EMPTYSET(workset, m)`, the splitter's labels added (`ADDELEMENT`), and the window scans leave
the invariant for the model's `workset` (`midWs`, as `RefineCore.nontrivial` builds it) at 217,
with `wlo = lowNZ`, `wn = highNZ` in `rax`, `rdx` and `split1`, `split2` in `r10`, `r11`.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes ints words bit addElt upd)
open NautyVerified.RefineCore (LabOk addLabs lowNZ highNZ)
set_option linter.deprecated false

/-- The model's `workset` of a nontrivial pass for the splitter `[c, e]`. -/
def midWs (P : NautyVerified.RefineCore.Par) (c e : Nat) (s : NautyVerified.RefineCore.St) : Nat → BitVec 64 :=
  addLabs s.lab (e + 1 - c) c (fun k => if k < P.m then 0 else s.workset k)

theorem or_bit_ne (x : BitVec 64) (c : Nat) : x ||| bit c ≠ 0 := by
  intro h
  have := (and_bit_ne (x ||| bit c) c).mpr (by
    rw [BitVec.getMsbD_or, getMsbD_bit c _ (Nat.mod_lt _ (by decide))]; simp)
  rw [h] at this; exact this BitVec.zero_and

theorem or_ne_of_ne {x : BitVec 64} (y : BitVec 64) (h : x ≠ 0) : x ||| y ≠ 0 :=
  fun h' => h (BitVec.or_eq_zero_iff.mp h').1

theorem addElt_ne {a : Nat → BitVec 64} {w : Nat} (h : a w ≠ 0) (c : Nat) : addElt a c w ≠ 0 := by
  show upd a (c / 64) (a (c / 64) ||| bit c) w ≠ 0
  unfold upd
  split
  · rename_i hw; subst hw; exact or_ne_of_ne _ h
  · exact h

theorem addElt_self (a : Nat → BitVec 64) (c : Nat) : addElt a c (c / 64) ≠ 0 := by
  show upd a (c / 64) (a (c / 64) ||| bit c) (c / 64) ≠ 0
  unfold upd; rw [if_pos rfl]; exact or_bit_ne _ _

theorem addLabs_ne (lab : Nat → Int) :
    ∀ (k i : Nat) (ws : Nat → BitVec 64) (w : Nat), ws w ≠ 0 → addLabs lab k i ws w ≠ 0 := by
  intro k
  induction k with
  | zero => intro i ws w h; exact h
  | succ k ih => intro i ws w h; exact ih (i + 1) _ w (addElt_ne h _)

variable [Kraken.WellFormedLayout rc]

set_option maxHeartbeats 1000000 in
/-- Instructions 201-240: `EMPTYSET`, `ADDELEMENT` of `lab[c .. e]`, `wlo`, `wn`: from `R29` (201)
    to the cells call (217) with the invariant for the model's `workset`. -/
theorem rc_mid {L : Lay} {m1 : DataMem} {lv mm : BitVec 32} {DF : Bool} {P : NautyVerified.RefineCore.Par}
    {s : NautyVerified.RefineCore.St} {d : MachineData} (hI : Inv L m1 lv mm DF P s d) (Q : MachineState → Prop)
    (c e : Nat) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 e)
    (hce : c ≤ e) (he : e < P.n) (hlab : LabOk P.n s.lab)
    (hK : ∀ d', Inv L m1 lv mm DF P { s with workset := midWs P c e s } d' →
      lowNZ (midWs P c e s) P.m 0 < highNZ (midWs P c e s) P.m P.m → highNZ (midWs P c e s) P.m P.m ≤ P.m →
      d'.regs.rax.toBitVec = BitVec.ofNat 64 (lowNZ (midWs P c e s) P.m 0) →
      d'.regs.rdx.toBitVec = BitVec.ofNat 64 (highNZ (midWs P c e s) P.m P.m) →
      d'.regs.r10.toBitVec = BitVec.ofNat 64 c → d'.regs.r11.toBitVec = BitVec.ofNat 64 e → At 241 d' Q) :
    At 201 d Q := by
  have ok := hI.ok
  have hn := ok.n_lt
  have hnm := ok.n_le
  have hm := ok.m_lt
  have hnp := ok.n_pos
  have hpm := hI.pm
  have hpn := hI.pn
  rw [hpn] at he hlab
  have hws : Img d.dmem (L.WS, 8 * L.m) (words s.workset L.m) := hI.ws
  have hlabI : Img d.dmem (L.LAB, 4 * L.n) (ints s.lab L.n) := hI.lab
  have ld0 : ∀ {mem : DataMem}, Frame (L.In [8]) d.dmem mem → ∀ o w, o + w ≤ 84 →
      Mem.loadInt mem (L.A + BitVec.ofNat 64 o) w = Mem.loadInt (proMem m1 L lv mm) (L.A + BitVec.ofNat 64 o) w :=
    fun hf o w hw => by rw [ok.load (j := 0) (by decide) hf (b := L.A) rfl (by simpa using hw), hI.ld o w hw]
  have h76 : ∀ {mem : DataMem}, Frame (L.In [8]) d.dmem mem →
      Mem.loadInt mem (L.A + 76#64) 4 = some ((BitVec.ofNat 32 L.m).toNat : Int) := fun hf => by
    rw [ld0 hf 76 4 (by decide), ← hI.hmm]; exact hI.fields.m
  -- 177-184
  refine At.seq (blk_nt d L.A L.WS L.m (by omega) hI.rbx (by rw [hI.ld 48 8 (by decide)]; exact hI.fields.ws)
    (h76 (Frame.refl _ _))) ?_
  intro d1 hr1 hz1 hm1 hdf1
  -- EMPTYSET
  refine loop_ez L.WS L.m (by omega) Q 0 (Nat.zero_le _) d1 (by rw [hr1]) (by rw [hr1]) (by rw [hr1])
    (by rw [hr1]) (fun i _ h2 => by rw [hm1, load_words hws (Nat.le_refl _) h2]; rfl) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have fE : Frame (L.In [8]) d.dmem d2.dmem := by
    rw [hm2, hm1]; exact ok.frame_ez (S := [8]) (by decide) (L.m - 0) d.dmem 0 (by omega)
  obtain ⟨ws0, hws0⟩ : ∃ f : Nat → BitVec 64, f = fun k => if k < L.m then 0 else s.workset k := ⟨_, rfl⟩
  have img0 : Img d2.dmem (L.WS, 8 * L.m) (words (addLabs s.lab (c - c) c ws0) L.m) := by
    rw [hm2, hm1, Nat.sub_self]
    have := img_ezMem (b := L.WS) (n := L.m) (by omega) (L.m - 0) 0 d.dmem s.workset (by omega) hws
    have e0 : (fun i => if 0 ≤ i ∧ i < 0 + (L.m - 0) then (0 : BitVec 64) else s.workset i) = ws0 := by
      rw [hws0]; funext i
      by_cases hi : i < L.m
      · rw [if_pos ⟨Nat.zero_le _, by omega⟩, if_pos hi]
      · rw [if_neg (by omega), if_neg hi]
    rw [e0] at this; exact this
  -- 191-193
  refine At.seq (blk_add0 d2 L.A L.LAB (by rw [hr2, hr1]; exact hI.rbx)
    (by rw [ld0 fE 8 8 (by decide)]; exact hI.fields.lab)) ?_
  intro d3 hr3 hz3 hm3 hdf3
  -- ADDELEMENT
  obtain ⟨v, hv⟩ : ∃ v : Nat → Nat, v = fun i => if i < L.n then (s.lab i).toNat else 0 := ⟨_, rfl⟩
  have hvlt : ∀ i, v i < L.n := fun i => by
    rw [hv]; dsimp only
    split
    · rename_i hi; have := hlab i hi; omega
    · omega
  have hvi : ∀ i, i < L.n → (s.lab i).toNat = v i := fun i hi => by rw [hv]; dsimp only; rw [if_pos hi]
  refine loop_add L.WS L.LAB e (by omega) v (fun i => by have := hvlt i; omega)
    (fun i mem => c ≤ i ∧ Frame (L.In [8]) d.dmem mem ∧
      Img mem (L.WS, 8 * L.m) (words (addLabs s.lab (i - c) c ws0) L.m)) ?_ Q (e - c) c d3 (by omega)
    (by rw [hr3, hr2, hr1]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3, hr2, hr1]; exact hrcx)
    (by rw [hr3, hr2, hr1]; exact hrdx) ⟨Nat.le_refl _, by rw [hm3]; exact fE, by rw [hm3]; exact img0⟩ ?_
  · intro i mem hie ⟨hci, hf, himg⟩
    have hi : i < L.n := by omega
    refine ⟨?_, addLabs s.lab (i - c) c ws0 (v i / 64), ?_, ?_⟩
    · rw [ok.load (j := 3) (by decide) hf (b := L.LAB) rfl (o := 4 * i) (w := 4) (by simp; omega),
        load_ints hlabI (Nat.le_refl _) hi, ← hvi i hi, ← BitVec.ofInt_natCast,
        Int.toNat_of_nonneg (hlab i hi).1]
    · exact load_words himg (Nat.le_refl _) (by have := hvlt i; omega)
    · refine ⟨by omega, hf.trans (ok.frame_add (S := [8]) (by decide) mem (v i) (hvlt i) _), ?_⟩
      have := img_store_word himg (by omega) (i := v i / 64) (by have := hvlt i; omega)
        (addLabs s.lab (i - c) c ws0 (v i / 64) ||| bit (v i))
      rw [show i + 1 - c = (i - c) + 1 by omega, addLabs_snoc, show c + (i - c) = i by omega, hvi i hi]
      exact this
  intro d4 hr4 hz4 hJ4 hdf4
  obtain ⟨_, hf4, himg4⟩ := hJ4
  obtain ⟨W, hW⟩ : ∃ W : Nat → BitVec 64, W = addLabs s.lab (e + 1 - c) c ws0 := ⟨_, rfl⟩
  rw [← hW] at himg4
  have hWm : midWs P c e s = W := by rw [hW, midWs, hpm, hws0]
  rw [hWm, hpm] at hK
  -- the word of `lab[c]` is nonzero
  have hb : v c / 64 < L.m := by have := hvlt c; omega
  have hWb : W (v c / 64) ≠ 0 := by
    rw [hW, show e + 1 - c = (e - c) + 1 by omega, ← hvi c (by omega), addLabs]
    exact addLabs_ne _ _ _ _ _ (addElt_self _ _)
  -- wlo
  refine At.seq (blk_wlo0 d4) ?_
  intro d5 hr5 hz5 hm5 hdf5
  refine loop_wlo L.WS W Q (v c / 64) 0 d5 (by omega) (by rw [hr5, hr4, hr3, hr2, hr1]) (by rw [hr5])
    (fun i _ h2 => by rw [hm5]; exact load_words himg4 (Nat.le_refl _) (by omega)) (by rw [Nat.zero_add]; exact hWb)
    ?_
  intro a h1 h2 hza ha d6 hr6 hz6 hm6 hdf6
  have hlo : lowNZ W L.m 0 = a := lowNZ_eq W L.m 0 a h1 (by omega) hza ha
  -- wn
  have f6 : Frame (L.In [8]) d.dmem d6.dmem := by rw [hm6, hm5]; exact hf4
  refine At.seq (blk_wn0 d6 L.A L.m (by omega) (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; exact hI.rbx) (h76 f6)) ?_
  intro d7 hr7 hz7 hm7 hdf7
  refine loop_wn L.WS W a ha Q (L.m - 1 - a) d7 (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1])
    (by rw [hr7, show a + (L.m - 1 - a) + 1 = L.m by omega])
    (fun i _ h2 => by rw [hm7, hm6, hm5]; exact load_words himg4 (Nat.le_refl _) (by omega)) ?_
  intro K k1 k2 hzK hK' d8 hr8 hz8 hm8 hdf8
  have hhi : highNZ W L.m L.m = K :=
    highNZ_eq W L.m L.m K (by omega) (by omega) (by omega) (fun i i1 i2 => hzK i i1 (by omega)) hK'
  have f8 : Frame (L.In [8]) d.dmem d8.dmem := by rw [hm8, hm7]; exact f6
  have img8 : Img d8.dmem (L.area 8) (words W L.m) := by
    show Img d8.dmem (L.WS, 8 * L.m) (words W L.m)
    rw [hm8, hm7, hm6, hm5]; exact himg4
  have hI8 := hI.mem8 (d' := d8) f8 W img8 (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1])
    (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]) (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1])
    (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]) (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1])
    (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]) (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1])
    (by rw [hdf8, hdf7, hdf6, hdf5, hdf4, hdf3, hdf2, hdf1])
  refine hK d8 hI8 (by omega) (by omega) (by rw [hlo, hr8, hr7, hr6]) (by rw [hhi, hr8])
    (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hrcx) (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hrdx)

end NautyVerified.Hybrid.RcAsm
