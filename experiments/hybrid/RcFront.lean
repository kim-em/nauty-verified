import RcInv

/-!
# The front of a main-loop iteration: 110 to 167, 177 or 238

`rc_front`: from 110 (`*numcells < n`, `0 ≤ hint < n`) the splitter search finds the model's
`pick` (`RcPick`), or, if `active` is empty, goes to `.Lend` (238); then `DELELEMENT`, the
`split2` scan (the model's `cellEnd`) and `MASH` leave the invariant for the model's state
`front2 P c s` (`active` without `split1 = c`, `longcode` mashed) at 167 (a trivial cell) or 177.

`Inv.mem7` / `Inv.mem8`: the invariant after a change of `active` / `workset` only.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes ints words bit mash delElt cellEnd upd)
open NautyVerified.RefineCore (pick)
open NautyVerified.Word (InInt)
set_option linter.deprecated false

/-- The model's state after `DELELEMENT(active, c)`, `split2` and `MASH`. -/
def front2 (P : NautyVerified.RefineCore.Par) (c : Nat) (s : NautyVerified.RefineCore.St) :
    NautyVerified.RefineCore.St :=
  { s with active := delElt s.active c, longcode := mash s.longcode (c + cellEnd s.ptn P.level (P.n - c) c) }

section
variable {L : Lay} {m1 : DataMem} {lv mm : BitVec 32} {DF : Bool} {P : NautyVerified.RefineCore.Par}
  {s : NautyVerified.RefineCore.St} {d : MachineData}

theorem frame_loopV_of {pm m m' : DataMem} {S : List Nat} (hS : ∀ i ∈ S, i ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
    (h0 : Frame L.LoopV pm m) (h1 : Frame (L.In S) m m') : Frame L.LoopV pm m' :=
  h0.trans (h1.mono fun _ ⟨i, hi, hin⟩ => Or.inl ⟨i, hS i hi, hin⟩)

/-- The invariant after a change of `active` (area 7) only. -/
theorem Inv.mem7 (h : Inv L m1 lv mm DF P s d) {d' : MachineData} (hf : Frame (L.In [7]) d.dmem d'.dmem)
    (a : Nat → BitVec 64) (himg : Img d'.dmem (L.area 7) (words a L.m)) (lc : Nat)
    (hrbx : d'.regs.rbx = d.regs.rbx) (hrbp : d'.regs.rbp.toBitVec = BitVec.ofNat 64 lc)
    (hr12 : d'.regs.r12 = d.regs.r12) (hr13 : d'.regs.r13 = d.regs.r13) (hr14 : d'.regs.r14 = d.regs.r14)
    (hr15 : d'.regs.r15 = d.regs.r15) (hrsp : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df) :
    Inv L m1 lv mm DF P { s with active := a, longcode := lc } d' := by
  have ok := h.ok
  have miss : ∀ j, j ≠ 7 → ∀ x, Inside (L.area j).1 (L.area j).2 x → ¬ L.In [7] x :=
    fun j hj x hx => ok.notIn (S := [7]) (by simpa using hj) hx
  have len : ∀ j, (L.area j).2 ≤ 2 ^ 64 := fun j => by have := ok.len_lt j; omega
  exact ⟨ok,
    h.hmm,
    h.pn,
    h.pm,
    h.plv,
    h.mapd,
    h.fields,
    frame_loopV_of (by decide) h.frame hf,
    by rw [hrbx]; exact h.rbx,
    hrbp,
    by rw [hr12]; exact h.r12,
    by rw [hr13]; exact h.r13,
    by rw [hr14]; exact h.r14,
    by rw [hr15]; exact h.r15,
    by rw [hrsp]; exact h.rsp,
    h.g.frame hf (miss 2 (by decide)) (len 2),
    h.lab.frame hf (miss 3 (by decide)) (len 3),
    h.ptn.frame hf (miss 4 (by decide)) (len 4),
    h.nc.frame hf (miss 5 (by decide)) (len 5),
    h.count.frame hf (miss 6 (by decide)) (len 6),
    himg,
    h.ws.frame hf (miss 8 (by decide)) (len 8),
    h.bucket.frame hf (miss 9 (by decide)) (len 9),
    h.wp.frame hf (miss 10 (by decide)) (len 10),
    h.posp.frame hf (miss 11 (by decide)) (len 11),
    h.ptnI,
    h.ncI,
    h.hintI,
    h.maxI,
    by rw [hdf]; exact h.dfe⟩

/-- The invariant after a change of `workset` (area 8) only. -/
theorem Inv.mem8 (h : Inv L m1 lv mm DF P s d) {d' : MachineData} (hf : Frame (L.In [8]) d.dmem d'.dmem)
    (w : Nat → BitVec 64) (himg : Img d'.dmem (L.area 8) (words w L.m))
    (hrbx : d'.regs.rbx = d.regs.rbx) (hrbp : d'.regs.rbp = d.regs.rbp)
    (hr12 : d'.regs.r12 = d.regs.r12) (hr13 : d'.regs.r13 = d.regs.r13) (hr14 : d'.regs.r14 = d.regs.r14)
    (hr15 : d'.regs.r15 = d.regs.r15) (hrsp : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df) :
    Inv L m1 lv mm DF P { s with workset := w } d' := by
  have ok := h.ok
  have miss : ∀ j, j ≠ 8 → ∀ x, Inside (L.area j).1 (L.area j).2 x → ¬ L.In [8] x :=
    fun j hj x hx => ok.notIn (S := [8]) (by simpa using hj) hx
  have len : ∀ j, (L.area j).2 ≤ 2 ^ 64 := fun j => by have := ok.len_lt j; omega
  exact ⟨ok,
    h.hmm,
    h.pn,
    h.pm,
    h.plv,
    h.mapd,
    h.fields,
    frame_loopV_of (by decide) h.frame hf,
    by rw [hrbx]; exact h.rbx,
    by rw [hrbp]; exact h.rbp,
    by rw [hr12]; exact h.r12,
    by rw [hr13]; exact h.r13,
    by rw [hr14]; exact h.r14,
    by rw [hr15]; exact h.r15,
    by rw [hrsp]; exact h.rsp,
    h.g.frame hf (miss 2 (by decide)) (len 2),
    h.lab.frame hf (miss 3 (by decide)) (len 3),
    h.ptn.frame hf (miss 4 (by decide)) (len 4),
    h.nc.frame hf (miss 5 (by decide)) (len 5),
    h.count.frame hf (miss 6 (by decide)) (len 6),
    h.active.frame hf (miss 7 (by decide)) (len 7),
    himg,
    h.bucket.frame hf (miss 9 (by decide)) (len 9),
    h.wp.frame hf (miss 10 (by decide)) (len 10),
    h.posp.frame hf (miss 11 (by decide)) (len 11),
    h.ptnI,
    h.ncI,
    h.hintI,
    h.maxI,
    by rw [hdf]; exact h.dfe⟩

end

variable [Kraken.WellFormedLayout rc]

/-- From the found splitter `c` at `R18` (145): `DELELEMENT`, `split2`, `MASH`, with the invariant
    for `front2 P c s` at 167 or 177. -/
theorem rc_split {L : Lay} {m1 : DataMem} {lv mm : BitVec 32} {DF : Bool} {P : NautyVerified.RefineCore.Par}
    {s : NautyVerified.RefineCore.St} {d : MachineData} (hI : Inv L m1 lv mm DF P s d) (Q : MachineState → Prop)
    (c : Nat) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hc : c < P.n)
    (hsp : cellEnd s.ptn P.level (P.n - c) c < P.n)
    (hK : ∀ d', Inv L m1 lv mm DF P (front2 P c s) d' → d'.regs.rcx.toBitVec = BitVec.ofNat 64 c →
      d'.regs.rdx.toBitVec = BitVec.ofNat 64 (cellEnd s.ptn P.level (P.n - c) c) →
      At (if cellEnd s.ptn P.level (P.n - c) c = c then 167 else 177) d' Q) :
    At 145 d Q := by
  have ok := hI.ok
  have hn := ok.n_lt
  have hnm := ok.n_le
  rw [hI.pn] at hc hsp hK
  obtain ⟨hce, hpe, hlt⟩ := cellEnd_lt s.ptn P.level (L.n - c) c (by omega)
  generalize he : cellEnd s.ptn P.level (L.n - c) c = e at hce hpe hlt hsp hK
  have hcm : c / 64 < L.m := by omega
  have ia : Img d.dmem (L.ACT, 8 * L.m) (words s.active L.m) := hI.active
  have hu := load_words ia (Nat.le_refl _) hcm
  have fD := ok.frame_del (S := [7]) (by decide) d.dmem c (by omega) (s.active (c / 64) &&& ~~~bit c).toInt
  have hstr : ∀ o w, o + w ≤ 84 → Mem.loadInt (Mem.storeInt d.dmem (L.ACT + BitVec.ofNat 64 (8 * (c / 64))) 8
      (s.active (c / 64) &&& ~~~bit c).toInt) (L.A + BitVec.ofNat 64 o) w =
      Mem.loadInt (proMem m1 L lv mm) (L.A + BitVec.ofNat 64 o) w := fun o w hw => by
    rw [ok.load (j := 0) (by decide) fD (b := L.A) rfl (by simpa using hw), hI.ld o w hw]
  have ip : Img d.dmem (L.PT, 4 * L.n) (ints s.ptn L.n) := hI.ptn
  refine seg_split' d L.A L.ACT L.PT (s.active (c / 64)) lv (fun i => BitVec.ofInt 32 (s.ptn i)) c (e - c)
    s.longcode (by omega) Q hI.rbx hrcx hI.r14 hI.rbp hu
    (by rw [hstr 16 8 (by decide)]; exact hI.fields.ptn) (by rw [hstr 72 4 (by decide)]; exact hI.fields.lv)
    (fun i h1 h2 => by
      rw [ok.load (j := 4) (by decide) fD (b := L.PT) rfl (o := 4 * i) (w := 4) (by simp; omega)]
      exact load_ints ip (Nat.le_refl _) (by omega))
    (by rw [toInt_ofInt32 (hI.ptnI _ (by omega)), hI.plv, show c + (e - c) = e by omega]; exact hpe) ?_
  intro e' h1 h2 hlt' he' d' hr' hz' hm' hdf'
  have hpi : ∀ i, i < L.n → (BitVec.ofInt 32 (s.ptn i)).toInt = s.ptn i := fun i hi => toInt_ofInt32 (hI.ptnI i hi)
  have ee : e' = e := by
    rw [← he]
    refine (cellEnd_eq s.ptn P.level (L.n - c) c e' h1 (by omega) (fun i i1 i2 => ?_) ?_).symm
    · have := hlt' i i1 i2; rw [hpi i (by omega), hI.plv] at this; exact this
    · have := he'; rw [hpi e' (by omega), hI.plv] at this; exact this
  subst ee
  have hm2 : d'.dmem = Mem.storeInt d.dmem (L.ACT + BitVec.ofNat 64 (8 * (c / 64))) 8
      (s.active (c / 64) &&& ~~~bit c).toInt := hm'
  have img7 : Img d'.dmem (L.area 7) (words (delElt s.active c) L.m) := by
    rw [hm2]
    exact img_store_word ia (by have := ok.m_lt; omega) hcm _
  have hI2 := hI.mem7 (d' := d') (by rw [hm2]; exact fD) (delElt s.active c) img7
    (mash s.longcode (c + e')) (by rw [hr']) (by rw [hr']) (by rw [hr']) (by rw [hr']) (by rw [hr'])
    (by rw [hr']) (by rw [hr']) hdf'
  have := hK d' (by unfold front2; rw [hI.pn, he]; exact hI2) (by rw [hr']; exact hrcx) (by rw [hr'])
  exact this

/-- Instructions 110-166: the splitter search (the model's `pick` of `active` from `hint`), then
    `rc_split`; or `.Lend` (238) if `active` is empty, the invariant kept. -/
theorem rc_front {L : Lay} {m1 : DataMem} {lv mm : BitVec 32} {DF : Bool} {P : NautyVerified.RefineCore.Par}
    {s : NautyVerified.RefineCore.St} {d : MachineData} (hI : Inv L m1 lv mm DF P s d) (Q : MachineState → Prop)
    (h0 : 0 ≤ s.hint) (hh : s.hint < P.n)
    (hexit : pick P.m s.active s.hint.toNat = none → ∀ d', Inv L m1 lv mm DF P s d' → At 238 d' Q)
    (hc : ∀ c, pick P.m s.active s.hint.toNat = some c → c < P.n ∧ cellEnd s.ptn P.level (P.n - c) c < P.n)
    (hK : ∀ c, pick P.m s.active s.hint.toNat = some c →
      ∀ d', Inv L m1 lv mm DF P (front2 P c s) d' → d'.regs.rcx.toBitVec = BitVec.ofNat 64 c →
        d'.regs.rdx.toBitVec = BitVec.ofNat 64 (cellEnd s.ptn P.level (P.n - c) c) →
        At (if cellEnd s.ptn P.level (P.n - c) c = c then 167 else 177) d' Q) :
    At 110 d Q := by
  have ok := hI.ok
  have hn := ok.n_lt
  have hnm := ok.n_le
  have hm := ok.m_lt
  rw [hI.pm] at hexit hc hK
  have eh : s.hint = (s.hint.toNat : Int) := by omega
  have hhn : s.hint.toNat < L.n := by rw [← hI.pn]; omega
  have hr12 : d.regs.r12.toBitVec = BitVec.ofNat 64 s.hint.toNat := by rw [hI.r12, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0]
  have ia : Img d.dmem (L.ACT, 8 * L.m) (words s.active L.m) := hI.active
  have go : ∀ c, pick L.m s.active s.hint.toNat = some c → ∀ d' : MachineData,
      d'.dmem = d.dmem → d'.regs.rbx = d.regs.rbx → d'.regs.rbp = d.regs.rbp → d'.regs.r12 = d.regs.r12 →
      d'.regs.r13 = d.regs.r13 → d'.regs.r14 = d.regs.r14 → d'.regs.r15 = d.regs.r15 →
      d'.regs.rsp = d.regs.rsp → d'.df = d.df → d'.regs.rcx.toBitVec = BitVec.ofNat 64 c → At 145 d' Q :=
    fun c hp d' e1 e2 e3 e4 e5 e6 e7 e8 e9 hrcx =>
      rc_split (hI.congr e1 e2 e3 e4 e5 e6 e7 e8 e9) Q c hrcx (hc c hp).1 (hc c hp).2 (hK c hp)
  refine search d L.A L.ACT L.m s.hint.toNat (by omega) (by omega) (by omega) s.active Q hI.rbx hr12 hI.r14
    (by rw [hI.ld 76 4 (by decide), ← hI.hmm]; exact hI.fields.m)
    (fun k hk => load_words ia (Nat.le_refl _) hk) ?_ ?_ ?_ ?_
  · intro hb d' hr' _ hm' hdf'
    exact go _ (pick_hit _ _ _ hb) d' hm' (by rw [hr']) (by rw [hr']) (by rw [hr']) (by rw [hr']) (by rw [hr'])
      (by rw [hr']) (by rw [hr']) hdf' (by rw [hr'])
  · intro hb j h1 h2 hz hj d' hr' _ hm' hdf'
    exact go _ (pick_scan _ _ _ (by omega) hb j h1 h2 hz hj) d' hm' (by rw [hr']) (by rw [hr']) (by rw [hr'])
      (by rw [hr']) (by rw [hr']) (by rw [hr']) (by rw [hr']) hdf' (by rw [hr'])
  · intro hb hz j h2 hz' hj d' hr' _ hm' hdf'
    exact go _ (pick_wrap _ _ _ hb hz j h2 hz' hj) d' hm' (by rw [hr']) (by rw [hr']) (by rw [hr'])
      (by rw [hr']) (by rw [hr']) (by rw [hr']) (by rw [hr']) hdf' (by rw [hr'])
  · intro hb hz hz' d' hr' _ hm' hdf'
    exact hexit (pick_empty _ _ _ hb hz hz') d' (hI.congr hm' (by rw [hr']) (by rw [hr']) (by rw [hr'])
      (by rw [hr']) (by rw [hr']) (by rw [hr']) (by rw [hr']) hdf')

end NautyVerified.Hybrid.RcAsm
