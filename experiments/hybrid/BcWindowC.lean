import BcWindowB

/-!
# The window path of `bestcell_core`: the row loops

`.Lword` (`loop_word`: `cnt` of one row), the row loop `.Lwv1` (`step_wv1`, `loop_wv1`) and the
one-word row loop `.Lw1v1` (`step_w1v1`, `loop_w1v1`): each bumps `bucket[v1]` for the
`v1 < v2` passing the model's window test `winT` and counts them in `r15`.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd bit addElt)

set_option linter.deprecated false

theorem ite_or32 (p q : Prop) [Decidable p] [Decidable q] (b : Bool) (hb : b = true ↔ ¬ p ∧ ¬ q) :
    (if p ∨ q then 0#32 else 1#32) = if b then 1#32 else 0#32 := by
  by_cases hpq : p ∨ q
  · have hb' : b = false := by
      cases e : b
      · rfl
      · have := hb.mp e
        exact absurd hpq (fun hh => hh.elim this.1 this.2)
    rw [if_pos hpq, hb']; rfl
  · have hb' : b = true := hb.mpr ⟨fun hp => hpq (.inl hp), fun hq => hpq (.inr hq)⟩
    rw [if_neg hpq, hb']; rfl

theorem ofNat64_inj (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · rintro rfl; rfl

theorem wcnt_le (ws gr : Nat → BitVec 64) (wlo wn : Nat) : wcnt ws gr wlo wn ≤ 64 * (wn - wlo) :=
  csum_le _ _ _ (fun _ => BitVec.toNat_cpop_le _) _

theorem wsize_le (ws : Nat → BitVec 64) (wlo wn : Nat) : wsize ws wlo wn ≤ 64 * (wn - wlo) :=
  csum_le _ _ _ (fun _ => BitVec.toNat_cpop_le _) _

/-- The `.Lwv1` row loop's registers: `rcx = k`, `r15 = c2`, the scratch `rax`, `rdx`, `r9`, `rdi`. -/
def winR (r1 : Reg64s) (v1 v2 c : Nat) (x y u w : UInt64) : Reg64s :=
  { r1 with
      rax := x, rdx := y, r9 := u, rdi := w, rcx := .ofBitVec (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2),
      r15 := .ofBitVec ((BitVec.ofNat 32 c).setWidth 64) }

variable [Kraken.WellFormedLayout bc]

/-- `.Lword` (185): `cnt = popcount(workset[wlo .. wn) & row[wlo .. wn))`. -/
theorem loop_word {E : Ctx} (h : E.Ok) (st : St) (r1 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
    (r wlo wn : Nat) (hr : r < E.P.n) (hwn : wn ≤ E.P.m)
    (hrsi : r1.rsi.toBitVec = E.ws + BitVec.ofNat 64 (8 * wn))
    (hrax : r1.rax.toBitVec = E.g + BitVec.ofNat 64 (8 * (r * E.P.m + wn)))
    (cont : ∀ (d : MachineData) (x y : UInt64),
      d.regs = { r1 with rdi := x, rdx := .ofBitVec (BitVec.ofNat 64 (wcnt st.workset (row E.P r) wlo wn)), r9 := y } →
      d.zmms = z → d.df = df → E.Img st d.dmem → At 192 d Q) :
    ∀ k w (d : MachineData) (x : UInt64), wlo ≤ w → w + k + 1 = wn →
      d.regs =
        { r1 with
            rdi := x,
            rdx := .ofBitVec (BitVec.ofNat 64 (csum (fun t => (st.workset t &&& row E.P r t).cpop.toNat) wlo (w - wlo))),
            r9 := .ofBitVec (BitVec.ofNat 64 w - BitVec.ofNat 64 wn) } →
      d.zmms = z → d.df = df → E.Img st d.dmem → At 185 d Q := by
  have hm := h.m_lt'
  intro k
  induction k with
  | zero =>
    intro w d x hw hk hd hz hdf himg
    have hx := h.load_ws himg w (by omega)
    rw [← addr8_0 E.ws w wn] at hx
    have hy := h.load_g himg (r * E.P.m + w) (rowm_lt h hr (by omega))
    rw [← addr8] at hy
    refine At.seq (blk_word d (E.ws + BitVec.ofNat 64 (8 * wn)) (E.g + BitVec.ofNat 64 (8 * (r * E.P.m + wn)))
      (BitVec.ofNat 64 w - BitVec.ofNat 64 wn)
      (BitVec.ofNat 64 (csum (fun t => (st.workset t &&& row E.P r t).cpop.toNat) wlo (w - wlo))) (st.workset w)
      (E.P.g (r * E.P.m + w)) (by rw [hd]; exact hrsi) (by rw [hd]; exact hrax) (by rw [hd]) (by rw [hd]) hx hy) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have ks : BitVec.ofNat 64 w - BitVec.ofNat 64 wn + 1 = BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 wn :=
      k_succ w wn
    rw [ks] at hr1 ⊢
    simp only [k_zero (w + 1) wn (by omega) (by omega)]
    rw [if_pos (by omega)]
    refine cont d1 (.ofBitVec (st.workset w &&& E.P.g (r * E.P.m + w)).cpop)
      (.ofBitVec (BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 wn)) ?_ (by rw [hz1, hz]) (by rw [hdf1, hdf])
      (by rw [hm1]; exact himg)
    rw [hr1, hd]
    simp only [UInt64.toBitVec_ofBitVec, ofNat_add_bv]
    unfold wcnt
    rw [show E.P.g (r * E.P.m + w) = row E.P r w from rfl]
    rw [← csum_succ' (fun t => (st.workset t &&& row E.P r t).cpop.toNat) _ _ hw, show w + 1 = wn by omega]
  | succ k ih =>
    intro w d x hw hk hd hz hdf himg
    have hx := h.load_ws himg w (by omega)
    rw [← addr8_0 E.ws w wn] at hx
    have hy := h.load_g himg (r * E.P.m + w) (rowm_lt h hr (by omega))
    rw [← addr8] at hy
    refine At.seq (blk_word d (E.ws + BitVec.ofNat 64 (8 * wn)) (E.g + BitVec.ofNat 64 (8 * (r * E.P.m + wn)))
      (BitVec.ofNat 64 w - BitVec.ofNat 64 wn)
      (BitVec.ofNat 64 (csum (fun t => (st.workset t &&& row E.P r t).cpop.toNat) wlo (w - wlo))) (st.workset w)
      (E.P.g (r * E.P.m + w)) (by rw [hd]; exact hrsi) (by rw [hd]; exact hrax) (by rw [hd]) (by rw [hd]) hx hy) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have ks : BitVec.ofNat 64 w - BitVec.ofNat 64 wn + 1 = BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 wn :=
      k_succ w wn
    rw [ks] at hr1 ⊢
    simp only [k_zero (w + 1) wn (by omega) (by omega)]
    rw [if_neg (by omega)]
    refine ih (w + 1) d1 (.ofBitVec (st.workset w &&& E.P.g (r * E.P.m + w)).cpop) (by omega) (by omega) ?_
      (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1]; exact himg)
    rw [hr1, hd]
    simp only [UInt64.toBitVec_ofBitVec, ofNat_add_bv]
    rw [show E.P.g (r * E.P.m + w) = row E.P r w from rfl]
    rw [← csum_succ' (fun t => (st.workset t &&& row E.P r t).cpop.toNat) _ _ hw]

section rows
variable {E : Ctx} (h : E.Ok) (nnt v2 wlo wn : Nat) (st : St) (r1 : Reg64s) (z : RegZmms) (df : Bool)
  (Q : MachineState → Prop)
  (hv2 : v2 < 2 ^ 31) (hnnt : 2 * nnt ≤ E.P.n) (hv2n : v2 < nnt) (hc : Cached E.P nnt st.workperm)
  (hlo : wlo < wn) (hwn : wn ≤ E.P.m)
  (hr10 : r1.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)))
  (hr14 : r1.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2))
  (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hrsi : r1.rsi.toBitVec = E.ws + BitVec.ofNat 64 (8 * wn))
  (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * wn))
  (hrbx : r1.rbx.toBitVec = BitVec.ofNat 64 wlo - BitVec.ofNat 64 wn)
  (hrbp : r1.rbp.toBitVec = BitVec.ofNat 64 (wsize st.workset wlo wn))
  (hr13 : r1.r13.toBitVec = 0)
include h hv2 hnnt hv2n hc hlo hwn hr10 hr14 hr12 hrsi hr11 hrbx hrbp hr13

/-- One `.Lwv1` iteration (179-200) at `v1 < v2`. -/
theorem step_wv1 (v1 : Nat) (hv1 : v1 < v2) (d : MachineData) (x y u w : UInt64)
    (hd : d.regs = winR r1 v1 v2 (cntT (winT E.P nnt wlo wn st.workset st.workperm) 0 v1) x y u w)
    (hz : d.zmms = z) (hdf : d.df = df)
    (himg : E.Img { st with bucket := addT (winT E.P nnt wlo wn st.workset st.workperm) st.bucket 0 v1 } d.dmem)
    (cont : ∀ (d' : MachineData) (x' y' u' w' : UInt64),
      d'.regs = winR r1 (v1 + 1) v2 (cntT (winT E.P nnt wlo wn st.workset st.workperm) 0 (v1 + 1)) x' y' u' w' →
      d'.zmms = z → d'.df = df →
      E.Img { st with bucket := addT (winT E.P nnt wlo wn st.workset st.workperm) st.bucket 0 (v1 + 1) } d'.dmem →
      At (if v1 + 1 = v2 then 201 else 179) d' Q) : At 179 d Q := by
  have hn := h.n_lt
  have hm := h.m_lt'
  obtain ⟨c0, c1⟩ := hc v1 (by omega)
  have hTc := winT_cnt E.P nnt wlo wn st.workset st.workperm v1
  generalize hT : winT E.P nnt wlo wn st.workset st.workperm = T at *
  generalize hr : (st.workperm (nnt + v1)).toNat = r at *
  have hrn : r < E.P.n := by omega
  have hx := h.load_wp himg (nnt + v1) (by omega)
  rw [ofInt_eq_ofNat32 _ c0, hr, ← addr_k E.wp nnt v1 v2, ← hr10] at hx
  refine At.seq (blk_row d r1.r10.toBitVec (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2) r1.r11.toBitVec
    (BitVec.ofNat 64 wlo - BitVec.ofNat 64 wn) r E.P.m (by omega) (by omega) (by rw [hd]; rfl) (by rw [hd]; rfl)
    (by rw [hd]; exact hr12) (by rw [hd]; rfl) (by rw [hd]; exact hrbx) hx) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have himg1 : E.Img { st with bucket := addT T st.bucket 0 v1 } d1.dmem := by rw [hm1]; exact himg
  refine loop_word h { st with bucket := addT T st.bucket 0 v1 }
    { d.regs with rax := .ofBitVec (r1.r11.toBitVec + BitVec.ofNat 64 (8 * (r * E.P.m))) } z df Q r wlo wn hrn hwn
    (by rw [hd]; exact hrsi) (by simp only [UInt64.toBitVec_ofBitVec]; rw [hr11, addr_word]) ?_
    (wn - wlo - 1) wlo d1 d.regs.rdi (Nat.le_refl _) (by omega)
    (by rw [hr1]; simp only [Nat.sub_self, csum]; rfl) (by rw [hz1, hz]) (by rw [hdf1, hdf]) himg1
  intro d2 x2 y2 hd2 hz2 hdf2 himg2
  have hy := h.load_bk himg2 v1 (by omega)
  rw [← addr_k0 E.bk v1 v2, ← hr14] at hy
  dsimp only at hy
  refine At.seq (blk_wtest d2 r1.r14.toBitVec (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2)
    (BitVec.ofNat 64 (wcnt st.workset (row E.P r) wlo wn)) (BitVec.ofNat 64 (wsize st.workset wlo wn)) _
    (by rw [hd2]) (by rw [hd2, hd]; exact hrbp) (by rw [hd2, hd]; exact hr13) (by rw [hd2, hd]; rfl)
    (by rw [hd2, hd]; rfl) hy) ?_
  intro d3 hr3 hz3 hm3 hdf3
  have hcb := wcnt_le st.workset (row E.P r) wlo wn
  have hsb := wsize_le st.workset wlo wn
  have hdv : (if BitVec.ofNat 64 (wcnt st.workset (row E.P r) wlo wn) = 0#64 ∨
      BitVec.ofNat 64 (wcnt st.workset (row E.P r) wlo wn) = BitVec.ofNat 64 (wsize st.workset wlo wn)
      then 0#32 else 1#32) = if T v1 then 1#32 else 0#32 := by
    apply ite_or32
    rw [hTc, ofNat64_inj _ _ (by omega) (by omega), ofNat64_inj _ _ (by omega) (by omega)]
  rw [hdv] at hr3 hm3
  have ks : BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2 + 1 = BitVec.ofNat 64 (v1 + 1) - BitVec.ofNat 64 v2 :=
    k_succ v1 v2
  rw [ks] at hr3 ⊢
  simp only [k_zero (v1 + 1) v2 (by omega) (by omega)]
  have hst := h.store_bk himg2 v1 (by omega) (addT T st.bucket 0 v1 v1 + if T v1 then 1 else 0)
  rw [ofInt_bump] at hst
  have e1 : upd (addT T st.bucket 0 v1) v1 (addT T st.bucket 0 v1 v1 + if T v1 then 1 else 0) =
      addT T st.bucket 0 (v1 + 1) := by
    rw [addT_succ, Nat.zero_add]
  dsimp only at hst
  rw [e1] at hst
  have hcnt : cntT T 0 (v1 + 1) = cntT T 0 v1 + if T v1 then 1 else 0 := by
    simp only [cntT, Nat.zero_add]
  refine cont d3 (.ofBitVec ((if T v1 then 1#32 else 0#32).setWidth 64))
    (.ofBitVec (BitVec.ofNat 64 (wcnt st.workset (row E.P r) wlo wn))) y2 x2 ?_ (by rw [hz3, hz2])
    (by rw [hdf3, hdf2]) ?_
  · rw [hr3, hd2, hd]
    simp only [winR, UInt64.toBitVec_ofBitVec]
    rw [ofNat_bump, ← hcnt]
  · rw [hm3, hr14, addr_k0]
    exact hst

/-- `.Lwv1` (179) from `v1`, to `.Lwdone`'s jump (201). -/
theorem loop_wv1
    (cont : ∀ (d : MachineData) (x y u w : UInt64),
      d.regs = winR r1 v2 v2 (cntT (winT E.P nnt wlo wn st.workset st.workperm) 0 v2) x y u w →
      d.zmms = z → d.df = df →
      E.Img { st with bucket := addT (winT E.P nnt wlo wn st.workset st.workperm) st.bucket 0 v2 } d.dmem →
      At 201 d Q) :
    ∀ k v1 (d : MachineData) (x y u w : UInt64), v1 + k + 1 = v2 →
      d.regs = winR r1 v1 v2 (cntT (winT E.P nnt wlo wn st.workset st.workperm) 0 v1) x y u w →
      d.zmms = z → d.df = df →
      E.Img { st with bucket := addT (winT E.P nnt wlo wn st.workset st.workperm) st.bucket 0 v1 } d.dmem →
      At 179 d Q := by
  intro k
  induction k with
  | zero =>
    intro v1 d x y u w hk hd hz hdf himg
    refine step_wv1 h nnt v2 wlo wn st r1 z df Q hv2 hnnt hv2n hc hlo hwn hr10 hr14 hr12 hrsi hr11 hrbx hrbp hr13
      v1 (by omega) d x y u w hd hz hdf himg ?_
    intro d' x' y' u' w' hd' hz' hdf' himg'
    rw [if_pos (by omega)]
    have e : v1 + 1 = v2 := by omega
    rw [e] at hd' himg'
    exact cont d' x' y' u' w' hd' hz' hdf' himg'
  | succ k ih =>
    intro v1 d x y u w hk hd hz hdf himg
    refine step_wv1 h nnt v2 wlo wn st r1 z df Q hv2 hnnt hv2n hc hlo hwn hr10 hr14 hr12 hrsi hr11 hrbx hrbp hr13
      v1 (by omega) d x y u w hd hz hdf himg ?_
    intro d' x' y' u' w' hd' hz' hdf' himg'
    rw [if_neg (by omega)]
    exact ih (v1 + 1) d' x' y' u' w' (by omega) hd' hz' hdf' himg'

end rows

section rows1
variable {E : Ctx} (h : E.Ok) (nnt v2 wlo : Nat) (st : St) (r1 : Reg64s) (z : RegZmms) (df : Bool)
  (Q : MachineState → Prop)
  (hv2 : v2 < 2 ^ 31) (hnnt : 2 * nnt ≤ E.P.n) (hv2n : v2 < nnt) (hc : Cached E.P nnt st.workperm)
  (hwlo : wlo < E.P.m)
  (hr10 : r1.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)))
  (hr14 : r1.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2))
  (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hrsi : r1.rsi.toBitVec = st.workset wlo)
  (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * wlo))
  (hr13 : r1.r13.toBitVec = 0)
include h hv2 hnnt hv2n hc hwlo hr10 hr14 hr12 hrsi hr11 hr13

/-- One `.Lw1v1` iteration (205-218) at `v1 < v2`. -/
theorem step_w1v1 (v1 : Nat) (hv1 : v1 < v2) (d : MachineData) (x y : UInt64)
    (hd : d.regs = loopR r1 v1 v2 (cntT (winT E.P nnt wlo (wlo + 1) st.workset st.workperm) 0 v1) x y)
    (hz : d.zmms = z) (hdf : d.df = df)
    (himg : E.Img { st with bucket := addT (winT E.P nnt wlo (wlo + 1) st.workset st.workperm) st.bucket 0 v1 } d.dmem)
    (cont : ∀ (d' : MachineData) (x' y' : UInt64),
      d'.regs = loopR r1 (v1 + 1) v2 (cntT (winT E.P nnt wlo (wlo + 1) st.workset st.workperm) 0 (v1 + 1)) x' y' →
      d'.zmms = z → d'.df = df →
      E.Img { st with bucket := addT (winT E.P nnt wlo (wlo + 1) st.workset st.workperm) st.bucket 0 (v1 + 1) }
        d'.dmem →
      At (if v1 + 1 = v2 then 219 else 205) d' Q) : At 205 d Q := by
  have hn := h.n_lt
  have hm := h.m_lt'
  obtain ⟨c0, c1⟩ := hc v1 (by omega)
  have hT1 := winT_one E.P nnt wlo st.workset st.workperm v1
  generalize hT : winT E.P nnt wlo (wlo + 1) st.workset st.workperm = T at *
  generalize hr : (st.workperm (nnt + v1)).toNat = r at *
  have hrn : r < E.P.n := by omega
  have hx := h.load_wp himg (nnt + v1) (by omega)
  rw [ofInt_eq_ofNat32 _ c0, hr, ← addr_k E.wp nnt v1 v2, ← hr10] at hx
  have hg := h.load_g himg (r * E.P.m + wlo) (rowm_lt h hrn hwlo)
  rw [← addr_word, ← hr11] at hg
  have hy := h.load_bk himg v1 (by omega)
  rw [← addr_k0 E.bk v1 v2, ← hr14] at hy
  refine At.seq (blk_w1v1 d r1.r10.toBitVec r1.r14.toBitVec r1.r11.toBitVec (st.workset wlo)
    (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2) (E.P.g (r * E.P.m + wlo)) _ r E.P.m (by omega) (by omega)
    (by rw [hd]; rfl) (by rw [hd]; rfl) (by rw [hd]; rfl) (by rw [hd]; rfl) (by rw [hd]; exact hrsi)
    (by rw [hd]; exact hr13) (by rw [hd]; exact hr12) hx hg hy) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hdv : (if (E.P.g (r * E.P.m + wlo) &&& st.workset wlo) = 0#64 ∨
      (E.P.g (r * E.P.m + wlo) &&& st.workset wlo) = st.workset wlo then 0#32 else 1#32) =
      if T v1 then 1#32 else 0#32 := by
    apply ite_or32
    exact hT1
  rw [hdv] at hr1 hm1
  have ks : BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2 + 1 = BitVec.ofNat 64 (v1 + 1) - BitVec.ofNat 64 v2 :=
    k_succ v1 v2
  rw [ks] at hr1 ⊢
  simp only [k_zero (v1 + 1) v2 (by omega) (by omega)]
  have hst := h.store_bk himg v1 (by omega) (addT T st.bucket 0 v1 v1 + if T v1 then 1 else 0)
  rw [ofInt_bump] at hst
  have e1 : upd (addT T st.bucket 0 v1) v1 (addT T st.bucket 0 v1 v1 + if T v1 then 1 else 0) =
      addT T st.bucket 0 (v1 + 1) := by
    rw [addT_succ, Nat.zero_add]
  dsimp only at hst
  rw [e1] at hst
  have hcnt : cntT T 0 (v1 + 1) = cntT T 0 v1 + if T v1 then 1 else 0 := by
    simp only [cntT, Nat.zero_add]
  refine cont d1 (.ofBitVec (E.P.g (r * E.P.m + wlo) &&& st.workset wlo))
    (.ofBitVec ((if T v1 then 1#32 else 0#32).setWidth 64)) ?_ (by rw [hz1, hz]) (by rw [hdf1, hdf]) ?_
  · rw [hr1, hd]
    simp only [loopR, UInt64.toBitVec_ofBitVec]
    rw [ofNat_bump, ← hcnt]
  · rw [hm1, hr14, addr_k0]
    exact hst

/-- `.Lw1v1` (205) from `v1`, to `.Lwdone` (219). -/
theorem loop_w1v1
    (cont : ∀ (d : MachineData) (x y : UInt64),
      d.regs = loopR r1 v2 v2 (cntT (winT E.P nnt wlo (wlo + 1) st.workset st.workperm) 0 v2) x y →
      d.zmms = z → d.df = df →
      E.Img { st with bucket := addT (winT E.P nnt wlo (wlo + 1) st.workset st.workperm) st.bucket 0 v2 } d.dmem →
      At 219 d Q) :
    ∀ k v1 (d : MachineData) (x y : UInt64), v1 + k + 1 = v2 →
      d.regs = loopR r1 v1 v2 (cntT (winT E.P nnt wlo (wlo + 1) st.workset st.workperm) 0 v1) x y →
      d.zmms = z → d.df = df →
      E.Img { st with bucket := addT (winT E.P nnt wlo (wlo + 1) st.workset st.workperm) st.bucket 0 v1 } d.dmem →
      At 205 d Q := by
  intro k
  induction k with
  | zero =>
    intro v1 d x y hk hd hz hdf himg
    refine step_w1v1 h nnt v2 wlo st r1 z df Q hv2 hnnt hv2n hc hwlo hr10 hr14 hr12 hrsi hr11 hr13
      v1 (by omega) d x y hd hz hdf himg ?_
    intro d' x' y' hd' hz' hdf' himg'
    rw [if_pos (by omega)]
    have e : v1 + 1 = v2 := by omega
    rw [e] at hd' himg'
    exact cont d' x' y' hd' hz' hdf' himg'
  | succ k ih =>
    intro v1 d x y hk hd hz hdf himg
    refine step_w1v1 h nnt v2 wlo st r1 z df Q hv2 hnnt hv2n hc hwlo hr10 hr14 hr12 hrsi hr11 hr13
      v1 (by omega) d x y hd hz hdf himg ?_
    intro d' x' y' hd' hz' hdf' himg'
    rw [if_neg (by omega)]
    exact ih (v1 + 1) d' x' y' (by omega) hd' hz' hdf' himg'

end rows1

end NautyVerified.Hybrid.BcAsm
