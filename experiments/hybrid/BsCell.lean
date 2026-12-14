import BsCount

/-!
# The cell loop of `bestcell_sg_core`

The neighbour loop before the first hit (`.Lnb0`, 99, `loop_nb0`), the stack loop (`.Lstk`, 164,
`loop_stk`), one cell from the degree test to the next head (`cell_body`) and the cell loop
from `.Lcl` (79, `loop_cl`), following `cellLoop`.
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.BestcellSgCore
open NautyVerified.Sparse.RefineSg (upd i32)

set_option linter.deprecated false

/-- The registers of the neighbour loop before the first hit. -/
def naR (r1 : Reg64s) (ax : UInt64) (rem : Nat) (si : BitVec 64) : Reg64s :=
  { r1 with rax := ax, rdx := .ofBitVec (BitVec.ofNat 64 rem), rsi := .ofBitVec si, rbx := .ofBitVec 0 }

theorem HInv.zero (P : Par) (nnt : Nat) (M : Nat → Int) (h0 : ∀ c < nnt, M c = 0) : ∀ q, HInv P nnt q M 0
  | 0 => HInv.init P nnt M h0
  | q + 1 => (HInv.zero P nnt M h0 q).mono

section nb0
variable [Kraken.WellFormedLayout bs]
variable {E : Ctx} (h : E.Ok) (hD : Dom E.P) (r1 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
  (s : St) (nnt : Nat) (hF : Facts E.P nnt s) (hnnt : 0 < nnt)
  (hr8 : r1.r8.toBitVec = E.w2) (hr9 : r1.r9.toBitVec = E.w3)
  (hr10 : r1.r10.toBitVec = E.w3 + BitVec.ofNat 64 (4 * (E.P.n / 2)))
  (hrcx : r1.rcx.toBitVec = BitVec.ofNat 64 E.P.n)
include h hD hF hnnt hr8 hr9 hr10 hrcx

/-- The neighbour loop before the first hit (99), with `HITS[0 .. nnt)` zero: to the stack loop
    (159) with no hit, or through the first hit and the run-length loop. -/
theorem loop_nb0 (hz6 : z.zmm6 = vx E.A) (hw0 : ∀ c < nnt, s.w3 c = 0) (k : Nat) (hk : k < E.P.n)
    (res : (Nat → Int) × Nat)
    (cont : ∀ (d' : MachineData) (ax : UInt64) (si : BitVec 64) (cur run : Nat),
      d'.regs = { nbR r1 ax 0 si res.2 cur run with rdi := .ofBitVec E.A } →
      d'.zmms = z → d'.df = df → E.Img { s with w3 := res.1 } d'.dmem →
      HInv E.P nnt (E.P.d k).toNat res.1 res.2 → At 159 d' Q)
    (cont0 : ∀ (d' : MachineData) (ax : UInt64) (si : BitVec 64), d'.regs = naR r1 ax 0 si → d'.zmms = z →
      d'.df = df → E.Img s d'.dmem → res = (s.w3, 0) → At 159 d' Q) :
    ∀ r q (si : BitVec 64) (ax : UInt64) (d : MachineData), q + r = (E.P.d k).toNat → 1 ≤ r →
      si = E.e + BitVec.ofNat 64 (4 * (E.P.v k + q)) → d.regs = naR r1 ax r si → d.zmms = z → d.df = df →
      E.Img s d.dmem → hitPass E.P s.w2 r (E.P.v k + q) (s.w3, 0) = res → At 99 d Q := by
  have hn := h.n_lt
  have ht2 := hF.t2
  have hdk := (h.dI k).2
  intro r
  induction r with
  | zero => intro q si ax d _ hr; omega
  | succ r ih =>
    intro q si ax d hqr _ hsi hd hz hdf himg hres
    have hq : q < (E.P.d k).toNat := by omega
    have himgW : E.Img { s with w3 := s.w3 } d.dmem := himg
    obtain ⟨hx, he, hw, hg⟩ := nb_read h hD r1 s nnt hF hnnt hr8 hr9 hr10 hrcx s.w3 d.dmem himgW k q hk hq
    generalize hxdef : (E.P.e (E.P.v k + q)).toNat = x at hx he hw hg
    generalize hcdef : s.w2 x = c at hw hg
    have hc0 : 0 ≤ c := by rcases hg with hg | hg <;> omega
    obtain ⟨cn, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
    rw [Int.toNat_natCast] at hw
    have hcn : cn < 2 ^ 31 := by rcases hg with hg | hg <;> omega
    refine At.seq (blk_nb0 d si E.w2 x cn E.P.n (by omega) hcn hn (by rw [hd] <;> rfl) (by rw [hd]; exact hr8)
      (by rw [hd]; exact hrcx) (by rw [hsi]; exact he) hw) ?_
    intro d1 hr1' hz1 hm1 hdf1
    rw [← hm1] at himg
    by_cases hcN : cn = E.P.n
    · -- a singleton neighbour
      rw [if_pos hcN]
      have hres' : hitPass E.P s.w2 r (E.P.v k + q + 1) (s.w3, 0) = res := by
        rw [← hres, hp_skip _ _ _ _ _ _ (by rw [hxdef, hcdef, hcN])]
      refine At.seq (blk_dec 105 99 107 (.inl ⟨rfl, rfl, rfl⟩) d1 (r + 1) (by omega) (by omega)
        (by rw [hr1', hd] <;> rfl)) ?_
      intro d2 hr2 hz2 hm2 hdf2
      rw [← hm2] at himg
      rw [Nat.add_sub_cancel]
      by_cases hr0 : r = 0
      · rw [if_pos hr0]
        refine At.seq (blk_jmp 107 159 (.inr (.inl ⟨rfl, rfl⟩)) d2) ?_
        intro d3 hr3 hz3 hm3 hdf3
        subst hr0
        exact cont0 d3 _ (si + 4#64) (by rw [hr3, hr2, hr1', hd] <;> rfl) (by rw [hz3, hz2, hz1, hz])
          (by rw [hdf3, hdf2, hdf1, hdf]) (by rw [hm3]; exact himg) (by rw [← hres']; rfl)
      · rw [if_neg hr0]
        exact ih (q + 1) (si + 4#64) _ d2 (by omega) (by omega)
          (by rw [hsi, addr_off, show 4 * (E.P.v k + q) + 4 = 4 * (E.P.v k + (q + 1)) by omega])
          (by rw [hr2, hr1', hd] <;> rfl) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) himg hres'
    · -- the first hit
      rw [if_neg hcN]
      have hcl : cn < nnt := by rcases hg with hg | hg <;> omega
      have hw2 : s.w2 (E.P.e (E.P.v k + q)).toNat ≠ E.P.n := by rw [hxdef, hcdef]; exact_mod_cast hcN
      have hm := h.mapped_w3 himg (E.P.n / 2) (by omega)
      rw [← hr10] at hm
      refine At.seq (blk_first d1 r1.r10.toBitVec cn (by rw [hr1', hd] <;> rfl) (by rw [hr1'] <;> rfl) hm) ?_
      intro d2 hr2 hz2 hm2 hdf2
      have himg2 := h.store_w3 himg (E.P.n / 2) (by omega) (cn : Int)
      rw [ofInt_nat32, ← hr10, ← hm2] at himg2
      have hI := (HInv.zero E.P nnt s.w3 hw0 q).push ht2 cn hcl (hw0 cn hcl)
      have hW0 : upd s.w3 (E.P.n / 2) (cn : Int) cn = 0 := by rw [upd_ne _ _ (by omega)]; exact hw0 cn hcl
      have hnb : NB E.P nnt (q + 1) (upd s.w3 (E.P.n / 2) cn) 1 cn 1 :=
        ⟨by rw [hW0]; simpa using hI.1, Nat.le_refl _, by omega, hcl⟩
      have hres' : hitPass E.P s.w2 r (E.P.v k + q + 1)
          (upd (upd s.w3 (E.P.n / 2) cn) cn (upd s.w3 (E.P.n / 2) cn cn + ((1 : Nat) : Int)), 1) = res := by
        rw [← hres, hp_push _ _ _ _ _ _ hw2 (by rw [hxdef, hcdef]; simpa using hw0 cn hcl)]
        simp only [hxdef, hcdef, Int.toNat_natCast, hW0, Nat.add_zero, Nat.zero_add]
        rfl
      refine At.seq (blk_dec 113 115 156 (.inr (.inl ⟨rfl, rfl, rfl⟩)) d2 (r + 1) (by omega) (by omega)
        (by rw [hr2, hr1', hd] <;> rfl)) ?_
      intro d3 hr3 hz3 hm3 hdf3
      rw [← hm3] at himg2
      rw [Nat.add_sub_cancel]
      by_cases hr0 : r = 0
      · rw [if_pos hr0]
        subst hr0
        simp only [hitPass] at hres'
        subst hres'
        rw [show q + 1 = (E.P.d k).toNat by omega] at hnb
        exact nb_flush h hD r1 z df Q s nnt hF hnnt hr8 hr9 hr10 hrcx hz6 k _ 1 cn 1 hnb _ (si + 4#64) d3
          (by rw [hr3, hr2, hr1', hd] <;> rfl) (by rw [hz3, hz2, hz1, hz]) (by rw [hdf3, hdf2, hdf1, hdf]) himg2
          (fun d'' h1 h2 h3 h4 => cont d'' _ _ cn 1 h1 h2 h3 h4)
      · rw [if_neg hr0]
        exact loop_nb h hD r1 z df Q s nnt hF hnnt hr8 hr9 hr10 hrcx hz6 k hk res cont r 115 0 (q + 1) _ 1 cn 1
          (si + 4#64) _ d3 (.inl ⟨rfl, rfl⟩) (by omega) (by omega) hnb
          (by rw [BitVec.add_zero, hsi, addr_off, show 4 * (E.P.v k + q) + 4 = 4 * (E.P.v k + (q + 1)) by omega])
          (by rw [hr3, hr2, hr1', hd] <;> rfl) (by rw [hz3, hz2, hz1, hz]) (by rw [hdf3, hdf2, hdf1, hdf]) himg2 hres'

end nb0

/-- The stack loop's registers. -/
def stR (r2 : Reg64s) (ax dx : UInt64) (hh cnt : Nat) : Reg64s :=
  { r2 with rax := ax, rdx := dx, rsi := .ofBitVec (BitVec.ofNat 64 hh), rbp := .ofBitVec (BitVec.ofNat 64 cnt) }

section stk
variable [Kraken.WellFormedLayout bs]
variable {E : Ctx} (h : E.Ok) (r2 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
  (s : St) (nnt hc : Nat) (hF : Facts E.P nnt s) (hhc : hc ≤ nnt)
  (hr9 : r2.r9.toBitVec = E.w3) (hr10 : r2.r10.toBitVec = E.w3 + BitVec.ofNat 64 (4 * (E.P.n / 2)))
  (hr11 : r2.r11.toBitVec = E.w1 + BitVec.ofNat 64 (4 * (E.P.n / 2)))
  (hrbx : r2.rbx.toBitVec = BitVec.ofNat 64 hc)
  (res : (Nat → Int) × Nat)
  (cont : ∀ (d' : MachineData) (ax dx si : UInt64),
    d'.regs = { r2 with rax := ax, rdx := dx, rsi := si, rbp := .ofBitVec (BitVec.ofNat 64 res.2) } →
    d'.zmms = z → d'.df = df → E.Img { s with w3 := res.1 } d'.dmem → KInv E.P nnt hc res.1 hc res.2 →
    At 175 d' Q)
include h hF hhc hr9 hr10 hr11 hrbx cont

/-- The stack loop `.Lstk` (164) at entry `hh` with `k` entries left, following `stackPass`. -/
theorem loop_stk : ∀ k hh (M : Nat → Int) (cnt : Nat) (ax dx : UInt64) (d : MachineData), hh + k = hc → 1 ≤ k →
    KInv E.P nnt hc M hh cnt → d.regs = stR r2 ax dx hh cnt → d.zmms = z → d.df = df →
    E.Img { s with w3 := M } d.dmem → stackPass E.P s.w1 k hh (M, cnt) = res → At 164 d Q := by
  have hn := h.n_lt
  have ht2 := hF.t2
  intro k
  induction k with
  | zero => intro hh M cnt ax dx d _ hk; omega
  | succ k ih =>
    intro hh M cnt ax dx d hk _ hK hd hz hdf himg hres
    have hh' : hh < hc := by omega
    have := hK.cnt_le
    obtain ⟨s0, s1⟩ := hK.stk hh hh'
    generalize hcd : M (E.P.n / 2 + hh) = c at s0 s1
    obtain ⟨cn, rfl⟩ := Int.eq_ofNat_of_zero_le s0
    have hcl : cn < nnt := by omega
    have hks := h.load_w3 himg (E.P.n / 2 + hh) (by omega)
    simp only [hcd] at hks
    rw [ofInt_nat32, ← addr4, ← hr10] at hks
    have hy := h.load_w3 himg cn (by omega)
    have hzl := h.load_w1 himg (E.P.n / 2 + cn) (by omega)
    simp only at hy hzl
    rw [← addr4, ← hr11] at hzl
    obtain ⟨b0, b1⟩ := hK.bnd cn hcl
    obtain ⟨z0, z1⟩ := hF.sz cn hcl
    refine At.seq (blk_stk d r2.r10.toBitVec E.w3 r2.r11.toBitVec _ _ hh cn (by omega) (by rw [hd] <;> rfl)
      (by rw [hd]; exact hr9) (by rw [hd] <;> rfl) (by rw [hd] <;> rfl) hks hy hzl) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [← hm1] at himg
    rw [toInt_ofInt32 _ (by omega) (by omega), toInt_ofInt32 _ (by omega) (by omega)]
    rw [sp_step, hcd] at hres
    simp only [Int.toNat_natCast] at hres
    -- after the count: clear `HITS[c]`, on to the next entry
    have tail : ∀ (d2 : MachineData) (cnt' : Nat), cnt' ≤ hh + 1 →
        d2.regs = { d1.regs with rbp := .ofBitVec (BitVec.ofNat 64 cnt') } → d2.zmms = d1.zmms → d2.df = d1.df →
        d2.dmem = d1.dmem → stackPass E.P s.w1 k (hh + 1) (upd M cn 0, cnt') = res →
        KInv E.P nnt hc (upd M cn 0) (hh + 1) cnt' → At 170 d2 Q := by
      intro d2 cnt' hcnt hd2 hz2 hdf2 hm2 hres' hK'
      rw [← hm2] at himg
      have himg3 := h.store_w3 himg cn (by omega) 0
      rw [show (BitVec.ofInt 32 (0 : Int)).toInt = (0#32).toInt by decide] at himg3
      refine At.seq (blk_stkz d2 E.w3 cn hh hc (by omega) (by omega) (by rw [hd2, hr1, hd]; exact hr9)
        (by rw [hd2, hr1] <;> rfl) (by rw [hd2, hr1, hd] <;> rfl) (by rw [hd2, hr1, hd]; exact hrbx)
        (h.mapped_w3 himg cn (by omega))) ?_
      intro d3 hr3 hz3 hm3 hdf3
      rw [← hm3] at himg3
      by_cases hlt : hh + 1 < hc
      · rw [if_pos hlt]
        exact ih (hh + 1) _ cnt' _ _ d3 (by omega) (by omega) hK' (by rw [hr3, hd2, hr1, hd] <;> rfl)
          (by rw [hz3, hz2, hz1, hz]) (by rw [hdf3, hdf2, hdf1, hdf]) himg3 hres'
      · rw [if_neg hlt]
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [stackPass] at hres'
        subst hres'
        exact cont d3 _ _ _ (by rw [hr3, hd2, hr1, hd] <;> rfl) (by rw [hz3, hz2, hz1, hz]) (by rw [hdf3, hdf2, hdf1, hdf])
          himg3 (by rw [show hh + 1 = hc by omega] at hK'; exact hK')
    have hK1 := hK.step ht2 hh' (M cn < s.w1 (E.P.n / 2 + cn))
    simp only [hcd, Int.toNat_natCast] at hK1
    by_cases hle : s.w1 (E.P.n / 2 + cn) ≤ M cn
    · rw [if_pos hle]
      have hnl : ¬ M cn < s.w1 (E.P.n / 2 + cn) := by omega
      simp only [hnl, if_false, decide_false] at hres hK1
      exact tail d1 cnt (by have := hK.cnt_le; omega) (by rw [hr1, hd] <;> rfl) rfl rfl rfl hres hK1
    · rw [if_neg hle]
      have hl : M cn < s.w1 (E.P.n / 2 + cn) := by omega
      simp only [hl, if_true, decide_true] at hres hK1
      refine At.seq (blk_cnt d1 cnt (by omega) (by rw [hr1, hd] <;> rfl)) ?_
      intro d2 hr2 hz2 hm2 hdf2
      exact tail d2 (cnt + 1) (by have := hK.cnt_le; omega) (by rw [hr2]) hz2 hdf2 hm2 hres hK1

/-- The stack loop from `.Lstk0` (159). -/
theorem stk_entry (q : Nat) (hq : q < 2 ^ 31) (M : Nat → Int) (hI : HInv E.P nnt q M hc)
    (hres : stackPass E.P s.w1 hc 0 (M, 0) = res) (d : MachineData) (hd : d.regs = r2) (hz : d.zmms = z)
    (hdf : d.df = df) (himg : E.Img { s with w3 := M } d.dmem) : At 159 d Q := by
  have hn := h.n_lt
  have ht2 := hF.t2
  refine At.seq (blk_stk0 d hc (by omega) (by rw [hd]; exact hrbx)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  rw [← hm1] at himg
  by_cases h0 : hc = 0
  · rw [if_pos h0]
    subst h0
    simp only [stackPass] at hres
    subst hres
    exact cont d1 r2.rax r2.rdx r2.rsi (by rw [hr1, hd]; rfl) (by rw [hz1, hz]) (by rw [hdf1, hdf]) himg
      (KInv.of_hinv hI hq)
  · rw [if_neg h0]
    refine At.seq (blk_stkinit d1) ?_
    intro d2 hr2 hz2 hm2 hdf2
    rw [← hm2] at himg
    exact loop_stk h r2 z df Q s nnt hc hF hhc hr9 hr10 hr11 hrbx res cont hc 0 M 0 r2.rax r2.rdx d2 (by omega)
      (by omega) (KInv.of_hinv hI hq) (by rw [hr2, hr1, hd]; rfl) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf])
      himg hres

end stk

end NautyVerified.Hybrid.BsAsm
