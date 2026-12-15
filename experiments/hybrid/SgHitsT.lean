import SgSelect
import SgBlocksD

/-!
# The trivial hit pass: `RESETMARKS2` and the pass over the splitter's row
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem sw16_ofInt (x : Int) : (BitVec.ofInt 32 x).setWidth 16 = BitVec.ofInt 16 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega
theorem toNat_ofInt16 (x : Int) : ((BitVec.ofInt 16 x).toNat : Int) = x % 2 ^ 16 := by
  simp only [BitVec.toNat_ofInt]; omega
theorem ofInt16_inj (a b : Int) (ha : -2 ^ 15 ≤ a ∧ a < 2 ^ 15) (hb : -2 ^ 15 ≤ b ∧ b < 2 ^ 15) :
    BitVec.ofInt 16 a = BitVec.ofInt 16 b ↔ a = b := by
  constructor
  · intro e
    have := congrArg (fun v => (v.toNat : Int)) e
    simp only [toNat_ofInt16] at this
    omega
  · intro e; rw [e]

theorem cst_word (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) : x % 2 ^ 32 = ((BitVec.ofNat 32 x.toNat).toNat : Int) := by
  rw [toNat_ofNat32 _ (by omega)]; omega

theorem Ctx.Ok.load_cst {E : Ctx} (h : E.Ok) {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.cst + BitVec.ofNat 64 (4 * i)) 4 = some (s.cst i % 2 ^ 32) :=
  h.load_int hm 3 (by simp [Ctx.regions]) s.cst rfl i (by simp [Ctx.regions]; omega)

theorem Ctx.Ok.load_hcl {E : Ctx} (h : E.Ok) {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.hcl + BitVec.ofNat 64 (4 * i)) 4 = some (s.hcl i % 2 ^ 32) :=
  h.load_int hm 6 (by simp [Ctx.regions]) s.hcl rfl i (by simp [Ctx.regions]; omega)

theorem Ctx.Ok.store_hcl {E : Ctx} (h : E.Ok) {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n)
    (x : Int) :
    E.Img { s with hcl := upd s.hcl i x }
      (Mem.storeInt m (E.hcl + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 6 (by simp [Ctx.regions]) s.hcl rfl i (by simp [Ctx.regions]; omega) x _ rfl

/-- What `pick` leaves alone. -/
theorem pick_same (P : Par) (s : St) :
    (pick P s).2.2.lab = s.lab ∧ (pick P s).2.2.cst = s.cst ∧ (pick P s).2.2.vm1 = s.vm1 ∧
      (pick P s).2.2.vm2 = s.vm2 ∧ (pick P s).2.2.mv1 = s.mv1 ∧ (pick P s).2.2.mv2 = s.mv2 ∧
      (pick P s).2.2.ptn = s.ptn := by
  unfold pick; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What the trivial hit pass needs of the state at `.Lm1ok`. -/
theorem pre_facts (P : Par) (s : St) (hR : Ranged P s) (hmv : 1 ≤ s.mv1 ∧ s.mv1 ≤ 32000) :
    (pre P s).2.2.lab = s.lab ∧ (pre P s).2.2.cst = s.cst ∧ (pre P s).2.2.vm2 = s.vm2 ∧
      (pre P s).2.2.mv2 = s.mv2 ∧ (1 ≤ (pre P s).2.2.mv1 ∧ (pre P s).2.2.mv1 ≤ 32000) ∧
      (∀ i < P.vm1sz, I16 ((pre P s).2.2.vm1 i)) := by
  have hp := pick_same P s
  generalize hq : pick P s = q at hp
  obtain ⟨c, t, s1⟩ := q
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hp
  simp only [pre, hq]
  refine ⟨h1, h2, h4, h6, ?_, ?_⟩
  · rw [h5]; unfold resetMarks; split <;> (dsimp only; omega)
  · intro i hi
    unfold resetMarks; split
    · dsimp only; rw [if_pos hi]; decide
    · dsimp only; rw [h3]; exact hR.vm1 i hi

/-- The trivial pass keeps `longcode`, `nactive` and `cst`. -/
theorem trivHits_same (P : Par) : ∀ k p (S : St) hc S2 hc2, trivHits P k p (S, hc) = some (S2, hc2) →
    S2.longcode = S.longcode ∧ S2.nactive = S.nactive ∧ S2.cst = S.cst
  | 0, p, S, hc, S2, hc2, ht => by
    simp only [trivHits, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact ⟨rfl, rfl, rfl⟩
  | k + 1, p, S, hc, S2, hc2, ht => by
    simp only [trivHits] at ht
    split at ht
    · split at ht
      · have := trivHits_same P k _ _ _ _ _ ht; exact this
      · cases ht
    · have := trivHits_same P k _ _ _ _ _ ht; exact this

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `.Lclr2`: `vm2[j] = 0` for `j ∈ [i, vm2sz)`. -/
theorem loop_clr2 (S : St) (r1 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
    (hrsi : r1.rsi.toBitVec = E.vm2) (hrcx : r1.rcx.toBitVec = BitVec.ofNat 64 E.P.vm2sz)
    (cont : ∀ d : MachineData, d.regs = { r1 with rax := .ofBitVec (BitVec.ofNat 64 E.P.vm2sz) } →
      d.zmms = z → d.df = df →
      E.Img { S with vm2 := fun j => if j < E.P.vm2sz then 0 else S.vm2 j } d.dmem → At 115 d Q) :
    ∀ t i (d : MachineData), i + t = E.P.vm2sz →
      d.regs = { r1 with rax := .ofBitVec (BitVec.ofNat 64 i) } → d.zmms = z → d.df = df →
      E.Img { S with vm2 := fun j => if j < i then 0 else S.vm2 j } d.dmem → At 112 d Q := by
  have hsz : E.P.vm2sz < 2 ^ 64 := by have := h.vm2_lt; omega
  have hsz' : (BitVec.ofNat 64 E.P.vm2sz).toNat = E.P.vm2sz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
  intro t
  induction t with
  | zero =>
    intro i d hi hd hz hdf himg
    refine At.seq (blk_clrt2 d i (BitVec.ofNat 64 E.P.vm2sz) (by omega) (by rw [hd]) (by rw [hd]; exact hrcx)) fun d1 r1' z1 m1 df1 => ?_
    rw [hsz', if_neg (by omega)]
    have hi' : i = E.P.vm2sz := by omega
    subst hi'
    exact cont d1 (by rw [r1', hd]) (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
  | succ t ih =>
    intro i d hi hd hz hdf himg
    refine At.seq (blk_clrt2 d i (BitVec.ofNat 64 E.P.vm2sz) (by omega) (by rw [hd]) (by rw [hd]; exact hrcx)) fun d1 r1' z1 m1 df1 => ?_
    rw [hsz', if_pos (by omega)]
    have himg1 : E.Img { S with vm2 := fun j => if j < i then 0 else S.vm2 j } d1.dmem := by rw [m1]; exact himg
    have hl := h.load_vm2 himg1 i (by omega)
    refine At.seq (blk_clr2 d1 E.vm2 i (by omega) (by rw [r1', hd]) (by rw [r1', hd]; exact hrsi)
      (by rw [hl]; rfl)) fun d2 r2 z2 m2 df2 => ?_
    have hs := h.store_vm2 himg1 i (by omega) 0
    rw [show (BitVec.ofInt 16 (0 : Int)).toInt = 0 from rfl] at hs
    have e : upd (fun j => if j < i then (0 : Int) else S.vm2 j) i 0 =
        fun j => if j < i + 1 then 0 else S.vm2 j := by
      funext j; simp only [upd]; by_cases hj : j = i
      · simp [hj]
      · simp only [hj, ↓reduceIte]; by_cases h1 : j < i <;> simp [h1] <;> omega
    rw [e] at hs
    exact ih (i + 1) d2 (by omega) (by rw [r2, r1', hd]) (by rw [z2, z1, hz]) (by rw [df2, df1, hdf])
      (by rw [m2]; exact Ctx.img_congr rfl hs)

/-- Instructions 100-115: `RESETMARKS2`. -/
theorem marks2 {s2 : St} (r0 : Reg64s) (z : RegZmms) (df : Bool) (hrdi : r0.rdi.toBitVec = E.A)
    (hmv : 1 ≤ s2.mv2 ∧ s2.mv2 ≤ 32000) (Q : MachineState → Prop)
    (cont : ∀ d' : MachineData, (∃ a b c e : UInt64, d'.regs = { r0 with rax := a, rdx := b, rsi := c, rcx := e }) →
      d'.zmms = z → d'.df = df →
      E.Img { s2 with vm2 := (resetMarks E.P.vm2sz s2.vm2 s2.mv2).1, mv2 := (resetMarks E.P.vm2sz s2.vm2 s2.mv2).2 }
        d'.dmem → At 116 d' Q)
    (d : MachineData) (hd : d.regs = r0) (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img s2 d.dmem) :
    At 100 d Q := by
  have hsz : E.P.vm2sz < 2 ^ 64 := by have := h.vm2_lt; omega
  obtain ⟨mv, hmvd⟩ : ∃ mv : Nat, s2.mv2 = mv := ⟨s2.mv2.toNat, by omega⟩
  have hl := h.load_tail himg 2 (by decide)
  rw [show tailf s2 2 = s2.mv2 by simp [tailf], hmvd] at hl
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hl
  have hv : Mem.loadInt d.dmem (E.A + 156#64) 4 = some ((BitVec.ofNat 32 mv).toNat : Int) := by
    rw [toNat_ofNat32' _ (by omega)]; exact hl
  refine At.seq (blk_mv2 d E.A (BitVec.ofNat 32 mv) (by rw [hd]; exact hrdi) hv (by rw [hv]; rfl))
    fun d1 r1 z1 m1 df1 => ?_
  have ev : BitVec.ofNat 32 mv + 1#32 = BitVec.ofInt 32 (s2.mv2 + 1) := by
    rw [hmvd, show ((mv : Int) + 1) = ((mv + 1 : Nat) : Int) by omega, BitVec.ofInt_natCast, BitVec.ofNat_add]
  have himg1 : E.Img { s2 with mv2 := s2.mv2 + 1 } d1.dmem := by
    rw [m1, ev]; exact h.store_mv2 himg _
  rw [toInt_ofNat32 _ (by omega)]
  by_cases hlt : (mv : Int) < 32000
  · rw [if_pos hlt]
    refine cont d1 ⟨_, _, r0.rsi, r0.rcx, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) ?_
    have : resetMarks E.P.vm2sz s2.vm2 s2.mv2 = (s2.vm2, s2.mv2 + 1) := by
      simp only [resetMarks]; rw [if_neg (by omega)]
    rw [this]
    exact Ctx.img_congr rfl himg1
  · rw [if_neg hlt]
    have h88 : Mem.loadInt d1.dmem (E.A + 88#64) 8 = some (E.vm2.toNat : Int) := by
      rw [show E.A + 88#64 = E.A + BitVec.ofNat 64 88 from rfl, h.load_struct himg1 88 8 (by decide)]
      exact h.p_vm2
    have h104 : Mem.loadInt d1.dmem (E.A + 104#64) 8 = some ((BitVec.ofNat 64 E.P.vm2sz).toNat : Int) := by
      rw [show E.A + 104#64 = E.A + BitVec.ofNat 64 104 from rfl, h.load_struct himg1 104 8 (by decide),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
      exact h.f_vm2sz
    refine At.seq (blk_clrinit2 d1 E.A E.vm2 (BitVec.ofNat 64 E.P.vm2sz) (by rw [r1, hd]; exact hrdi) h88 h104)
      fun d2 r2 z2 m2 df2 => ?_
    refine loop_clr2 h { s2 with mv2 := s2.mv2 + 1 } d2.regs d2.zmms d2.df Q (by rw [r2]) (by rw [r2]) ?_
      E.P.vm2sz 0 d2 (by omega) (by rw [r2]) rfl rfl ?_
    · intro d3 hd3 hz3 hdf3 himg3
      have hm3 : (Mem.loadInt d3.dmem (E.A + 156#64) 4).isSome := by
        rw [show E.A + 156#64 = E.A + BitVec.ofNat 64 (148 + 4 * 2) from rfl, h.load_tail himg3 2 (by decide)]
        rfl
      refine At.seq (blk_mvone2 d3 E.A (by rw [hd3, r2, r1, hd]; exact hrdi) hm3) fun d4 r4 z4 m4 df4 => ?_
      refine cont d4 ⟨_, _, _, _, by rw [r4, hd3, r2, r1, hd]⟩ (by rw [z4, hz3, z2, z1, hz])
        (by rw [df4, hdf3, df2, df1, hdf]) ?_
      have : resetMarks E.P.vm2sz s2.vm2 s2.mv2 = (fun j => if j < E.P.vm2sz then 0 else s2.vm2 j, 1) := by
        simp only [resetMarks]; rw [if_pos (by omega)]
      rw [this, m4]
      have := h.store_mv2 himg3 1
      exact Ctx.img_congr rfl this
    · rw [m2]
      refine Ctx.img_congr ?_ himg1
      simp only [Ctx.regions]
      congr


/-- One neighbour `e[p]` of the trivial pass, at either half of the unrolled loop `.Lth`:
    the blocks `B1` (from `i0`: `j = e[p]` loaded from `Pe`, `vm2[j] = mv2`, `c = cst[j]`),
    `B2` (from `i1`: the mark test) and `B3` (from `i2`: a new hit cell), all ending at `i3`.
    `rsi` and `rcx` (fixed in `r0`) are left alone. -/
theorem th_step (i0 i1 i2 i3 : Nat) (Rsi Pe : BitVec 64)
    (B1 : ∀ (s : MachineData) (j c : Nat) (m2 : BitVec 32), j < 2 ^ 31 → c < 2 ^ 31 →
      s.regs.rsi.toBitVec = Rsi → s.regs.r9.toBitVec = E.vm2 → s.regs.r10.toBitVec = E.cst →
      s.regs.rbx.toBitVec = m2.setWidth 64 → s.regs.r14.toBitVec = BitVec.ofNat 64 E.P.n →
      Mem.loadInt s.dmem Pe 4 = some ((BitVec.ofNat 32 j).toNat : Int) →
      (Mem.loadInt s.dmem (E.vm2 + BitVec.ofNat 64 (2 * j)) 2).isSome →
      Mem.loadInt (Mem.storeInt s.dmem (E.vm2 + BitVec.ofNat 64 (2 * j)) 2 (m2.setWidth 16).toInt)
        (E.cst + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 c).toNat : Int) →
      At i0 s (Post (if c = E.P.n then i3 else i1)
        { s.regs with rax := .ofBitVec (BitVec.ofNat 64 j), rdx := .ofBitVec (BitVec.ofNat 64 c) }
        s.zmms (Mem.storeInt s.dmem (E.vm2 + BitVec.ofNat 64 (2 * j)) 2 (m2.setWidth 16).toInt) s.df))
    (B2 : ∀ (s : MachineData) (c : Nat) (m1 : BitVec 32) (u : BitVec 16),
      s.regs.r8.toBitVec = E.vm1 → s.regs.rdx.toBitVec = BitVec.ofNat 64 c → s.regs.r11.toBitVec = m1.setWidth 64 →
      Mem.loadInt s.dmem (E.vm1 + BitVec.ofNat 64 (2 * c)) 2 = some (u.toNat : Int) →
      At i1 s (Post (if u = m1.setWidth 16 then i3 else i2) s.regs s.zmms s.dmem s.df))
    (B3 : ∀ (s : MachineData) (c hc : Nat) (m1 : BitVec 32), hc + 1 < 2 ^ 31 → c < 2 ^ 31 →
      s.regs.r8.toBitVec = E.vm1 → s.regs.rdx.toBitVec = BitVec.ofNat 64 c →
      s.regs.r11.toBitVec = m1.setWidth 64 → s.regs.r12.toBitVec = E.hcl → s.regs.rbp.toBitVec = BitVec.ofNat 64 hc →
      (Mem.loadInt s.dmem (E.vm1 + BitVec.ofNat 64 (2 * c)) 2).isSome →
      (Mem.loadInt (Mem.storeInt s.dmem (E.vm1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
        (E.hcl + BitVec.ofNat 64 (4 * hc)) 4).isSome →
      At i2 s (Post i3 { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 (hc + 1)) } s.zmms
        (Mem.storeInt (Mem.storeInt s.dmem (E.vm1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
          (E.hcl + BitVec.ofNat 64 (4 * hc)) 4 (BitVec.ofNat 32 c).toInt) s.df))
    (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (m1 m2 : Int)
    (hm1 : 1 ≤ m1 ∧ m1 ≤ 32000) (hm2 : I16 m2)
    (hr8 : r0.r8.toBitVec = E.vm1) (hr9 : r0.r9.toBitVec = E.vm2) (hr10 : r0.r10.toBitVec = E.cst)
    (hr12 : r0.r12.toBitVec = E.hcl) (hr14 : r0.r14.toBitVec = BitVec.ofNat 64 E.P.n)
    (hr11 : r0.r11.toBitVec = (BitVec.ofInt 32 m1).setWidth 64)
    (hrbx : r0.rbx.toBitVec = (BitVec.ofInt 32 m2).setWidth 64) (hrsi : r0.rsi.toBitVec = Rsi)
    (S2 : St) (hc2 : Nat) (k p : Nat) (S : St) (hc : Nat) (d : MachineData)
    (hS1 : S.mv1 = m1) (hS2 : S.mv2 = m2) (hcst : ∀ j < E.P.n, 0 ≤ S.cst j ∧ S.cst j ≤ E.P.n)
    (hvm : ∀ i < E.P.vm1sz, I16 (S.vm1 i)) (hpk : p < E.P.elen)
    (he : 0 ≤ E.P.e p ∧ E.P.e p < E.P.n) (hhc : hc ≤ E.P.n) (hPe : Pe = E.e + BitVec.ofNat 64 (4 * p))
    (ht : trivHits E.P (k + 1) p (S, hc) = some (S2, hc2))
    (hd : ∃ a b : UInt64, d.regs = { r0 with rax := a, rdx := b, rbp := .ofBitVec (BitVec.ofNat 64 hc) })
    (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img S d.dmem)
    (cont : ∀ (S' : St) (hc' : Nat) (d' : MachineData), trivHits E.P k (p + 1) (S', hc') = some (S2, hc2) →
        S'.mv1 = S.mv1 → S'.mv2 = S.mv2 → S'.cst = S.cst → (∀ i < E.P.vm1sz, I16 (S'.vm1 i)) → hc' ≤ E.P.n →
        (∃ a b : UInt64, d'.regs = { r0 with rax := a, rdx := b, rbp := .ofBitVec (BitVec.ofNat 64 hc') }) →
        d'.zmms = z → d'.df = df → E.Img S' d'.dmem → At i3 d' Q) :
    At i0 d Q := by
  have hn := h.n_lt
  have hv1 := h.vm1_le
  have hv2 := h.vm2_le
  obtain ⟨a, b, hd⟩ := hd
  subst hS1 hS2
  obtain ⟨he0, he1⟩ := he
  generalize hj : (E.P.e p).toNat = j
  have hjn : j < E.P.n := by omega
  have hej : E.P.e p = (j : Int) := by omega
  obtain ⟨hc0, hc1⟩ := hcst j hjn
  generalize hcd : (S.cst j).toNat = c
  have hcn : c ≤ E.P.n := by omega
  have hce : S.cst j = (c : Int) := by omega
  have hle := h.load_e himg p hpk
  rw [hej, cst_word _ (by omega) (by omega), Int.toNat_natCast, ← hPe] at hle
  have hl2 := h.load_vm2 himg j (by omega)
  have himg1 := h.store_vm2 himg j (by omega) S.mv2
  have hlc := h.load_cst himg1 j hjn
  simp only [] at hlc
  rw [hce, cst_word _ (by omega) (by omega), Int.toNat_natCast] at hlc
  rw [← sw16_ofInt] at himg1
  refine At.seq (B1 d j c (BitVec.ofInt 32 S.mv2) (by omega) (by omega) (by rw [hd]; exact hrsi)
    (by rw [hd]; exact hr9) (by rw [hd]; exact hr10) (by rw [hd]; exact hrbx) (by rw [hd]; exact hr14) hle
    (by rw [hl2]; rfl) (by rw [sw16_ofInt]; exact hlc)) fun d1 r1 z1 m1' df1 => ?_
  simp only [trivHits, hj, hce, Int.toNat_natCast] at ht
  by_cases hcn' : c = E.P.n
  · rw [if_pos hcn']
    rw [if_neg (by omega)] at ht
    exact cont _ hc d1 ht rfl rfl rfl hvm hhc ⟨_, _, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf])
      (by rw [m1']; exact himg1)
  · rw [if_neg hcn']
    have hcn2 : c < E.P.n := by omega
    have hl1 := h.load_vm1 himg1 c (by omega)
    have hu : Mem.loadInt d1.dmem (E.vm1 + BitVec.ofNat 64 (2 * c)) 2 =
        some ((BitVec.ofInt 16 (S.vm1 c)).toNat : Int) := by
      rw [m1', toNat_ofInt16]; exact hl1
    have hI := hvm c (by omega)
    refine At.seq (B2 d1 c (BitVec.ofInt 32 S.mv1) (BitVec.ofInt 16 (S.vm1 c)) (by rw [r1, hd]; exact hr8)
      (by rw [r1]) (by rw [r1, hd]; exact hr11) hu) fun d2 r2 z2 m2' df2 => ?_
    by_cases hv : S.vm1 c = S.mv1
    · rw [if_pos (by rw [sw16_ofInt, hv])]
      rw [if_neg (fun hh => hh.2 hv)] at ht
      exact cont _ hc d2 ht rfl rfl rfl hvm hhc ⟨_, _, by rw [r2, r1, hd]⟩ (by rw [z2, z1, hz])
        (by rw [df2, df1, hdf]) (by rw [m2', m1']; exact himg1)
    · rw [if_neg (by rw [sw16_ofInt, ofInt16_inj _ _ hI ⟨by omega, by omega⟩]; exact hv)]
      rw [if_pos ⟨by omega, hv⟩] at ht
      by_cases hhc' : hc < E.P.n
      · rw [if_pos hhc'] at ht
        have himg2 := h.store_vm1 himg1 c (by omega) S.mv1
        rw [← sw16_ofInt] at himg2
        have hlh := h.load_hcl himg2 hc hhc'
        have himg3 := h.store_hcl himg2 hc hhc' (c : Int)
        rw [BitVec.ofInt_natCast] at himg3
        refine At.seq (B3 d2 c hc (BitVec.ofInt 32 S.mv1) (by omega) (by omega)
          (by rw [r2, r1, hd]; exact hr8) (by rw [r2, r1]) (by rw [r2, r1, hd]; exact hr11)
          (by rw [r2, r1, hd]; exact hr12) (by rw [r2, r1, hd]) (by rw [m2', hu]; rfl)
          (by rw [m2', m1', hlh]; rfl)) fun d3 r3 z3 m3 df3 => ?_
        refine cont _ (hc + 1) d3 ht rfl rfl rfl ?_ (by omega) ⟨_, _, by rw [r3, r2, r1, hd]⟩
          (by rw [z3, z2, z1, hz]) (by rw [df3, df2, df1, hdf]) (by rw [m3, m2', m1']; exact himg3)
        intro i hi
        simp only [upd]
        split
        · constructor <;> omega
        · exact hvm i hi
      · rw [if_neg hhc'] at ht
        exact absurd ht (by simp)

omit h in
theorem ersi_th (e : BitVec 64) (p : Nat) :
    e + BitVec.ofNat 64 (4 * p) + 4#64 = e + BitVec.ofNat 64 (4 * (p + 1)) := by
  rw [show 4 * (p + 1) = 4 * p + 4 by omega, BitVec.ofNat_add]; bv_omega

omit h in
theorem ersi_th8 (e : BitVec 64) (p : Nat) :
    8#64 + (e + BitVec.ofNat 64 (4 * p)) = e + BitVec.ofNat 64 (4 * (p + 1 + 1)) := by
  rw [show 4 * (p + 1 + 1) = 4 * p + 8 by omega, BitVec.ofNat_add]; bv_omega

omit h in
theorem ersi_th4 (e : BitVec 64) (p : Nat) :
    8#64 + (e + BitVec.ofNat 64 (4 * p) - 4#64) = e + BitVec.ofNat 64 (4 * (p + 1)) := by
  rw [show 4 * (p + 1) = 4 * p + 4 by omega, BitVec.ofNat_add]; bv_omega

/-- `.Lth`: the unrolled trivial pass over the `2 * m` neighbours from `e[p]`, two per round. -/
theorem loop_th2 (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (m1 m2 : Int)
    (hm1 : 1 ≤ m1 ∧ m1 ≤ 32000) (hm2 : I16 m2)
    (hr8 : r0.r8.toBitVec = E.vm1) (hr9 : r0.r9.toBitVec = E.vm2) (hr10 : r0.r10.toBitVec = E.cst)
    (hr12 : r0.r12.toBitVec = E.hcl) (hr14 : r0.r14.toBitVec = BitVec.ofNat 64 E.P.n)
    (hr11 : r0.r11.toBitVec = (BitVec.ofInt 32 m1).setWidth 64)
    (hrbx : r0.rbx.toBitVec = (BitVec.ofInt 32 m2).setWidth 64) (S2 : St) (hc2 : Nat)
    (cont : ∀ d : MachineData, (∃ a b c e : UInt64,
        d.regs = { r0 with rax := a, rdx := b, rsi := c, rcx := e, rbp := .ofBitVec (BitVec.ofNat 64 hc2) }) →
      d.zmms = z → d.df = df → E.Img S2 d.dmem → At 163 d Q) :
    ∀ m p (S : St) (hc : Nat) (d : MachineData), S.mv1 = m1 → S.mv2 = m2 →
      (∀ j < E.P.n, 0 ≤ S.cst j ∧ S.cst j ≤ E.P.n) → (∀ i < E.P.vm1sz, I16 (S.vm1 i)) →
      p + 2 * m ≤ E.P.elen → (∀ i < 2 * m, 0 ≤ E.P.e (p + i) ∧ E.P.e (p + i) < E.P.n) → hc ≤ E.P.n →
      trivHits E.P (2 * m) p (S, hc) = some (S2, hc2) → 1 ≤ m → 2 * m < 2 ^ 31 →
      (∃ a b : UInt64, d.regs = { r0 with
          rax := a, rdx := b, rsi := .ofBitVec (E.e + BitVec.ofNat 64 (4 * p)),
          rcx := .ofBitVec (BitVec.ofNat 64 (2 * m)), rbp := .ofBitVec (BitVec.ofNat 64 hc) }) →
      d.zmms = z → d.df = df → E.Img S d.dmem → At 137 d Q := by
  have hn := h.n_lt
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hm _; omega
  | succ m ih =>
    intro p S hc d hS1 hS2 hcst hvm hpk he hhc ht _ hk31 ⟨a, b, hd⟩ hz hdf himg
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] at ht hd
    generalize hR : E.e + BitVec.ofNat 64 (4 * p) = R at hd
    refine th_step h 137 143 145 148 R R
      (fun s j c m2 hj hc hrsi hr9 hr10 hrbx hr14 he hm hcst =>
        blk_th1a s R E.vm2 E.cst j c E.P.n m2 hj hc hn hrsi hr9 hr10 hrbx hr14 he hm hcst)
      (fun s c m1 u => blk_th2a s E.vm1 c m1 u) (fun s c hc m1 => blk_th3a s E.vm1 E.hcl c hc m1)
      { r0 with rsi := .ofBitVec R, rcx := .ofBitVec (BitVec.ofNat 64 (2 * m + 1 + 1)) } z df Q m1 m2 hm1 hm2
      hr8 hr9 hr10 hr12 hr14 hr11 hrbx rfl S2 hc2 (2 * m + 1) p S hc d hS1 hS2 hcst hvm (by omega)
      (by have := he 0 (by omega); simpa using this) hhc hR.symm ht ⟨a, b, by rw [hd]⟩ hz hdf himg ?_
    intro S' hc' d' ht' h1 h2 h3 h4 h5 hd' hz' hdf' himg'
    refine th_step h 148 154 156 159 R (R + 4#64)
      (fun s j c m2 hj hc hrsi hr9 hr10 hrbx hr14 he hm hcst =>
        blk_th1b s R E.vm2 E.cst j c E.P.n m2 hj hc hn hrsi hr9 hr10 hrbx hr14 he hm hcst)
      (fun s c m1 u => blk_th2b s E.vm1 c m1 u) (fun s c hc m1 => blk_th3b s E.vm1 E.hcl c hc m1)
      { r0 with rsi := .ofBitVec R, rcx := .ofBitVec (BitVec.ofNat 64 (2 * m + 1 + 1)) } z df Q m1 m2 hm1 hm2
      hr8 hr9 hr10 hr12 hr14 hr11 hrbx rfl S2 hc2 (2 * m) (p + 1) S' hc' d' (h1.trans hS1) (h2.trans hS2)
      (by rw [h3]; exact hcst) h4 (by omega)
      (he 1 (by omega)) h5 (by rw [← hR, ersi_th]) ht' hd' hz' hdf'
      himg' ?_
    intro S'' hc'' d'' ht'' g1 g2 g3 g4 g5 ⟨a'', b'', hd''⟩ hz'' hdf'' himg''
    refine At.seq (blk_th4 d'' R (2 * m + 1 + 1) (by omega) (by omega) (by rw [hd'']) (by rw [hd'']))
      fun d3 r3 z3 m3 df3 => ?_
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_neg (by omega)]
      simp only [trivHits, Option.some.injEq, Prod.mk.injEq] at ht''
      obtain ⟨rfl, rfl⟩ := ht''
      exact cont d3 ⟨a'', b'', _, _, by rw [r3, hd'']⟩ (by rw [z3, hz'']) (by rw [df3, hdf''])
        (by rw [m3]; exact himg'')
    · rw [if_pos (by omega)]
      refine ih (p + 1 + 1) S'' hc'' d3 ((g1.trans h1).trans hS1) ((g2.trans h2).trans hS2)
        (by rw [g3, h3]; exact hcst) g4 (by omega)
        (fun i hi => by rw [show p + 1 + 1 + i = p + (i + 2) by omega]; exact he (i + 2) (by omega))
        g5 ht'' (by omega) (by omega) ⟨a'', b'', ?_⟩ (by rw [z3, hz'']) (by rw [df3, hdf''])
        (by rw [m3]; exact himg'')
      rw [r3, hd'', ← hR, ersi_th8, show 2 * m + 1 + 1 - 2 = 2 * m by omega]

/-- `.Lth`: the trivial pass over the `k` neighbours from `e[p]`; an odd `k` enters the
    unrolled loop at its second half. -/
theorem loop_th (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (m1 m2 : Int)
    (hm1 : 1 ≤ m1 ∧ m1 ≤ 32000) (hm2 : I16 m2)
    (hr8 : r0.r8.toBitVec = E.vm1) (hr9 : r0.r9.toBitVec = E.vm2) (hr10 : r0.r10.toBitVec = E.cst)
    (hr12 : r0.r12.toBitVec = E.hcl) (hr14 : r0.r14.toBitVec = BitVec.ofNat 64 E.P.n)
    (hr11 : r0.r11.toBitVec = (BitVec.ofInt 32 m1).setWidth 64)
    (hrbx : r0.rbx.toBitVec = (BitVec.ofInt 32 m2).setWidth 64) (S2 : St) (hc2 : Nat)
    (cont : ∀ d : MachineData, (∃ a b c e : UInt64,
        d.regs = { r0 with rax := a, rdx := b, rsi := c, rcx := e, rbp := .ofBitVec (BitVec.ofNat 64 hc2) }) →
      d.zmms = z → d.df = df → E.Img S2 d.dmem → At 163 d Q) :
    ∀ k p (S : St) (hc : Nat) (d : MachineData), S.mv1 = m1 → S.mv2 = m2 →
      (∀ j < E.P.n, 0 ≤ S.cst j ∧ S.cst j ≤ E.P.n) → (∀ i < E.P.vm1sz, I16 (S.vm1 i)) →
      p + k ≤ E.P.elen → (∀ i < k, 0 ≤ E.P.e (p + i) ∧ E.P.e (p + i) < E.P.n) → hc ≤ E.P.n →
      trivHits E.P k p (S, hc) = some (S2, hc2) → 1 ≤ k → k < 2 ^ 31 →
      (∃ a b : UInt64, d.regs = { r0 with
          rax := a, rdx := b, rsi := .ofBitVec (E.e + BitVec.ofNat 64 (4 * p)),
          rcx := .ofBitVec (BitVec.ofNat 64 k), rbp := .ofBitVec (BitVec.ofNat 64 hc) }) →
      d.zmms = z → d.df = df → E.Img S d.dmem → At 132 d Q := by
  have hn := h.n_lt
  intro k p S hc d hS1 hS2 hcst hvm hpk he hhc ht hk1 hk31 ⟨a, b, hd⟩ hz hdf himg
  refine At.seq (blk_thpar d k (by rw [hd])) fun d1 r1 z1 m1' df1 => ?_
  by_cases hpar : k % 2 = 0
  · rw [if_pos hpar]
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    exact loop_th2 h r0 z df Q m1 m2 hm1 hm2 hr8 hr9 hr10 hr12 hr14 hr11 hrbx S2 hc2 cont m p S hc d1 hS1 hS2 hcst
      hvm hpk he hhc ht (by omega) hk31 ⟨a, b, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf])
      (by rw [m1']; exact himg)
  · rw [if_neg hpar]
    generalize hR : E.e + BitVec.ofNat 64 (4 * p) = R at hd
    refine At.seq (blk_thodd d1 R k (by omega) (by rw [r1, hd]) (by rw [r1, hd])) fun d2 r2 z2 m2' df2 => ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    refine th_step h 148 154 156 159 (R - 4#64) (R - 4#64 + 4#64)
      (fun s j c m2 hj hc hrsi hr9 hr10 hrbx hr14 he hm hcst =>
        blk_th1b s (R - 4#64) E.vm2 E.cst j c E.P.n m2 hj hc hn hrsi hr9 hr10 hrbx hr14 he hm hcst)
      (fun s c m1 u => blk_th2b s E.vm1 c m1 u) (fun s c hc m1 => blk_th3b s E.vm1 E.hcl c hc m1)
      { r0 with rsi := .ofBitVec (R - 4#64), rcx := .ofBitVec (BitVec.ofNat 64 (2 * m + 1 + 1)) } z df Q m1 m2
      hm1 hm2 hr8 hr9 hr10 hr12 hr14 hr11 hrbx rfl S2 hc2 (2 * m) p S hc d2 hS1 hS2 hcst hvm (by omega)
      (by have := he 0 (by omega); simpa using this) hhc (by rw [BitVec.sub_add_cancel, hR]) ht
      ⟨a, b, by rw [r2, r1, hd]⟩ (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) (by rw [m2', m1']; exact himg) ?_
    intro S' hc' d' ht' h1 h2 h3 h4 h5 ⟨a', b', hd'⟩ hz' hdf' himg'
    refine At.seq (blk_th4 d' (R - 4#64) (2 * m + 1 + 1) (by omega) (by omega) (by rw [hd']) (by rw [hd']))
      fun d3 r3 z3 m3 df3 => ?_
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_neg (by omega)]
      simp only [trivHits, Option.some.injEq, Prod.mk.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      exact cont d3 ⟨a', b', _, _, by rw [r3, hd']⟩ (by rw [z3, hz']) (by rw [df3, hdf'])
        (by rw [m3]; exact himg')
    · rw [if_pos (by omega)]
      refine loop_th2 h r0 z df Q m1 m2 hm1 hm2 hr8 hr9 hr10 hr12 hr14 hr11 hrbx S2 hc2 cont m (p + 1) S' hc' d3
        (h1.trans hS1) (h2.trans hS2) (by rw [h3]; exact hcst) h4 (by omega)
        (fun i hi => by rw [show p + 1 + i = p + (i + 1) by omega]; exact he (i + 1) (by omega))
        h5 ht' (by omega) (by omega) ⟨a', b', ?_⟩ (by rw [z3, hz']) (by rw [df3, hdf'])
        (by rw [m3]; exact himg')
      rw [r3, hd', ← hR, ersi_th4, show 2 * m + 1 + 1 - 2 = 2 * m by omega]


/-- `.Lm1ok` to `.Lsort` for a trivial splitter: `RESETMARKS2` and the trivial hit pass. -/
theorem part_hits_triv {s s2 : St} {hc : Nat} {d : MachineData} (hW : Wf E.P s) (hC : Cond E.P s)
    (ht : (pre E.P s).2.1 = true) (hS : Sel E (pre E.P s).1 true (pre E.P s).2.2 d)
    (hh : hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2 = some (s2, hc))
    (Q : MachineState → Prop) (cont : ∀ d', Srt E true s2 hc d' → At 246 d' Q) : At 95 d Q := by
  have hn := h.n_lt
  obtain ⟨hlab, hcst, -, hmv2, hmv1, hvm1⟩ := pre_facts E.P s hW.rng hW.mv1
  have hisp : (pre E.P s).1 < E.P.n := by
    have hq : pre E.P s = ((pick E.P s).1, (pre E.P s).2) := by
      unfold pre; generalize pick E.P s = q; obtain ⟨_, _, _⟩ := q; rfl
    rw [hq]
    exact (pick_facts E.P s hW hC.1 (c := (pick E.P s).1) (triv := (pick E.P s).2.1) (s1 := (pick E.P s).2.2) rfl).1
  generalize (pre E.P s).1 = isp at hS hh hisp
  generalize hs1 : (pre E.P s).2.2 = s1 at hS hh hlab hcst hmv2 hmv1 hvm1
  have hrmv : 1 ≤ (resetMarks E.P.vm2sz s1.vm2 s1.mv2).2 ∧ (resetMarks E.P.vm2sz s1.vm2 s1.mv2).2 ≤ 32000 := by
    have := hW.mv2; unfold resetMarks; split <;> (dsimp only; omega)
  obtain ⟨l0, l1⟩ := hW.lab isp hisp
  rw [← hlab] at l0 l1
  generalize hx : (s1.lab isp).toNat = x
  have hxn : x < E.P.n := by omega
  have hxe : s1.lab isp = (x : Int) := by omega
  obtain ⟨hrow, hrowe⟩ := hW.rows x hxn
  have hel := h.elen_lt
  obtain ⟨dI0, dI1⟩ := h.dI x
  refine At.seq (blk_m1ok d true hS.r14) fun d1 r1 z1 m1 df1 => ?_
  rw [if_pos rfl]
  refine marks2 h d1.regs d1.zmms d1.df (by rw [r1]; exact hS.rdi) (by rw [hmv2]; exact hW.mv2) Q ?_ d1 rfl rfl rfl
    (by rw [m1]; exact hS.img)
  rintro d2 ⟨a2, b2, c2, e2, hd2⟩ hz2 hdf2 himg2
  simp only [hitsOf, ↓reduceIte] at hh
  generalize hrm : resetMarks E.P.vm2sz s1.vm2 s1.mv2 = rm at himg2 hh hrmv
  obtain ⟨v2, m2⟩ := rm
  dsimp only at himg2 hrmv hh
  generalize hS3 : ({ s1 with vm2 := v2, mv2 := m2 } : St) = S3 at himg2 hh
  have hS3l : S3.lab = s1.lab := by rw [← hS3]
  have hS3c : S3.cst = s1.cst := by rw [← hS3]
  have hS3v : S3.vm1 = s1.vm1 := by rw [← hS3]
  have hS3m1 : S3.mv1 = s1.mv1 := by rw [← hS3]
  have hS3m2 : S3.mv2 = m2 := by rw [← hS3]
  have hS3lc : S3.longcode = s1.longcode := by rw [← hS3]
  have hS3na : S3.nactive = s1.nactive := by rw [← hS3]
  rw [hx] at hh
  have hl : Mem.loadInt d2.dmem (E.lab + BitVec.ofNat 64 (4 * isp)) 4 = some ((BitVec.ofNat 32 x).toNat : Int) := by
    have := h.load_int himg2 0 (by simp [Ctx.regions]) S3.lab rfl isp (by simp [Ctx.regions]; omega)
    rw [hS3l, hxe, cst_word _ (by omega) (by omega), Int.toNat_natCast] at this
    exact this
  have h24 : Mem.loadInt d2.dmem (E.A + 24#64) 8 = some (E.v.toNat : Int) := by
    rw [show E.A + 24#64 = E.A + BitVec.ofNat 64 24 from rfl, h.load_struct himg2 24 8 (by decide)]; exact h.p_v
  have h40 : Mem.loadInt d2.dmem (E.A + 40#64) 8 = some (E.e.toNat : Int) := by
    rw [show E.A + 40#64 = E.A + BitVec.ofNat 64 40 from rfl, h.load_struct himg2 40 8 (by decide)]; exact h.p_e
  have h32 : Mem.loadInt d2.dmem (E.A + 32#64) 8 = some (E.d.toNat : Int) := by
    rw [show E.A + 32#64 = E.A + BitVec.ofNat 64 32 from rfl, h.load_struct himg2 32 8 (by decide)]; exact h.p_d
  have h80 : Mem.loadInt d2.dmem (E.A + 80#64) 8 = some (E.vm1.toNat : Int) := by
    rw [show E.A + 80#64 = E.A + BitVec.ofNat 64 80 from rfl, h.load_struct himg2 80 8 (by decide)]; exact h.p_vm1
  have h88 : Mem.loadInt d2.dmem (E.A + 88#64) 8 = some (E.vm2.toNat : Int) := by
    rw [show E.A + 88#64 = E.A + BitVec.ofNat 64 88 from rfl, h.load_struct himg2 88 8 (by decide)]; exact h.p_vm2
  have h132 : Mem.loadInt d2.dmem (E.A + 132#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    have := h.load_struct himg2 132 4 (by decide)
    have hf := h.f_n
    rw [show (E.A + 132 : BitVec 64) = E.A + 132#64 from rfl] at hf
    rw [show E.A + 132#64 = E.A + BitVec.ofNat 64 132 from rfl, this, hf, toNat_ofNat32' _ (by omega)]
  have h152 : Mem.loadInt d2.dmem (E.A + 152#64) 4 = some ((BitVec.ofInt 32 S3.mv1).toNat : Int) := by
    rw [show E.A + 152#64 = E.A + BitVec.ofNat 64 (148 + 4 * 1) from rfl, h.load_tail himg2 1 (by decide),
      show tailf S3 1 = S3.mv1 by simp [tailf], toNat_ofInt32]
  have h156 : Mem.loadInt d2.dmem (E.A + 156#64) 4 = some ((BitVec.ofInt 32 S3.mv2).toNat : Int) := by
    rw [show E.A + 156#64 = E.A + BitVec.ofNat 64 (148 + 4 * 2) from rfl, h.load_tail himg2 2 (by decide),
      show tailf S3 2 = S3.mv2 by simp [tailf], toNat_ofInt32]
  have hv : Mem.loadInt d2.dmem (E.v + BitVec.ofNat 64 (8 * x)) 8 = some ((BitVec.ofNat 64 (E.P.v x)).toNat : Int) := by
    rw [h.load_v himg2 x hxn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hd : Mem.loadInt d2.dmem (E.d + BitVec.ofNat 64 (4 * x)) 4 = some ((BitVec.ofInt 32 (E.P.d x)).toNat : Int) := by
    rw [h.load_d himg2 x hxn]; congr 1; simp only [BitVec.toNat_ofInt]; omega
  refine At.seq (blk_thinit d2 E.A E.lab E.v E.e E.d E.vm1 E.vm2 isp x (BitVec.ofNat 64 (E.P.v x))
    (BitVec.ofInt 32 (E.P.d x)) (BitVec.ofInt 32 S3.mv1) (BitVec.ofInt 32 S3.mv2) E.P.n (by omega) hn
    (by rw [hd2, r1]; exact hS.rdi) (by rw [hd2, r1]; exact hS.r8) (by rw [hd2, r1]; exact hS.r13) hl h24 hv h40 h32
    hd h80 h88 h152 h156 h132) fun d3 r3 z3 m3 df3 => ?_
  rw [toInt_ofInt32 _ dI0 dI1]
  obtain ⟨hlc2, hna2, -⟩ := trivHits_same E.P _ _ _ _ _ _ hh
  have fin : ∀ d4 : MachineData, (∃ a b c e : UInt64,
      d4.regs = { d3.regs with rax := a, rdx := b, rsi := c, rcx := e, rbp := .ofBitVec (BitVec.ofNat 64 hc) }) →
      d4.zmms = d3.zmms → d4.df = d3.df → E.Img s2 d4.dmem → At 163 d4 Q := by
    rintro d4 ⟨a4, b4, c4, e4, hd4⟩ hz4 hdf4 himg4
    have h0 : Mem.loadInt d4.dmem E.A 8 = some (E.lab.toNat : Int) := by
      have := h.load_struct himg4 0 8 (by decide)
      rw [show E.A + BitVec.ofNat 64 0 = E.A from BitVec.add_zero _] at this
      rw [this]; have := h.p_lab; rw [show (E.A + 0 : BitVec 64) = E.A from BitVec.add_zero _] at this; exact this
    have h8 : Mem.loadInt d4.dmem (E.A + 8#64) 8 = some (E.ptn.toNat : Int) := by
      rw [show E.A + 8#64 = E.A + BitVec.ofNat 64 8 from rfl, h.load_struct himg4 8 8 (by decide)]; exact h.p_ptn
    have h64 : Mem.loadInt d4.dmem (E.A + 64#64) 8 = some (E.hits.toNat : Int) := by
      rw [show E.A + 64#64 = E.A + BitVec.ofNat 64 64 from rfl, h.load_struct himg4 64 8 (by decide)]; exact h.p_hits
    refine At.seq (blk_thdone d4 E.A E.lab E.ptn E.hits (by rw [hd4, r3, hd2, r1]; exact hS.rdi) h0 h8 h64)
      fun d5 r5 z5 m5 df5 => ?_
    exact cont d5 {
      rdi := by rw [r5, hd4, r3, hd2, r1]; exact hS.rdi
      rsp := by rw [r5, hd4, r3, hd2, r1]; exact hS.rsp
      z := by rw [z5, hz4, z3, hz2, z1]; exact hS.z
      df := by rw [df5, hdf4, df3, hdf2, df1]; exact hS.df
      r8 := by rw [r5]
      r9 := by rw [r5]
      r10 := by rw [r5, hd4, r3, hd2, r1]; exact hS.r10
      r11 := by rw [r5]
      r12 := by rw [r5, hd4, r3, hd2, r1]; exact hS.r12
      r15 := by rw [r5, hd4, r3, hd2, r1]; exact hS.r15
      rbp := by rw [r5, hd4]
      r14 := by rw [r5]; rfl
      z8 := by rw [z5, hz4, z3, hz2, z1, hlc2, hS3lc]; show vx d.regs.rbx.toBitVec = _; rw [hS.rbx]
      z9 := by rw [z5, hz4, z3, hz2, z1, hna2, hS3na]; show vx d.regs.rbp.toBitVec = _; rw [hS.rbp]
      img := by rw [m5]; exact himg4 }
  by_cases hd0 : E.P.d x ≤ 0
  · rw [if_pos hd0]
    rw [show (E.P.d x).toNat = 0 by omega] at hh
    simp only [trivHits, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact fin d3 ⟨d3.regs.rax, d3.regs.rdx, d3.regs.rsi, d3.regs.rcx, by rw [r3]⟩ rfl rfl (by rw [m3]; exact himg2)
  · rw [if_neg hd0]
    have ersi : E.e + BitVec.ofNat 64 (E.P.v x) * 4#64 = E.e + BitVec.ofNat 64 (4 * E.P.v x) := by
      rw [Nat.mul_comm, BitVec.ofNat_mul]
    have ercx : (BitVec.ofInt 32 (E.P.d x)).setWidth 64 = BitVec.ofNat 64 (E.P.d x).toNat := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
    refine loop_th h d3.regs d3.zmms d3.df Q S3.mv1 S3.mv2 (by rw [hS3m1]; exact hmv1)
      (by rw [hS3m2]; constructor <;> omega) (by rw [r3]) (by rw [r3]) (by rw [r3, hd2, r1]; exact hS.r10)
      (by rw [r3, hd2, r1]; exact hS.r12) (by rw [r3]) (by rw [r3]) (by rw [r3]) s2 hc ?_ (E.P.d x).toNat (E.P.v x) S3 0 d3
      rfl rfl (by rw [hS3c, hcst]; exact hW.cst) (by rw [hS3v]; exact hvm1) hrow
      (fun i hi => hrowe i hi) (by omega) hh (by omega) (by omega)
      ⟨d3.regs.rax, d3.regs.rdx, by rw [r3, ersi, ercx]⟩ rfl rfl (by rw [m3]; exact himg2)
    rintro d4 ⟨a4, b4, c4, e4, hd4⟩ hz4 hdf4 himg4
    exact fin d4 ⟨a4, b4, c4, e4, hd4⟩ hz4 hdf4 himg4

end

end NautyVerified.Hybrid.SgAsm
