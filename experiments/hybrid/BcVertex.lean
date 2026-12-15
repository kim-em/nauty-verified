import BcVModel
import BcBlocksV
import BcQ

/-!
# The vertex scan of `bestcell_core`

For a multiword window the routine may test each row `v1 < v2` against the cell `lab[s .. e]`
directly (`.Lvv1`, 301): `d = 1` iff some `lab[j]`, `s < j ≤ e`, has a membership in the row
different from `lab[s]`'s. `loop_vout`/`loop_vin` are the scans of `lab[s + 1 .. e]` for an
element in/out of the row (when `lab[s]` is out/in), `step_vv1` one row, `loop_vv1` the row loop
to `.Lwdone`'s jump (336). The test is any `T` with `T j ↔ ∃ t ∈ (s, e], memb ≠ memb s` (the
model's window test, by `winT_vertex`).
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd bit)

set_option linter.deprecated false

/-- The vertex scan's registers at `.Lvv1`: `r11 = k = v1 - v2`, `r15 = c2`, the scratch `rax`,
    `rdx`, `rcx`, `r9`. -/
def vR (r1 : Reg64s) (v1 v2 c : Nat) (x y u w : UInt64) : Reg64s :=
  { r1 with
      rax := x, rdx := y, rcx := u, r9 := w, r11 := .ofBitVec (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2),
      r15 := .ofBitVec ((BitVec.ofNat 32 c).setWidth 64) }

/-- The sign of `w << SETBT(a)` is `ISELEMENT`. -/
theorem msb_shl_memb (w : BitVec 64) (a : Nat) : (w <<< (a % 64)).msb = w.getLsbD (63 - a % 64) := by
  have hk : a % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [BitVec.msb_eq_getLsbD_last]
  simp only [BitVec.getLsbD_shiftLeft]
  simp only [show 64 - 1 = 63 from rfl, show (63 < 64) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    decide_true, Bool.true_and]
  have h63 : decide (63 < a % 64) = false := decide_eq_false (by omega)
  rw [h63]; rfl

theorem and_bit_zero (w : BitVec 64) (a : Nat) : (w &&& bit a = 0#64) ↔ w.getLsbD (63 - a % 64) = false := by
  rw [and_bit]
  cases w.getLsbD (63 - a % 64)
  · simp
  · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
    intro e
    have := cpop_bit a
    rw [e] at this
    exact absurd this (by decide)

theorem ea_row (G : BitVec 64) (a b : Nat) :
    G + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) = G + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem ea_rbp (G : BitVec 64) (a b : Nat) :
    G + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 b * 8#64 = G + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [← ea_row]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]
  omega

variable [Kraken.WellFormedLayout bc]

/-- The scan `.Lvout` (308) of `lab[jj .. e]` for an element in the row `rr` (`lab[s]` is not). -/
theorem loop_vout {E : Ctx} (h : E.Ok) (hD : Dom E.P) (s e : Nat) (hen : e < E.P.n)
    (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (r2 : Reg64s) (rr : Nat) (hrr : rr < E.P.n)
    (hrax : r2.rax.toBitVec = E.g + BitVec.ofNat 64 (8 * (rr * E.P.m)))
    (hrsi : r2.rsi.toBitVec = E.lab + BitVec.ofNat 64 (4 * (e + 1)))
    (mem : DataMem) (stI : St) (himg : E.Img stI mem)
    (cF : ∀ (d : MachineData) (y u w : UInt64), d.regs = { r2 with rdx := y, rcx := u, r9 := w } → d.zmms = z →
      d.df = df → d.dmem = mem → (∃ t, s < t ∧ t ≤ e ∧ memb (row E.P rr) (E.P.lab t).toNat = true) → At 330 d Q)
    (cN : ∀ (d : MachineData) (y u w : UInt64), d.regs = { r2 with rdx := y, rcx := u, r9 := w } → d.zmms = z →
      d.df = df → d.dmem = mem → (∀ t, s < t → t ≤ e → memb (row E.P rr) (E.P.lab t).toNat = false) →
      At 333 d Q) :
    ∀ k jj (d : MachineData) (y u : UInt64), jj + k = e → s < jj →
      (∀ t, s < t → t < jj → memb (row E.P rr) (E.P.lab t).toNat = false) →
      d.regs = { r2 with rdx := y, rcx := u, r9 := .ofBitVec (BitVec.ofNat 64 jj - BitVec.ofNat 64 (e + 1)) } →
      d.zmms = z → d.df = df → d.dmem = mem → At 308 d Q := by
  have hn := h.n_lt
  have hm := h.m_lt'
  intro k
  induction k with
  | zero | succ k ih =>
    intro jj d y u hk hs hpre hd hz hdf hmem
    have hjn : jj < E.P.n := by omega
    obtain ⟨l0, l1⟩ := hD.lab jj hjn
    have hl := h.load_lab himg jj hjn
    rw [ofInt_eq_ofNat32 _ l0, ← addr_k0 E.lab jj (e + 1)] at hl
    generalize hx : (E.P.lab jj).toNat = x at hl l1
    have hxw : x / 64 < E.P.m := by have := h.n_le; omega
    have hw := h.load_g himg (rr * E.P.m + x / 64) (rowm_lt h hrr hxw)
    rw [← ea_row] at hw
    rw [← hmem] at hl hw
    refine At.seq (blk_voutA d (E.lab + BitVec.ofNat 64 (4 * (e + 1)))
      (BitVec.ofNat 64 jj - BitVec.ofNat 64 (e + 1)) (E.g + BitVec.ofNat 64 (8 * (rr * E.P.m)))
      (E.P.g (rr * E.P.m + x / 64)) x (by omega) (by rw [hd]; exact hrsi) (by rw [hd]) (by rw [hd]; exact hrax)
      hl hw) ?_
    intro d1 hr1 hz1 hm1 hdf1
    refine At.seq (blk_vouts d1 _ (by rw [hr1])) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hmb : (E.P.g (rr * E.P.m + x / 64) <<< (x % 64)).msb = memb (row E.P rr) x := by
      rw [msb_shl_memb]; rfl
    rw [hmb]
    cases hb : memb (row E.P rr) x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine At.seq (blk_voutn d2 _ (by rw [hr2, hr1, hd])) ?_
      intro d3 hr3 hz3 hm3 hdf3
      rw [k_add1] at hr3 ⊢
      simp only [k_zero (jj + 1) (e + 1) (by omega) (by omega)]
      have hpre2 : ∀ t, s < t → t < jj + 1 → memb (row E.P rr) (E.P.lab t).toNat = false := by
        intro t t1 t2
        by_cases et : t = jj
        · subst et; rw [hx]; exact hb
        · exact hpre t t1 (by omega)
      first
      | (rw [if_pos (by omega)]
         refine At.seq (blk_j318 d3) ?_
         intro d4 hr4 hz4 hm4 hdf4
         refine cN d4 _ _ _ (by rw [hr4, hr3, hr2, hr1, hd]) (by rw [hz4, hz3, hz2, hz1, hz])
           (by rw [hdf4, hdf3, hdf2, hdf1, hdf]) (by rw [hm4, hm3, hm2, hm1, hmem]) ?_
         intro t t1 t2
         exact hpre2 t t1 (by omega))
      | (rw [if_neg (by omega)]
         exact ih (jj + 1) d3 _ _ (by omega) (by omega) hpre2
           (by rw [hr3, hr2, hr1, hd]) (by rw [hz3, hz2, hz1, hz]) (by rw [hdf3, hdf2, hdf1, hdf])
           (by rw [hm3, hm2, hm1, hmem]))
    · simp only [↓reduceIte]
      exact cF d2 _ _ _ (by rw [hr2, hr1, hd]) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf])
        (by rw [hm2, hm1, hmem]) ⟨jj, hs, by omega, by rw [hx]; exact hb⟩

/-- The scan `.Lvin` (319) of `lab[jj .. e]` for an element out of the row `rr` (`lab[s]` is in). -/
theorem loop_vin {E : Ctx} (h : E.Ok) (hD : Dom E.P) (s e : Nat) (hen : e < E.P.n)
    (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (r2 : Reg64s) (rr : Nat) (hrr : rr < E.P.n)
    (hrax : r2.rax.toBitVec = E.g + BitVec.ofNat 64 (8 * (rr * E.P.m)))
    (hrsi : r2.rsi.toBitVec = E.lab + BitVec.ofNat 64 (4 * (e + 1)))
    (mem : DataMem) (stI : St) (himg : E.Img stI mem)
    (cF : ∀ (d : MachineData) (y u w : UInt64), d.regs = { r2 with rdx := y, rcx := u, r9 := w } → d.zmms = z →
      d.df = df → d.dmem = mem → (∃ t, s < t ∧ t ≤ e ∧ memb (row E.P rr) (E.P.lab t).toNat = false) → At 330 d Q)
    (cN : ∀ (d : MachineData) (y u w : UInt64), d.regs = { r2 with rdx := y, rcx := u, r9 := w } → d.zmms = z →
      d.df = df → d.dmem = mem → (∀ t, s < t → t ≤ e → memb (row E.P rr) (E.P.lab t).toNat = true) →
      At 333 d Q) :
    ∀ k jj (d : MachineData) (y u : UInt64), jj + k = e → s < jj →
      (∀ t, s < t → t < jj → memb (row E.P rr) (E.P.lab t).toNat = true) →
      d.regs = { r2 with rdx := y, rcx := u, r9 := .ofBitVec (BitVec.ofNat 64 jj - BitVec.ofNat 64 (e + 1)) } →
      d.zmms = z → d.df = df → d.dmem = mem → At 319 d Q := by
  have hn := h.n_lt
  have hm := h.m_lt'
  intro k
  induction k with
  | zero | succ k ih =>
    intro jj d y u hk hs hpre hd hz hdf hmem
    have hjn : jj < E.P.n := by omega
    obtain ⟨l0, l1⟩ := hD.lab jj hjn
    have hl := h.load_lab himg jj hjn
    rw [ofInt_eq_ofNat32 _ l0, ← addr_k0 E.lab jj (e + 1)] at hl
    generalize hx : (E.P.lab jj).toNat = x at hl l1
    have hxw : x / 64 < E.P.m := by have := h.n_le; omega
    have hw := h.load_g himg (rr * E.P.m + x / 64) (rowm_lt h hrr hxw)
    rw [← ea_row] at hw
    rw [← hmem] at hl hw
    refine At.seq (blk_vinA d (E.lab + BitVec.ofNat 64 (4 * (e + 1)))
      (BitVec.ofNat 64 jj - BitVec.ofNat 64 (e + 1)) (E.g + BitVec.ofNat 64 (8 * (rr * E.P.m)))
      (E.P.g (rr * E.P.m + x / 64)) x (by omega) (by rw [hd]; exact hrsi) (by rw [hd]) (by rw [hd]; exact hrax)
      hl hw) ?_
    intro d1 hr1 hz1 hm1 hdf1
    refine At.seq (blk_vins d1 _ (by rw [hr1])) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hmb : (E.P.g (rr * E.P.m + x / 64) <<< (x % 64)).msb = memb (row E.P rr) x := by
      rw [msb_shl_memb]; rfl
    rw [hmb]
    cases hb : memb (row E.P rr) x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact cF d2 _ _ _ (by rw [hr2, hr1, hd]) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf])
        (by rw [hm2, hm1, hmem]) ⟨jj, hs, by omega, by rw [hx]; exact hb⟩
    · simp only [↓reduceIte]
      refine At.seq (blk_vinn d2 _ (by rw [hr2, hr1, hd])) ?_
      intro d3 hr3 hz3 hm3 hdf3
      rw [k_add1] at hr3 ⊢
      simp only [k_zero (jj + 1) (e + 1) (by omega) (by omega)]
      have hpre2 : ∀ t, s < t → t < jj + 1 → memb (row E.P rr) (E.P.lab t).toNat = true := by
        intro t t1 t2
        by_cases et : t = jj
        · subst et; rw [hx]; exact hb
        · exact hpre t t1 (by omega)
      first
      | (rw [if_pos (by omega)]
         refine At.seq (blk_j329 d3) ?_
         intro d4 hr4 hz4 hm4 hdf4
         refine cN d4 _ _ _ (by rw [hr4, hr3, hr2, hr1, hd]) (by rw [hz4, hz3, hz2, hz1, hz])
           (by rw [hdf4, hdf3, hdf2, hdf1, hdf]) (by rw [hm4, hm3, hm2, hm1, hmem]) ?_
         intro t t1 t2
         exact hpre2 t t1 (by omega))
      | (rw [if_neg (by omega)]
         exact ih (jj + 1) d3 _ _ (by omega) (by omega) hpre2
           (by rw [hr3, hr2, hr1, hd]) (by rw [hz3, hz2, hz1, hz]) (by rw [hdf3, hdf2, hdf1, hdf])
           (by rw [hm3, hm2, hm1, hmem]))

section vertex
variable {E : Ctx} (h : E.Ok) (hD : Dom E.P) (nnt v2 : Nat) (st : St) (T : Nat → Bool) (s e : Nat) (r1 : Reg64s)
  (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
  (hv2 : v2 < 2 ^ 31) (hnnt : 2 * nnt ≤ E.P.n) (hv2n : v2 < nnt) (hc : Cached E.P nnt st.workperm)
  (hse : s < e) (hen : e < E.P.n)
  (hT : ∀ j, T j = true ↔ ∃ t, s < t ∧ t ≤ e ∧ memb (row E.P (st.workperm (nnt + j)).toNat) (E.P.lab t).toNat ≠
    memb (row E.P (st.workperm (nnt + j)).toNat) (E.P.lab s).toNat)
  (hr10 : r1.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)))
  (hr14 : r1.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2))
  (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m) (hr13 : r1.r13.toBitVec = E.g)
  (hrsi : r1.rsi.toBitVec = E.lab + BitVec.ofNat 64 (4 * (e + 1)))
  (hrbx : r1.rbx.toBitVec = BitVec.ofNat 64 (s + 1) - BitVec.ofNat 64 (e + 1))
  (hrbp : r1.rbp.toBitVec = BitVec.ofNat 64 ((E.P.lab s).toNat / 64))
  (hrdi : r1.rdi.toBitVec = bit (E.P.lab s).toNat)
include h hD hv2 hnnt hv2n hc hse hen hT hr10 hr14 hr12 hr13 hrsi hrbx hrbp hrdi

/-- One `.Lvv1` row (301-335) at `v1 < v2`. -/
theorem step_vv1 (v1 : Nat) (hv1 : v1 < v2) (d : MachineData) (x y u w : UInt64)
    (hd : d.regs = vR r1 v1 v2 (cntT T 0 v1) x y u w) (hz : d.zmms = z) (hdf : d.df = df)
    (himg : E.Img { st with bucket := addT T st.bucket 0 v1 } d.dmem)
    (cont : ∀ (d' : MachineData) (x' y' u' w' : UInt64),
      d'.regs = vR r1 (v1 + 1) v2 (cntT T 0 (v1 + 1)) x' y' u' w' → d'.zmms = z → d'.df = df →
      E.Img { st with bucket := addT T st.bucket 0 (v1 + 1) } d'.dmem →
      At (if v1 + 1 = v2 then 336 else 301) d' Q) : At 301 d Q := by
  have hn := h.n_lt
  have hm := h.m_lt'
  obtain ⟨c0, c1⟩ := hc v1 (by omega)
  have hTv := hT v1
  generalize hr : (st.workperm (nnt + v1)).toNat = r at hTv c1
  have hrn : r < E.P.n := by omega
  have hx := h.load_wp himg (nnt + v1) (by omega)
  rw [ofInt_eq_ofNat32 _ c0, hr, ← addr_k E.wp nnt v1 v2, ← hr10] at hx
  obtain ⟨l0, l1⟩ := hD.lab s (by omega)
  generalize hx0 : (E.P.lab s).toNat = x0 at hTv hrbp hrdi l1
  have hxw : x0 / 64 < E.P.m := by have := h.n_le; omega
  have hg := h.load_g himg (r * E.P.m + x0 / 64) (rowm_lt h hrn hxw)
  rw [← ea_rbp] at hg
  refine At.seq (blk_vv1 d r1.r10.toBitVec (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2) E.g
    (BitVec.ofNat 64 (s + 1) - BitVec.ofNat 64 (e + 1)) (BitVec.ofNat 64 (x0 / 64)) (bit x0)
    (E.P.g (r * E.P.m + x0 / 64)) r E.P.m (by omega) (by omega) (by rw [hd]; rfl) (by rw [hd]; rfl)
    (by rw [hd]; exact hr13) (by rw [hd]; exact hrbx) (by rw [hd]; exact hrbp) (by rw [hd]; exact hrdi)
    (by rw [hd]; exact hr12) hx hg) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have himg1 : E.Img { st with bucket := addT T st.bucket 0 v1 } d1.dmem := by rw [hm1]; exact himg
  -- the row's base registers, with the count `c`
  let r2 : Nat → Reg64s := fun c => vR r1 v1 v2 c (.ofBitVec (E.g + BitVec.ofNat 64 (8 * (r * E.P.m)))) y u w
  have hd1 : d1.regs =
      { r2 (cntT T 0 v1) with
          rdx := y, rcx := u, r9 := .ofBitVec (BitVec.ofNat 64 (s + 1) - BitVec.ofNat 64 (e + 1)) } := by
    rw [hr1, hd]; rfl
  -- `.Lvn` to the next row
  have tail : ∀ (d2 : MachineData) (y2 u2 w2 : UInt64),
      d2.regs = { r2 (cntT T 0 (v1 + 1)) with rdx := y2, rcx := u2, r9 := w2 } →
      d2.zmms = z → d2.df = df → E.Img { st with bucket := addT T st.bucket 0 (v1 + 1) } d2.dmem →
      At 333 d2 Q := by
    intro d2 y2 u2 w2 hd2 hz2 hdf2 himg2
    refine At.seq (blk_vn d2 (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2) (by rw [hd2]; rfl)) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [k_add1] at hr3 ⊢
    simp only [k_zero (v1 + 1) v2 (by omega) (by omega)]
    exact cont d3 _ _ _ _ (by rw [hr3, hd2]; rfl) (by rw [hz3, hz2]) (by rw [hdf3, hdf2])
      (by rw [hm3]; exact himg2)
  -- the bump `.Lvd`
  have bump : T v1 = true → ∀ (d2 : MachineData) (y2 u2 w2 : UInt64),
      d2.regs = { r2 (cntT T 0 v1) with rdx := y2, rcx := u2, r9 := w2 } → d2.zmms = z → d2.df = df →
      d2.dmem = d1.dmem → At 330 d2 Q := by
    intro hTt d2 y2 u2 w2 hd2 hz2 hdf2 hm2
    have himg2 : E.Img { st with bucket := addT T st.bucket 0 v1 } d2.dmem := by rw [hm2]; exact himg1
    have hy := h.load_bk himg2 v1 (by omega)
    rw [← addr_k0 E.bk v1 v2, ← hr14] at hy
    refine At.seq (blk_vd d2 _ _ _ (by rw [hd2]; rfl) (by rw [hd2]; rfl) hy) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have hst := h.store_bk himg2 v1 (by omega) (addT T st.bucket 0 v1 v1 + 1)
    rw [← ofInt_inc, ← addr_k0 E.bk v1 v2, ← hr14] at hst
    have e1 := addT_succ_true T st.bucket 0 v1 (by simpa using hTt)
    simp only [Nat.zero_add] at e1
    refine tail d3 y2 u2 w2 ?_ (by rw [hz3, hz2]) (by rw [hdf3, hdf2]) (by rw [e1, hm3]; exact hst)
    rw [hr3, hd2]
    simp only [r2, vR, UInt64.toBitVec_ofBitVec]
    rw [r15_inc]
    have : cntT T 0 (v1 + 1) = cntT T 0 v1 + 1 := by simp [cntT, hTt]
    rw [this]
  -- a row without a bump
  have skip : T v1 = false → ∀ (d2 : MachineData) (y2 u2 w2 : UInt64),
      d2.regs = { r2 (cntT T 0 v1) with rdx := y2, rcx := u2, r9 := w2 } → d2.zmms = z → d2.df = df →
      d2.dmem = d1.dmem → At 333 d2 Q := by
    intro hTf d2 y2 u2 w2 hd2 hz2 hdf2 hm2
    have hcn : cntT T 0 (v1 + 1) = cntT T 0 v1 := by simp [cntT, hTf]
    have ha := addT_succ_false T st.bucket 0 v1 (by simpa using hTf)
    try simp only [Nat.zero_add] at ha
    exact tail d2 y2 u2 w2 (by rw [hd2, hcn]) hz2 hdf2 (by rw [ha, hm2]; exact himg1)
  by_cases hb : memb (row E.P r) x0 = false
  · rw [if_pos ((and_bit_zero (E.P.g (r * E.P.m + x0 / 64)) x0).mpr hb)]
    refine loop_vout h hD s e hen z df Q (r2 (cntT T 0 v1)) r hrn rfl (by exact hrsi) d1.dmem _ himg1 ?_ ?_
      (e - (s + 1)) (s + 1) d1 y u (by omega) (by omega) (fun t t1 t2 => absurd t2 (by omega)) hd1
      (by rw [hz1, hz]) (by rw [hdf1, hdf]) rfl
    · intro d2 y2 u2 w2 hd2 hz2 hdf2 hm2 ⟨t, t1, t2, t3⟩
      exact bump (hTv.mpr ⟨t, t1, t2, by rw [t3, hb]; decide⟩) d2 y2 u2 w2 hd2 hz2 hdf2 hm2
    · intro d2 y2 u2 w2 hd2 hz2 hdf2 hm2 H
      refine skip ?_ d2 y2 u2 w2 hd2 hz2 hdf2 hm2
      cases hq : T v1
      · rfl
      · obtain ⟨t, t1, t2, t3⟩ := hTv.mp hq
        exact absurd (by rw [H t t1 t2, hb]) t3
  · have hb' : memb (row E.P r) x0 = true := by simpa using hb
    rw [if_neg (fun e' => hb ((and_bit_zero (E.P.g (r * E.P.m + x0 / 64)) x0).mp e'))]
    refine loop_vin h hD s e hen z df Q (r2 (cntT T 0 v1)) r hrn rfl (by exact hrsi) d1.dmem _ himg1 ?_ ?_
      (e - (s + 1)) (s + 1) d1 y u (by omega) (by omega) (fun t t1 t2 => absurd t2 (by omega)) hd1
      (by rw [hz1, hz]) (by rw [hdf1, hdf]) rfl
    · intro d2 y2 u2 w2 hd2 hz2 hdf2 hm2 ⟨t, t1, t2, t3⟩
      exact bump (hTv.mpr ⟨t, t1, t2, by rw [t3, hb']; decide⟩) d2 y2 u2 w2 hd2 hz2 hdf2 hm2
    · intro d2 y2 u2 w2 hd2 hz2 hdf2 hm2 H
      refine skip ?_ d2 y2 u2 w2 hd2 hz2 hdf2 hm2
      cases hq : T v1
      · rfl
      · obtain ⟨t, t1, t2, t3⟩ := hTv.mp hq
        exact absurd (by rw [H t t1 t2, hb']) t3

/-- `.Lvv1` (301) from `v1`, to `.Lwdone`'s jump (336). -/
theorem loop_vv1
    (cont : ∀ (d : MachineData) (x y u w : UInt64),
      d.regs = vR r1 v2 v2 (cntT T 0 v2) x y u w → d.zmms = z → d.df = df →
      E.Img { st with bucket := addT T st.bucket 0 v2 } d.dmem → At 336 d Q) :
    ∀ k v1 (d : MachineData) (x y u w : UInt64), v1 + k + 1 = v2 →
      d.regs = vR r1 v1 v2 (cntT T 0 v1) x y u w → d.zmms = z → d.df = df →
      E.Img { st with bucket := addT T st.bucket 0 v1 } d.dmem → At 301 d Q := by
  intro k
  induction k with
  | zero =>
    intro v1 d x y u w hk hd hz hdf himg
    refine step_vv1 h hD nnt v2 st T s e r1 z df Q hv2 hnnt hv2n hc hse hen hT hr10 hr14 hr12 hr13 hrsi hrbx
      hrbp hrdi v1 (by omega) d x y u w hd hz hdf himg ?_
    intro d' x' y' u' w' hd' hz' hdf' himg'
    rw [if_pos (by omega)]
    have e : v1 + 1 = v2 := by omega
    rw [e] at hd' himg'
    exact cont d' x' y' u' w' hd' hz' hdf' himg'
  | succ k ih =>
    intro v1 d x y u w hk hd hz hdf himg
    refine step_vv1 h hD nnt v2 st T s e r1 z df Q hv2 hnnt hv2n hc hse hen hT hr10 hr14 hr12 hr13 hrsi hrbx
      hrbp hrdi v1 (by omega) d x y u w hd hz hdf himg ?_
    intro d' x' y' u' w' hd' hz' hdf' himg'
    rw [if_neg (by omega)]
    exact ih (v1 + 1) d' x' y' u' w' (by omega) hd' hz' hdf' himg'

end vertex

end NautyVerified.Hybrid.BcAsm
