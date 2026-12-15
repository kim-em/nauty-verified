import PuBlocks
import PuState

/-!
# The loop of `nv_put_core`

`loop_num`: from `.Lnum` (17) after `k` numbers and `len` bytes of text (`Lr`), the buffer
holding the model's bytes, the routine reaches `.Ldone` (48) in the state of the model's
`loop` (at most `f` more rounds, `j + k + f = n`). Each round is the blocks `blk_load`
(range check), `blk_arith`, `blk_lea`, `blk_tz`, `blk_shift`, `blk_st` (the 8-byte store,
the model's `put` of `word x`), `blk_adv`, then the limit exit `blk_lim` and the loop test
`blk_more`.
-/

namespace NautyVerified.Hybrid.PuAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.PutCore

set_option linter.deprecated false

/-! ## The model's round -/

/-- The state after converting the next number. -/
def next (P : Par) (s : St) : St :=
  ⟨s.k + 1, s.len + (text (P.a (P.j + s.k)).toNat).length, put s.buf s.len (word (P.a (P.j + s.k)).toNat)⟩

theorem loop_stop (P : Par) (f : Nat) (s : St) (hs : ¬ Small (P.a (P.j + s.k))) : loop P (f + 1) s = s := by
  simp [loop, hs]

theorem loop_next (P : Par) (f : Nat) (s : St) (hs : Small (P.a (P.j + s.k))) :
    loop P (f + 1) s =
      if limit < P.pos + (next P s).len ∨ P.n ≤ P.j + (next P s).k then next P s else loop P f (next P s) := by
  rw [loop]
  dsimp only
  rw [if_neg (fun h' => h' hs)]
  rfl

/-! ## Addresses -/

theorem r10_eq (B : BitVec 64) (pos : Nat) (h : pos ≤ 32744) :
    B + (32744#64 - BitVec.ofNat 64 pos) = B + BitVec.ofNat 64 (32744 - pos) := by
  rw [show 32744#64 - BitVec.ofNat 64 pos = BitVec.ofNat 64 (32744 - pos) from ?_]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  omega

theorem addr_step (A : BitVec 64) (i : Nat) :
    A + BitVec.ofNat 64 (4 * i) + 4#64 = A + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc, show (4#64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 2

theorem addr_len (B : BitVec 64) (l L : Nat) :
    B + BitVec.ofNat 64 l + BitVec.ofNat 64 L = B + BitVec.ofNat 64 (l + L) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem adv_r8 (B : BitVec 64) (l z : Nat) (hz : z ≤ 3) :
    5#64 + (B + BitVec.ofNat 64 l - BitVec.ofNat 64 z) = B + BitVec.ofNat 64 (l + (5 - z)) := by
  rw [← addr_len]
  have : BitVec.ofNat 64 (5 - z) = 5#64 - BitVec.ofNat 64 z := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega), show (5#64).toNat = 5 from rfl]
    omega
  rw [this]
  bv_omega

/-- `Lr` after a block writing only `rax, rcx, r8, r9`. -/
theorem Lr.of_regs {E : Ctx} {k len k' len' : Nat} {d d' : MachineData} (h : Lr E k len d)
    {a c e f : UInt64} (hr : d'.regs = { d.regs with rax := a, rcx := c, r8 := e, r9 := f })
    (hz : d'.zmms = d.zmms) (hdf : d'.df = d.df) (he : e.toBitVec = E.B + BitVec.ofNat 64 len')
    (hf : f.toBitVec = E.A + BitVec.ofNat 64 (4 * (E.P.j + k'))) : Lr E k' len' d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  constructor <;> simp only [hr, hz, hdf] <;> assumption

variable [Kraken.WellFormedLayout pu]

set_option maxHeartbeats 4000000 in
/-- From `.Lnum` (17): the rest of the loop. -/
theorem loop_num {E : Ctx} (h : E.Ok) (Q : MachineState → Prop) :
    ∀ (f : Nat) (st : St) (d : MachineData),
      E.P.j + st.k + f = E.P.n → E.P.j + st.k < E.P.n → E.P.pos + st.len ≤ limit → st.buf.length = cap →
      Lr E st.k st.len d → E.Img (bufOf st.buf) d.dmem →
      (∀ d', Lr E (loop E.P f st).k (loop E.P f st).len d' →
        E.P.j + (loop E.P f st).k ≤ E.P.n → E.P.pos + (loop E.P f st).len ≤ limit + 5 →
        E.Img (bufOf (loop E.P f st).buf) d'.dmem → At 48 d' Q) →
      At 17 d Q := by
  have hn := h.n_lt
  have hpl := h.pos_le
  intro f
  induction f with
  | zero => intro st d hf hk; omega
  | succ f ih =>
    intro st d hf hk hp hb hL hI hK
    have hvr := h.ar (E.P.j + st.k) hk
    generalize hv : E.P.a (E.P.j + st.k) = v at hvr
    refine At.seq (blk_load d _ (BitVec.ofInt 32 v) hL.r9 (by rw [← hv]; exact h.load_a hI _ hk)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [sext_int v hvr] at hr1 ⊢
    have hL1 : Lr E st.k st.len d1 :=
      hL.of_regs (c := d.regs.rcx) (e := d.regs.r8) (f := d.regs.r9) hr1 hz1 hdf1 hL.r8 hL.r9
    have hI1 : E.Img (bufOf st.buf) d1.dmem := by rw [hm1]; exact hI
    by_cases hs : Small v
    rotate_left
    · -- out of range: back to C with the current state
      rw [if_pos ((big_iff v hvr).mpr hs)]
      rw [← hv] at hs
      rw [loop_stop _ _ _ hs] at hK
      exact hK d1 hL1 (by omega) (by omega) hI1
    rw [if_neg (fun e => (big_iff v hvr).mp e hs)]
    have hx : v.toNat ≤ 9999 := by unfold Small at hs; omega
    generalize hxd : v.toNat = x at hx
    have hrax1 : d1.regs.rax.toBitVec = BitVec.ofNat 64 x := by
      rw [hr1, ← hxd]; exact ofInt_small v hs
    -- the arithmetic
    refine At.seq (blk_arith d1 x hx hrax1 hL1.rdx hL1.r11 hL1.rbx hL1.r12) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine At.seq (blk_lea d2 (BitVec.ofNat 64 (dN x)) (by rw [hr2])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    refine At.seq (blk_tz d3) ?_
    intro d4 hr4 hz4 hm4 hdf4
    refine At.seq (blk_shift d4 _ (BitVec.ofNat 64 (dN x)) 43758137392#64 (zN x) (zN_le x)
      (by simp only [hr4, hr3] <;> rfl) (z8_eq x hx) (by simp only [hr4, hr3, hr2])
      (by simp only [hr4, hr3, hr2]; exact hL1.r13)) ?_
    intro d5 hr5 hz5 hm5 hdf5
    have hv5 : d5.regs.rax.toBitVec = BitVec.ofNat 64 (vN x) := by
      simp only [hr5]
      rw [BitVec.add_comm, show (43758137392#64) = BitVec.ofNat 64 ascii from rfl, v_eq x hx _ rfl]
    have hI5 : E.Img (bufOf st.buf) d5.dmem := by rw [hm5, hm4, hm3, hm2]; exact hI1
    have h85 : d5.regs.r8.toBitVec = E.B + BitVec.ofNat 64 st.len := by
      simp only [hr5, hr4, hr3, hr2]; exact hL1.r8
    -- the store
    refine At.seq (blk_st d5 _ _ h85 hv5 (by rw [h85]; exact h.mapped_buf hI5 st.len (by unfold limit cap at *; omega))) ?_
    intro d6 hr6 hz6 hm6 hdf6
    have hI6 : E.Img (bufOf (put st.buf st.len (word x))) d6.dmem := by
      have := h.store_buf hI5 st.len (by unfold limit cap at *; omega) (BitVec.ofNat 64 (vN x)).toInt
      rw [bufOf_put _ _ _ hx (by rw [hb]; unfold limit cap at *; omega)] at this
      rw [hm6]; exact this
    refine At.seq (blk_adv d6 _ (E.A + BitVec.ofNat 64 (4 * (E.P.j + st.k))) (zN x) (zN_le x)
      (by rw [hr6] <;> exact h85) (by simp only [hr6, hr5]) (by simp only [hr6, hr5, hr4, hr3, hr2]; exact hL1.r9)) ?_
    intro d7 hr7 hz7 hm7 hdf7
    -- the next state
    have hnx : next E.P st = ⟨st.k + 1, st.len + (5 - zN x), put st.buf st.len (word x)⟩ := by
      unfold next; rw [hv, hxd, text_length]
    have hL7 : Lr E (st.k + 1) (st.len + (5 - zN x)) d7 := by
      have e : d7.regs = { d1.regs with rax := d7.regs.rax, rcx := d7.regs.rcx, r8 := d7.regs.r8, r9 := d7.regs.r9 } := by
        rw [hr7, hr6, hr5, hr4, hr3, hr2]
      refine hL1.of_regs e (by rw [hz7, hz6, hz5, hz4, hz3, hz2]) (by rw [hdf7, hdf6, hdf5, hdf4, hdf3, hdf2]) ?_ ?_
      · simp only [hr7, h85]; exact adv_r8 _ _ _ (zN_le x)
      · simp only [hr7, UInt64.toBitVec_ofBitVec]; rw [BitVec.add_comm, addr_step, Nat.add_assoc]
    have hI7 : E.Img (bufOf (put st.buf st.len (word x))) d7.dmem := by rw [hm7]; exact hI6
    have hz3 := zN_le x
    rw [← hv] at hs
    rw [loop_next _ _ _ hs, hnx] at hK
    -- the limit exit
    refine At.seq (blk_lim d7 E.B (32744 - E.P.pos) (st.len + (5 - zN x)) (by omega) (by unfold limit cap at *; omega)
      (by rw [hL7.r10, r10_eq _ _ (by unfold limit cap at hpl; omega)]) hL7.r8) ?_
    intro d8 hr8 hz8 hm8 hdf8
    have hL8 : Lr E (st.k + 1) (st.len + (5 - zN x)) d8 :=
      hL7.of_regs (a := d7.regs.rax) (c := d7.regs.rcx) (e := d7.regs.r8) (f := d7.regs.r9) hr8 hz8 hdf8
        hL7.r8 hL7.r9
    have hI8 : E.Img (bufOf (put st.buf st.len (word x))) d8.dmem := by rw [hm8]; exact hI7
    have hlen : (put st.buf st.len (word x)).length = cap := by
      rw [put_length _ _ _ (by rw [word_length x hx, hb]; unfold limit cap at *; omega), hb]
    by_cases hlim : 32744 - E.P.pos < st.len + (5 - zN x)
    · rw [if_pos hlim]
      have c : limit < E.P.pos + (st.len + (5 - zN x)) ∨ E.P.n ≤ E.P.j + (st.k + 1) := by
        left; unfold limit cap; omega
      simp only [if_pos c] at hK ⊢
      exact hK d8 hL8 (by omega) (by unfold limit cap at *; omega) hI8
    rw [if_neg hlim]
    -- the loop test
    refine At.seq (blk_more d8 E.A (4 * (E.P.j + (st.k + 1))) (4 * E.P.n) (by omega) (by omega) hL8.r9 hL8.rsi) ?_
    intro d9 hr9 hz9 hm9 hdf9
    have hL9 : Lr E (st.k + 1) (st.len + (5 - zN x)) d9 :=
      hL8.of_regs (a := d8.regs.rax) (c := d8.regs.rcx) (e := d8.regs.r8) (f := d8.regs.r9) hr9 hz9 hdf9
        hL8.r8 hL8.r9
    have hI9 : E.Img (bufOf (put st.buf st.len (word x))) d9.dmem := by rw [hm9]; exact hI8
    by_cases hend : E.P.j + (st.k + 1) = E.P.n
    · rw [if_pos (by omega)]
      have c : limit < E.P.pos + (st.len + (5 - zN x)) ∨ E.P.n ≤ E.P.j + (st.k + 1) := Or.inr (by omega)
      simp only [if_pos c] at hK ⊢
      exact hK d9 hL9 (by omega) (by unfold limit cap at *; omega) hI9
    · rw [if_neg (by omega)]
      have c : ¬ (limit < E.P.pos + (st.len + (5 - zN x)) ∨ E.P.n ≤ E.P.j + (st.k + 1)) := by
        unfold limit cap at *; omega
      simp only [if_neg c] at hK ⊢
      exact ih ⟨st.k + 1, st.len + (5 - zN x), put st.buf st.len (word x)⟩ d9 (by simp only; omega)
        (by simp only; omega) (by simp only; unfold limit cap at *; omega) hlen hL9 hI9 hK

end NautyVerified.Hybrid.PuAsm
