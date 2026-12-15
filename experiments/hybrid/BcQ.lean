import BcPair
import BcBlocksQ

/-!
# The branch forms of the pair loops of `bestcell_core`

`.Lq2` (135, two words) and `.Lq1` (189, one word) bump `bucket[v1]` and `c2` only when the
pair test holds, by an out-of-line stub. Each iteration (`qstep2`, `qstep1`) is a body block and,
when the test holds, its stub; it keeps the invariant of `loop_p2`/`loop_p1` (`loopR`, `addT`,
`cntT`), so the adaptive choice between the two forms needs no invariant of its own. The loops
(`loop_q2`, `loop_q1`) peel one iteration when the count `v2` is odd, then run two per round.
The path (`pair_path`) and `bucket[v2] += c2` (`pdone`) follow.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd bit)

set_option linter.deprecated false

/-! ## Arithmetic -/

theorem k_add (v1 v2 c : Nat) :
    BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2 + BitVec.ofNat 64 c = BitVec.ofNat 64 (v1 + c) - BitVec.ofNat 64 v2 := by
  rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_comm (-_)]

theorem addr_ko (W : BitVec 64) (c j o v2 : Nat) (ho : o ≤ j) :
    W + BitVec.ofNat 64 (4 * (c + v2)) + (BitVec.ofNat 64 (j - o) - BitVec.ofNat 64 v2) * 4#64 +
      BitVec.ofNat 64 (4 * o) = W + BitVec.ofNat 64 (4 * (c + j)) := by
  rw [addr_k, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

theorem addr_ko0 (W : BitVec 64) (j o v2 : Nat) (ho : o ≤ j) :
    W + BitVec.ofNat 64 (4 * v2) + (BitVec.ofNat 64 (j - o) - BitVec.ofNat 64 v2) * 4#64 +
      BitVec.ofNat 64 (4 * o) = W + BitVec.ofNat 64 (4 * j) := by
  have := addr_ko W 0 j o v2 ho
  simpa using this

theorem par_neg (v : Nat) (hv : v < 2 ^ 63) :
    ((BitVec.ofNat 64 0 - BitVec.ofNat 64 v) &&& 1#64 = 0#64) ↔ v % 2 = 0 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod] at this
    omega
  · intro e
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod]
    omega

theorem addT_succ_false (T : Nat → Bool) (b : Nat → Int) (lo k : Nat) (hT : T (lo + k) = false) :
    addT T b lo (k + 1) = addT T b lo k := by
  funext j; simp only [addT]
  by_cases e : j = lo + k
  · subst e; simp [hT]
  · by_cases h1 : lo ≤ j ∧ j < lo + (k + 1) ∧ T j = true
    · rw [if_pos h1, if_pos ⟨h1.1, by omega, h1.2.2⟩]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, by omega, h2.2.2⟩)]

theorem addT_succ_true (T : Nat → Bool) (b : Nat → Int) (lo k : Nat) (hT : T (lo + k) = true) :
    addT T b lo (k + 1) = upd (addT T b lo k) (lo + k) (addT T b lo k (lo + k) + 1) := by
  rw [addT_succ, hT]; rfl

theorem r15_inc (c : Nat) :
    ((((BitVec.ofNat 32 c).setWidth 64).setWidth 32 + 1#32).setWidth 64) = (BitVec.ofNat 32 (c + 1)).setWidth 64 := by
  have e : ((BitVec.ofNat 32 c).setWidth 64).setWidth 32 = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, BitVec.ofNat_add]

theorem ofInt_inc (b : Int) : BitVec.ofInt 32 b + 1#32 = BitVec.ofInt 32 (b + 1) := by
  rw [BitVec.ofInt_add]; rfl

/-- `.Lq2`'s test: the 32-bit difference of the two popcounts is zero iff the bits agree. -/
theorem q2_d (wa wb : BitVec 64) (a b : Nat) :
    ((wa &&& bit a).cpop.setWidth 32 - (wb &&& bit b).cpop.setWidth 32 = 0#32) ↔
      (wa.getLsbD (63 - a % 64) ^^ wb.getLsbD (63 - b % 64)) = false := by
  rw [cpop_and_bit, cpop_and_bit]
  cases wa.getLsbD (63 - a % 64) <;> cases wb.getLsbD (63 - b % 64) <;> decide

theorem and1_64 (x : BitVec 64) : (x &&& 1#64 = 0#64) ↔ (x.setWidth 32 &&& 1#32 = 0#32) := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod] at this ⊢
    omega
  · intro e
    have := congrArg BitVec.toNat e
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod] at this ⊢
    omega

/-- `.Lq1`'s test: the low bit of `popcount(w & (NV_BIT(a) ^ NV_BIT(b)))`. -/
theorem q1_d (w : BitVec 64) (a b : Nat) :
    ((w &&& (bit a ^^^ bit b)).cpop &&& 1#64 = 0#64) ↔
      (w.getLsbD (63 - a % 64) ^^ w.getLsbD (63 - b % 64)) = false := by
  rw [and1_64, pair1_d]
  cases (w.getLsbD (63 - a % 64) ^^ w.getLsbD (63 - b % 64)) <;> decide


theorem loopR_rcx (r1 : Reg64s) (j j' v2 c : Nat) (x y : UInt64) :
    { loopR r1 j v2 c x y with rcx := .ofBitVec (BitVec.ofNat 64 j' - BitVec.ofNat 64 v2) } = loopR r1 j' v2 c x y :=
  rfl

theorem loopR_sub0 (r1 : Reg64s) (j v2 c : Nat) (x y : UInt64) : loopR r1 (j - 0) v2 c x y = loopR r1 j v2 c x y := by
  rw [Nat.sub_zero]

theorem k_add1 (j v2 : Nat) : BitVec.ofNat 64 j - BitVec.ofNat 64 v2 + 1 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 v2 :=
  k_add j v2 1

theorem k_add2 (j v2 : Nat) : BitVec.ofNat 64 j - BitVec.ofNat 64 v2 + 2 = BitVec.ofNat 64 (j + 2) - BitVec.ofNat 64 v2 :=
  k_add j v2 2


variable [Kraken.WellFormedLayout bc]

section loops
variable {E : Ctx} (h : E.Ok) (nnt v2 a b : Nat) (st : St) (r1 : Reg64s) (z : RegZmms) (df : Bool)
  (Q : MachineState → Prop)
  (hv2 : v2 < 2 ^ 31) (hnnt : 2 * nnt ≤ E.P.n) (hv2n : v2 < nnt) (hc : Cached E.P nnt st.workperm)
  (ha : a < E.P.n)
  (hr10 : r1.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)))
  (hr14 : r1.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2))
  (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hrsi : r1.rsi.toBitVec = E.g + BitVec.ofNat 64 (8 * (a / 64)))
include h hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi

omit hv2 hc ha hr10 hr12 hrsi in
/-- The stub's effect on the image and the count, when the test holds at `j`. -/
theorem bump_step {T : Nat → Bool} (j o : Nat) (ho : o ≤ j) (hj : j < v2) (hT : T j = true)
    (ad : BitVec 64 → BitVec 64 → BitVec 64) (had : ∀ R K, ad R K = R + K * 4#64 + BitVec.ofNat 64 (4 * o))
    (H N : Nat)
    (stub : ∀ (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32), s.regs.r14.toBitVec = R14 →
      s.regs.rcx.toBitVec = K → Mem.loadInt s.dmem (ad R14 K) 4 = some (y.toNat : Int) →
      At H s (Post N { s.regs with r15 := .ofBitVec ((s.regs.r15.toBitVec.setWidth 32 + 1#32).setWidth 64) }
        s.zmms (Mem.storeInt s.dmem (ad R14 K) 4 (y + 1#32).toInt) s.df))
    (d : MachineData) (x y : UInt64)
    (hd : d.regs = loopR r1 (j - o) v2 (cntT T 0 j) x y) (hz : d.zmms = z) (hdf : d.df = df)
    (himg : E.Img { st with bucket := addT T st.bucket 0 j } d.dmem)
    (cont : ∀ (d' : MachineData),
      d'.regs = loopR r1 (j - o) v2 (cntT T 0 (j + 1)) x y → d'.zmms = z → d'.df = df →
      E.Img { st with bucket := addT T st.bucket 0 (j + 1) } d'.dmem → At N d' Q) : At H d Q := by
  have hn := h.n_lt
  have ea : ad r1.r14.toBitVec (BitVec.ofNat 64 (j - o) - BitVec.ofNat 64 v2) = E.bk + BitVec.ofNat 64 (4 * j) := by
    rw [had, hr14, addr_ko0 _ _ _ _ ho]
  have hy := h.load_bk himg j (by omega)
  rw [← ea] at hy
  refine At.seq (stub d _ _ _ (by rw [hd]; rfl) (by rw [hd]; rfl) hy) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hst := h.store_bk himg j (by omega) (addT T st.bucket 0 j j + 1)
  rw [← ofInt_inc, ← ea] at hst
  have e1 := addT_succ_true T st.bucket 0 j (by simpa using hT)
  simp only [Nat.zero_add] at e1
  refine cont d1 ?_ (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [e1, hm1]; exact hst)
  rw [hr1, hd]
  simp only [loopR, UInt64.toBitVec_ofBitVec]
  rw [r15_inc]
  have : cntT T 0 (j + 1) = cntT T 0 j + 1 := by simp [cntT, hT]
  rw [this]

omit h hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi in
theorem skip_step {T : Nat → Bool} (j : Nat) (hT : T j = false) (cnt : Nat) (o : Nat) (d : MachineData)
    (x y : UInt64) (N : Nat)
    (himg : E.Img { st with bucket := addT T st.bucket 0 j } d.dmem)
    (hd : d.regs = loopR r1 (j - o) v2 cnt x y)
    (cont : d.regs = loopR r1 (j - o) v2 (cntT T 0 (j + 1)) x y →
      E.Img { st with bucket := addT T st.bucket 0 (j + 1) } d.dmem → At N d Q)
    (hcnt : cnt = cntT T 0 j) : At N d Q := by
  refine cont (by rw [hd, hcnt]; simp [cntT, hT]) ?_
  have := addT_succ_false T st.bucket 0 j (by simpa using hT)
  rw [this]; exact himg

/-- One iteration of `.Lq2` at `v1 = j`, read at `k = j - o - v2` plus `o`: the body and, if the
    two bits differ, the stub. -/
theorem qstep2 (hb : b < E.P.n) (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (b / 64)))
    (hrbx : r1.rbx.toBitVec = bit a) (hrbp : r1.rbp.toBitVec = bit b)
    (B H N o : Nat) (ad : BitVec 64 → BitVec 64 → BitVec 64)
    (had : ∀ R K, ad R K = R + K * 4#64 + BitVec.ofNat 64 (4 * o))
    (body : ∀ (s : MachineData) (R10 PA PB MA MB K wa wb : BitVec 64) (r m : Nat), r < 2 ^ 31 → m < 2 ^ 31 →
      s.regs.r10.toBitVec = R10 → s.regs.rcx.toBitVec = K → s.regs.rsi.toBitVec = PA →
      s.regs.r11.toBitVec = PB → s.regs.rbx.toBitVec = MA → s.regs.rbp.toBitVec = MB →
      s.regs.r12.toBitVec = BitVec.ofNat 64 m →
      Mem.loadInt s.dmem (ad R10 K) 4 = some ((BitVec.ofNat 32 r).toNat : Int) →
      Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int) →
      Mem.loadInt s.dmem (PB + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wb.toNat : Int) →
      At B s (Post (if (wa &&& MA).cpop.setWidth 32 - (wb &&& MB).cpop.setWidth 32 = 0#32 then N else H)
        { s.regs with rax := .ofBitVec (wb &&& MB).cpop, rdx := .ofBitVec (wa &&& MA).cpop }
        s.zmms s.dmem s.df))
    (stub : ∀ (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32), s.regs.r14.toBitVec = R14 →
      s.regs.rcx.toBitVec = K → Mem.loadInt s.dmem (ad R14 K) 4 = some (y.toNat : Int) →
      At H s (Post N { s.regs with r15 := .ofBitVec ((s.regs.r15.toBitVec.setWidth 32 + 1#32).setWidth 64) }
        s.zmms (Mem.storeInt s.dmem (ad R14 K) 4 (y + 1#32).toInt) s.df))
    (j : Nat) (ho : o ≤ j) (hj : j < v2) (d : MachineData) (x y : UInt64)
    (hd : d.regs = loopR r1 (j - o) v2 (cntT (pairT E.P nnt a b st.workperm) 0 j) x y) (hz : d.zmms = z)
    (hdf : d.df = df)
    (himg : E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 j } d.dmem)
    (cont : ∀ (d' : MachineData) (x' y' : UInt64),
      d'.regs = loopR r1 (j - o) v2 (cntT (pairT E.P nnt a b st.workperm) 0 (j + 1)) x' y' →
      d'.zmms = z → d'.df = df →
      E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 (j + 1) } d'.dmem → At N d' Q) :
    At B d Q := by
  have hn := h.n_lt
  have hm := h.m_lt'
  obtain ⟨c0, c1⟩ := hc j (by omega)
  generalize hT : pairT E.P nnt a b st.workperm = T at *
  generalize hr : (st.workperm (nnt + j)).toNat = r
  have hrn : r < E.P.n := by omega
  have ea : ad r1.r10.toBitVec (BitVec.ofNat 64 (j - o) - BitVec.ofNat 64 v2) =
      E.wp + BitVec.ofNat 64 (4 * (nnt + j)) := by
    rw [had, hr10, addr_ko _ _ _ _ _ ho]
  have hx := h.load_wp himg (nnt + j) (by omega)
  rw [ofInt_eq_ofNat32 _ c0, hr, ← ea] at hx
  have hwa := h.load_g himg _ (row_word_lt h hrn ha)
  rw [← addr_word, ← hrsi] at hwa
  have hwb := h.load_g himg _ (row_word_lt h hrn hb)
  rw [← addr_word, ← hr11] at hwb
  refine At.seq (body d r1.r10.toBitVec r1.rsi.toBitVec r1.r11.toBitVec (bit a) (bit b)
    (BitVec.ofNat 64 (j - o) - BitVec.ofNat 64 v2) _ _ r E.P.m (by omega) (by omega) (by rw [hd]; rfl)
    (by rw [hd]; rfl) (by rw [hd]; rfl) (by rw [hd]; rfl) (by rw [hd]; exact hrbx) (by rw [hd]; exact hrbp)
    (by rw [hd]; exact hr12) hx hwa hwb) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hdv := q2_d (E.P.g (r * E.P.m + a / 64)) (E.P.g (r * E.P.m + b / 64)) a b
  have hTj : T j = ((E.P.g (r * E.P.m + a / 64)).getLsbD (63 - a % 64) ^^
      (E.P.g (r * E.P.m + b / 64)).getLsbD (63 - b % 64)) := by
    rw [← hT, pairT_eq, hr]; rfl
  rw [← hTj] at hdv
  have hd1 : d1.regs = loopR r1 (j - o) v2 (cntT T 0 j) (.ofBitVec (E.P.g (r * E.P.m + b / 64) &&& bit b).cpop)
      (.ofBitVec (E.P.g (r * E.P.m + a / 64) &&& bit a).cpop) := by
    rw [hr1, hd]; rfl
  cases hTv : T j
  · rw [if_pos (hdv.mpr hTv)]
    exact skip_step v2 st r1 Q j hTv _ o d1 _ _ N
      (by rw [hm1]; exact himg) hd1
      (fun e1 e2 => cont d1 _ _ e1 (by rw [hz1, hz]) (by rw [hdf1, hdf]) e2) rfl
  · rw [if_neg (fun e => by rw [hdv.mp e] at hTv; cases hTv)]
    exact bump_step h nnt v2 st r1 z df Q hnnt hv2n hr14 j o ho hj hTv ad had H N stub
      d1 _ _ hd1 (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1]; exact himg)
      (fun d' e1 e2 e3 e4 => cont d' _ _ e1 e2 e3 e4)

/-- One iteration of `.Lq1` at `v1 = j` (one word, `M = ma ^ mb`). -/
theorem qstep1 (hab : a / 64 = b / 64) (hrbx : r1.rbx.toBitVec = bit a ^^^ bit b)
    (B H N o : Nat) (ad : BitVec 64 → BitVec 64 → BitVec 64)
    (had : ∀ R K, ad R K = R + K * 4#64 + BitVec.ofNat 64 (4 * o))
    (body : ∀ (s : MachineData) (R10 PA MM K wa : BitVec 64) (r m : Nat), r < 2 ^ 31 → m < 2 ^ 31 →
      s.regs.r10.toBitVec = R10 → s.regs.rcx.toBitVec = K → s.regs.rsi.toBitVec = PA →
      s.regs.rbx.toBitVec = MM → s.regs.r12.toBitVec = BitVec.ofNat 64 m →
      Mem.loadInt s.dmem (ad R10 K) 4 = some ((BitVec.ofNat 32 r).toNat : Int) →
      Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int) →
      At B s (Post (if (wa &&& MM).cpop &&& 1#64 = 0#64 then N else H)
        { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (r * m)), rdx := .ofBitVec (wa &&& MM).cpop }
        s.zmms s.dmem s.df))
    (stub : ∀ (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32), s.regs.r14.toBitVec = R14 →
      s.regs.rcx.toBitVec = K → Mem.loadInt s.dmem (ad R14 K) 4 = some (y.toNat : Int) →
      At H s (Post N { s.regs with r15 := .ofBitVec ((s.regs.r15.toBitVec.setWidth 32 + 1#32).setWidth 64) }
        s.zmms (Mem.storeInt s.dmem (ad R14 K) 4 (y + 1#32).toInt) s.df))
    (j : Nat) (ho : o ≤ j) (hj : j < v2) (d : MachineData) (x y : UInt64)
    (hd : d.regs = loopR r1 (j - o) v2 (cntT (pairT E.P nnt a b st.workperm) 0 j) x y) (hz : d.zmms = z)
    (hdf : d.df = df)
    (himg : E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 j } d.dmem)
    (cont : ∀ (d' : MachineData) (x' y' : UInt64),
      d'.regs = loopR r1 (j - o) v2 (cntT (pairT E.P nnt a b st.workperm) 0 (j + 1)) x' y' →
      d'.zmms = z → d'.df = df →
      E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 (j + 1) } d'.dmem → At N d' Q) :
    At B d Q := by
  have hn := h.n_lt
  have hm := h.m_lt'
  obtain ⟨c0, c1⟩ := hc j (by omega)
  generalize hT : pairT E.P nnt a b st.workperm = T at *
  generalize hr : (st.workperm (nnt + j)).toNat = r
  have hrn : r < E.P.n := by omega
  have ea : ad r1.r10.toBitVec (BitVec.ofNat 64 (j - o) - BitVec.ofNat 64 v2) =
      E.wp + BitVec.ofNat 64 (4 * (nnt + j)) := by
    rw [had, hr10, addr_ko _ _ _ _ _ ho]
  have hx := h.load_wp himg (nnt + j) (by omega)
  rw [ofInt_eq_ofNat32 _ c0, hr, ← ea] at hx
  have hwa := h.load_g himg _ (row_word_lt h hrn ha)
  rw [← addr_word, ← hrsi] at hwa
  refine At.seq (body d r1.r10.toBitVec r1.rsi.toBitVec (bit a ^^^ bit b)
    (BitVec.ofNat 64 (j - o) - BitVec.ofNat 64 v2) _ r E.P.m (by omega) (by omega) (by rw [hd]; rfl)
    (by rw [hd]; rfl) (by rw [hd]; rfl) (by rw [hd]; exact hrbx) (by rw [hd]; exact hr12) hx hwa) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hdv := q1_d (E.P.g (r * E.P.m + a / 64)) a b
  have hTj : T j = ((E.P.g (r * E.P.m + a / 64)).getLsbD (63 - a % 64) ^^
      (E.P.g (r * E.P.m + a / 64)).getLsbD (63 - b % 64)) := by
    rw [← hT, pairT_eq, hr, ← hab]; rfl
  rw [← hTj] at hdv
  have hd1 : d1.regs = loopR r1 (j - o) v2 (cntT T 0 j) (.ofBitVec (BitVec.ofNat 64 (r * E.P.m)))
      (.ofBitVec (E.P.g (r * E.P.m + a / 64) &&& (bit a ^^^ bit b)).cpop) := by
    rw [hr1, hd]; rfl
  cases hTv : T j
  · rw [if_pos (hdv.mpr hTv)]
    exact skip_step v2 st r1 Q j hTv _ o d1 _ _ N
      (by rw [hm1]; exact himg) hd1
      (fun e1 e2 => cont d1 _ _ e1 (by rw [hz1, hz]) (by rw [hdf1, hdf]) e2) rfl
  · rw [if_neg (fun e => by rw [hdv.mp e] at hTv; cases hTv)]
    exact bump_step h nnt v2 st r1 z df Q hnnt hv2n hr14 j o ho hj hTv ad had H N stub
      d1 _ _ hd1 (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1]; exact himg)
      (fun d' e1 e2 e3 e4 => cont d' _ _ e1 e2 e3 e4)

/-- `.Lq2e` (151) with `v1 = j` and an even count `v2 - j > 0` left, to `.Lpdone` (125). -/
theorem loop_q2e (hb : b < E.P.n) (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (b / 64)))
    (hrbx : r1.rbx.toBitVec = bit a) (hrbp : r1.rbp.toBitVec = bit b)
    (cont : ∀ (d : MachineData) (x y : UInt64), d.regs = loopR r1 v2 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v2) x y →
      d.zmms = z → d.df = df → E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v2 } d.dmem →
      At 125 d Q) :
    ∀ k j (d : MachineData) (x y : UInt64), j + 2 * k + 2 = v2 →
      d.regs = loopR r1 j v2 (cntT (pairT E.P nnt a b st.workperm) 0 j) x y → d.zmms = z → d.df = df →
      E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 j } d.dmem → At 151 d Q := by
  intro k
  induction k with
  | zero | succ k ih =>
    intro j d x y hk hd hz hdf himg
    refine qstep2 h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hb hr11 hrbx hrbp 151 181 162 0
      (fun R K => R + K * 4#64) (fun R K => by simp) (fun s R10 PA PB MA MB K wa wb r m => blk_q2b1 s R10 PA PB MA MB K wa wb r m)
      (fun s R14 K y => blk_q2h1 s R14 K y) j (by omega) (by omega) d x y (by rw [loopR_sub0]; exact hd) hz hdf himg ?_
    intro d1 x1 y1 hd1 hz1 hdf1 himg1
    refine qstep2 h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hb hr11 hrbx hrbp 162 185 173 1
      (fun R K => R + K * 4#64 + 4#64) (fun R K => rfl)
      (fun s R10 PA PB MA MB K wa wb r m => blk_q2b2 s R10 PA PB MA MB K wa wb r m)
      (fun s R14 K y => blk_q2h2 s R14 K y) (j + 1) (by omega) (by omega) d1 x1 y1
      (by simp only [Nat.add_sub_cancel, Nat.sub_zero] at hd1 ⊢; exact hd1) hz1 hdf1 himg1 ?_
    intro d2 x2 y2 hd2 hz2 hdf2 himg2
    rw [Nat.add_sub_cancel] at hd2
    refine At.seq (blk_q2n2 d2 (BitVec.ofNat 64 j - BitVec.ofNat 64 v2) (by simp only [hd2, loopR])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [k_add2, hd2] at hr3
    simp only [k_add2, k_zero (j + 2) v2 (by omega) (by omega)]
    first
    | (rw [if_pos (by omega)]
       refine At.seq (blk_j176 d3) ?_
       intro d4 hr4 hz4 hm4 hdf4
       have e : j + 1 + 1 = v2 := by omega
       rw [e] at himg2
       refine cont d4 x2 y2 (by rw [hr4, hr3, ← e]; rfl) (by rw [hz4, hz3, hz2])
         (by rw [hdf4, hdf3, hdf2]) (by rw [hm4, hm3]; exact himg2))
    | (rw [if_neg (by omega)]
       exact ih (j + 2) d3 x2 y2 (by omega) (by rw [hr3]; rfl) (by rw [hz3, hz2]) (by rw [hdf3, hdf2])
         (by rw [hm3]; exact himg2))

/-- `.Lq2` (135) from `v1 = 0`, to `.Lpdone` (125). -/
theorem loop_q2 (hb : b < E.P.n) (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (b / 64)))
    (hrbx : r1.rbx.toBitVec = bit a) (hrbp : r1.rbp.toBitVec = bit b) (hv1 : 1 ≤ v2)
    (cont : ∀ (d : MachineData) (x y : UInt64), d.regs = loopR r1 v2 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v2) x y →
      d.zmms = z → d.df = df → E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v2 } d.dmem →
      At 125 d Q)
    (d : MachineData) (x y : UInt64)
    (hd : d.regs = loopR r1 0 v2 (cntT (pairT E.P nnt a b st.workperm) 0 0) x y) (hz : d.zmms = z) (hdf : d.df = df)
    (himg : E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 0 } d.dmem) : At 135 d Q := by
  refine At.seq (blk_q2t d (BitVec.ofNat 64 0 - BitVec.ofNat 64 v2) (by simp only [hd, loopR])) ?_
  intro d1 hr1 hz1 hm1 hdf1
  rw [← hm1] at himg
  by_cases hp : v2 % 2 = 0
  · rw [if_pos ((par_neg v2 (by omega)).mpr hp)]
    exact loop_q2e h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hb hr11 hrbx hrbp cont
      ((v2 - 2) / 2) 0 d1 x y (by omega) (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) himg
  · rw [if_neg (fun e => hp ((par_neg v2 (by omega)).mp e))]
    refine qstep2 h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hb hr11 hrbx hrbp 138 177 148 0
      (fun R K => R + K * 4#64) (fun R K => by simp) (fun s R10 PA PB MA MB K wa wb r m => blk_q2b0 s R10 PA PB MA MB K wa wb r m)
      (fun s R14 K y => blk_q2h0 s R14 K y) 0 (by omega) (by omega) d1 x y (by rw [hr1, hd]) (by rw [hz1, hz])
      (by rw [hdf1, hdf]) himg ?_
    intro d2 x2 y2 hd2 hz2 hdf2 himg2
    refine At.seq (blk_q2n0 d2 (BitVec.ofNat 64 0 - BitVec.ofNat 64 v2) (by simp only [hd2, loopR])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [k_add1, hd2] at hr3
    simp only [k_add1, k_zero (0 + 1) v2 (by omega) (by omega)]
    by_cases e1 : v2 = 1
    · subst e1
      rw [if_pos rfl]
      exact cont d3 x2 y2 (by rw [hr3]; rfl) (by rw [hz3, hz2]) (by rw [hdf3, hdf2]) (by rw [hm3]; exact himg2)
    · rw [if_neg (by omega)]
      exact loop_q2e h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hb hr11 hrbx hrbp cont
        ((v2 - 3) / 2) 1 d3 x2 y2 (by omega) (by rw [hr3]; rfl) (by rw [hz3, hz2]) (by rw [hdf3, hdf2])
        (by rw [hm3]; exact himg2)

/-- `.Lq1e` (202) with `v1 = j` and an even count `v2 - j > 0` left, to `.Lpdone` (125). -/
theorem loop_q1e (hab : a / 64 = b / 64) (hrbx : r1.rbx.toBitVec = bit a ^^^ bit b)
    (cont : ∀ (d : MachineData) (x y : UInt64), d.regs = loopR r1 v2 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v2) x y →
      d.zmms = z → d.df = df → E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v2 } d.dmem →
      At 125 d Q) :
    ∀ k j (d : MachineData) (x y : UInt64), j + 2 * k + 2 = v2 →
      d.regs = loopR r1 j v2 (cntT (pairT E.P nnt a b st.workperm) 0 j) x y → d.zmms = z → d.df = df →
      E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 j } d.dmem → At 202 d Q := by
  intro k
  induction k with
  | zero | succ k ih =>
    intro j d x y hk hd hz hdf himg
    refine qstep1 h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hab hrbx 202 226 210 0
      (fun R K => R + K * 4#64) (fun R K => by simp) (fun s R10 PA MM K wa r m => blk_q1b1 s R10 PA MM K wa r m)
      (fun s R14 K y => blk_q1h1 s R14 K y) j (by omega) (by omega) d x y (by rw [loopR_sub0]; exact hd) hz hdf himg ?_
    intro d1 x1 y1 hd1 hz1 hdf1 himg1
    refine qstep1 h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hab hrbx 210 230 218 1
      (fun R K => R + K * 4#64 + 4#64) (fun R K => rfl)
      (fun s R10 PA MM K wa r m => blk_q1b2 s R10 PA MM K wa r m)
      (fun s R14 K y => blk_q1h2 s R14 K y) (j + 1) (by omega) (by omega) d1 x1 y1
      (by simp only [Nat.add_sub_cancel, Nat.sub_zero] at hd1 ⊢; exact hd1) hz1 hdf1 himg1 ?_
    intro d2 x2 y2 hd2 hz2 hdf2 himg2
    rw [Nat.add_sub_cancel] at hd2
    refine At.seq (blk_q1n2 d2 (BitVec.ofNat 64 j - BitVec.ofNat 64 v2) (by simp only [hd2, loopR])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [k_add2, hd2] at hr3
    simp only [k_add2, k_zero (j + 2) v2 (by omega) (by omega)]
    first
    | (rw [if_pos (by omega)]
       refine At.seq (blk_j221 d3) ?_
       intro d4 hr4 hz4 hm4 hdf4
       have e : j + 1 + 1 = v2 := by omega
       rw [e] at himg2
       refine cont d4 x2 y2 (by rw [hr4, hr3, ← e]; rfl) (by rw [hz4, hz3, hz2])
         (by rw [hdf4, hdf3, hdf2]) (by rw [hm4, hm3]; exact himg2))
    | (rw [if_neg (by omega)]
       exact ih (j + 2) d3 x2 y2 (by omega) (by rw [hr3]; rfl) (by rw [hz3, hz2]) (by rw [hdf3, hdf2])
         (by rw [hm3]; exact himg2))

/-- `.Lq1` (189) from `v1 = 0`, to `.Lpdone` (125). -/
theorem loop_q1 (hab : a / 64 = b / 64) (hrbx : r1.rbx.toBitVec = bit a ^^^ bit b) (hv1 : 1 ≤ v2)
    (cont : ∀ (d : MachineData) (x y : UInt64), d.regs = loopR r1 v2 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v2) x y →
      d.zmms = z → d.df = df → E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v2 } d.dmem →
      At 125 d Q)
    (d : MachineData) (x y : UInt64)
    (hd : d.regs = loopR r1 0 v2 (cntT (pairT E.P nnt a b st.workperm) 0 0) x y) (hz : d.zmms = z) (hdf : d.df = df)
    (himg : E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 0 } d.dmem) : At 189 d Q := by
  refine At.seq (blk_q1t d (BitVec.ofNat 64 0 - BitVec.ofNat 64 v2) (by simp only [hd, loopR])) ?_
  intro d1 hr1 hz1 hm1 hdf1
  rw [← hm1] at himg
  by_cases hp : v2 % 2 = 0
  · rw [if_pos ((par_neg v2 (by omega)).mpr hp)]
    exact loop_q1e h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hab hrbx cont
      ((v2 - 2) / 2) 0 d1 x y (by omega) (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) himg
  · rw [if_neg (fun e => hp ((par_neg v2 (by omega)).mp e))]
    refine qstep1 h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hab hrbx 192 222 199 0
      (fun R K => R + K * 4#64) (fun R K => by simp) (fun s R10 PA MM K wa r m => blk_q1b0 s R10 PA MM K wa r m)
      (fun s R14 K y => blk_q1h0 s R14 K y) 0 (by omega) (by omega) d1 x y (by rw [hr1, hd]) (by rw [hz1, hz])
      (by rw [hdf1, hdf]) himg ?_
    intro d2 x2 y2 hd2 hz2 hdf2 himg2
    refine At.seq (blk_q1n0 d2 (BitVec.ofNat 64 0 - BitVec.ofNat 64 v2) (by simp only [hd2, loopR])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [k_add1, hd2] at hr3
    simp only [k_add1, k_zero (0 + 1) v2 (by omega) (by omega)]
    by_cases e1 : v2 = 1
    · subst e1
      rw [if_pos rfl]
      exact cont d3 x2 y2 (by rw [hr3]; rfl) (by rw [hz3, hz2]) (by rw [hdf3, hdf2]) (by rw [hm3]; exact himg2)
    · rw [if_neg (by omega)]
      exact loop_q1e h nnt v2 a b st r1 z df Q hv2 hnnt hv2n hc ha hr10 hr14 hr12 hrsi hab hrbx cont
        ((v2 - 3) / 2) 1 d3 x2 y2 (by omega) (by rw [hr3]; rfl) (by rw [hz3, hz2]) (by rw [hdf3, hdf2])
        (by rw [hm3]; exact himg2)

end loops

/-- `.Lpdone` (125): `bucket[v2] += c2`, to the next head. -/
theorem pdone {E : Ctx} (h : E.Ok) (nnt v2 : Nat) (st : St) (T : Nat → Bool) (r1 : Reg64s) (z : RegZmms)
    (d : MachineData) (x y : UInt64) (Q : MachineState → Prop) (hv2 : v2 < nnt) (hnnt : 2 * nnt ≤ E.P.n)
    (hrdi : r1.rdi.toBitVec = E.A) (hr8 : r1.r8.toBitVec = BitVec.ofNat 64 v2)
    (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 nnt)
    (hr10 : r1.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)))
    (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m) (hr13 : r1.r13.toBitVec = E.g)
    (hr14 : r1.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2)) (hrsp : r1.rsp = E.s0.regs.rsp)
    (hzz : z.zmm0 = vx E.s0.regs.rbx.toBitVec ∧ z.zmm1 = vx E.s0.regs.rbp.toBitVec ∧
      z.zmm2 = vx E.s0.regs.r12.toBitVec ∧ z.zmm3 = vx E.s0.regs.r13.toBitVec ∧
      z.zmm4 = vx E.s0.regs.r14.toBitVec ∧ z.zmm5 = vx E.s0.regs.r15.toBitVec ∧ z.zmm6 = vx E.A)
    (hd : d.regs = loopR r1 v2 v2 (cntT T 0 v2) x y) (hz : d.zmms = z) (hdf : d.df = E.s0.df)
    (himg : E.Img { st with bucket := addT T st.bucket 0 v2 } d.dmem)
    (cont : ∀ d' : MachineData, Row E nnt (v2 + 1) d' →
      E.Img { st with bucket := rowB T st.bucket 0 v2 v2 } d'.dmem → At 63 d' Q) : At 125 d Q := by
  have hn := h.n_lt
  have hy := h.load_bk himg v2 (by omega)
  dsimp only at hy
  rw [addT_out T st.bucket 0 v2 v2 (by omega)] at hy
  have h14 : d.regs.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2) := by rw [hd]; exact hr14
  refine At.seq (blk_pdone d _ _ h14 hy) ?_
  intro d' hr' hz' hm' hdf'
  have hst := h.store_bk himg v2 (by omega) (st.bucket v2 + cntT T 0 v2)
  have e15 : d.regs.r15.toBitVec.setWidth 32 + BitVec.ofInt 32 (st.bucket v2) =
      BitVec.ofInt 32 (st.bucket v2 + cntT T 0 v2) := by
    rw [hd]; exact ofInt_addNat _ _
  rw [e15] at hm'
  obtain ⟨z0, z1, z2, z3, z4, z5, z6⟩ := hzz
  refine cont d' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by rw [hm']; exact hst) <;>
    simp only [hr', hz', hdf', hd, hz, hdf, loopR, UInt64.toBitVec_ofBitVec, hrdi, hr8, hr9, hr10, hr12, hr13, hrsp,
      z0, z1, z2, z3, z4, z5, z6] <;> (try rfl)
  · rw [BitVec.ofNat_add]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2

/-- The pair path, from `blk_round`'s pair exit (72) when `ptn[i + 1] ≤ level`. -/
theorem pair_path : PathFrom 72 E (fun p => p ≤ E.P.level) := by
  intro nnt v2 st st' d Q h hD hM hround hside hR hrax hrdx hrcx himg cont
  have hn := h.n_lt
  have hm := h.m_lt'
  have hv2 := hM.v2_lt
  have hnnt := hM.nnt_le
  obtain ⟨s0, s1, -⟩ := hM.starts v2 hv2
  unfold round at hround
  dsimp only at hround
  rw [if_pos hside] at hround
  have hst' := Option.some.inj hround
  rw [pairs_eq _ _ _ _ _ st.workperm v2 0 st rfl (by omega)] at hst'
  subst hst'
  generalize hi : (st.workperm v2).toNat = i at *
  have hi1 : i + 1 < E.P.n := by omega
  obtain ⟨la0, la1⟩ := hD.lab i (by omega)
  obtain ⟨lb0, lb1⟩ := hD.lab (i + 1) hi1
  have hla := h.load_lab himg i (by omega)
  rw [ofInt_eq_ofNat32 _ la0] at hla
  have hlb := h.load_lab himg (i + 1) hi1
  rw [ofInt_eq_ofNat32 _ lb0] at hlb
  generalize ha : (E.P.lab i).toNat = a at *
  generalize hb : (E.P.lab (i + 1)).toNat = b at *
  have han : a < E.P.n := by omega
  have hbn : b < E.P.n := by omega
  have h8 : Mem.loadInt d.dmem (E.A + 8#64) 8 = some (E.lab.toNat : Int) := by
    rw [h.load_struct himg 8 8 (by omega)]; exact h.p_lab
  refine At.seq (blk_pairA d E.A E.lab E.g i a b (by omega) (by omega) hR.rdi hrax hR.r13 h8 hla hlb) ?_
  intro d1 hr1 hz1 hm1 hdf1
  refine At.seq (blk_shrA d1 a (by omega) (by rw [hr1])) ?_
  intro d2 hr2 hz2 hm2 hdf2
  refine At.seq (blk_shrB d2 b (by omega) (by rw [hr2, hr1])) ?_
  intro d3 hr3 hz3 hm3 hdf3
  refine At.seq (blk_pairC d3 v2 (a / 64) (b / 64) (by omega) (by omega) (by rw [hr3, hr2, hr1]; exact hR.r8)
    (by rw [hr3, hr2, hr1]) (by rw [hr3, hr2, hr1])) ?_
  intro d4 hr4 hz4 hm4 hdf4
  have himg4 : E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 0 } d4.dmem := by
    rw [addT_zero, hm4, hm3, hm2, hm1]; exact himg
  have hzz : d.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec ∧ d.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec ∧
      d.zmms.zmm2 = vx E.s0.regs.r12.toBitVec ∧ d.zmms.zmm3 = vx E.s0.regs.r13.toBitVec ∧
      d.zmms.zmm4 = vx E.s0.regs.r14.toBitVec ∧ d.zmms.zmm5 = vx E.s0.regs.r15.toBitVec ∧ d.zmms.zmm6 = vx E.A :=
    ⟨hR.z0, hR.z1, hR.z2, hR.z3, hR.z4, hR.z5, hR.z6⟩
  have hz4 : d4.zmms = d.zmms := by rw [hz4, hz3, hz2, hz1]
  have hdf4 : d4.df = E.s0.df := by rw [hdf4, hdf3, hdf2, hdf1]; exact hR.df
  have hc4 : d4.regs.rcx.toBitVec = -BitVec.ofNat 64 v2 := by rw [hr4]
  have h154 : d4.regs.r15.toBitVec = 0 := by rw [hr4]
  have q10 : d4.regs.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)) := by
    rw [hr4, hr3, hr2, hr1]; exact hR.r10
  have q14 : d4.regs.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2) := by rw [hr4, hr3, hr2, hr1]; exact hR.r14
  have q12 : d4.regs.r12.toBitVec = BitVec.ofNat 64 E.P.m := by rw [hr4, hr3, hr2, hr1]; exact hR.r12
  have qdi : d4.regs.rdi.toBitVec = E.A := by rw [hr4, hr3, hr2, hr1]; exact hR.rdi
  have q8 : d4.regs.r8.toBitVec = BitVec.ofNat 64 v2 := by rw [hr4, hr3, hr2, hr1]; exact hR.r8
  have q9 : d4.regs.r9.toBitVec = BitVec.ofNat 64 nnt := by rw [hr4, hr3, hr2, hr1]; exact hR.r9
  have q13 : d4.regs.r13.toBitVec = E.g := by rw [hr4, hr3, hr2, hr1]; exact hR.r13
  have qsp : d4.regs.rsp = E.s0.regs.rsp := by rw [hr4, hr3, hr2, hr1]; exact hR.rsp
  have qsi : d4.regs.rsi.toBitVec = E.g + BitVec.ofNat 64 (8 * (a / 64)) := by rw [hr4, hr3, hr2, hr1]
  have q11 : d4.regs.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (b / 64)) := by rw [hr4, hr3, hr2, hr1]
  have qbx : d4.regs.rbx.toBitVec = bit a := by rw [hr4, hr3, hr2]
  have qbp : d4.regs.rbp.toBitVec = bit b := by rw [hr4, hr3]
  have hc := hM.cached
  by_cases hab : a / 64 = b / 64
  · rw [if_pos hab]
    refine At.seq (blk_p1m d4 _ rfl) ?_
    intro d5 hr5 hz5 hm5 hdf5
    have e5 : d5.regs = loopR d5.regs 0 v2 (cntT (pairT E.P nnt a b st.workperm) 0 0) d5.regs.rax d5.regs.rdx :=
      loopR_self _ _ _ (by rw [hr5]; exact hc4) (by rw [hr5]; exact h154)
    have cont' : ∀ (d6 : MachineData) (x y : UInt64),
        d6.regs = loopR d5.regs v2 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v2) x y → d6.zmms = d.zmms →
        d6.df = E.s0.df →
        E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v2 } d6.dmem → At 125 d6 Q :=
      fun d6 x y hd6 hz6 hdf6 himg6 =>
        pdone h nnt v2 st _ d5.regs d.zmms d6 x y Q hv2 hnnt (by rw [hr5]; exact qdi) (by rw [hr5]; exact q8)
          (by rw [hr5]; exact q9) (by rw [hr5]; exact q10) (by rw [hr5]; exact q12) (by rw [hr5]; exact q13)
          (by rw [hr5]; exact q14) (by rw [hr5]; exact qsp) hzz hd6 hz6 hdf6 himg6 cont
    cases hx : d4.regs.rax.toBitVec.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact loop_p1 h nnt v2 a b st d5.regs d.zmms E.s0.df Q (by omega) hnnt hv2 hc han
        (by rw [hr5]; exact q10) (by rw [hr5]; exact q14) (by rw [hr5]; exact q12) (by rw [hr5]; exact qsi) hab
        (by rw [hr5]; simp only [qbx, qbp]) cont' (v2 - 1) 0 d5 _ _ (by have := hM.v2_pos; omega)
        e5 (by rw [hz5, hz4]) (by rw [hdf5, hdf4]) (by rw [hm5]; exact himg4)
    · simp only [↓reduceIte]
      exact loop_q1 h nnt v2 a b st d5.regs d.zmms E.s0.df Q (by omega) hnnt hv2 hc han
        (by rw [hr5]; exact q10) (by rw [hr5]; exact q14) (by rw [hr5]; exact q12) (by rw [hr5]; exact qsi) hab
        (by rw [hr5]; simp only [qbx, qbp]) hM.v2_pos cont' d5 _ _
        e5 (by rw [hz5, hz4]) (by rw [hdf5, hdf4]) (by rw [hm5]; exact himg4)
  · rw [if_neg hab]
    refine At.seq (blk_sel2 d4 _ rfl) ?_
    intro d5 hr5 hz5 hm5 hdf5
    have e4 : d5.regs = loopR d4.regs 0 v2 (cntT (pairT E.P nnt a b st.workperm) 0 0) d4.regs.rax d4.regs.rdx := by
      rw [hr5]; exact loopR_self _ _ _ hc4 h154
    have himg5 : E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 0 } d5.dmem := by
      rw [hm5]; exact himg4
    have cont' : ∀ (d6 : MachineData) (x y : UInt64),
        d6.regs = loopR d4.regs v2 v2 (cntT (pairT E.P nnt a b st.workperm) 0 v2) x y → d6.zmms = d.zmms →
        d6.df = E.s0.df →
        E.Img { st with bucket := addT (pairT E.P nnt a b st.workperm) st.bucket 0 v2 } d6.dmem → At 125 d6 Q :=
      fun d6 x y hd6 hz6 hdf6 himg6 =>
        pdone h nnt v2 st _ d4.regs d.zmms d6 x y Q hv2 hnnt qdi q8 q9 q10 q12 q13 q14 qsp hzz hd6 hz6 hdf6 himg6 cont
    cases hx : d4.regs.rax.toBitVec.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine loop_p2 h nnt v2 a b st d4.regs d.zmms E.s0.df Q (by omega) hnnt hv2 hc han hbn q10 q14 q12 qsi q11
        qbx qbp ?_ (v2 - 1) 0 d5 _ _ (by have := hM.v2_pos; omega) e4 (by rw [hz5, hz4]) (by rw [hdf5, hdf4]) himg5
      intro d6 x y hd6 hz6 hdf6 himg6
      refine At.seq (blk_j109 d6) ?_
      intro d7 hr7 hz7 hm7 hdf7
      exact cont' d7 x y (by rw [hr7, hd6]) (by rw [hz7, hz6]) (by rw [hdf7, hdf6]) (by rw [hm7]; exact himg6)
    · simp only [↓reduceIte]
      exact loop_q2 h nnt v2 a b st d4.regs d.zmms E.s0.df Q (by omega) hnnt hv2 hc han q10 q14 q12 qsi hbn q11
        qbx qbp hM.v2_pos cont' d5 _ _ e4 (by rw [hz5, hz4]) (by rw [hdf5, hdf4]) himg5

end NautyVerified.Hybrid.BcAsm
