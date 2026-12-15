import SgHitsT
import SgBlocksE

/-!
# The nontrivial hit pass: the rows of the splitter cell's members
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem ofInt_i32_succ (x : Int) : BitVec.ofInt 32 (i32 (x + 1)) = BitVec.ofInt 32 x + 1#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_add, i32]
  rw [show (1#32).toNat = 1 from rfl]
  omega

/-- What the nontrivial pass over a row keeps. -/
theorem rowHits_same (P : Par) (hP : P.n ≤ P.vm1sz) : ∀ k p (S : St) hc S2 hc2,
    rowHits P k p (S, hc) = some (S2, hc2) → I16 S.mv1 → (∀ i < P.vm1sz, I16 (S.vm1 i)) → hc ≤ P.n →
    S2.lab = S.lab ∧ S2.ptn = S.ptn ∧ S2.cst = S.cst ∧ S2.mv1 = S.mv1 ∧ S2.longcode = S.longcode ∧
      S2.nactive = S.nactive ∧ (∀ i < P.vm1sz, I16 (S2.vm1 i)) ∧ hc2 ≤ P.n
  | 0, p, S, hc, S2, hc2, ht, _, hv, hh => by
    simp only [rowHits, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv, hh⟩
  | k + 1, p, S, hc, S2, hc2, ht, hm, hv, hh => by
    simp only [rowHits] at ht
    split at ht
    · exact rowHits_same P hP k _ _ _ _ _ ht hm hv hh
    · split at ht
      · split at ht
        · have := rowHits_same P hP k _ _ _ _ _ ht hm ?_ (by omega)
          · exact this
          · intro i hi
            simp only [upd]
            split
            · exact hm
            · exact hv i hi
        · cases ht
      · have := rowHits_same P hP k _ _ _ _ _ ht hm hv hh; exact this

/-- What the nontrivial pass keeps. -/
theorem cellHits_same (P : Par) (hP : P.n ≤ P.vm1sz) : ∀ f i (S : St) hc S2 hc2,
    cellHits P f i (S, hc) = some (S2, hc2) → I16 S.mv1 → (∀ i < P.vm1sz, I16 (S.vm1 i)) → hc ≤ P.n →
    S2.lab = S.lab ∧ S2.ptn = S.ptn ∧ S2.cst = S.cst ∧ S2.mv1 = S.mv1 ∧ S2.longcode = S.longcode ∧
      S2.nactive = S.nactive ∧ (∀ i < P.vm1sz, I16 (S2.vm1 i)) ∧ hc2 ≤ P.n
  | 0, i, S, hc, S2, hc2, ht, _, hv, hh => by
    simp only [cellHits, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv, hh⟩
  | f + 1, i, S, hc, S2, hc2, ht, hm, hv, hh => by
    simp only [cellHits] at ht
    split at ht
    · cases ht
    · rename_i st hr
      obtain ⟨S1, hc1⟩ := st
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := rowHits_same P hP _ _ _ _ _ _ hr hm hv hh
      split at ht
      · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
          cellHits_same P hP f _ _ _ _ _ ht (by rw [e4]; exact hm) e7 e8
        exact ⟨g1.trans e1, g2.trans e2, g3.trans e3, g4.trans e4, g5.trans e5, g6.trans e6, g7, g8⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        exact ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩

theorem pre_ptn (P : Par) (s : St) : (pre P s).2.2.ptn = s.ptn := by
  have hp := (pick_same P s).2.2.2.2.2.2
  generalize hq : pick P s = q at hp
  obtain ⟨c, t, s1⟩ := q
  simp only [pre, hq]
  exact hp

theorem trivHits_hcl (P : Par) : ∀ k p (S : St) hc S2 hc2, trivHits P k p (S, hc) = some (S2, hc2) →
    (∀ i < k, I32 (S.cst (P.e (p + i)).toNat)) → (∀ i < P.n, I32 (S.hcl i)) → hc ≤ P.n →
    (∀ i < P.n, I32 (S2.hcl i)) ∧ hc2 ≤ P.n
  | 0, p, S, hc, S2, hc2, ht, _, hh, hc' => by
    simp only [trivHits, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact ⟨hh, hc'⟩
  | k + 1, p, S, hc, S2, hc2, ht, hcs, hh, hc' => by
    have hcs' : ∀ i < k, I32 (S.cst (P.e (p + 1 + i)).toNat) := fun i hi => by
      rw [show p + 1 + i = p + (i + 1) by omega]; exact hcs (i + 1) (by omega)
    have h0 := hcs 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [trivHits] at ht
    split at ht
    · split at ht
      · refine trivHits_hcl P k _ _ _ _ _ ht hcs' ?_ (by omega)
        intro i hi; simp only [upd]; split
        · exact h0
        · exact hh i hi
      · cases ht
    · exact trivHits_hcl P k _ _ _ _ _ ht hcs' hh hc'

theorem rowHits_hcl (P : Par) : ∀ k p (S : St) hc S2 hc2, rowHits P k p (S, hc) = some (S2, hc2) →
    (∀ i < k, I32 (S.cst (P.e (p + i)).toNat)) → (∀ i < P.n, I32 (S.hcl i)) → hc ≤ P.n →
    (∀ i < P.n, I32 (S2.hcl i)) ∧ hc2 ≤ P.n
  | 0, p, S, hc, S2, hc2, ht, _, hh, hc' => by
    simp only [rowHits, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact ⟨hh, hc'⟩
  | k + 1, p, S, hc, S2, hc2, ht, hcs, hh, hc' => by
    have hcs' : ∀ i < k, I32 (S.cst (P.e (p + 1 + i)).toNat) := fun i hi => by
      rw [show p + 1 + i = p + (i + 1) by omega]; exact hcs (i + 1) (by omega)
    have h0 := hcs 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [rowHits] at ht
    split at ht
    · exact rowHits_hcl P k _ _ _ _ _ ht hcs' hh hc'
    · split at ht
      · split at ht
        · refine rowHits_hcl P k _ _ _ _ _ ht hcs' ?_ (by omega)
          intro i hi; simp only [upd]; split
          · exact h0
          · exact hh i hi
        · cases ht
      · exact rowHits_hcl P k _ _ _ _ _ ht hcs' hh hc'

theorem cellHits_hcl (P : Par) (hP : P.n ≤ P.vm1sz) (hn : P.n < 2 ^ 31) (hrows : ∀ x < P.n, ∀ p < (P.d x).toNat,
      0 ≤ P.e (P.v x + p) ∧ P.e (P.v x + p) < P.n) :
    ∀ f i (S : St) hc S2 hc2, cellHits P f i (S, hc) = some (S2, hc2) → i < P.n → i + f ≤ P.n →
    I16 S.mv1 → (∀ i < P.vm1sz, I16 (S.vm1 i)) → (∀ i < P.n, 0 ≤ S.lab i ∧ S.lab i < P.n) →
    (∀ j < P.n, 0 ≤ S.cst j ∧ S.cst j ≤ P.n) → (∀ i < P.n, I32 (S.hcl i)) → hc ≤ P.n →
    (∀ i < P.n, I32 (S2.hcl i)) ∧ hc2 ≤ P.n
  | 0, i, S, hc, S2, hc2, ht, _, _, _, _, _, _, hh, hc' => by
    simp only [cellHits, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact ⟨hh, hc'⟩
  | f + 1, i, S, hc, S2, hc2, ht, hi, hif, hm, hv, hl, hcs, hh, hc' => by
    simp only [cellHits] at ht
    split at ht
    · cases ht
    · rename_i st hr
      obtain ⟨S1, hc1⟩ := st
      obtain ⟨e1, -, e3, e4, -, -, e7, e8⟩ := rowHits_same P hP _ _ _ _ _ _ hr hm hv hc'
      obtain ⟨l0, l1⟩ := hl i hi
      have hx : (S.lab i).toNat < P.n := by omega
      obtain ⟨g1, g2⟩ := rowHits_hcl P _ _ _ _ _ _ hr (fun p hp => by
        obtain ⟨a0, a1⟩ := hrows _ hx p hp
        obtain ⟨b0, b1⟩ := hcs _ (by omega : (P.e (P.v (S.lab i).toNat + p)).toNat < P.n)
        constructor <;> omega) hh hc'
      split at ht
      · by_cases hi1 : i + 1 < P.n
        · exact cellHits_hcl P hP hn hrows f _ _ _ _ _ ht hi1 (by omega) (by rw [e4]; exact hm) e7
            (by rw [e1]; exact hl) (by rw [e3]; exact hcs) g1 g2
        · have hf : f = 0 := by omega
          subst hf
          simp only [cellHits, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht; exact ⟨g1, g2⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        exact ⟨g1, g2⟩

theorem pre_hcl (P : Par) (s : St) : (pre P s).2.2.hcl = s.hcl := by
  have hp : (pick P s).2.2.hcl = s.hcl := by unfold pick; split <;> rfl
  generalize hq : pick P s = q at hp
  obtain ⟨c, t, s1⟩ := q
  simp only [pre, hq]
  exact hp

/-- The hit pass leaves at most `n` hit cells, and `hcl` holds `int`s. -/
theorem hits_bounds (P : Par) (s s2 : St) (hc : Nat) (hW : Wf P s) (hC : Cond P s) (hP : P.n ≤ P.vm1sz) (hn : P.n < 2 ^ 31)
    (hh : hitsOf P (pre P s).1 (pre P s).2.1 (pre P s).2.2 = some (s2, hc)) :
    hc ≤ P.n ∧ ∀ i < P.n, I32 (s2.hcl i) := by
  obtain ⟨hlab, hcst, -, -, hmv1, hvm1⟩ := pre_facts P s hW.rng hW.mv1
  have hhcl := pre_hcl P s
  have hisp : (pre P s).1 < P.n := by
    have hq : pre P s = ((pick P s).1, (pre P s).2) := by
      unfold pre; generalize pick P s = q; obtain ⟨_, _, _⟩ := q; rfl
    rw [hq]
    exact (pick_facts P s hW hC.1 (c := (pick P s).1) (triv := (pick P s).2.1) (s1 := (pick P s).2.2) rfl).1
  generalize (pre P s).1 = isp at hh hisp
  generalize (pre P s).2.1 = triv at hh
  generalize hs1 : (pre P s).2.2 = s1 at hh hlab hcst hmv1 hvm1 hhcl
  have hcs : ∀ j < P.n, I32 (s1.cst j) := fun j hj => by
    obtain ⟨a, b⟩ := hW.cst j hj; rw [hcst]; constructor <;> omega
  have hr : ∀ i < P.n, I32 (s1.hcl i) := by rw [hhcl]; exact hW.rng.hcl
  cases triv
  · simp only [hitsOf, Bool.false_eq_true, ↓reduceIte] at hh
    obtain ⟨g1, g2⟩ := cellHits_hcl P hP hn (fun x hx => (hW.rows x hx).2) _ _ _ _ _ _ hh hisp (by omega)
      (by constructor <;> omega) hvm1 (by rw [hlab]; exact hW.lab) (by rw [hcst]; exact hW.cst) hr (by omega)
    exact ⟨g2, g1⟩
  · simp only [hitsOf, ↓reduceIte] at hh
    obtain ⟨l0, l1⟩ := hW.lab isp hisp
    rw [← hlab] at l0 l1
    have hx : (s1.lab isp).toNat < P.n := by omega
    obtain ⟨g1, g2⟩ := trivHits_hcl P _ _ _ _ _ _ hh (fun p hp => by
      obtain ⟨a0, a1⟩ := (hW.rows _ hx).2 p hp
      exact hcs _ (by omega)) hr (by omega)
    exact ⟨g2, g1⟩

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

theorem Ctx.Ok.load_lab {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.lab + BitVec.ofNat 64 (4 * i)) 4 = some (s.lab i % 2 ^ 32) :=
  h.load_int hm 0 (by simp [Ctx.regions]) s.lab rfl i (by simp [Ctx.regions]; omega)

theorem Ctx.Ok.load_ptn {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.ptn + BitVec.ofNat 64 (4 * i)) 4 = some (s.ptn i % 2 ^ 32) :=
  h.load_int hm 1 (by simp [Ctx.regions]) s.ptn rfl i (by simp [Ctx.regions]; omega)

theorem Ctx.Ok.load_hits {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.hits + BitVec.ofNat 64 (4 * i)) 4 = some (s.hits i % 2 ^ 32) :=
  h.load_int hm 5 (by simp [Ctx.regions]) s.hits rfl i (by simp [Ctx.regions]; omega)

theorem Ctx.Ok.store_hits {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with hits := upd s.hits i x }
      (Mem.storeInt m (E.hits + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 5 (by simp [Ctx.regions]) s.hits rfl i (by simp [Ctx.regions]; omega) x _ rfl

/-- `.Lntz0`/`.Lntz1`: `ZEROCELL`, from `k`, for either copy `Bz` of the loop body (from `iz`,
    leaving to `ie`). -/
theorem loop_zero (iz ie : Nat)
    (Bz : ∀ (s : MachineData) (k y : Nat) (p l : BitVec 32), k + 1 < 2 ^ 31 → y < 2 ^ 31 →
      s.regs.r8.toBitVec = E.lab → s.regs.rdx.toBitVec = BitVec.ofNat 64 k → s.regs.r11.toBitVec = E.hits →
      s.regs.r9.toBitVec = E.ptn → s.regs.r15.toBitVec = l.setWidth 64 →
      Mem.loadInt s.dmem (E.lab + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofNat 32 y).toNat : Int) →
      (Mem.loadInt s.dmem (E.hits + BitVec.ofNat 64 (4 * y)) 4).isSome →
      Mem.loadInt (Mem.storeInt s.dmem (E.hits + BitVec.ofNat 64 (4 * y)) 4 0) (E.ptn + BitVec.ofNat 64 (4 * k)) 4 =
        some (p.toNat : Int) →
      At iz s (Post (if l.toInt < p.toInt then iz else ie)
        { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 y), rdx := .ofBitVec (BitVec.ofNat 64 (k + 1)) }
        s.zmms (Mem.storeInt s.dmem (E.hits + BitVec.ofNat 64 (4 * y)) 4 0) s.df))
    (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (Hf : Nat → Int)
    (hr8 : r0.r8.toBitVec = E.lab) (hr9 : r0.r9.toBitVec = E.ptn) (hr11 : r0.r11.toBitVec = E.hits)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hlab : ∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) (hptn : ∀ i < E.P.n, I32 (S.ptn i))
    (hlast : S.ptn (E.P.n - 1) ≤ E.P.level)
    (cont : ∀ d : MachineData, (∃ a b : UInt64, d.regs = { r0 with rcx := a, rdx := b }) → d.zmms = z →
      d.df = df → E.Img { S with hits := Hf } d.dmem → At ie d Q) :
    ∀ f k (H : Nat → Int) (d : MachineData), k + f = E.P.n → k < E.P.n →
      zeroCell E.P S.lab S.ptn f k H = Hf →
      (∃ a : UInt64, d.regs = { r0 with rcx := a, rdx := .ofBitVec (BitVec.ofNat 64 k) }) → d.zmms = z →
      d.df = df → E.Img { S with hits := H } d.dmem → At iz d Q := by
  have hn := h.n_lt
  have hlv := h.level
  intro f
  induction f with
  | zero => intro k _ _ _ _ hk; omega
  | succ f ih =>
    intro k H d hkf hk hz ⟨a, hd⟩ hzz hdf himg
    obtain ⟨l0, l1⟩ := hlab k hk
    generalize hy : (S.lab k).toNat = y
    have hyn : y < E.P.n := by omega
    have hye : S.lab k = (y : Int) := by omega
    have hl := h.load_lab himg k hk
    simp only [] at hl
    rw [hye, cst_word _ (by omega) (by omega), Int.toNat_natCast] at hl
    have hm := h.load_hits himg y hyn
    have himg1 := h.store_hits himg y hyn 0
    rw [show (BitVec.ofInt 32 (0 : Int)).toInt = 0 from rfl] at himg1
    have hp := h.load_ptn himg1 k hk
    simp only [] at hp
    rw [← toNat_ofInt32] at hp
    obtain ⟨p0, p1⟩ := hptn k hk
    refine At.seq (Bz d k y (BitVec.ofInt 32 (S.ptn k)) (BitVec.ofInt 32 E.P.level)
      (by omega) (by omega) (by rw [hd]; exact hr8) (by rw [hd]) (by rw [hd]; exact hr11) (by rw [hd]; exact hr9)
      (by rw [hd]; exact hr15) hl (by rw [hm]; rfl) hp) fun d1 r1 z1 m1 df1 => ?_
    rw [toInt_ofInt32 _ hlv.1 hlv.2, toInt_ofInt32 _ p0 p1]
    simp only [zeroCell, hy] at hz
    by_cases hlt : E.P.level < S.ptn k
    · rw [if_pos hlt]
      rw [if_pos hlt] at hz
      have hk1 : k + 1 < E.P.n := by
        by_cases e : k = E.P.n - 1
        · rw [e] at hlt; omega
        · omega
      exact ih (k + 1) _ d1 (by omega) hk1 hz ⟨_, by rw [r1, hd]⟩ (by rw [z1, hzz]) (by rw [df1, hdf])
        (by rw [m1]; exact himg1)
    · rw [if_neg hlt]
      rw [if_neg hlt] at hz
      subst hz
      exact cont d1 ⟨_, _, by rw [r1, hd]⟩ (by rw [z1, hzz]) (by rw [df1, hdf]) (by rw [m1]; exact himg1)

/-- One neighbour `e[p]` of the nontrivial pass, at either half of the unrolled loop `.Lnti`:
    `B1` (from `i0`: `j = e[p]` loaded from `Pe`, `c = cst[j]`), `B2` (from `i1`: the mark
    test), `Binc` (from `iinc`: `++hits[j]`), `Bnew` (from `inew`: a new hit cell), `Bz` (the
    `ZEROCELL` loop at `iz`) and `Bzend` (from `ie`: restore the count), ending at `i3`. `rsi`
    and `rcx` (fixed in `r0`) are left alone. -/
theorem nt_step (i0 i1 iinc i3 inew iz ie : Nat) (Rsi Pe : BitVec 64)
    (B1 : ∀ (s : MachineData) (j c : Nat), j < 2 ^ 31 → c < 2 ^ 31 →
      s.regs.rsi.toBitVec = Rsi → s.regs.r10.toBitVec = E.cst → s.regs.r14.toBitVec = BitVec.ofNat 64 E.P.n →
      Mem.loadInt s.dmem Pe 4 = some ((BitVec.ofNat 32 j).toNat : Int) →
      Mem.loadInt s.dmem (E.cst + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 c).toNat : Int) →
      At i0 s (Post (if c = E.P.n then i3 else i1)
        { s.regs with rax := .ofBitVec (BitVec.ofNat 64 j), rdx := .ofBitVec (BitVec.ofNat 64 c) }
        s.zmms s.dmem s.df))
    (B2 : ∀ (s : MachineData) (c : Nat) (m1 : BitVec 32) (u : BitVec 16),
      s.regs.rbx.toBitVec = E.vm1 → s.regs.rdx.toBitVec = BitVec.ofNat 64 c → s.regs.rdi.toBitVec = m1.setWidth 64 →
      Mem.loadInt s.dmem (E.vm1 + BitVec.ofNat 64 (2 * c)) 2 = some (u.toNat : Int) →
      At i1 s (Post (if u = m1.setWidth 16 then iinc else inew) s.regs s.zmms s.dmem s.df))
    (Binc : ∀ (s : MachineData) (j : Nat) (w : BitVec 32),
      s.regs.rax.toBitVec = BitVec.ofNat 64 j → s.regs.r11.toBitVec = E.hits →
      Mem.loadInt s.dmem (E.hits + BitVec.ofNat 64 (4 * j)) 4 = some (w.toNat : Int) →
      At iinc s (Post i3 s.regs s.zmms (Mem.storeInt s.dmem (E.hits + BitVec.ofNat 64 (4 * j)) 4 (w + 1#32).toInt)
        s.df))
    (Bnew : ∀ (s : MachineData) (c hc : Nat) (m1 : BitVec 32), hc + 1 < 2 ^ 31 → c < 2 ^ 31 →
      s.regs.rbx.toBitVec = E.vm1 → s.regs.rdx.toBitVec = BitVec.ofNat 64 c →
      s.regs.rdi.toBitVec = m1.setWidth 64 → s.regs.r12.toBitVec = E.hcl → s.regs.rbp.toBitVec = BitVec.ofNat 64 hc →
      (Mem.loadInt s.dmem (E.vm1 + BitVec.ofNat 64 (2 * c)) 2).isSome →
      (Mem.loadInt (Mem.storeInt s.dmem (E.vm1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
        (E.hcl + BitVec.ofNat 64 (4 * hc)) 4).isSome →
      At inew s (Post iz { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 (hc + 1)) }
        { s.zmms with zmm7 := vx s.regs.rcx.toBitVec }
        (Mem.storeInt (Mem.storeInt s.dmem (E.vm1 + BitVec.ofNat 64 (2 * c)) 2 (m1.setWidth 16).toInt)
          (E.hcl + BitVec.ofNat 64 (4 * hc)) 4 (BitVec.ofNat 32 c).toInt) s.df))
    (Bz : ∀ (s : MachineData) (k y : Nat) (p l : BitVec 32), k + 1 < 2 ^ 31 → y < 2 ^ 31 →
      s.regs.r8.toBitVec = E.lab → s.regs.rdx.toBitVec = BitVec.ofNat 64 k → s.regs.r11.toBitVec = E.hits →
      s.regs.r9.toBitVec = E.ptn → s.regs.r15.toBitVec = l.setWidth 64 →
      Mem.loadInt s.dmem (E.lab + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofNat 32 y).toNat : Int) →
      (Mem.loadInt s.dmem (E.hits + BitVec.ofNat 64 (4 * y)) 4).isSome →
      Mem.loadInt (Mem.storeInt s.dmem (E.hits + BitVec.ofNat 64 (4 * y)) 4 0) (E.ptn + BitVec.ofNat 64 (4 * k)) 4 =
        some (p.toNat : Int) →
      At iz s (Post (if l.toInt < p.toInt then iz else ie)
        { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 y), rdx := .ofBitVec (BitVec.ofNat 64 (k + 1)) }
        s.zmms (Mem.storeInt s.dmem (E.hits + BitVec.ofNat 64 (4 * y)) 4 0) s.df))
    (Bzend : ∀ (s : MachineData) (X : BitVec 64), s.zmms.zmm7 = vx X →
      At ie s (Post iinc { s.regs with rcx := .ofBitVec X } s.zmms s.dmem s.df))
    (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (m1 : Int)
    (hm1 : 1 ≤ m1 ∧ m1 ≤ 32000)
    (hr8 : r0.r8.toBitVec = E.lab) (hr9 : r0.r9.toBitVec = E.ptn) (hr10 : r0.r10.toBitVec = E.cst)
    (hr11 : r0.r11.toBitVec = E.hits) (hr12 : r0.r12.toBitVec = E.hcl)
    (hr14 : r0.r14.toBitVec = BitVec.ofNat 64 E.P.n)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hrbx : r0.rbx.toBitVec = E.vm1) (hrdi : r0.rdi.toBitVec = (BitVec.ofInt 32 m1).setWidth 64)
    (hrsi : r0.rsi.toBitVec = Rsi)
    (S2 : St) (hc2 : Nat) (k p : Nat) (S : St) (hc : Nat) (d : MachineData) (hS1 : S.mv1 = m1)
    (hcst : ∀ j < E.P.n, 0 ≤ S.cst j ∧ S.cst j ≤ E.P.n) (hvm : ∀ i < E.P.vm1sz, I16 (S.vm1 i))
    (hlab : ∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) (hptn : ∀ i < E.P.n, I32 (S.ptn i))
    (hlast : S.ptn (E.P.n - 1) ≤ E.P.level) (hpk : p < E.P.elen)
    (he : 0 ≤ E.P.e p ∧ E.P.e p < E.P.n) (hhc : hc ≤ E.P.n) (hPe : Pe = E.e + BitVec.ofNat 64 (4 * p))
    (ht : rowHits E.P (k + 1) p (S, hc) = some (S2, hc2))
    (hd : ∃ a b : UInt64, d.regs = { r0 with rax := a, rdx := b, rbp := .ofBitVec (BitVec.ofNat 64 hc) })
    (hz : ∃ w : BitVec 512, d.zmms = { z with zmm7 := w }) (hdf : d.df = df) (himg : E.Img S d.dmem)
    (cont : ∀ (S' : St) (hc' : Nat) (d' : MachineData), rowHits E.P k (p + 1) (S', hc') = some (S2, hc2) →
        S'.mv1 = S.mv1 → S'.cst = S.cst → S'.lab = S.lab → S'.ptn = S.ptn →
        (∀ i < E.P.vm1sz, I16 (S'.vm1 i)) → hc' ≤ E.P.n →
        (∃ a b : UInt64, d'.regs = { r0 with rax := a, rdx := b, rbp := .ofBitVec (BitVec.ofNat 64 hc') }) →
        (∃ w : BitVec 512, d'.zmms = { z with zmm7 := w }) → d'.df = df → E.Img S' d'.dmem → At i3 d' Q) :
    At i0 d Q := by
  have hn := h.n_lt
  have hv1 := h.vm1_le
  obtain ⟨a, b, hd⟩ := hd
  obtain ⟨w7, hz⟩ := hz
  subst hS1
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
  have hlc := h.load_cst himg j hjn
  rw [hce, cst_word _ (by omega) (by omega), Int.toNat_natCast] at hlc
  refine At.seq (B1 d j c (by omega) (by omega) (by rw [hd]; exact hrsi) (by rw [hd]; exact hr10)
    (by rw [hd]; exact hr14) hle hlc) fun d1 r1 z1 m1' df1 => ?_
  simp only [rowHits, hj, hce, Int.toNat_natCast] at ht
  by_cases hcn' : c = E.P.n
  · rw [if_pos hcn']
    rw [if_pos (by omega)] at ht
    exact cont _ hc d1 ht rfl rfl rfl rfl hvm hhc ⟨_, _, by rw [r1, hd]⟩ ⟨w7, by rw [z1, hz]⟩
      (by rw [df1, hdf]) (by rw [m1']; exact himg)
  · rw [if_neg hcn']
    rw [if_neg (by omega)] at ht
    have hcn2 : c < E.P.n := by omega
    have hl1 := h.load_vm1 himg c (by omega)
    have hu : Mem.loadInt d1.dmem (E.vm1 + BitVec.ofNat 64 (2 * c)) 2 =
        some ((BitVec.ofInt 16 (S.vm1 c)).toNat : Int) := by
      rw [m1', toNat_ofInt16]; exact hl1
    have hI := hvm c (by omega)
    refine At.seq (B2 d1 c (BitVec.ofInt 32 S.mv1) (BitVec.ofInt 16 (S.vm1 c))
      (by rw [r1, hd]; exact hrbx) (by rw [r1]) (by rw [r1, hd]; exact hrdi) hu) fun d2 r2 z2 m2' df2 => ?_
    by_cases hv : S.vm1 c = S.mv1
    · rw [if_pos (by rw [sw16_ofInt, hv])]
      rw [if_neg (fun hh => hh hv)] at ht
      have hw := h.load_hits himg j hjn
      rw [← toNat_ofInt32] at hw
      refine At.seq (Binc d2 j (BitVec.ofInt 32 (S.hits j)) (by rw [r2, r1])
        (by rw [r2, r1, hd]; exact hr11) (by rw [m2', m1']; exact hw)) fun d3 r3 z3 m3 df3 => ?_
      have himg3 := h.store_hits himg j hjn (i32 (S.hits j + 1))
      rw [ofInt_i32_succ] at himg3
      exact cont _ hc d3 ht rfl rfl rfl rfl hvm hhc ⟨_, _, by rw [r3, r2, r1, hd]⟩
        ⟨w7, by rw [z3, z2, z1, hz]⟩ (by rw [df3, df2, df1, hdf]) (by rw [m3, m2', m1']; exact himg3)
    · rw [if_neg (by rw [sw16_ofInt, ofInt16_inj _ _ hI ⟨by omega, by omega⟩]; exact hv)]
      rw [if_pos hv] at ht
      by_cases hhc' : hc < E.P.n
      · rw [if_pos hhc'] at ht
        have himg2 := h.store_vm1 himg c (by omega) S.mv1
        rw [← sw16_ofInt] at himg2
        have hlh := h.load_hcl himg2 hc hhc'
        have himg3 := h.store_hcl himg2 hc hhc' (c : Int)
        rw [BitVec.ofInt_natCast] at himg3
        refine At.seq (Bnew d2 c hc (BitVec.ofInt 32 S.mv1) (by omega) (by omega)
          (by rw [r2, r1, hd]; exact hrbx) (by rw [r2, r1]) (by rw [r2, r1, hd]; exact hrdi)
          (by rw [r2, r1, hd]; exact hr12) (by rw [r2, r1, hd]) (by rw [m2', m1', hl1]; rfl)
          (by rw [m2', m1', hlh]; rfl)) fun d3 r3 z3 m3 df3 => ?_
        refine loop_zero h iz ie Bz { S with vm1 := upd S.vm1 c S.mv1, hcl := upd S.hcl hc c } d3.regs d3.zmms d3.df Q
          (zeroCell E.P S.lab S.ptn (E.P.n - c) c S.hits)
          (by rw [r3, r2, r1, hd]; exact hr8) (by rw [r3, r2, r1, hd]; exact hr9) (by rw [r3, r2, r1, hd]; exact hr11)
          (by rw [r3, r2, r1, hd]; exact hr15) hlab hptn hlast ?_ (E.P.n - c) c S.hits d3 (by omega) hcn2 rfl
          ⟨d3.regs.rcx, by rw [r3, r2, r1]⟩ rfl rfl (by rw [m3, m2', m1']; exact himg3)
        rintro d4 ⟨a4, b4, hd4⟩ hz4 hdf4 himg4
        refine At.seq (Bzend d4 r0.rcx.toBitVec
          (by rw [hz4, z3]; show vx d2.regs.rcx.toBitVec = _; rw [r2, r1, hd])) fun d5 r5 z5 m5 df5 => ?_
        have hw := h.load_hits himg4 j hjn
        rw [← toNat_ofInt32] at hw
        refine At.seq (Binc d5 j (BitVec.ofInt 32 (zeroCell E.P S.lab S.ptn (E.P.n - c) c S.hits j))
          (by rw [r5, hd4, r3, r2, r1]) (by rw [r5, hd4, r3, r2, r1, hd]; exact hr11) (by rw [m5]; exact hw))
          fun d6 r6 z6 m6 df6 => ?_
        have himg6 := h.store_hits himg4 j hjn (i32 (zeroCell E.P S.lab S.ptn (E.P.n - c) c S.hits j + 1))
        rw [ofInt_i32_succ] at himg6
        refine cont _ (hc + 1) d6 ht rfl rfl rfl rfl ?_ (by omega) ⟨_, _, by rw [r6, r5, hd4, r3, r2, r1, hd]⟩
          ⟨_, by rw [z6, z5, hz4, z3, z2, z1, hz]⟩ (by rw [df6, df5, hdf4, df3, df2, df1, hdf])
          (by rw [m6, m5]; exact himg6)
        intro i hi
        simp only [upd]
        split
        · constructor <;> omega
        · exact hvm i hi
      · rw [if_neg hhc'] at ht
        exact absurd ht (by simp)

/-- `.Lnti`: the unrolled nontrivial pass over the `2 * m` neighbours from `e[p]`, two per round. -/
theorem loop_row2 (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (m1 : Int)
    (hm1 : 1 ≤ m1 ∧ m1 ≤ 32000)
    (hr8 : r0.r8.toBitVec = E.lab) (hr9 : r0.r9.toBitVec = E.ptn) (hr10 : r0.r10.toBitVec = E.cst)
    (hr11 : r0.r11.toBitVec = E.hits) (hr12 : r0.r12.toBitVec = E.hcl)
    (hr14 : r0.r14.toBitVec = BitVec.ofNat 64 E.P.n)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hrbx : r0.rbx.toBitVec = E.vm1) (hrdi : r0.rdi.toBitVec = (BitVec.ofInt 32 m1).setWidth 64)
    (S2 : St) (hc2 : Nat)
    (cont : ∀ d : MachineData, (∃ a b c e : UInt64,
        d.regs = { r0 with rax := a, rdx := b, rsi := c, rcx := e, rbp := .ofBitVec (BitVec.ofNat 64 hc2) }) →
      (∃ w : BitVec 512, d.zmms = { z with zmm7 := w }) → d.df = df → E.Img S2 d.dmem → At 213 d Q) :
    ∀ m p (S : St) (hc : Nat) (d : MachineData), S.mv1 = m1 →
      (∀ j < E.P.n, 0 ≤ S.cst j ∧ S.cst j ≤ E.P.n) → (∀ i < E.P.vm1sz, I16 (S.vm1 i)) →
      (∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) → (∀ i < E.P.n, I32 (S.ptn i)) →
      S.ptn (E.P.n - 1) ≤ E.P.level →
      p + 2 * m ≤ E.P.elen → (∀ i < 2 * m, 0 ≤ E.P.e (p + i) ∧ E.P.e (p + i) < E.P.n) → hc ≤ E.P.n →
      rowHits E.P (2 * m) p (S, hc) = some (S2, hc2) → 1 ≤ m → 2 * m < 2 ^ 31 →
      (∃ a b : UInt64, d.regs = { r0 with
          rax := a, rdx := b, rsi := .ofBitVec (E.e + BitVec.ofNat 64 (4 * p)),
          rcx := .ofBitVec (BitVec.ofNat 64 (2 * m)), rbp := .ofBitVec (BitVec.ofNat 64 hc) }) →
      (∃ w : BitVec 512, d.zmms = { z with zmm7 := w }) → d.df = df → E.Img S d.dmem → At 191 d Q := by
  have hn := h.n_lt
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _; omega
  | succ m ih =>
    intro p S hc d hS1 hcst hvm hlab hptn hlast hpk he hhc ht _ hk31 ⟨a, b, hd⟩ hz hdf himg
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] at ht hd
    generalize hR : E.e + BitVec.ofNat 64 (4 * p) = R at hd
    refine nt_step h 191 196 198 200 220 225 231 R R
      (fun s j c hj hc hrsi hr10 hr14 he hcst => blk_nti1a s R E.cst j c E.P.n hj hc hn hrsi hr10 hr14 he hcst)
      (fun s c m1 u => blk_nti2a s E.vm1 c m1 u) (fun s j w => blk_ntinc0 s E.hits j w)
      (fun s c hc m1 => blk_ntnew0 s E.vm1 E.hcl c hc m1) (fun s k y p l => blk_ntz0 s E.lab E.hits E.ptn k y p l)
      (fun s X => blk_ntzend0 s X)
      { r0 with rsi := .ofBitVec R, rcx := .ofBitVec (BitVec.ofNat 64 (2 * m + 1 + 1)) } z df Q m1 hm1
      hr8 hr9 hr10 hr11 hr12 hr14 hr15 hrbx hrdi rfl S2 hc2 (2 * m + 1) p S hc d hS1 hcst hvm hlab hptn hlast
      (by omega) (by have := he 0 (by omega); simpa using this) hhc hR.symm ht ⟨a, b, by rw [hd]⟩ hz hdf himg ?_
    intro S' hc' d' ht' h1 h2 h3 h4 h5 h6 hd' hz' hdf' himg'
    refine nt_step h 200 205 207 209 233 238 244 R (R + 4#64)
      (fun s j c hj hc hrsi hr10 hr14 he hcst => blk_nti1b s R E.cst j c E.P.n hj hc hn hrsi hr10 hr14 he hcst)
      (fun s c m1 u => blk_nti2b s E.vm1 c m1 u) (fun s j w => blk_ntinc1 s E.hits j w)
      (fun s c hc m1 => blk_ntnew1 s E.vm1 E.hcl c hc m1) (fun s k y p l => blk_ntz1 s E.lab E.hits E.ptn k y p l)
      (fun s X => blk_ntzend1 s X)
      { r0 with rsi := .ofBitVec R, rcx := .ofBitVec (BitVec.ofNat 64 (2 * m + 1 + 1)) } z df Q m1 hm1
      hr8 hr9 hr10 hr11 hr12 hr14 hr15 hrbx hrdi rfl S2 hc2 (2 * m) (p + 1) S' hc' d' (h1.trans hS1)
      (by rw [h2]; exact hcst) h5 (by rw [h3]; exact hlab) (by rw [h4]; exact hptn) (by rw [h4]; exact hlast)
      (by omega) (he 1 (by omega)) h6 (by rw [← hR, ersi_th]) ht' hd' hz' hdf' himg' ?_
    intro S'' hc'' d'' ht'' g1 g2 g3 g4 g5 g6 ⟨a'', b'', hd''⟩ hz'' hdf'' himg''
    refine At.seq (blk_ntn d'' R (2 * m + 1 + 1) (by omega) (by omega) (by rw [hd'']) (by rw [hd'']))
      fun d3 r3 z3 m3 df3 => ?_
    obtain ⟨w'', hz''⟩ := hz''
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_neg (by omega)]
      simp only [rowHits, Option.some.injEq, Prod.mk.injEq] at ht''
      obtain ⟨rfl, rfl⟩ := ht''
      exact cont d3 ⟨a'', b'', _, _, by rw [r3, hd'']⟩ ⟨w'', by rw [z3, hz'']⟩ (by rw [df3, hdf''])
        (by rw [m3]; exact himg'')
    · rw [if_pos (by omega)]
      refine ih (p + 1 + 1) S'' hc'' d3 ((g1.trans h1).trans hS1) (by rw [g2, h2]; exact hcst) g5
        (by rw [g3, h3]; exact hlab) (by rw [g4, h4]; exact hptn) (by rw [g4, h4]; exact hlast) (by omega)
        (fun i hi => by rw [show p + 1 + 1 + i = p + (i + 2) by omega]; exact he (i + 2) (by omega))
        g6 ht'' (by omega) (by omega) ⟨a'', b'', ?_⟩ ⟨w'', by rw [z3, hz'']⟩ (by rw [df3, hdf''])
        (by rw [m3]; exact himg'')
      rw [r3, hd'', ← hR, ersi_th8, show 2 * m + 1 + 1 - 2 = 2 * m by omega]

/-- `.Lnti`: the nontrivial pass over the `k` neighbours from `e[p]`; an odd `k` enters the
    unrolled loop at its second half. -/
theorem loop_row (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (m1 : Int)
    (hm1 : 1 ≤ m1 ∧ m1 ≤ 32000)
    (hr8 : r0.r8.toBitVec = E.lab) (hr9 : r0.r9.toBitVec = E.ptn) (hr10 : r0.r10.toBitVec = E.cst)
    (hr11 : r0.r11.toBitVec = E.hits) (hr12 : r0.r12.toBitVec = E.hcl)
    (hr14 : r0.r14.toBitVec = BitVec.ofNat 64 E.P.n)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hrbx : r0.rbx.toBitVec = E.vm1) (hrdi : r0.rdi.toBitVec = (BitVec.ofInt 32 m1).setWidth 64)
    (S2 : St) (hc2 : Nat)
    (cont : ∀ d : MachineData, (∃ a b c e : UInt64,
        d.regs = { r0 with rax := a, rdx := b, rsi := c, rcx := e, rbp := .ofBitVec (BitVec.ofNat 64 hc2) }) →
      (∃ w : BitVec 512, d.zmms = { z with zmm7 := w }) → d.df = df → E.Img S2 d.dmem → At 213 d Q) :
    ∀ k p (S : St) (hc : Nat) (d : MachineData), S.mv1 = m1 →
      (∀ j < E.P.n, 0 ≤ S.cst j ∧ S.cst j ≤ E.P.n) → (∀ i < E.P.vm1sz, I16 (S.vm1 i)) →
      (∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) → (∀ i < E.P.n, I32 (S.ptn i)) →
      S.ptn (E.P.n - 1) ≤ E.P.level →
      p + k ≤ E.P.elen → (∀ i < k, 0 ≤ E.P.e (p + i) ∧ E.P.e (p + i) < E.P.n) → hc ≤ E.P.n →
      rowHits E.P k p (S, hc) = some (S2, hc2) → 1 ≤ k → k < 2 ^ 31 →
      (∃ a b : UInt64, d.regs = { r0 with
          rax := a, rdx := b, rsi := .ofBitVec (E.e + BitVec.ofNat 64 (4 * p)),
          rcx := .ofBitVec (BitVec.ofNat 64 k), rbp := .ofBitVec (BitVec.ofNat 64 hc) }) →
      (∃ w : BitVec 512, d.zmms = { z with zmm7 := w }) → d.df = df → E.Img S d.dmem → At 186 d Q := by
  have hn := h.n_lt
  intro k p S hc d hS1 hcst hvm hlab hptn hlast hpk he hhc ht hk1 hk31 ⟨a, b, hd⟩ ⟨w7, hz⟩ hdf himg
  refine At.seq (blk_ntpar d k (by rw [hd])) fun d1 r1 z1 m1' df1 => ?_
  by_cases hpar : k % 2 = 0
  · rw [if_pos hpar]
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    exact loop_row2 h r0 z df Q m1 hm1 hr8 hr9 hr10 hr11 hr12 hr14 hr15 hrbx hrdi S2 hc2 cont m p S hc d1 hS1 hcst
      hvm hlab hptn hlast hpk he hhc ht (by omega) hk31 ⟨a, b, by rw [r1, hd]⟩ ⟨w7, by rw [z1, hz]⟩
      (by rw [df1, hdf]) (by rw [m1']; exact himg)
  · rw [if_neg hpar]
    generalize hR : E.e + BitVec.ofNat 64 (4 * p) = R at hd
    refine At.seq (blk_ntodd d1 R k (by omega) (by rw [r1, hd]) (by rw [r1, hd])) fun d2 r2 z2 m2' df2 => ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    refine nt_step h 200 205 207 209 233 238 244 (R - 4#64) (R - 4#64 + 4#64)
      (fun s j c hj hc hrsi hr10 hr14 he hcst =>
        blk_nti1b s (R - 4#64) E.cst j c E.P.n hj hc hn hrsi hr10 hr14 he hcst)
      (fun s c m1 u => blk_nti2b s E.vm1 c m1 u) (fun s j w => blk_ntinc1 s E.hits j w)
      (fun s c hc m1 => blk_ntnew1 s E.vm1 E.hcl c hc m1) (fun s k y p l => blk_ntz1 s E.lab E.hits E.ptn k y p l)
      (fun s X => blk_ntzend1 s X)
      { r0 with rsi := .ofBitVec (R - 4#64), rcx := .ofBitVec (BitVec.ofNat 64 (2 * m + 1 + 1)) } z df Q m1
      hm1 hr8 hr9 hr10 hr11 hr12 hr14 hr15 hrbx hrdi rfl S2 hc2 (2 * m) p S hc d2 hS1 hcst hvm hlab hptn hlast
      (by omega) (by have := he 0 (by omega); simpa using this) hhc (by rw [BitVec.sub_add_cancel, hR]) ht
      ⟨a, b, by rw [r2, r1, hd]⟩ ⟨w7, by rw [z2, z1, hz]⟩ (by rw [df2, df1, hdf]) (by rw [m2', m1']; exact himg) ?_
    intro S' hc' d' ht' h1 h2 h3 h4 h5 h6 ⟨a', b', hd'⟩ hz' hdf' himg'
    refine At.seq (blk_ntn d' (R - 4#64) (2 * m + 1 + 1) (by omega) (by omega) (by rw [hd']) (by rw [hd']))
      fun d3 r3 z3 m3 df3 => ?_
    obtain ⟨w', hz'⟩ := hz'
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_neg (by omega)]
      simp only [rowHits, Option.some.injEq, Prod.mk.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      exact cont d3 ⟨a', b', _, _, by rw [r3, hd']⟩ ⟨w', by rw [z3, hz']⟩ (by rw [df3, hdf'])
        (by rw [m3]; exact himg')
    · rw [if_pos (by omega)]
      refine loop_row2 h r0 z df Q m1 hm1 hr8 hr9 hr10 hr11 hr12 hr14 hr15 hrbx hrdi S2 hc2 cont m (p + 1) S' hc' d3
        (h1.trans hS1) (by rw [h2]; exact hcst) h5 (by rw [h3]; exact hlab) (by rw [h4]; exact hptn)
        (by rw [h4]; exact hlast) (by omega)
        (fun i hi => by rw [show p + 1 + i = p + (i + 1) by omega]; exact he (i + 1) (by omega))
        h6 ht' (by omega) (by omega) ⟨a', b', ?_⟩ ⟨w', by rw [z3, hz']⟩ (by rw [df3, hdf'])
        (by rw [m3]; exact himg')
      rw [r3, hd', ← hR, ersi_th4, show 2 * m + 1 + 1 - 2 = 2 * m by omega]


/-- `.Lnto`: the nontrivial pass over the members of the splitter cell, from `i`. -/
theorem loop_cell (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (m1 : Int)
    (hm1 : 1 ≤ m1 ∧ m1 ≤ 32000)
    (hr8 : r0.r8.toBitVec = E.lab) (hr9 : r0.r9.toBitVec = E.ptn) (hr10 : r0.r10.toBitVec = E.cst)
    (hr11 : r0.r11.toBitVec = E.hits) (hr12 : r0.r12.toBitVec = E.hcl)
    (hr14 : r0.r14.toBitVec = BitVec.ofNat 64 E.P.n)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hrbx : r0.rbx.toBitVec = E.vm1) (hrdi : r0.rdi.toBitVec = (BitVec.ofInt 32 m1).setWidth 64)
    (hz6 : z.zmm6 = vx E.A) (S2 : St) (hc2 : Nat)
    (cont : ∀ d : MachineData, (∃ a b c e r : UInt64,
        d.regs = { r0 with rax := a, rdx := b, rsi := c, rcx := e, rbp := .ofBitVec (BitVec.ofNat 64 hc2), r13 := r }) →
      (∃ w : BitVec 512, d.zmms = { z with zmm7 := w }) → d.df = df → E.Img S2 d.dmem → At 217 d Q) :
    ∀ f i (S : St) (hc : Nat) (d : MachineData), i + f = E.P.n → i < E.P.n → S.mv1 = m1 →
      (∀ j < E.P.n, 0 ≤ S.cst j ∧ S.cst j ≤ E.P.n) → (∀ i < E.P.vm1sz, I16 (S.vm1 i)) →
      (∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) → (∀ i < E.P.n, I32 (S.ptn i)) →
      S.ptn (E.P.n - 1) ≤ E.P.level → hc ≤ E.P.n →
      (∀ x < E.P.n, E.P.v x + (E.P.d x).toNat ≤ E.P.elen ∧
        ∀ p < (E.P.d x).toNat, 0 ≤ E.P.e (E.P.v x + p) ∧ E.P.e (E.P.v x + p) < E.P.n) →
      cellHits E.P f i (S, hc) = some (S2, hc2) →
      (∃ a b c e : UInt64, d.regs = { r0 with
          rax := a, rdx := b, rsi := c, rcx := e, rbp := .ofBitVec (BitVec.ofNat 64 hc),
          r13 := .ofBitVec (BitVec.ofNat 64 i) }) →
      (∃ w : BitVec 512, d.zmms = { z with zmm7 := w }) → d.df = df → E.Img S d.dmem → At 175 d Q := by
  have hn := h.n_lt
  have hv1 := h.vm1_le
  have hel := h.elen_lt
  have hlv := h.level
  intro f
  induction f with
  | zero => intro i _ _ _ hi hi2; omega
  | succ f ih =>
    intro i S hc d hif hi hS1 hcst hvm hlab hptn hlast hhc hrows ht ⟨a, b, c, e, hd⟩ ⟨w7, hz⟩ hdf himg
    obtain ⟨l0, l1⟩ := hlab i hi
    generalize hx : (S.lab i).toNat = x
    have hxn : x < E.P.n := by omega
    have hxe : S.lab i = (x : Int) := by omega
    obtain ⟨hrow, hrowe⟩ := hrows x hxn
    obtain ⟨dI0, dI1⟩ := h.dI x
    have hl := h.load_lab himg i hi
    rw [hxe, cst_word _ (by omega) (by omega), Int.toNat_natCast] at hl
    have h24 : Mem.loadInt d.dmem (E.A + 24#64) 8 = some (E.v.toNat : Int) := by
      rw [show E.A + 24#64 = E.A + BitVec.ofNat 64 24 from rfl, h.load_struct himg 24 8 (by decide)]; exact h.p_v
    have h40 : Mem.loadInt d.dmem (E.A + 40#64) 8 = some (E.e.toNat : Int) := by
      rw [show E.A + 40#64 = E.A + BitVec.ofNat 64 40 from rfl, h.load_struct himg 40 8 (by decide)]; exact h.p_e
    have h32 : Mem.loadInt d.dmem (E.A + 32#64) 8 = some (E.d.toNat : Int) := by
      rw [show E.A + 32#64 = E.A + BitVec.ofNat 64 32 from rfl, h.load_struct himg 32 8 (by decide)]; exact h.p_d
    have hv : Mem.loadInt d.dmem (E.v + BitVec.ofNat 64 (8 * x)) 8 = some ((BitVec.ofNat 64 (E.P.v x)).toNat : Int) := by
      rw [h.load_v himg x hxn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hdl : Mem.loadInt d.dmem (E.d + BitVec.ofNat 64 (4 * x)) 4 = some ((BitVec.ofInt 32 (E.P.d x)).toNat : Int) := by
      rw [h.load_d himg x hxn]; congr 1; simp only [BitVec.toNat_ofInt]; omega
    refine At.seq (blk_nto d E.A E.lab E.v E.e E.d i x (BitVec.ofNat 64 (E.P.v x)) (BitVec.ofInt 32 (E.P.d x))
      (by omega) (by rw [hz]; exact hz6) (by rw [hd]; exact hr8) (by rw [hd]) hl h24 hv h40 h32 hdl)
      fun d1 r1 z1 m1' df1 => ?_
    rw [toInt_ofInt32 _ dI0 dI1]
    simp only [cellHits, hx] at ht
    generalize hR : rowHits E.P (E.P.d x).toNat (E.P.v x) (S, hc) = R at ht
    obtain _ | ⟨S1, hc1⟩ := R
    · cases ht
    dsimp only at ht
    obtain ⟨e1, e2, e3, e4, -, -, e7, e8⟩ :=
      rowHits_same E.P h.vm1_le _ _ _ _ _ _ hR (by rw [hS1]; constructor <;> omega) hvm hhc
    have at182 : ∀ d' : MachineData, (∃ a b c e : UInt64, d'.regs = { r0 with
          rax := a, rdx := b, rsi := c, rcx := e, rbp := .ofBitVec (BitVec.ofNat 64 hc1),
          r13 := .ofBitVec (BitVec.ofNat 64 i) }) →
        (∃ w : BitVec 512, d'.zmms = { z with zmm7 := w }) → d'.df = df → E.Img S1 d'.dmem → At 213 d' Q := by
      rintro d' ⟨a', b', c', e', hd'⟩ ⟨w', hz'⟩ hdf' himg'
      obtain ⟨p0, p1⟩ := hptn i hi
      have hp := h.load_ptn himg' i hi
      rw [e2, ← toNat_ofInt32] at hp
      refine At.seq (blk_ntnext d' E.ptn i (BitVec.ofInt 32 (S.ptn i)) (BitVec.ofInt 32 E.P.level)
        (by rw [hd']; exact hr9) (by rw [hd']) (by rw [hd']; exact hr15) hp) fun d2 r2 z2 m2 df2 => ?_
      rw [toInt_ofInt32 _ hlv.1 hlv.2, toInt_ofInt32 _ p0 p1]
      rw [e2] at ht
      by_cases hlt : E.P.level < S.ptn i
      · rw [if_pos hlt]
        rw [if_pos hlt] at ht
        have hi1 : i + 1 < E.P.n := by
          by_cases eq : i = E.P.n - 1
          · rw [eq] at hlt; omega
          · omega
        exact ih (i + 1) S1 hc1 d2 (by omega) hi1 (by rw [e4, hS1]) (by rw [e3]; exact hcst) e7
          (by rw [e1]; exact hlab) (by rw [e2]; exact hptn) (by rw [e2]; exact hlast) e8 hrows ht
          ⟨a', b', c', e', by rw [r2, hd']⟩ ⟨w', by rw [z2, hz']⟩ (by rw [df2, hdf']) (by rw [m2]; exact himg')
      · rw [if_neg hlt]
        rw [if_neg hlt] at ht
        simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        exact cont d2 ⟨a', b', c', e', _, by rw [r2, hd']⟩ ⟨w', by rw [z2, hz']⟩ (by rw [df2, hdf'])
          (by rw [m2]; exact himg')
    by_cases hd0 : E.P.d x ≤ 0
    · rw [if_pos hd0]
      rw [show (E.P.d x).toNat = 0 by omega] at hR
      simp only [rowHits, Option.some.injEq, Prod.mk.injEq] at hR
      obtain ⟨rfl, rfl⟩ := hR
      exact at182 d1 ⟨_, _, _, _, by rw [r1, hd]⟩ ⟨w7, by rw [z1, hz]⟩ (by rw [df1, hdf]) (by rw [m1']; exact himg)
    · rw [if_neg hd0]
      have ersi : E.e + BitVec.ofNat 64 (E.P.v x) * 4#64 = E.e + BitVec.ofNat 64 (4 * E.P.v x) := by
        rw [Nat.mul_comm, BitVec.ofNat_mul]
      have ercx : (BitVec.ofInt 32 (E.P.d x)).setWidth 64 = BitVec.ofNat 64 (E.P.d x).toNat := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
      refine loop_row h { r0 with r13 := .ofBitVec (BitVec.ofNat 64 i) } z df Q m1 hm1 hr8 hr9 hr10 hr11 hr12 hr14 hr15
        hrbx hrdi S1 hc1 ?_ (E.P.d x).toNat (E.P.v x) S hc d1 hS1 hcst hvm hlab hptn hlast hrow
        (fun p hp => hrowe p hp) hhc hR (by omega) (by omega)
        ⟨_, _, by rw [r1, hd, ersi, ercx]⟩ ⟨w7, by rw [z1, hz]⟩ (by rw [df1, hdf]) (by rw [m1']; exact himg)
      rintro d4 ⟨a4, b4, c4, e4', hd4⟩ hz4 hdf4 himg4
      exact at182 d4 ⟨a4, b4, c4, e4', by rw [hd4]⟩ hz4 hdf4 himg4

/-- `.Lm1ok` to `.Lsort` for a nontrivial splitter: the nontrivial hit pass. -/
theorem part_hits_nt {s s2 : St} {hc : Nat} {d : MachineData} (hW : Wf E.P s) (hC : Cond E.P s)
    (ht : (pre E.P s).2.1 = false) (hS : Sel E (pre E.P s).1 false (pre E.P s).2.2 d)
    (hh : hitsOf E.P (pre E.P s).1 false (pre E.P s).2.2 = some (s2, hc))
    (Q : MachineState → Prop) (cont : ∀ d', Srt E false s2 hc d' → At 246 d' Q) : At 95 d Q := by
  have hn := h.n_lt
  obtain ⟨hlab, hcst, -, -, hmv1, hvm1⟩ := pre_facts E.P s hW.rng hW.mv1
  have hptn := pre_ptn E.P s
  have hisp : (pre E.P s).1 < E.P.n := by
    have hq : pre E.P s = ((pick E.P s).1, (pre E.P s).2) := by
      unfold pre; generalize pick E.P s = q; obtain ⟨_, _, _⟩ := q; rfl
    rw [hq]
    exact (pick_facts E.P s hW hC.1 (c := (pick E.P s).1) (triv := (pick E.P s).2.1) (s1 := (pick E.P s).2.2) rfl).1
  generalize (pre E.P s).1 = isp at hS hh hisp
  generalize hs1 : (pre E.P s).2.2 = s1 at hS hh hlab hcst hmv1 hvm1 hptn
  simp only [hitsOf, Bool.false_eq_true, ↓reduceIte] at hh
  obtain ⟨-, -, -, -, hlc2, hna2, -, -⟩ :=
    cellHits_same E.P h.vm1_le _ _ _ _ _ _ hh (by constructor <;> omega) hvm1 (by omega)
  refine At.seq (blk_m1ok d false hS.r14) fun d1 r1 z1 m1 df1 => ?_
  rw [if_neg (by decide)]
  have himg1 : E.Img s1 d1.dmem := by rw [m1]; exact hS.img
  have h132 : Mem.loadInt d1.dmem (E.A + 132#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    have := h.load_struct himg1 132 4 (by decide)
    have hf := h.f_n
    rw [show (E.A + 132 : BitVec 64) = E.A + 132#64 from rfl] at hf
    rw [show E.A + 132#64 = E.A + BitVec.ofNat 64 132 from rfl, this, hf, toNat_ofNat32' _ (by omega)]
  have h80 : Mem.loadInt d1.dmem (E.A + 80#64) 8 = some (E.vm1.toNat : Int) := by
    rw [show E.A + 80#64 = E.A + BitVec.ofNat 64 80 from rfl, h.load_struct himg1 80 8 (by decide)]; exact h.p_vm1
  have h152 : Mem.loadInt d1.dmem (E.A + 152#64) 4 = some ((BitVec.ofInt 32 s1.mv1).toNat : Int) := by
    rw [show E.A + 152#64 = E.A + BitVec.ofNat 64 (148 + 4 * 1) from rfl, h.load_tail himg1 1 (by decide),
      show tailf s1 1 = s1.mv1 by simp [tailf], toNat_ofInt32]
  refine At.seq (blk_ntinit d1 E.A E.vm1 (BitVec.ofInt 32 s1.mv1) E.P.n hn (by rw [r1]; exact hS.rdi) h132 h80 h152)
    fun d2 r2 z2 m2 df2 => ?_
  have hr15 : d2.regs.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64 := by
    rw [r2, r1, sw_ofInt32 E.P.level]; exact hS.r15
  have e13 : d2.regs.r13 = .ofBitVec (BitVec.ofNat 64 isp) := by
    rw [← show d2.regs.r13.toBitVec = BitVec.ofNat 64 isp by rw [r2, r1]; exact hS.r13]
  have e14 : d2.regs.rbp = .ofBitVec (BitVec.ofNat 64 0) := by rw [r2]
  refine loop_cell h d2.regs d2.zmms d2.df Q s1.mv1 hmv1 (by rw [r2, r1]; exact hS.r8) (by rw [r2, r1]; exact hS.r9)
    (by rw [r2, r1]; exact hS.r10) (by rw [r2, r1]; exact hS.r11) (by rw [r2, r1]; exact hS.r12) (by rw [r2])
    hr15 (by rw [r2]) (by rw [r2]) (by rw [z2]) s2 hc ?_ (E.P.n - isp) isp s1 0 d2 (by omega) hisp rfl
    (by rw [hcst]; exact hW.cst) hvm1 (by rw [hlab]; exact hW.lab) (by rw [hptn]; exact hW.rng.ptn)
    (by rw [hptn]; exact hW.last) (by omega) hW.rows hh
    ⟨d2.regs.rax, d2.regs.rdx, d2.regs.rsi, d2.regs.rcx, by rw [← e13, ← e14]⟩ ⟨d2.zmms.zmm7, rfl⟩ rfl
    (by rw [m2]; exact himg1)
  rintro d3 ⟨a3, b3, c3, e3, r3', hd3⟩ ⟨w3, hz3⟩ hdf3 himg3
  refine At.seq (blk_ntend d3 E.A (by rw [hz3, z2])) fun d4 r4 z4 m4 df4 => ?_
  exact cont d4 {
    rdi := by rw [r4]
    rsp := by rw [r4, hd3, r2, r1]; exact hS.rsp
    z := by rw [z4, hz3, z2, z1]; exact hS.z
    df := by rw [df4, hdf3, df2, df1]; exact hS.df
    r8 := by rw [r4, hd3, r2, r1]; exact hS.r8
    r9 := by rw [r4, hd3, r2, r1]; exact hS.r9
    r10 := by rw [r4, hd3, r2, r1]; exact hS.r10
    r11 := by rw [r4, hd3, r2, r1]; exact hS.r11
    r12 := by rw [r4, hd3, r2, r1]; exact hS.r12
    r15 := by rw [r4, hd3, r2, r1]; exact hS.r15
    rbp := by rw [r4, hd3]
    r14 := by rw [r4]; rfl
    z8 := by rw [z4, hz3, z2, z1, hlc2]; show vx d.regs.rbx.toBitVec = _; rw [hS.rbx]
    z9 := by rw [z4, hz3, z2, z1, hna2]; show vx d.regs.rbp.toBitVec = _; rw [hS.rbp]
    img := by rw [m4]; exact himg3 }

end

end NautyVerified.Hybrid.SgAsm
