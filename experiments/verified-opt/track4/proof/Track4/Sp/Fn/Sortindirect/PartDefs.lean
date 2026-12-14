import Track4.Sp.Fn.Sortindirect.Pop
import Track4.Sp.Fn.Sortindirect.Vals

/-!
# `sortindirect`'s partition block (`PartB`): cut points and memory helpers

The block `L407930 … ` (`nn > 10`) is cut at

* `PHead` (idx 50, `L4079b0`): the head of the left scan, model `contL` (`SortMathPart`);
* `PRight` (idx 350, `L407db9`): the head of the right scan, model `contR`;
* `PExit` (idx 66, `L4079e2`): the partition loop is over, the model state is the loop's
  final state `PT` (`c ≤ b`);
* `PRunL` (idx 147, `L407af3`): after the left block swap;
* `PRunR` (idx 223, `L407be9`): after the right block swap, the array is `(partition …).1`,
  `r10d = ba`, `r11d = dc`, spilled at `-0x70(%rsp)`, `-0x6c(%rsp)`.

Machine cursors: `r8 = xb = p + 4 b`, `r11 = xa = p + 4 a`, `rdi = xc` with `rdi + 4 = p + 4 c`,
`rax = xd` with `rax + 4 = p + 4 d` (the model's `c`, `d` are exclusive).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortindirect.Part

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath Track4.Sp.Fn.Sortindirect
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC

/-! ## Model -/

/-- The pivot of the current segment. -/
abbrev PV (P : Par) (a : Array Nat) (s0 nn : Nat) : Nat := pivot a P.Y s0 nn

/-- The final state of the partition loop. -/
abbrev PT (P : Par) (a : Array Nat) (s0 nn : Nat) : Array Nat × Nat × Nat × Nat × Nat :=
  iterF (bodyP P.Y (PV P a s0 nn) nn) (nn + 1) (a, s0, s0, s0 + nn, s0 + nn)

/-- The cursors' order inside the segment. -/
def Bd (s0 nn aa b c d : Nat) : Prop := s0 ≤ aa ∧ aa ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ s0 + nn

/-- The segment's entries index `Y`; the array keeps its size. -/
def VB (P : Par) (s0 nn : Nat) (x : Array Nat) : Prop :=
  x.size = P.X.size ∧ ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size

theorem vb_swap {P : Par} {s0 nn : Nat} {x : Array Nat} (h : VB P s0 nn x) {i j : Nat}
    (hi1 : s0 ≤ i) (hi2 : i < s0 + nn) (hj1 : s0 ≤ j) (hj2 : j < s0 + nn)
    (hN : s0 + nn ≤ P.X.size) : VB P s0 nn (x.swapIfInBounds i j) := by
  have hs := h.1
  refine ⟨by simp [h.1], fun k hk1 hk2 => ?_⟩
  rw [Hex.GraphIso.Nauty.Sparse.Sort.get_swap x i j k (by omega) (by omega) (by omega)]
  split
  · exact h.2 j hj1 hj2
  · split
    · exact h.2 i hi1 hi2
    · exact h.2 k hk1 hk2

theorem vb_swapRun {P : Par} {s0 nn : Nat} {x : Array Nat} (h : VB P s0 nn x) (p q k : Nat)
    (hp1 : s0 ≤ p) (hp2 : p + k ≤ s0 + nn) (hq1 : s0 ≤ q) (hq2 : q + k ≤ s0 + nn)
    (hN : s0 + nn ≤ P.X.size) : VB P s0 nn (swapRun p q k x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [swapRun_succ]
    exact vb_swap (ih (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) hN

theorem y31 {P : Par} (hok : P.Ok) (i : Nat) : P.Y[i]! < 2 ^ 31 := by
  by_cases h : i < P.Y.size
  · exact hok.2.2.2.2.1 i h
  · rw [getElem!_neg P.Y i h]; decide

theorem median_lt {a b c M : Nat} (ha : a < M) (hb : b < M) (hc : c < M) : median a b c < M := by
  unfold median; split <;> (try split) <;> (try split) <;> omega

theorem pv31 {P : Par} (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) : PV P a s0 nn < 2 ^ 31 := by
  unfold PV pivot
  have := y31 hok
  split
  · exact median_lt (this _) (this _) (this _)
  · exact median_lt (median_lt (this _) (this _) (this _)) (median_lt (this _) (this _) (this _))
      (median_lt (this _) (this _) (this _))

/-! ## Machine state -/

/-- `Base` with the three spilled locals explicit. -/
def BaseL (P : Par) (x : Array Nat) (A L : Nat → Int) (l0 l1 l2 : Int) (s : MachineData) :
    Prop :=
  ∃ vs, SortFrame.SavedOk P.t vs ∧ s.regs.rsp.toBitVec = P.t.regs.rsp.toBitVec - 0x250 ∧
    s.df = false ∧ s.regs.r12.toBitVec = P.q ∧
    (s.dmem =⋆ SortFrame.Fr P.t.regs.rsp.toBitVec vs l0 l1 l2 A L P.ra
      (CellsAt 4 P.p (arrInt x) P.X.size ⋆ (CellsAt 4 P.q (arrInt P.Y) P.Y.size ⋆ P.R)))

theorem BaseL.base {P : Par} {x : Array Nat} {A L : Nat → Int} {l0 l1 l2 : Int} {s : MachineData}
    (h : BaseL P x A L l0 l1 l2 s) : Base P x A L s := by
  obtain ⟨vs, h1, h2, h3, h4, h5⟩ := h
  exact ⟨vs, l0, l1, l2, h1, h2, h3, h4, h5⟩

/-- The registers fixed during the block and the stack below the popped entry. -/
def PCm (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (A L : Nat → Int) (s : MachineData) :
    Prop :=
  StkOk P.p A L rest ∧ BitVec.ofInt 64 (A rest.length) = P.p + BitVec.ofNat 64 (4 * s0) ∧
    s.regs.r13.toBitVec = P.p + BitVec.ofNat 64 (4 * s0) ∧
    s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 nn ∧
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length ∧
    s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 (rest.length + 1)

/-- During the scans: array `x`, `nn` spilled at `-0x78(%rsp)`. -/
def PS (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (x : Array Nat) (s : MachineData) :
    Prop :=
  ∃ A L l1 l2, BaseL P x A L (nn : Int) l1 l2 s ∧ PCm P s0 nn rest A L s ∧ VB P s0 nn x

/-- After the scans: also `ba`, `dc` spilled. -/
def PSb (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (x : Array Nat) (ba dc : Nat)
    (s : MachineData) : Prop :=
  ∃ A L, BaseL P x A L (nn : Int) (ba : Int) (dc : Int) s ∧ PCm P s0 nn rest A L s ∧
    VB P s0 nn x

/-- `L4079b0` (idx 50): head of the left scan at `b < c`, key `ecx = y[x[b]]`. -/
def PHead (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (g f : Nat)
    (x : Array Nat) (aa b c d : Nat) (s : MachineData) : Prop :=
  PS P s0 nn rest x s ∧ PT P a s0 nn = contL P.Y (PV P a s0 nn) nn g f x aa b c d ∧
    Bd s0 nn aa b c d ∧ b < c ∧ c - b ≤ f ∧ c - b < g ∧
    s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * b) ∧
    s.regs.rbx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4 ∧
    s.regs.rdi.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * c) ∧
    s.regs.rax.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d) ∧
    s.regs.r11.toBitVec = P.p + BitVec.ofNat 64 (4 * aa) ∧
    s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.Y[x[b]!]! ∧
    s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn)

/-- `L407db9` (idx 350): head of the right scan; the key at `b` is above the pivot. -/
def PRight (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (g f : Nat)
    (x : Array Nat) (aa b c d : Nat) (s : MachineData) : Prop :=
  PS P s0 nn rest x s ∧ PT P a s0 nn = contR P.Y (PV P a s0 nn) nn g x aa b c d f ∧
    Bd s0 nn aa b c d ∧ c - b ≤ f ∧ c - b < g ∧ (b < c → PV P a s0 nn < P.Y[x[b]!]!) ∧
    s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * b) ∧
    s.regs.rdx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) ∧
    s.regs.rbx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4 ∧
    s.regs.rdi.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * c) ∧
    s.regs.rax.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d) ∧
    s.regs.r11.toBitVec = P.p + BitVec.ofNat 64 (4 * aa) ∧
    s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn)

/-- `L4079e2` (idx 66): the partition loop is over with state `PT = (x, aa, b, c, d)`. -/
def PExit (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) :
    Prop :=
  ∃ x aa b c d, PT P a s0 nn = (x, aa, b, c, d) ∧ c ≤ b ∧ Bd s0 nn aa b c d ∧
    PS P s0 nn rest x s ∧
    s.regs.rdx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) ∧
    s.regs.rdi.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * c) ∧
    s.regs.rax.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d) ∧
    s.regs.r11.toBitVec = P.p + BitVec.ofNat 64 (4 * aa)

/-- `L407af3` (idx 147): after the left block swap. -/
def PRunL (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) :
    Prop :=
  ∃ x aa b c d, PT P a s0 nn = (x, aa, b, c, d) ∧ c ≤ b ∧ Bd s0 nn aa b c d ∧
    PSb P s0 nn rest (swapRun s0 (b - min (aa - s0) (b - aa)) (min (aa - s0) (b - aa)) x)
      (b - aa) (d - c) s ∧
    s.regs.rdx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) ∧
    s.regs.rax.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d) ∧
    s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (b - aa) ∧
    s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (d - c)

/-- `L407be9` (idx 223): the partition is done. -/
def PRunR (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) :
    Prop :=
  PSb P s0 nn rest (partition a P.Y s0 nn).1 (partition a P.Y s0 nn).2.1
      (partition a P.Y s0 nn).2.2 s ∧
    s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (partition a P.Y s0 nn).2.1 ∧
    s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (partition a P.Y s0 nn).2.2

theorem ps_of {P : Par} {s0 nn : Nat} {rest : List (Nat × Nat)} {x : Array Nat} {s st : MachineData}
    (h : PS P s0 nn rest x s) (e1 : st.regs.rsp = s.regs.rsp) (e2 : st.df = s.df)
    (e3 : st.regs.r12 = s.regs.r12) (e4 : st.dmem = s.dmem) (e5 : st.regs.r13 = s.regs.r13)
    (e6 : st.regs.r15 = s.regs.r15) (e7 : st.regs.r9 = s.regs.r9) (e8 : st.regs.r14 = s.regs.r14) :
    PS P s0 nn rest x st := by
  obtain ⟨A, L, l1, l2, ⟨vs, h1, h2, h3, h4, h5⟩, ⟨c1, c2, c3, c4, c5, c6⟩, hv⟩ := h
  exact ⟨A, L, l1, l2, ⟨vs, h1, by rw [e1, h2], by rw [e2, h3], by rw [e3, h4], by rw [e4]; exact h5⟩,
    ⟨c1, c2, by rw [e5, c3], by rw [e6, c4], by rw [e7, c5], by rw [e8, c6]⟩, hv⟩

theorem psb_of {P : Par} {s0 nn : Nat} {rest : List (Nat × Nat)} {x : Array Nat} {ba dc : Nat}
    {s st : MachineData}
    (h : PSb P s0 nn rest x ba dc s) (e1 : st.regs.rsp = s.regs.rsp) (e2 : st.df = s.df)
    (e3 : st.regs.r12 = s.regs.r12) (e4 : st.dmem = s.dmem) (e5 : st.regs.r13 = s.regs.r13)
    (e6 : st.regs.r15 = s.regs.r15) (e7 : st.regs.r9 = s.regs.r9) (e8 : st.regs.r14 = s.regs.r14) :
    PSb P s0 nn rest x ba dc st := by
  obtain ⟨A, L, ⟨vs, h1, h2, h3, h4, h5⟩, ⟨c1, c2, c3, c4, c5, c6⟩, hv⟩ := h
  exact ⟨A, L, ⟨vs, h1, by rw [e1, h2], by rw [e2, h3], by rw [e3, h4], by rw [e4]; exact h5⟩,
    ⟨c1, c2, by rw [e5, c3], by rw [e6, c4], by rw [e7, c5], by rw [e8, c6]⟩, hv⟩

/-! ## Memory helpers -/

theorem x_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {p : BitVec 64} {x : Array Nat} {N : Nat} {Rest : Mem 64 → Prop}
    (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra (CellsAt 4 p (arrInt x) N ⋆ Rest)) {j : Nat} (hj : j < N) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt x j)).At (cellAddr 4 p j)) ⋆ F := by
  rw [fr_rest] at h
  exact CellsAt.load h hj

theorem y_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {p q : BitVec 64} {x y : Array Nat} {N M : Nat} {Rest : Mem 64 → Prop}
    (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra (CellsAt 4 p (arrInt x) N ⋆ (CellsAt 4 q (arrInt y) M ⋆ Rest)))
    {j : Nat} (hj : j < M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt y j)).At (cellAddr 4 q j)) ⋆ F := by
  rw [fr_rest, fr_rest] at h
  exact CellsAt.load₃ (A := emp) (by rw [emp_sep]; exact h) hj

theorem arrInt_set (x : Array Nat) (j v : Nat) (hj : j < x.size) :
    arrInt (x.set! j v) = upd (arrInt x) j (v : Int) := by
  funext k
  unfold arrInt upd
  by_cases hk : k = j
  · subst hk; simp [Array.set!, Array.setIfInBounds, hj]
  · simp only [hk, ite_false]
    rw [Array.getElem!_set!_ne]; omega

/-- A swap is two stores: first `i := x[j]`, then `j := x[i]`. -/
theorem swap_set (x : Array Nat) (i j : Nat) (hi : i < x.size) (hj : j < x.size) :
    x.swapIfInBounds i j = (x.set! i x[j]!).set! j x[i]! := by
  apply Array.ext
  · simp
  · intro k h1 h2
    have e1 := Hex.GraphIso.Nauty.Sparse.Sort.get_swap x i j k hi hj (by simpa using h1)
    rw [getElem!_pos _ k h1] at e1
    rw [e1]
    have hs : (x.set! i x[j]!).size = x.size := by simp
    by_cases hkj : k = j
    · subst hkj
      simp only [Array.set!, Array.setIfInBounds, hj, dite_true, Array.getElem_set_self]
      split <;> simp_all
    · rw [← getElem!_pos ((x.set! i x[j]!).set! j x[i]!) k h2, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hkj)]
      by_cases hki : k = i
      · subst hki; simp [Array.set!, Array.setIfInBounds, hi, hkj]
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hki)]; simp [hki, hkj]

theorem x_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {p : BitVec 64} {x : Array Nat} {Rest : Mem 64 → Prop}
    {N : Nat} (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra (CellsAt 4 p (arrInt x) N ⋆ Rest)) {j : Nat}
    (hj : j < x.size) (hjN : j < N) (v : Nat) :
    m.storeInt (cellAddr 4 p j) 4 (v : Int) =⋆
      SortFrame.Fr r vs l0 l1 l2 A L ra (CellsAt 4 p (arrInt (x.set! j v)) N ⋆ Rest) := by
  rw [fr_rest] at h ⊢
  rw [arrInt_set x j v hj]
  exact CellsAt.store h hjN _

/-- The three spilled locals: `l0` at `r - 0x2c8` (8 bytes), `l1`, `l2` at `r - 0x2c0`,
`r - 0x2bc` (4 bytes). -/
theorem fr_l0 (r : BitVec 64) (vs : Nat → Int) (l1 l2 : Int) (A L : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) : ∃ F, ∀ l0, SortFrame.Fr r vs l0 l1 l2 A L ra Rest = cell 8 (r - 0x2c8) l0 ⋆ F :=
  ⟨CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (StkAt (r - 0x2b8) A L 40 ⋆
    (cell 4 (r - 0x2c0) l1 ⋆ (cell 4 (r - 0x2bc) l2 ⋆
    (Owned 8 (r - 720) ⋆ (RetCell ra r ⋆ Rest)))))), fun l0 => by
    unfold SortFrame.Fr
    rw [sep_comm_l (StkAt _ _ _ _), sep_comm_l (Owned 8 (r - 56)), sep_comm_l (CellsAt 8 _ _ _)]⟩

theorem fr_l1 (r : BitVec 64) (vs : Nat → Int) (l0 l2 : Int) (A L : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) : ∃ F, ∀ l1, SortFrame.Fr r vs l0 l1 l2 A L ra Rest = cell 4 (r - 0x2c0) l1 ⋆ F :=
  ⟨CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (StkAt (r - 0x2b8) A L 40 ⋆
    (cell 8 (r - 0x2c8) l0 ⋆ (cell 4 (r - 0x2bc) l2 ⋆
    (Owned 8 (r - 720) ⋆ (RetCell ra r ⋆ Rest)))))), fun l1 => by
    unfold SortFrame.Fr
    rw [sep_comm_l (cell 8 _ _), sep_comm_l (StkAt _ _ _ _), sep_comm_l (Owned 8 (r - 56)),
      sep_comm_l (CellsAt 8 _ _ _)]⟩

theorem fr_l2 (r : BitVec 64) (vs : Nat → Int) (l0 l1 : Int) (A L : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) : ∃ F, ∀ l2, SortFrame.Fr r vs l0 l1 l2 A L ra Rest = cell 4 (r - 0x2bc) l2 ⋆ F :=
  ⟨CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (StkAt (r - 0x2b8) A L 40 ⋆
    (cell 8 (r - 0x2c8) l0 ⋆ (cell 4 (r - 0x2c0) l1 ⋆
    (Owned 8 (r - 720) ⋆ (RetCell ra r ⋆ Rest)))))), fun l2 => by
    unfold SortFrame.Fr
    rw [sep_comm_l (cell 4 (r - 0x2c0) _), sep_comm_l (cell 8 _ _), sep_comm_l (StkAt _ _ _ _),
      sep_comm_l (Owned 8 (r - 56)), sep_comm_l (CellsAt 8 _ _ _)]⟩

theorem l0_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 l0).At (r - 0x2c8)) ⋆ F := by
  obtain ⟨F, hF⟩ := fr_l0 r vs l1 l2 A L ra Rest
  rw [hF] at h; exact ⟨F, h⟩

theorem l0_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra Rest) (v : Int) :
    m.storeInt (r - 0x2c8) 8 v =⋆ SortFrame.Fr r vs v l1 l2 A L ra Rest := by
  obtain ⟨F, hF⟩ := fr_l0 r vs l1 l2 A L ra Rest
  rw [hF] at h ⊢
  exact Mem.storeInt_sep _ 8 _ _ m ⟨h, Int.toBytes_length _ _⟩ v

theorem l1_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 l1).At (r - 0x2c0)) ⋆ F := by
  obtain ⟨F, hF⟩ := fr_l1 r vs l0 l2 A L ra Rest
  rw [hF] at h; exact ⟨F, h⟩

theorem l1_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra Rest) (v : Int) :
    m.storeInt (r - 0x2c0) 4 v =⋆ SortFrame.Fr r vs l0 v l2 A L ra Rest := by
  obtain ⟨F, hF⟩ := fr_l1 r vs l0 l2 A L ra Rest
  rw [hF] at h ⊢
  exact Mem.storeInt_sep _ 4 _ _ m ⟨h, Int.toBytes_length _ _⟩ v

theorem l2_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 l2).At (r - 0x2bc)) ⋆ F := by
  obtain ⟨F, hF⟩ := fr_l2 r vs l0 l1 A L ra Rest
  rw [hF] at h; exact ⟨F, h⟩

theorem l2_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra Rest) (v : Int) :
    m.storeInt (r - 0x2bc) 4 v =⋆ SortFrame.Fr r vs l0 l1 v A L ra Rest := by
  obtain ⟨F, hF⟩ := fr_l2 r vs l0 l1 A L ra Rest
  rw [hF] at h ⊢
  exact Mem.storeInt_sep _ 4 _ _ m ⟨h, Int.toBytes_length _ _⟩ v

/-! ## Values and addresses -/

theorem sext32 (v : Nat) (h : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int)))) = BitVec.ofNat 64 v := by
  rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  rw [BitVec.toInt_eq_toNat_of_msb, BitVec.toInt_eq_toNat_of_msb]
  · simp only [BitVec.toNat_ofNat]; omega
  · simp [BitVec.msb_eq_decide]; omega
  · simp [BitVec.msb_eq_decide]; omega

theorem ld32 (v : Nat) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int))) = BitVec.ofNat 32 v := by
  rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]

theorem toInt64_ofNat {v : Nat} (h : v < 2 ^ 63) : (BitVec.ofNat 64 v).toInt = v := by
  rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega

theorem ofNat64_toNat (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by simp

theorem sw32_ofNat (v : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `p + 4b = p + 4a + 0 + c` when `4a + c = 4b`. -/
theorem addrD (p : BitVec 64) (a b : Nat) (c : Int) (hc : 4 * (a : Int) + c = 4 * (b : Int)) :
    p + BitVec.ofNat 64 (4 * b) = p + BitVec.ofNat 64 (4 * a) + BitVec.ofInt 64 0 + BitVec.ofInt 64 c := by
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  congr 2
  push_cast
  omega

/-- The address of `y[v]` as the machine computes it (`(%r12,%rax,4)`). -/
theorem addrY (q : BitVec 64) (v : Nat) (h : v < 2 ^ 63) :
    q + BitVec.ofNat 64 (4 * v) = q + BitVec.ofInt 64 ((BitVec.ofNat 64 v).toInt * ((4 : Nat) : Int)) + BitVec.ofInt 64 0 := by
  rw [toInt64_ofNat h, ← BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofInt_add]
  congr 2
  push_cast
  omega

/-- Moving a cursor: `p + 4(b + k) = p + 4b + 4k` as bit vectors. -/
theorem addrK (p : BitVec 64) (b k : Nat) :
    p + BitVec.ofNat 64 (4 * (b + k)) = p + BitVec.ofNat 64 (4 * b) + BitVec.ofNat 64 (4 * k) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

/-! ## Unsigned pointer comparisons -/

/-- `jbe` after `cmp y, x`. -/
theorem cond_be64 (x y : BitVec 64) :
    (((x - y).unsigned != x.unsigned - y.unsigned) || (x - y == BitVec.zero 64)) =
      decide (x.toNat ≤ y.toNat) := by
  have h1 := Track4.cond_b64 x y
  have h2 := Track4.cond_z64 x y
  simp only [BitVec.unsigned] at *
  rw [h1, h2]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp only [h, decide_false, Bool.or_false]
    by_cases hl : x.toNat < y.toNat
    · simp [hl]; omega
    · simp [hl]; omega

theorem tn_add (p : BitVec 64) (k : Nat) (h : p.toNat + k < 2 ^ 64) :
    (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem tn_m4 (y p : BitVec 64) (k : Nat) (e : y + 4 = p + BitVec.ofNat 64 k) (h1 : 4 ≤ p.toNat + k)
    (h2 : p.toNat + k < 2 ^ 64) : y.toNat + 4 = p.toNat + k := by
  have := congrArg BitVec.toNat e
  rw [tn_add p k h2, BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 from rfl] at this
  have := y.isLt
  omega

theorem m4_of (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 (4 * k) + 4 = p + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

end Track4.Sp.Fn.Sortindirect.Part
