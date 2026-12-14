import Track4.Sp.Fn.Sortints.Ins
import Track4.Sp.Fn.Sortindirect.PartDefs

/-!
# `sortints`'s partition block (`PartB`): cut points

Port of `Sortindirect/PartDefs.lean` (model `SortMathPart` with `Y := Yid`; the memory helpers
of `Sortindirect.Part` are generic and reused). gcc's registers for `sortints` (directive
indices of `sortintsProg`, `gen/sortints.map`):

* `PHead` (idx 46, `L4080a8`): head of the left scan: `rdi = xb = p + 4 b`, `r10 = xb + 4`,
  `r8 = xa = p + 4 aa`, `rbp = xc` with `rbp + 4 = p + 4 c`, `rdx = xd` with `rdx + 4 = p + 4 d`,
  `eax = v` (the key is read by `cmp %eax,(%rdi)`, not preloaded).
* `PRight` (idx 343, `L40849a`): head of the right scan, same registers and `rcx = xb`.
* `PExit` (idx 62, `L4080d2`): loop over, `rcx = xb`, `r8 = xa`, `rbp = xc`, `rdx = xd`, `eax = v`.
* `PRunL` (idx 143, `L4081e3`): after the left block move; `r10d = ba`, `r13d = dc` (spilled at
  `-0x70`/`-0x6c(%rsp)`), `rcx = xb`, `rdx = xd`, `eax = v`.
* `PRunR` (idx 219, `L4082de`): the array is `(partition …).1`, `r10d = ba`, `r13d = dc`.

Throughout: `r15 = x0`, `r14d = nn`, `r9d = top`, `r11d = top + 1`, `nn` spilled at `-0x78(%rsp)`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortints.Part

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath Track4.Sp.Fn.Sortints
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC

/-! ## Model -/

/-- The pivot of the current segment. -/
abbrev PV (P : Par) (a : Array Nat) (s0 nn : Nat) : Nat := pivot a Yid s0 nn

/-- The final state of the partition loop. -/
abbrev PT (P : Par) (a : Array Nat) (s0 nn : Nat) : Array Nat × Nat × Nat × Nat × Nat :=
  iterF (bodyP Yid (PV P a s0 nn) nn) (nn + 1) (a, s0, s0, s0 + nn, s0 + nn)

/-- The cursors' order inside the segment. -/
def Bd (s0 nn aa b c d : Nat) : Prop := s0 ≤ aa ∧ aa ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ s0 + nn

/-- The segment's entries are `int`s; the array keeps its size. -/
def VB (P : Par) (s0 nn : Nat) (x : Array Nat) : Prop :=
  x.size = P.X.size ∧ ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31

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

theorem yid_size : Yid.size = 2 ^ 31 := by
  unfold Yid; simp only [Array.size_range]

theorem yid31 (i : Nat) : Yid[i]! < 2 ^ 31 := by
  by_cases h : i < 2 ^ 31
  · rw [yid_get h]; exact h
  · rw [getElem!_neg Yid i (by rw [yid_size]; exact h)]; decide

theorem pv31 (P : Par) (a : Array Nat) (s0 nn : Nat) : PV P a s0 nn < 2 ^ 31 := by
  unfold PV pivot
  split
  · exact Sortindirect.Part.median_lt (yid31 _) (yid31 _) (yid31 _)
  · exact Sortindirect.Part.median_lt
      (Sortindirect.Part.median_lt (yid31 _) (yid31 _) (yid31 _))
      (Sortindirect.Part.median_lt (yid31 _) (yid31 _) (yid31 _))
      (Sortindirect.Part.median_lt (yid31 _) (yid31 _) (yid31 _))

/-! ## Machine state -/

/-- `Base` with the three spilled locals explicit. -/
def BaseL (P : Par) (x : Array Nat) (A L : Nat → Int) (l0 l1 l2 : Int) (s : MachineData) :
    Prop :=
  ∃ vs, SortFrame.SavedOk P.t vs ∧ s.regs.rsp.toBitVec = P.t.regs.rsp.toBitVec - 0x250 ∧
    s.df = false ∧
    (s.dmem =⋆ SortFrame.Fr P.t.regs.rsp.toBitVec vs l0 l1 l2 A L P.ra
      (CellsAt 4 P.p (arrInt x) P.X.size ⋆ P.R))

theorem BaseL.base {P : Par} {x : Array Nat} {A L : Nat → Int} {l0 l1 l2 : Int} {s : MachineData}
    (h : BaseL P x A L l0 l1 l2 s) : Base P x A L s := by
  obtain ⟨vs, h1, h2, h3, h5⟩ := h
  exact ⟨vs, l0, l1, l2, h1, h2, h3, h5⟩

/-- The registers fixed during the block and the stack below the popped entry. -/
def PCm (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (A L : Nat → Int) (s : MachineData) :
    Prop :=
  StkOk P.p A L rest ∧ BitVec.ofInt 64 (A rest.length) = P.p + BitVec.ofNat 64 (4 * s0) ∧
    s.regs.r15.toBitVec = P.p + BitVec.ofNat 64 (4 * s0) ∧
    s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 nn ∧
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length ∧
    s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (rest.length + 1)

/-- During the scans: array `x`, `nn` spilled at `-0x78(%rsp)`. -/
def PS (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (x : Array Nat) (s : MachineData) :
    Prop :=
  ∃ A L l1 l2, BaseL P x A L (nn : Int) l1 l2 s ∧ PCm P s0 nn rest A L s ∧ VB P s0 nn x

/-- After the scans: also `ba`, `dc` spilled. -/
def PSb (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (x : Array Nat) (ba dc : Nat)
    (s : MachineData) : Prop :=
  ∃ A L, BaseL P x A L (nn : Int) (ba : Int) (dc : Int) s ∧ PCm P s0 nn rest A L s ∧
    VB P s0 nn x

/-- `L4080a8` (idx 46): head of the left scan at `b < c`. -/
def PHead (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (g f : Nat)
    (x : Array Nat) (aa b c d : Nat) (s : MachineData) : Prop :=
  PS P s0 nn rest x s ∧ PT P a s0 nn = contL Yid (PV P a s0 nn) nn g f x aa b c d ∧
    Bd s0 nn aa b c d ∧ b < c ∧ c - b ≤ f ∧ c - b < g ∧
    s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * b) ∧
    s.regs.r10.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4 ∧
    s.regs.rbp.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * c) ∧
    s.regs.rdx.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d) ∧
    s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * aa) ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn)

/-- `L40849a` (idx 343): head of the right scan; the entry at `b` is above the pivot. -/
def PRight (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (g f : Nat)
    (x : Array Nat) (aa b c d : Nat) (s : MachineData) : Prop :=
  PS P s0 nn rest x s ∧ PT P a s0 nn = contR Yid (PV P a s0 nn) nn g x aa b c d f ∧
    Bd s0 nn aa b c d ∧ c - b ≤ f ∧ c - b < g ∧ (b < c → PV P a s0 nn < Yid[x[b]!]!) ∧
    s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * b) ∧
    s.regs.r10.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4 ∧
    s.regs.rbp.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * c) ∧
    s.regs.rdx.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d) ∧
    s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * aa) ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn) ∧
    s.regs.rcx.toBitVec = P.p + BitVec.ofNat 64 (4 * b)

/-- `L4080d2` (idx 62): the partition loop is over with state `PT = (x, aa, b, c, d)`. -/
def PExit (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) :
    Prop :=
  ∃ x aa b c d, PT P a s0 nn = (x, aa, b, c, d) ∧ c ≤ b ∧ Bd s0 nn aa b c d ∧
    PS P s0 nn rest x s ∧
    s.regs.rcx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) ∧
    s.regs.rbp.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * c) ∧
    s.regs.rdx.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d) ∧
    s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * aa) ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn)

/-- `L4081e3` (idx 143): after the left block move (= `swapRun`, by `Cuts.left_eq`). -/
def PRunL (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) :
    Prop :=
  ∃ x aa b c d, PT P a s0 nn = (x, aa, b, c, d) ∧ c ≤ b ∧ Bd s0 nn aa b c d ∧
    PSb P s0 nn rest (swapRun s0 (b - min (aa - s0) (b - aa)) (min (aa - s0) (b - aa)) x)
      (b - aa) (d - c) s ∧
    s.regs.rcx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) ∧
    s.regs.rdx.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d) ∧
    s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (b - aa) ∧
    s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (d - c) ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn)

/-- `L4082de` (idx 219): the partition is done. -/
def PRunR (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) :
    Prop :=
  PSb P s0 nn rest (partition a Yid s0 nn).1 (partition a Yid s0 nn).2.1
      (partition a Yid s0 nn).2.2 s ∧
    s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (partition a Yid s0 nn).2.1 ∧
    s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (partition a Yid s0 nn).2.2

theorem ps_of {P : Par} {s0 nn : Nat} {rest : List (Nat × Nat)} {x : Array Nat} {s st : MachineData}
    (h : PS P s0 nn rest x s) (e1 : st.regs.rsp = s.regs.rsp) (e2 : st.df = s.df)
    (e4 : st.dmem = s.dmem) (e5 : st.regs.r15 = s.regs.r15) (e6 : st.regs.r14 = s.regs.r14)
    (e7 : st.regs.r9 = s.regs.r9) (e8 : st.regs.r11 = s.regs.r11) :
    PS P s0 nn rest x st := by
  obtain ⟨A, L, l1, l2, ⟨vs, h1, h2, h3, h5⟩, ⟨c1, c2, c3, c4, c5, c6⟩, hv⟩ := h
  exact ⟨A, L, l1, l2, ⟨vs, h1, by rw [e1, h2], by rw [e2, h3], by rw [e4]; exact h5⟩,
    ⟨c1, c2, by rw [e5, c3], by rw [e6, c4], by rw [e7, c5], by rw [e8, c6]⟩, hv⟩

theorem psb_of {P : Par} {s0 nn : Nat} {rest : List (Nat × Nat)} {x : Array Nat} {ba dc : Nat}
    {s st : MachineData}
    (h : PSb P s0 nn rest x ba dc s) (e1 : st.regs.rsp = s.regs.rsp) (e2 : st.df = s.df)
    (e4 : st.dmem = s.dmem) (e5 : st.regs.r15 = s.regs.r15) (e6 : st.regs.r14 = s.regs.r14)
    (e7 : st.regs.r9 = s.regs.r9) (e8 : st.regs.r11 = s.regs.r11) :
    PSb P s0 nn rest x ba dc st := by
  obtain ⟨A, L, ⟨vs, h1, h2, h3, h5⟩, ⟨c1, c2, c3, c4, c5, c6⟩, hv⟩ := h
  exact ⟨A, L, ⟨vs, h1, by rw [e1, h2], by rw [e2, h3], by rw [e4]; exact h5⟩,
    ⟨c1, c2, by rw [e5, c3], by rw [e6, c4], by rw [e7, c5], by rw [e8, c6]⟩, hv⟩

/-- At the loop exit the model's cut regions hold (`cutsP`); with the identity keys the
left and right `= v` regions hold the pivot itself (the runs copy `v` rather than swap). -/
theorem exit_cuts (P : Par) (a : Array Nat) (s0 nn : Nat) (hN : s0 + nn ≤ a.size)
    {x : Array Nat} {aa b c d : Nat} (hT : PT P a s0 nn = (x, aa, b, c, d)) :
    Hex.GraphIso.Nauty.Sparse.Sort.Cuts x Yid s0 (s0 + nn) (PV P a s0 nn) aa b c d := by
  have h := cutsP Yid s0 (s0 + nn) (PV P a s0 nn) nn (nn + 1) a s0 s0 (s0 + nn) (s0 + nn)
    (Hex.GraphIso.Nauty.Sparse.Sort.Cuts.initial a Yid s0 (s0 + nn) _ (by omega)) hN (by omega)
  unfold PT at hT
  rw [hT] at h
  exact h

end Track4.Sp.Fn.Sortints.Part
