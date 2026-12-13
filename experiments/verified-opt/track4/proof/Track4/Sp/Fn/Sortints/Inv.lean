import Track4.Sp.Fn.SortFrame
import Track4.Sp.Fn.SortintsProg
import Track4.Sp.Fn.SortMathPart
import Track4.Sparse.All
import Track4.Fn.Nextelement
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `sortints`: the cut points of the work-stack loop and their assembly

Same structure as `Sortindirect/Inv.lean` (the two functions share the algorithm and the frame)
with the identity keys `Yid`, no key array, and gcc's register choice for `sortints`
(directive indices of `sortintsProg`, see `gen/sortints.map` in the scratch project):

* `AtDisp` at idx 18 (`L408040`, `nn > 10`: partition) or idx 246 (`L408343`, `nn ≤ 10`:
  insertion): `r15 = x0 = p + 4 s0`, `r14d = nn`, `r9d = top = |rest|`, `r11d = top + 1`, the
  entries below in the stack array, entry `top` still holds `x0`.
* `AtNext` at idx 323 (`L408461`: `test r9d; je ret; pop`), `r9d = |stk|`.
* `AtPop` at idx 240 (`L40832c`): `rax = |stk| - 1`, `r11d = |stk|`, `r14d = len of the top`.

The machine computes `Sort.indirect X Yid start len` (`DoneI`); `Sortints.lean` turns that into
`SortintsC`'s post with `post_of_indirect`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortints

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath
open Hex.GraphIso.Nauty.Sparse.Sort

/-- Identity keys on the `int` range. -/
@[irreducible] def Yid : Array Nat := Array.range (2 ^ 31)

theorem yid_get {i : Nat} (h : i < 2 ^ 31) : Yid[i]! = i := by
  unfold Yid
  simp [getElem!_pos (Array.range (2 ^ 31)) i (by simpa using h)]

/-- Returned to `ra` with the array sorted as `Sort.indirect X Yid start len`. -/
def DoneI (t : MachineData) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (st : MachineState) : Prop :=
  st.pc = ra ∧
    SysV.Ret sortD (CellsAt 4 p (arrInt (Hex.GraphIso.Nauty.Sparse.Sort.indirect X Yid start len))
      X.size ⋆ R) ra t st.data

/-- The parameters of one call. -/
structure Par where
  t : MachineData
  p : BitVec 64
  X : Array Nat
  start : Nat
  len : Nat
  R : Mem 64 → Prop
  ra : Int64

/-- The model invariant of the loop. -/
abbrev Par.Out (P : Par) (a : Array Nat) (stk : List (Nat × Nat)) : Prop :=
  Outer P.X.size P.start (P.start + P.len) P.len Yid (indirect P.X Yid P.start P.len) a stk

/-- The machine's stack array holds `stk` (bottom first). -/
def StkOk (p : BitVec 64) (A L : Nat → Int) (stk : List (Nat × Nat)) : Prop :=
  ∀ i < stk.length, BitVec.ofInt 64 (A i) = p + BitVec.ofNat 64 (4 * (stk.reverse[i]!).1) ∧
    L i = ((stk.reverse[i]!).2 : Int)

/-- Saved registers, stack pointer, and the memory with the array as `a`. -/
def Base (P : Par) (a : Array Nat) (A L : Nat → Int) (s : MachineData) : Prop :=
  ∃ vs l0 l1 l2, SavedOk P.t vs ∧ s.regs.rsp.toBitVec = P.t.regs.rsp.toBitVec - 0x250 ∧
    s.df = false ∧
    (s.dmem =⋆ Fr P.t.regs.rsp.toBitVec vs l0 l1 l2 A L P.ra (CellsAt 4 P.p (arrInt a) P.X.size ⋆ P.R))

/-- At a dispatch (`L408040` / `L408343`). -/
def AtDisp (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) :
    Prop :=
  P.Out a ((s0, nn) :: rest) ∧ ∃ A L, Base P a A L s ∧ StkOk P.p A L rest ∧
    BitVec.ofInt 64 (A rest.length) = P.p + BitVec.ofNat 64 (4 * s0) ∧
    s.regs.r15.toBitVec = P.p + BitVec.ofNat 64 (4 * s0) ∧
    s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 nn ∧
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length ∧
    s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (rest.length + 1)

/-- At `L408461` (`test r9d; je ret`). -/
def AtNext (P : Par) (a : Array Nat) (stk : List (Nat × Nat)) (s : MachineData) : Prop :=
  P.Out a stk ∧ ∃ A L, Base P a A L s ∧ StkOk P.p A L stk ∧
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 stk.length

/-- At `L40832c` (load the top entry's address, dispatch on its length). -/
def AtPop (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) :
    Prop :=
  P.Out a ((s0, nn) :: rest) ∧ ∃ A L, Base P a A L s ∧ StkOk P.p A L ((s0, nn) :: rest) ∧
    s.regs.rax.toBitVec = BitVec.ofNat 64 rest.length ∧
    s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (rest.length + 1) ∧
    s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 nn

theorem cost_lt_ins (s0 nn : Nat) (rest : List (Nat × Nat)) (h : 1 < nn) :
    cost rest < cost ((s0, nn) :: rest) := by simp; omega

/-! ## Block contracts -/

section Blocks
variable [WellFormedLayout sortintsProg]


/-- Global facts on the call (from `SortintsC`'s precondition). -/
def Par.Ok (P : Par) : Prop :=
  P.start + P.len ≤ P.X.size ∧ P.len < 2 ^ 31 ∧
    (∀ i, P.start ≤ i → i < P.start + P.len → P.X[i]! < 2 ^ 31) ∧
    4 ≤ P.p.toNat ∧ P.p.toNat + 4 * P.X.size ≤ 2 ^ 47

/-- `L408461`: empty stack returns, otherwise pops into `L40832c`. -/
def NextB (P : Par) : Prop :=
  ∀ a stk s, AtNext P a stk s →
    Eventually (step1 sortintsProg.toExecutable) (fun st => (stk = [] ∧ DoneI P.t P.p P.X P.start P.len P.R P.ra st) ∨
      ∃ s0 nn rest, stk = (s0, nn) :: rest ∧ st.pc = sortintsProg.toExecutable.addrOf 240 ∧ AtPop P a s0 nn rest st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 323⟩

/-- `L40832c`: load the entry, dispatch. -/
def PopB (P : Par) : Prop :=
  ∀ a s0 nn rest s, AtPop P a s0 nn rest s →
    Eventually (step1 sortintsProg.toExecutable) (fun st => AtDisp P a s0 nn rest st.data ∧
      st.pc = sortintsProg.toExecutable.addrOf (if 10 < nn then 18 else 246)) ⟨s, sortintsProg.toExecutable.addrOf 240⟩

/-- `L408343`: the insertion sort of a short segment, then `L408461`. -/
def InsB (P : Par) : Prop :=
  ∀ a s0 nn rest s, AtDisp P a s0 nn rest s → nn ≤ 10 →
    Eventually (step1 sortintsProg.toExecutable) (fun st => st.pc = sortintsProg.toExecutable.addrOf 323 ∧
      AtNext P (insertion a Yid s0 nn) rest st.data) ⟨s, sortintsProg.toExecutable.addrOf 246⟩

/-- `L408040`: pivot, partition, block moves, pushes; then `L40832c` or `L408461`. -/
def PartB (P : Par) : Prop :=
  ∀ a s0 nn rest s, AtDisp P a s0 nn rest s → 10 < nn →
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      let stk := children s0 nn (partition a Yid s0 nn).2.1 (partition a Yid s0 nn).2.2 rest
      (st.pc = sortintsProg.toExecutable.addrOf 323 ∧ AtNext P (partition a Yid s0 nn).1 stk st.data) ∨
      ∃ s1 n1 rest1, stk = (s1, n1) :: rest1 ∧ st.pc = sortintsProg.toExecutable.addrOf 240 ∧
        AtPop P (partition a Yid s0 nn).1 s1 n1 rest1 st.data) ⟨s, sortintsProg.toExecutable.addrOf 18⟩

/-- From the entry with `len ≥ 2` to the first dispatch. -/
def EntryB (P : Par) : Prop :=
  SysV.Call sortD (CellsAt 4 P.p (arrInt P.X) P.X.size ⋆ P.R) P.ra P.t →
    P.t.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start) →
    P.t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.len → 2 ≤ P.len →
    Eventually (step1 sortintsProg.toExecutable) (fun st => AtDisp P P.X P.start P.len [] st.data ∧
      st.pc = sortintsProg.toExecutable.addrOf (if 10 < P.len then 18 else 246)) ⟨P.t, sortintsProg.toExecutable.addrOf 0⟩

/-- The loop, from a dispatch. -/
theorem loop_of_blocks (P : Par) (hN : NextB P) (hP : PopB P) (hI : InsB P) (hR : PartB P) :
    ∀ (n : Nat) a s0 nn rest s, cost ((s0, nn) :: rest) ≤ n → AtDisp P a s0 nn rest s →
      Eventually (step1 sortintsProg.toExecutable) (DoneI P.t P.p P.X P.start P.len P.R P.ra)
        ⟨s, sortintsProg.toExecutable.addrOf (if 10 < nn then 18 else 246)⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro a s0 nn rest s hc hd
  have hb := outer_bounds hd.1
  -- after a block: at `L408461` or at `L40832c` with a cheaper stack
  have hnext : ∀ a' stk' st, cost stk' < cost ((s0, nn) :: rest) → AtNext P a' stk' st →
      Eventually (step1 sortintsProg.toExecutable) (DoneI P.t P.p P.X P.start P.len P.R P.ra) ⟨st, sortintsProg.toExecutable.addrOf 323⟩ := by
    intro a' stk' st hc' hn
    refine eventually_trans _ _ _ _ (hN a' stk' st hn) ?_
    rintro ⟨d', pc'⟩ (⟨-, hdone⟩ | ⟨s1, n1, rest1, rfl, hpc, hpop⟩)
    · exact .done _ hdone
    · simp only at hpc; subst hpc
      refine eventually_trans _ _ _ _ (hP a' s1 n1 rest1 d' hpop) ?_
      rintro ⟨d'', pc''⟩ ⟨hdisp, hpc''⟩
      simp only at hpc''; subst hpc''
      exact ih (cost ((s1, n1) :: rest1)) (by omega) a' s1 n1 rest1 d'' (Nat.le_refl _) hdisp
  have hpop : ∀ a' s1 n1 rest1 st, cost ((s1, n1) :: rest1) < cost ((s0, nn) :: rest) →
      AtPop P a' s1 n1 rest1 st →
      Eventually (step1 sortintsProg.toExecutable) (DoneI P.t P.p P.X P.start P.len P.R P.ra) ⟨st, sortintsProg.toExecutable.addrOf 240⟩ := by
    intro a' s1 n1 rest1 st hc' hp
    refine eventually_trans _ _ _ _ (hP a' s1 n1 rest1 st hp) ?_
    rintro ⟨d'', pc''⟩ ⟨hdisp, hpc''⟩
    simp only at hpc''; subst hpc''
    exact ih (cost ((s1, n1) :: rest1)) (by omega) a' s1 n1 rest1 d'' (Nat.le_refl _) hdisp
  by_cases hn : 10 < nn
  · rw [if_pos hn]
    have hcc := children_cost s0 nn (partition a Yid s0 nn).2.1 (partition a Yid s0 nn).2.2 rest
      (partition_proper a Yid s0 nn (by omega) (by omega)).1 (by omega)
    refine eventually_trans _ _ _ _ (hR a s0 nn rest s hd hn) ?_
    rintro ⟨d, pc⟩ (⟨hpc, hnx⟩ | ⟨s1, n1, rest1, he, hpc, hpp⟩)
    · simp only at hpc; subst hpc
      exact hnext _ _ d (by simp only [cost_cons] at hcc ⊢; omega) hnx
    · simp only at hpc; subst hpc
      exact hpop _ s1 n1 rest1 d (by rw [← he]; simp only [cost_cons] at hcc ⊢; omega) hpp
  · rw [if_neg hn]
    have hI' := hI a s0 nn rest s hd (Nat.le_of_not_lt hn)
    refine eventually_trans _ _ _ _ hI' ?_
    rintro ⟨d, pc⟩ ⟨hpc, hnx⟩
    simp only at hpc; subst hpc
    exact hnext _ _ d (cost_lt_ins s0 nn rest hb.2.2.1) hnx

/-- `big_spec` from the five block contracts. -/
theorem big_of_blocks (P : Par) (hE : EntryB P) (hN : NextB P) (hP : PopB P) (hI : InsB P)
    (hR : PartB P)
    (hcall : SysV.Call sortD (CellsAt 4 P.p (arrInt P.X) P.X.size ⋆ P.R) P.ra P.t)
    (hrdi : P.t.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start))
    (hrsi : P.t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.len) (hl : 2 ≤ P.len) :
    Eventually (step1 sortintsProg.toExecutable) (DoneI P.t P.p P.X P.start P.len P.R P.ra) ⟨P.t, sortintsProg.toExecutable.addrOf 0⟩ := by
  refine eventually_trans _ _ _ _ (hE hcall hrdi hrsi hl) ?_
  rintro ⟨d, pc⟩ ⟨hd, hpc⟩
  simp only at hpc; subst hpc
  exact loop_of_blocks P hN hP hI hR _ _ _ _ _ _ (Nat.le_refl _) hd

end Blocks

end Track4.Sp.Fn.Sortints
