import Track4.Sp.Fn.SortFrame
import Track4.Sp.Fn.SortindirectProg
import Track4.Sp.Fn.SortMathPart
import Track4.Sparse.All
import Track4.Fn.Nextelement
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `sortindirect`: the cut points of the work-stack loop and their assembly

The loop `while (top > 0) { pop; insertion or partition + pushes }` is cut at three points
(directive indices of `sortindirectProg`, see `gen/sortindirect.map` in the scratch project):

* `AtDisp` at idx 18 (`L407930`, `nn > 10`: partition) or idx 250 (`L407c4f`, `nn ≤ 10`:
  insertion): the popped entry `(s0, nn)` is in `r13 = x0 = p + 4 s0`, `r15d = nn`; the entries
  below it are in the stack array (`StkOk` of `rest`), `r9d = top = |rest|`, `r14d = top + 1`, and
  entry `top` still holds `x0` (gcc reuses it for a push of the left fragment).
* `AtNext` at idx 330 (`L407d81`: `test r9d; je ret; pop`): the whole model stack is in the array,
  `r9d = |stk|`.
* `AtPop` at idx 244 (`L407c38`): the stack is non-empty and in the array (top entry included),
  `rax = |stk| - 1`, `r14d = |stk|`, `r15d = len of the top entry`.

All carry `Base` (saved registers, `rsp = r - 0x250`, `r12 = q`, the memory) and the model
invariant `Outer` of `SortMath` with target `Sort.indirect X Y start len`.

`loop_of_blocks` assembles the four block contracts `NextB`, `PopB`, `InsB`, `PartB` (strong
induction on the stack `cost`); `big_of_blocks` adds the entry block `EntryB`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.Sortindirect

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath
open Hex.GraphIso.Nauty.Sparse.Sort

/-- Returned to `ra` with the post of `SortindirectC`. -/
def Done (t : MachineData) (p : BitVec 64) (X : Array Nat) (start len : Nat) (q : BitVec 64)
    (Y : Array Nat) (R : Mem 64 → Prop) (ra : Int64) (st : MachineState) : Prop :=
  st.pc = ra ∧
    SysV.Ret sortD (CellsAt 4 p (arrInt (Hex.GraphIso.Nauty.Sparse.Sort.indirect X Y start len))
      X.size ⋆ (CellsAt 4 q (arrInt Y) Y.size ⋆ R)) ra t st.data

/-- The parameters of one call. -/
structure Par where
  t : MachineData
  p : BitVec 64
  X : Array Nat
  start : Nat
  len : Nat
  q : BitVec 64
  Y : Array Nat
  R : Mem 64 → Prop
  ra : Int64

/-- The model invariant of the loop. -/
abbrev Par.Out (P : Par) (a : Array Nat) (stk : List (Nat × Nat)) : Prop :=
  Outer P.X.size P.start (P.start + P.len) P.len P.Y (indirect P.X P.Y P.start P.len) a stk

/-- The machine's stack array holds `stk` (bottom first). -/
def StkOk (p : BitVec 64) (A L : Nat → Int) (stk : List (Nat × Nat)) : Prop :=
  ∀ i < stk.length, BitVec.ofInt 64 (A i) = p + BitVec.ofNat 64 (4 * (stk.reverse[i]!).1) ∧
    L i = ((stk.reverse[i]!).2 : Int)

/-- Saved registers, stack pointer, `r12 = q`, and the memory with the array as `a`. -/
def Base (P : Par) (a : Array Nat) (A L : Nat → Int) (s : MachineData) : Prop :=
  ∃ vs l0 l1 l2, SavedOk P.t vs ∧ s.regs.rsp.toBitVec = P.t.regs.rsp.toBitVec - 0x250 ∧
    s.df = false ∧ s.regs.r12.toBitVec = P.q ∧
    (s.dmem =⋆ Fr P.t.regs.rsp.toBitVec vs l0 l1 l2 A L P.ra
      (CellsAt 4 P.p (arrInt a) P.X.size ⋆ (CellsAt 4 P.q (arrInt P.Y) P.Y.size ⋆ P.R)))

/-- At a dispatch (`L407930` / `L407c4f`). -/
def AtDisp (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) :
    Prop :=
  P.Out a ((s0, nn) :: rest) ∧ ∃ A L, Base P a A L s ∧ StkOk P.p A L rest ∧
    BitVec.ofInt 64 (A rest.length) = P.p + BitVec.ofNat 64 (4 * s0) ∧
    s.regs.r13.toBitVec = P.p + BitVec.ofNat 64 (4 * s0) ∧
    s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 nn ∧
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length ∧
    s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 (rest.length + 1)

/-- At `L407d81` (`test r9d; je ret`). -/
def AtNext (P : Par) (a : Array Nat) (stk : List (Nat × Nat)) (s : MachineData) : Prop :=
  P.Out a stk ∧ ∃ A L, Base P a A L s ∧ StkOk P.p A L stk ∧
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 stk.length

/-- At `L407c38` (load the top entry's address, dispatch on its length). -/
def AtPop (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) :
    Prop :=
  P.Out a ((s0, nn) :: rest) ∧ ∃ A L, Base P a A L s ∧ StkOk P.p A L ((s0, nn) :: rest) ∧
    s.regs.rax.toBitVec = BitVec.ofNat 64 rest.length ∧
    s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 (rest.length + 1) ∧
    s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 nn

theorem cost_lt_ins (s0 nn : Nat) (rest : List (Nat × Nat)) (h : 1 < nn) :
    cost rest < cost ((s0, nn) :: rest) := by simp; omega

/-! ## Block contracts -/

section Blocks
variable [WellFormedLayout sortindirectProg]


/-- Global facts on the call (from `SortindirectC`'s precondition). -/
def Par.Ok (P : Par) : Prop :=
  P.start + P.len ≤ P.X.size ∧ P.len < 2 ^ 31 ∧
    (∀ i, P.start ≤ i → i < P.start + P.len → P.X[i]! < P.Y.size) ∧
    P.Y.size ≤ 2 ^ 31 ∧ (∀ v < P.Y.size, P.Y[v]! < 2 ^ 31) ∧
    4 ≤ P.p.toNat ∧ P.p.toNat + 4 * P.X.size ≤ 2 ^ 47 ∧ P.q.toNat + 4 * P.Y.size ≤ 2 ^ 47

/-- `L407d81`: empty stack returns, otherwise pops into `L407c38`. -/
def NextB (P : Par) : Prop :=
  ∀ a stk s, AtNext P a stk s →
    Eventually (step1 sortindirectProg.toExecutable) (fun st => (stk = [] ∧ Done P.t P.p P.X P.start P.len P.q P.Y P.R P.ra st) ∨
      ∃ s0 nn rest, stk = (s0, nn) :: rest ∧ st.pc = sortindirectProg.toExecutable.addrOf 244 ∧ AtPop P a s0 nn rest st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 330⟩

/-- `L407c38`: load the entry, dispatch. -/
def PopB (P : Par) : Prop :=
  ∀ a s0 nn rest s, AtPop P a s0 nn rest s →
    Eventually (step1 sortindirectProg.toExecutable) (fun st => AtDisp P a s0 nn rest st.data ∧
      st.pc = sortindirectProg.toExecutable.addrOf (if 10 < nn then 18 else 250)) ⟨s, sortindirectProg.toExecutable.addrOf 244⟩

/-- `L407c4f`: the insertion sort of a short segment, then `L407d81`. -/
def InsB (P : Par) : Prop :=
  ∀ a s0 nn rest s, AtDisp P a s0 nn rest s → nn ≤ 10 →
    Eventually (step1 sortindirectProg.toExecutable) (fun st => st.pc = sortindirectProg.toExecutable.addrOf 330 ∧
      AtNext P (insertion a P.Y s0 nn) rest st.data) ⟨s, sortindirectProg.toExecutable.addrOf 250⟩

/-- `L407930`: pivot, partition, block swaps, pushes; then `L407c38` or `L407d81`. -/
def PartB (P : Par) : Prop :=
  ∀ a s0 nn rest s, AtDisp P a s0 nn rest s → 10 < nn →
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      let stk := children s0 nn (partition a P.Y s0 nn).2.1 (partition a P.Y s0 nn).2.2 rest
      (st.pc = sortindirectProg.toExecutable.addrOf 330 ∧ AtNext P (partition a P.Y s0 nn).1 stk st.data) ∨
      ∃ s1 n1 rest1, stk = (s1, n1) :: rest1 ∧ st.pc = sortindirectProg.toExecutable.addrOf 244 ∧
        AtPop P (partition a P.Y s0 nn).1 s1 n1 rest1 st.data) ⟨s, sortindirectProg.toExecutable.addrOf 18⟩

/-- From the entry with `len ≥ 2` to the first dispatch. -/
def EntryB (P : Par) : Prop :=
  SysV.Call sortD (CellsAt 4 P.p (arrInt P.X) P.X.size ⋆ (CellsAt 4 P.q (arrInt P.Y) P.Y.size ⋆ P.R))
      P.ra P.t →
    P.t.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start) → P.t.regs.rsi.toBitVec = P.q →
    P.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.len → 2 ≤ P.len →
    Eventually (step1 sortindirectProg.toExecutable) (fun st => AtDisp P P.X P.start P.len [] st.data ∧
      st.pc = sortindirectProg.toExecutable.addrOf (if 10 < P.len then 18 else 250)) ⟨P.t, sortindirectProg.toExecutable.addrOf 0⟩

/-- The loop, from a dispatch. -/
theorem loop_of_blocks (P : Par) (hN : NextB P) (hP : PopB P) (hI : InsB P) (hR : PartB P) :
    ∀ (n : Nat) a s0 nn rest s, cost ((s0, nn) :: rest) ≤ n → AtDisp P a s0 nn rest s →
      Eventually (step1 sortindirectProg.toExecutable) (Done P.t P.p P.X P.start P.len P.q P.Y P.R P.ra)
        ⟨s, sortindirectProg.toExecutable.addrOf (if 10 < nn then 18 else 250)⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro a s0 nn rest s hc hd
  have hb := outer_bounds hd.1
  -- after a block: at `L407d81` or at `L407c38` with a cheaper stack
  have hnext : ∀ a' stk' st, cost stk' < cost ((s0, nn) :: rest) → AtNext P a' stk' st →
      Eventually (step1 sortindirectProg.toExecutable) (Done P.t P.p P.X P.start P.len P.q P.Y P.R P.ra) ⟨st, sortindirectProg.toExecutable.addrOf 330⟩ := by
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
      Eventually (step1 sortindirectProg.toExecutable) (Done P.t P.p P.X P.start P.len P.q P.Y P.R P.ra) ⟨st, sortindirectProg.toExecutable.addrOf 244⟩ := by
    intro a' s1 n1 rest1 st hc' hp
    refine eventually_trans _ _ _ _ (hP a' s1 n1 rest1 st hp) ?_
    rintro ⟨d'', pc''⟩ ⟨hdisp, hpc''⟩
    simp only at hpc''; subst hpc''
    exact ih (cost ((s1, n1) :: rest1)) (by omega) a' s1 n1 rest1 d'' (Nat.le_refl _) hdisp
  by_cases hn : 10 < nn
  · rw [if_pos hn]
    have hcc := children_cost s0 nn (partition a P.Y s0 nn).2.1 (partition a P.Y s0 nn).2.2 rest
      (partition_proper a P.Y s0 nn (by omega) (by omega)).1 (by omega)
    refine eventually_trans _ _ _ _ (hR a s0 nn rest s hd hn) ?_
    rintro ⟨d, pc⟩ (⟨hpc, hnx⟩ | ⟨s1, n1, rest1, he, hpc, hpp⟩)
    · simp only at hpc; subst hpc
      exact hnext _ _ d (by simp only [cost_cons] at hcc ⊢; omega) hnx
    · simp only at hpc; subst hpc
      exact hpop _ s1 n1 rest1 d (by rw [← he]; simp only [cost_cons] at hcc ⊢; omega) hpp
  · rw [if_neg hn]
    refine eventually_trans _ _ _ _ (hI a s0 nn rest s hd (by omega)) ?_
    rintro ⟨d, pc⟩ ⟨hpc, hnx⟩
    simp only at hpc; subst hpc
    exact hnext _ _ d (cost_lt_ins s0 nn rest hb.2.2.1) hnx

/-- `big_spec` from the five block contracts. -/
theorem big_of_blocks (P : Par) (hE : EntryB P) (hN : NextB P) (hP : PopB P) (hI : InsB P)
    (hR : PartB P)
    (hcall : SysV.Call sortD (CellsAt 4 P.p (arrInt P.X) P.X.size ⋆
      (CellsAt 4 P.q (arrInt P.Y) P.Y.size ⋆ P.R)) P.ra P.t)
    (hrdi : P.t.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start))
    (hrsi : P.t.regs.rsi.toBitVec = P.q)
    (hrdx : P.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.len) (hl : 2 ≤ P.len) :
    Eventually (step1 sortindirectProg.toExecutable) (Done P.t P.p P.X P.start P.len P.q P.Y P.R P.ra) ⟨P.t, sortindirectProg.toExecutable.addrOf 0⟩ := by
  refine eventually_trans _ _ _ _ (hE hcall hrdi hrsi hrdx hl) ?_
  rintro ⟨d, pc⟩ ⟨hd, hpc⟩
  simp only at hpc; subst hpc
  exact loop_of_blocks P hN hP hI hR _ _ _ _ _ _ (Nat.le_refl _) hd

end Blocks

end Track4.Sp.Fn.Sortindirect
