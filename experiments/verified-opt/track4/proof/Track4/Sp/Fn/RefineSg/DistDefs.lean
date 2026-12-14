import Track4.Sp.Fn.RefineSg.StartC
import Track4.Sp.Fn.RefineSg.PickPure
import Track4.Sp.Fn.RefineSg.Callees

/-!
# `refine_sg`'s distance split (`SegDist`): program points

The cell loop of the distance split runs from `L40ade2` (226) with
* `r13d = v1` (the cell start `first`), `r12 = lab`, `r15 = active`, `r8d = level`,
  `rcx = HITS` (`work3`), slot `0x18 = ptn`, slot `0x30 = ACTIVE` (`work2`);
* the memory holding HexGraphIso's working state `s` (`Rep`), `HITS` holding `s.hits`
  (the distances, `Refinement.distanceStart`), slot `0x08` = `s.longcode`.

`DM` is that relation, `LH` the loop head. The model of the loop is
`NautyVerified.Proofs.Sparse.Refine.distStep` (`distance_eq`), its invariant HexGraphIso's
`DistanceState level s0 s first` (`s0 = distanceStart g st`).

`CellSeg` is the split of one nontrivial cell (`splitCounts level first true s`, directives
238-310, 1274-1366, 1371-1542): from `C238` (after the `ptn[v1] > level` test) back to the head
226 with `r13d = cellend[first] + 1`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash cleanup)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitCounts DistanceState)

/-- The machine and memory hold the model state `s` in the distance pass. -/
structure DM (t : MachineData) (P : RP) (s : RefineSt P.n) (V : BV) (m : MachineData) :
    Prop where
  at_ : At t P V m
  rep : Rep P V s
  hits : ∀ v < P.n, V.w3 v = (s.hits[v]! : Int)
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 s.longcode
  lc : s.longcode < 2 ^ 31
  lab : m.regs.r12.toBitVec = P.pl
  act : m.regs.r15.toBitVec = P.pact
  level : m.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  hitsp : m.regs.rcx.toBitVec = P.p3
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.pp
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.p2

/-- **The cell loop's head `L40ade2` (226)** (and `L40adf0`, 229, when `first < n`). -/
structure LH (t : MachineData) (P : RP) (s : RefineSt P.n) (first : Nat) (V : BV)
    (m : MachineData) : Prop where
  dm : DM t P s V m
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  le : first ≤ P.n

/-- **At 238** (`ptn[v1] > level` just tested): `rdi = v1` (sign-extended), `rax = 4 v1`,
`ebx = v1 + 1` = slot `0x28`'s low half, `r10 = ptn`, `edx = ptn[v1]`. -/
structure C238 (t : MachineData) (P : RP) (s : RefineSt P.n) (first : Nat) (V : BV)
    (m : MachineData) : Prop where
  dm : DM t P s V m
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  lt : first < P.n
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 first
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 (4 * first)
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (first + 1)
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 (first + 1)
  r10 : m.regs.r10.toBitVec = P.pp
  rdx : m.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 s.ptn[first]!
  pf : P.level < s.ptn[first]!

/-- **One nontrivial cell** (238 → 226): `splitCounts level first true s`. The pure hypotheses
are those of HexGraphIso's `DistanceState.counts`. In the process (the `sortindirect` call at
1382). -/
def CellSeg : Prop :=
  SortindirectSpec →
  ∀ (t : MachineData) (P : RP) (s0 s : RefineSt P.n) (first : Nat) (V : BV) (m : MachineData)
    (os : OS) (Q : Proc → Prop),
    Fixed t P → C238 t P s first V m →
    DistanceState P.level s0 s first → s0.Valid P.level → (∀ v, v < P.n → s0.hits[v]! ≤ P.n) →
    (∀ V' m', DM t P (splitCounts P.level first true s) V' m' →
      m'.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (s.cellend[first]! + 1) →
      Eventually (Proc.step sparseImage) Q ⟨⟨m', sA 226⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨m, sA 238⟩, os, none⟩

/-! ## Pure facts -/

theorem dist_nodup_len : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, l, _, hb => by
    cases l with
    | nil => simp
    | cons x _ => exact absurd (hb x (by simp)) (by omega)
  | n + 1, l, h, hb => by
    have ih := dist_nodup_len n (l.erase n) (h.erase n) fun x hx => by
      rw [h.mem_erase_iff] at hx
      have := hb x hx.2; omega
    rw [List.length_erase] at ih
    split at ih <;> omega

/-- The queue of a valid state has at most `n` entries (distinct, below `n`). -/
theorem dist_qle {n level : Nat} {s : RefineSt n} (h : s.Valid level) : s.queue.size ≤ n := by
  have := dist_nodup_len n s.queue.toList h.queue.set.nodup fun x hx => h.queue.set.bound hx
  simpa using this

/-- The budget after a refinement step. -/
theorem dist_budget {P : RP} {s t : RefineSt P.n} (h : Hex.GraphIso.Nauty.Sparse.RefineSt.Step
    P.level s t) (hb : s.numcells + P.n ≤ 2 * P.n + Hex.GraphIso.Nauty.bcount s.ptn P.level P.n) :
    t.numcells + P.n ≤ 2 * P.n + Hex.GraphIso.Nauty.bcount t.ptn P.level P.n := by
  have hc := h.cuts.count
  omega

end Track4.Sp.Fn.RefineSg
