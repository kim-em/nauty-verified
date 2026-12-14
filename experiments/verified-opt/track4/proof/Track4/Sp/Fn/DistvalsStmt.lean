import Track4.Lib.SparseDispatch

/-!
# `distvals`: the contract (statement)

`distvals(g, v0, dist, n)` (nausparse.c, `0x40a870`, 456 bytes), called by `refine_sg` with
`dist = HITS = work3`. It fills `dist[0 .. n-1]` with HexGraphIso's breadth-first distances
`Sparse.distvals (.ofGraph G) v0` (`n` for an unreachable vertex), using `work4` as its queue.
The proof, `sparse_distvals_spec`, is in `Track4.Sp.Fn.Distvals`.

Memory: the graph `SgAt sg L G`; the `dist` array as `dcap ≥ n` `int` cells (refine_sg's `HITS`
block, `work3_sz ≥ n` cells, of which only the first `n` are written); nausparse.c's `work4_sz`
and `work4` cells (`nausparseR.addr .work4Sz`/`.work4`) and the `work4` block as `DynBlock`.

The `DYNALLOC1(int, work4, work4_sz, n)` reallocation branch (`free`, `nauty_zalloc`,
`alloc_error`) is not taken: the pre has `n ≤ work4_sz`, which holds in `refine_sg` (it has
just done the same `DYNALLOC1`). So nothing is called and the heap is not involved. The work4
pair is unchanged and its block is still owned (its contents are the queue's leftovers).
-/

namespace Track4.Sp.Fn

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Kraken.Stack (Owned)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch

/-- `distvals` in the sparse image. -/
abbrev distvalsA : Int := 0x40a870

/-- The values `distvals` leaves in a `dcap`-cell `dist` array that held `D`. -/
def distvalsOut {n : Nat} (G : Hex.SparseGraph n) (v0 : Nat) (D : Nat → Int) : Nat → Int :=
  fun i => if i < n then
    ((Hex.GraphIso.Nauty.Sparse.distvals (.ofGraph G) v0)[i]! : Int) else D i

/-- The memory `distvals` works on. -/
def DistvalsMem {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  SgAt sg L G ⋆ (CellsAt 4 pd D dcap ⋆ (cell 8 (nausparseR.addr .work4Sz) qSz ⋆
    (cell 8 (nausparseR.addr .work4) q ⋆ (DynBlock 4 qSz q ⋆ R))))

/-- **`distvals(g, v0, dist, n)`**: `dist[i] = Sparse.distvals (.ofGraph G) v0 [i]` for `i < n`,
cells `n .. dcap-1` of `dist` and everything else unchanged (the work4 block's bytes become
arbitrary). Pre: `v0 < n ≤ dcap`, `n ≤ work4_sz`, `dist` does not wrap. -/
def DistvalsC (entry : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int) (R : Mem 64 → Prop)
    (ra : Int64) : Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t => SysV.Call distvalsD (DistvalsMem G sg L pd D dcap qSz q R) ra t ∧
      t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 v0 ∧
      t.regs.rdx.toBitVec = pd ∧ t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      v0 < n ∧ n ≤ dcap ∧ (n : Int) ≤ qSz ∧ pd.toNat + 4 * dcap ≤ 2 ^ 47)
    (fun os t os' s => os' = os ∧
      SysV.Ret distvalsD (DistvalsMem G sg L pd (distvalsOut G v0 D) dcap qSz q R) ra t s)

end Track4.Sp.Fn
