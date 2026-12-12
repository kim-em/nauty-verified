import Track4.Fn.Harness.Densenauty
import NautyVerified.Statement.Expected

/-!
# What `main`'s loops compute (definitions)

The values `main` (chunk 0) leaves in its arrays and writes, as pure functions, so that its
machine-level segment lemmas (`Fn/Harness/Main*.lean`) and the pure lemmas relating them to
HexGraphIso's model (`Fn/Harness/MainPure.lean`) share them.

* `keyOf G v`: vertex `v`'s colour, as `main` reads it.
* `maxc G`: the largest colour (`main`'s `cmovl` loop, from 0).
* `listed key n c j`: what the `lab` loop has listed after colours below `c` and the vertices
  of colour `c` below `j` (Clight `Harness.listed`).
* `labAfter`/`ptnAfter`: `lab`/`ptn` (zero-allocated) after listing `listed key n c j`.
* `endPtn`: `ptn` after the end-marking loop has processed positions below `i`.
* `mainOut G cw`: every number `main` writes, `nauty()`'s generators first; `cw` is the
  canonical graph's setwords (`CanongAt`).
-/

namespace Track4.Fn.Harness.MainDefs
open Track4 Track4.NautyState Track4.NautyTop Track4.Search Track4.Fn.Harness.DN
open NautyVerified.Statement Hex.GraphIso

/-- The colours `main` reads, vertex by vertex (Clight `Harness.colours`). -/
def colours {n k : Nat} (G : Colored n k) : List Nat :=
  (List.finRange n).map fun v => (G.coloring.cells.get v).val

/-- Vertex `v`'s colour (Clight `Harness.keyOf`). -/
def keyOf {n k : Nat} (G : Colored n k) (v : Nat) : Nat := (colours G)[v]!

/-- The largest colour, from 0 (`main`'s `cmp`/`cmovl` loop at `0x4010d0`). -/
def maxc {n k : Nat} (G : Colored n k) : Nat := (colours G).foldl max 0

/-- The vertices of colour `c`, in increasing order. -/
def clsOf (key : Nat → Nat) (n c : Nat) : List Nat := (List.range n).filter fun v => key v = c

/-- What the `lab` loop has listed after colours below `c` and vertices of colour `c` below
`j` (Clight `Harness.listed`). -/
def listed (key : Nat → Nat) (n c j : Nat) : List Nat :=
  (List.range c).flatMap (clsOf key n) ++ (List.range j).filter fun v => key v = c

/-- `lab` after listing `listed key n c j` into a zeroed array. -/
def labAfter (key : Nat → Nat) (n c j : Nat) : Nat → Int := fun x =>
  if x < (listed key n c j).length then ((listed key n c j)[x]! : Int) else 0

/-- `ptn` after listing `listed key n c j` into a zeroed array (1 at each listed position). -/
def ptnAfter (key : Nat → Nat) (n c j : Nat) : Nat → Int := fun x =>
  if x < (listed key n c j).length then 1 else 0

/-- `ptn` after the end-marking loop (`0x401220`) has processed positions below `i`, with `lab`
holding `L`: 0 where a cell ends (the last position, or the next vertex has another colour). -/
def endPtn (key : Nat → Nat) (L : List Nat) (n i : Nat) : Nat → Int := fun x =>
  if x < i ∧ (x + 1 = n ∨ key L[x]! ≠ key L[x + 1]!) then 0 else 1

/-- What `movslq` of a 4-byte cell holding `v` loads. -/
def i32 (v : Int) : Int := (BitVec.ofInt 32 v).toInt

/-- What `mov` of an 8-byte cell holding `v` loads. -/
def i64 (v : Int) : Int := (BitVec.ofInt 64 v).toInt

/-- Every number `main` writes after `nauty()`'s generators: 2 and the canonical labelling,
3 and the orbits, 4 and the `M * n` canonical setwords `cw`, 5 and the statistics
(`numorbits`, `numgenerators`, `numnodes`, `numbadleaves`, `maxlevel`, `tctotal`, `canupdates`,
`errstatus`), as the loads at `0x4012c0`..`0x401387` read `DnOut`'s cells. -/
def mainTail {n k : Nat} (G : Colored n k) (M : Nat) (cw : Nat → BitVec 64) : List Int :=
  let st := (rootRes G).2
  (2 :: (List.range n).map (fun i => i32 (arrInt st.canonlab i))) ++
  (3 :: (List.range n).map (fun i => i32 (arrInt st.orbits i))) ++
  (4 :: (List.range (M * n)).map (words cw)) ++
  [5, i32 st.numorbits, i32 st.numgenerators, i64 st.numnodes, i64 st.numbadleaves,
    i32 st.maxlevel, i64 st.tctotal, i64 st.canupdates, i32 0]

/-- Everything `main` writes: `nauty()`'s generators (`DnOut`'s output), then `mainTail`. -/
def mainOut {n k : Nat} (G : Colored n k) (M : Nat) (cw : Nat → BitVec 64) : List Int :=
  emWords (ctxOf G) true 1 (rootCells G) (rootSt G) ++ mainTail G M cw

/-- The words after `ADDONEEDGE`'s half that sets bit `y` of row `x` (`or` with `bit[y & 63]`
into word `M * x + y / 64`). -/
def setEdge (M : Nat) (W : Nat → BitVec 64) (x y : Nat) : Nat → BitVec 64 := fun i =>
  if i = M * x + y / 64 then W i ||| NautyVerified.Spec.bitAt (y % 64) else W i

/-- The graph's words after the edge loop has added the first `k` edges of `es` (each as
`(x, y)`: bit `y` of row `x`, then bit `x` of row `y`), from a zeroed graph. -/
def edgeWords {n : Nat} (M : Nat) (es : List (Fin n × Fin n)) (k : Nat) : Nat → BitVec 64 :=
  (es.take k).foldl (fun W e => setEdge M (setEdge M W e.1.val e.2.val) e.2.val e.1.val)
    (fun _ => 0)

end Track4.Fn.Harness.MainDefs
