import Track4.Fn.Harness.Densenauty
import NautyVerified.Statement.Expected
import Track4.Shared.Fn.Harness.MainDefs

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
