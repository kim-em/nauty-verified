import NautyVerified.Build.Compile
import NautyVerified.Statement.IOModel
import CompCert4Lean.Common.Behaviors
import HexGraphIso

/-!
# The dense harness: environment, input and output

The verified program is `dense_main.c` linked with nauty and with
`c/harness/nv_io.c`, which parses and prints decimal numbers one byte at a
time through the trusted shim's external functions `nv_getc` and `nv_putc`
(`c/harness/nv_sys.h`; their model `xi` is in `Statement/IOModel.lean`).
This module fixes

* `Encodes G ins`: the numbers read encode the coloured graph `G`;
* `reads t`, `writes t`: the bytes `nv_getc` returned and the bytes passed to
  `nv_putc` in the trace `t`;
* `InputText ins s`: the bytes `s` are a text that `nv_read` parses as the
  numbers `ins`, in the grammar of C's `scanf("%ld")`. White space (space,
  `\t`, `\n`, `\v`, `\f`, `\r`) may come before each number. A number is an
  optional `+` or `-` and then one or more decimal digits; leading zeros are
  allowed. Consecutive numbers are separated by at least one white-space
  byte. The last number ends at the end of the text or at any byte that is not
  a digit, and whatever follows it is never read;
* `Consistent ins beh`: in the behaviour `beh`, the values `nv_getc` returned
  are a prefix of the bytes of one such text, followed by -1 (end of input),
  and every read of nauty's volatile `nauty_kill_request` returned 0 (nothing
  asked nauty to stop);
* `expected G`: the numbers the harness writes when nauty computes what
  HexGraphIso's search computes on `G`; the theorems say the program writes
  the bytes `render (expected G)`.
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.Behaviors CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open Hex.GraphIso

/-! ## Input -/

/-- The numbers `dense_main` reads encode `G`: `n`, the colour of each vertex,
the number of edges, and each edge as its two (distinct) endpoints. Every edge
of `G` appears exactly once, in one orientation. -/
def Encodes {n k : Nat} (G : Colored n k) (ins : List Int) : Prop :=
  ∃ es : List (Fin n × Fin n),
    ins = [(n : Int)] ++ (List.finRange n).map (fun v => ((G.coloring.cells.get v).val : Int)) ++
      [(es.length : Int)] ++ es.flatMap (fun e => [(e.1.val : Int), (e.2.val : Int)]) ∧
    es.Nodup ∧ (∀ u v, (u, v) ∈ es → (v, u) ∉ es) ∧
    (∀ e ∈ es, e.1 ≠ e.2) ∧
    ∀ u v : Fin n, G.graph.adj u v = true ↔ ((u, v) ∈ es ∨ (v, u) ∈ es)

/-! ## Traces -/

/-- The results `nv_getc` returned, in order (`none` for a result that is not
an `int`). -/
def reads : trace → List (Option Int)
  | [] => []
  | .Event_syscall name [] ev :: t =>
      if name = nameGetc then
        (match ev with
         | .EVint c => some (intOfZ (Lib.Integers.Int.signed c))
         | _ => none) :: reads t
      else reads t
  | _ :: t => reads t

/-- The bytes passed to `nv_putc`, in order (the shim writes `c mod 256`). -/
def writes : trace → List Nat
  | [] => []
  | .Event_syscall name [.EVint c] _ :: t =>
      if name = namePutc then (intOfZ (Lib.Integers.Int.unsigned c)).toNat % 256 :: writes t
      else writes t
  | _ :: t => writes t

/-! ## The input text -/

/-- C's `isspace` in the "C" locale: space, `\t`, `\n`, `\v`, `\f`, `\r`. -/
def IsSpace (b : Nat) : Prop := b = 32 ∨ (9 ≤ b ∧ b ≤ 13)

/-- A decimal digit, `0` to `9`. -/
def IsDigit (b : Nat) : Prop := 48 ≤ b ∧ b ≤ 57

/-- The value of decimal digit bytes, most significant first, leading zeros allowed. -/
def digitsValue (ds : List Nat) : Nat := ds.foldl (fun v b => 10 * v + (b - 48)) 0

/-- `Token x w`: the bytes `w` are white space, an optional `+` or `-`, then
one or more digits, and they denote `x`. -/
def Token (x : Int) (w : List Nat) : Prop :=
  ∃ sp sg ds, w = sp ++ sg ++ ds ∧ (∀ b ∈ sp, IsSpace b) ∧ (sg = [] ∨ sg = [43] ∨ sg = [45]) ∧
    ds ≠ [] ∧ (∀ b ∈ ds, IsDigit b) ∧
    x = if sg = [45] then -(digitsValue ds : Int) else digitsValue ds

/-- `Tokens l s`: the text `s` starts with the numbers `l`. Each is a `Token`.
Each but the last is followed by one white-space byte. The last is followed by
the end of the text or by a byte that is not a digit. Anything may come after
that. -/
def Tokens : List Int → List Nat → Prop
  | [], _ => True
  | [x], s => ∃ w r, s = w ++ r ∧ Token x w ∧ ∀ b r', r = b :: r' → ¬ IsDigit b
  | x :: y :: l, s => ∃ w b r, s = w ++ b :: r ∧ Token x w ∧ IsSpace b ∧ Tokens (y :: l) r

/-- `s` is an input text of the numbers `ins`: bytes, which start with `ins`. -/
def InputText (ins : List Int) (s : List Nat) : Prop := (∀ b ∈ s, b < 256) ∧ Tokens ins s

/-- What `nv_getc` returns on the text `s`: its bytes, then -1 (end of input). -/
def stream (s : List Nat) : List (Option Int) := s.map (fun b : Nat => some (b : Int)) ++ [some (-1)]

/-- Every volatile read in the trace returned 0. -/
def VloadsZero (t : trace) : Prop :=
  ∀ chunk id ofs ev, List.Mem (Event_vload chunk id ofs ev) (show List event from t) →
    ev = .EVint Lib.Integers.Int.zero

/-- The behaviour is consistent with the input `ins` and with nobody setting
`nauty_kill_request`: there is one input text `s` of `ins` such that every
finite part of the trace read a prefix of what `nv_getc` returns on `s`, and
read 0 from every volatile location. -/
def Consistent (ins : List Int) : program_behavior → Prop
  | .Terminates t _ | .Diverges t | .Goes_wrong t =>
      ∃ s, InputText ins s ∧ reads t <+: stream s ∧ VloadsZero t
  | .Reacts T => ∃ s, InputText ins s ∧ ∀ k, reads ((List.range k).map T) <+: stream s ∧
      VloadsZero ((List.range k).map T)

/-! ## Output -/

/-- nauty's setwords of a row: word `w` holds vertices `64 w .. 64 w + 63`,
most significant bit first, as a signed `long`. -/
def rowWords {n : Nat} (m : Nat) (s : Nauty.VSet n) : List Int :=
  (List.range m).map fun w =>
    (BitVec.ofNat 64 ((List.range 64).foldl
      (fun acc b => if 64 * w + b < n ∧ s.mem (64 * w + b) then acc + 2 ^ (63 - b) else acc) 0)).toInt

/-- `SETWORDSNEEDED(n)`. -/
def setwordsNeeded (n : Nat) : Nat := (n + 63) / 64

/-- A count as a C `int` holds it (modulo `2^32`, signed), which is what
`nv_write` receives for the `int` members of `statsblk`. -/
def asInt (v : Nat) : Int := (BitVec.ofNat 32 v).toInt

/-- A count as an `unsigned long` member of `statsblk` cast to `long`
(modulo `2^64`, signed). -/
def asLong (v : Nat) : Int := (BitVec.ofNat 64 v).toInt

/-- The final search state of HexGraphIso's dense search on `G`. -/
def finalState {n k : Nat} (G : Colored n k) : Nauty.Search n :=
  let (lab0, cellEnds) := Nauty.initialPartition G
  (Nauty.runState n (Nauty.rowsOf G) lab0 cellEnds).2

/-- What `dense_main` writes when nauty computes what HexGraphIso computes:
each generator HexGraphIso's search emits (`TraceRun.emitted`, tag 1), the canonical labelling (2), the orbits (3),
the canonical graph's setwords (4) and the statistics (5), the last of which,
`errstatus`, is 0. The statistics are written as the C types hold them
(`asInt`, `asLong`): nothing bounds the search's counters, and nauty never
reads them back to make a decision. -/
def expected {n k : Nat} (G : Colored n k) : List Int :=
  let r := Nauty.runColoredTraced G
  let m := setwordsNeeded n
  r.emitted.toList.flatMap (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int))) ++
  (2 :: r.result.canonlab.toList.map (fun (i : Nat) => (i : Int))) ++
  (3 :: (finalState G).orbits.toList.map (fun (i : Nat) => (i : Int))) ++
  (4 :: r.result.canong.toList.flatMap (rowWords m)) ++
  [5, asInt r.result.numorbits, asInt r.result.numgenerators, asLong r.result.numnodes,
    asLong r.result.numbadleaves, asInt r.result.maxlevel, asLong r.result.tctotal,
    asLong r.result.canupdates, 0]

end NautyVerified.Statement
