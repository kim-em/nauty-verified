import NautyVerified.Build.Compile
import NautyVerified.Statement.IOModel
import CompCert4Lean.Common.Behaviors
import HexGraphIso

/-!
# The dense harness: environment, input and output

The verified program is `dense_main.c` linked with nauty and with
`c/harness/nv_io.c`, which buffers, parses and formats the numbers. Its only
external functions are the trusted shim's `nv_sysread` and `nv_syswrite`
(`c/harness/nv_sys.h`; their model `xi` is in `Statement/IOModel.lean`), and
it reaches the shim's two buffers by volatile byte loads and stores. This
module fixes

* `Encodes G ins`: the numbers read encode the coloured graph `G`;
* `writes t`: the bytes the trace `t` sends to standard output: for each
  `nv_syswrite(buf, len)`, the `len` bytes at `buf` as the program's byte
  stores last set them (`outStep`). A byte nothing stored, and any event
  outside this protocol, contributes `junk` (256, not a byte), so `writes t`
  equals a text only if every output byte is justified by the trace;
* `InputText ins s`: the bytes `s` are a text that `nv_read` parses as the
  numbers `ins`, in the grammar of C's `scanf("%ld")`. White space (space,
  `\t`, `\n`, `\v`, `\f`, `\r`) may come before each number. A number is an
  optional `+` or `-` and then one or more decimal digits; leading zeros are
  allowed. Consecutive numbers are separated by at least one white-space
  byte. The last number ends at the end of the text or at any byte that is not
  a digit, and whatever follows it is never read;
* `Consistent ins beh`: there is one such text, delivered by `read(2)` in
  some chunks, such that every `nv_sysread` in the behaviour `beh` returned
  the length of the next chunk (0 once the text is exhausted), every byte load
  of a byte `read` delivered (or the program stored) returned that byte, and
  every other volatile load returned 0: nauty's `nauty_kill_request` (nothing
  asked nauty to stop) (`inStep`);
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

/-! ## The shim's buffers

The verified program reads and writes the shim's buffers only through
volatile byte loads and stores, which the trace records with the global and
the offset accessed. `Cells` follows the bytes of every volatile global: the
value of a byte, or `none` while it is not known. The trust assumption (see
`docs/trust.md`) is that these buffers are ordinary memory shared with the
shim's `read(2)` and `write(2)`: a byte holds what was last stored there by
the program or by `read`. -/

/-- The bytes of the volatile globals, at integer offsets: `none` when unknown. -/
abbrev Cells := Common.AST.ident → Int → Option Nat

/-- No byte known. -/
def Cells.none : Cells := fun _ _ => Option.none

/-- `c`, with the `bs.length` bytes of `id` from offset `lo` set to `bs`. -/
def Cells.set (c : Cells) (id : Common.AST.ident) (lo : Int) (bs : List (Option Nat)) : Cells :=
  fun j o => if j = id ∧ lo ≤ o ∧ o < lo + bs.length then bs[(o - lo).toNat]?.join else c j o

/-- `c`, with the `n` bytes of `id` from offset `lo` unknown. -/
def Cells.forget (c : Cells) (id : Common.AST.ident) (lo n : Int) : Cells :=
  fun j o => if j = id ∧ lo ≤ o ∧ o < lo + n then Option.none else c j o

/-- The offset a volatile access or a buffer argument names. -/
def offsetOf (ofs : Lib.Integers.ptrofs) : Int := intOfZ (Lib.Integers.Ptrofs.unsigned ofs)

/-- A `long` argument or result, as a mathematical integer. -/
def longOf (x : Lib.Integers.int64) : Int := intOfZ (Lib.Integers.Int64.signed x)

/-- The size of each of the shim's buffers (`NV_CAP` in `c/harness/nv_sys.h`). -/
def nvCap : Nat := 32768

/-- Every shim call in `t` is one the shim accepts (it exits with status 4
otherwise): `nv_sysread(nv_inbuf, nvCap)` and `nv_syswrite(nv_outbuf, len)`
with `0 ≤ len ≤ nvCap`, both at offset 0. `ib` and `ob` are the identifiers of
`nv_inbuf` and `nv_outbuf` in the linked program. -/
def SysOK (ib ob : Common.AST.ident) (t : trace) : Prop :=
  ∀ e ∈ (show List event from t), ∀ name args res, e = .Event_syscall name args res →
    (name = nameSysread →
      args = [.EVptr_global ib Lib.Integers.Ptrofs.zero, .EVlong (Lib.Integers.Int64.repr (zOfInt nvCap))]) ∧
    (name = nameSyswrite → ∃ len, args = [.EVptr_global ob Lib.Integers.Ptrofs.zero, .EVlong len] ∧
      0 ≤ longOf len ∧ longOf len ≤ nvCap)

/-! ## Output -/

/-- What standard output has received, and the bytes of the volatile globals
as the program has stored them. -/
structure OutState where
  cells : Cells
  out : List Nat

/-- `256`, which is not a byte: it marks output that the trace does not
justify, so that `writes t` can never equal a text. -/
def junk : Nat := 256

/-- One event's effect on the output:

* a byte store (`Mint8unsigned`) at an offset below `nvCap` sets that byte;
  any other volatile store is junk;
* `nv_syswrite(buf, len)`, with `buf` the start of a global and
  `0 ≤ len ≤ nvCap`, appends the `len` bytes at `buf`, each unknown byte as
  `junk`; a call with other arguments is junk;
* `nv_sysread(buf, cap)` makes the `cap` bytes at `buf` unknown (here the
  bytes `read` returns are not followed; `Consistent` follows them);
* other events change nothing. -/
def outStep (s : OutState) : event → OutState
  | .Event_vstore .Mint8unsigned id ofs (.EVint v) =>
      if offsetOf ofs < nvCap then
        { s with cells := s.cells.set id (offsetOf ofs) [some ((intOfZ (Lib.Integers.Int.unsigned v)).toNat % 256)] }
      else { s with out := s.out ++ [junk] }
  | .Event_vstore _ _ _ _ => { s with out := s.out ++ [junk] }
  | .Event_syscall name args _ =>
      if name = nameSyswrite then
        match args with
        | [.EVptr_global id ofs, .EVlong len] =>
            if offsetOf ofs = 0 ∧ 0 ≤ longOf len ∧ longOf len ≤ nvCap then
              { s with out := s.out ++ (List.range (longOf len).toNat).map fun (i : Nat) => (s.cells id (i : Int)).getD junk }
            else { s with out := s.out ++ [junk] }
        | _ => { s with out := s.out ++ [junk] }
      else if name = nameSysread then
        match args with
        | [.EVptr_global id ofs, .EVlong cap] =>
            { s with cells := s.cells.forget id (offsetOf ofs) (longOf cap) }
        | _ => s
      else s
  | _ => s

/-- The bytes the trace `t` writes to standard output. -/
def writes (t : trace) : List Nat := ((show List event from t).foldl outStep ⟨Cells.none, []⟩).out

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

/-! ## Input -/

/-- The input as `read(2)` delivers it: the chunks it has not yet returned,
and the bytes of the volatile globals as the program and `read` have left
them. -/
structure InState where
  cells : Cells
  rest : List (List Nat)

/-- One event checked against the input, `none` if it contradicts it:

* a byte load (`Mint8unsigned`) of a known byte returns that byte; of an
  unknown byte, anything;
* any other volatile load returns 0 (the only one is of nauty's
  `nauty_kill_request`, and nothing asks nauty to stop);
* a byte store sets the byte, and any other volatile store makes the 8 bytes
  from its offset unknown;
* `nv_sysread(buf, cap)` returns 0 if the input is exhausted or `cap` is 0;
  otherwise it returns the length of the next chunk, which is at most `cap`,
  and that chunk's bytes are now the bytes from `buf`;
* other events are unconstrained. -/
def inStep (s : InState) : event → Option InState
  | .Event_vload .Mint8unsigned id ofs ev =>
      match s.cells id (offsetOf ofs) with
      | some b =>
          match ev with
          | .EVint x => if x = Lib.Integers.Int.repr (zOfInt b) then some s else Option.none
          | _ => Option.none
      | Option.none => some s
  | .Event_vload _ _ _ (.EVint x) => if x = Lib.Integers.Int.zero then some s else Option.none
  | .Event_vload _ _ _ _ => Option.none
  | .Event_vstore .Mint8unsigned id ofs (.EVint v) =>
      some { s with cells := s.cells.set id (offsetOf ofs) [some ((intOfZ (Lib.Integers.Int.unsigned v)).toNat % 256)] }
  | .Event_vstore _ id ofs _ =>
      some { s with cells := s.cells.forget id (offsetOf ofs) 8 }
  | .Event_syscall name [.EVptr_global id ofs, .EVlong cap] res =>
      if name = nameSysread then
        match res with
        | .EVlong r =>
            if longOf r = 0 then
              if s.rest = [] ∨ longOf cap = 0 then some s else Option.none
            else
              match s.rest with
              | c :: rest =>
                  if longOf r = c.length ∧ (c.length : Int) ≤ longOf cap then
                    some ⟨s.cells.set id (offsetOf ofs) (c.map some), rest⟩
                  else Option.none
              | [] => Option.none
        | _ => Option.none
      else some s
  | _ => some s

/-- The events of `t` checked in order against the input in state `s`. -/
def inRun (s : InState) (t : trace) : Option InState :=
  (show List event from t).foldlM inStep s

/-- `cs` is a way `read(2)` can deliver the text `s`: nonempty chunks whose
concatenation is `s`, each of at most `nvCap` bytes (the shim never asks for more). -/
def Chunks (s : List Nat) (cs : List (List Nat)) : Prop :=
  cs.flatten = s ∧ ∀ c ∈ cs, c ≠ [] ∧ c.length ≤ nvCap

/-- The behaviour is consistent with the input `ins`: there is one input text
`s` of `ins`, delivered by `read(2)` in chunks `cs`, such that every finite
part of the trace agrees with it (`inRun`). -/
def Consistent (ins : List Int) : program_behavior → Prop
  | .Terminates t _ | .Diverges t | .Goes_wrong t =>
      ∃ s cs, InputText ins s ∧ Chunks s cs ∧ (inRun ⟨Cells.none, cs⟩ t).isSome
  | .Reacts T => ∃ s cs, InputText ins s ∧ Chunks s cs ∧
      ∀ k, (inRun ⟨Cells.none, cs⟩ ((List.range k).map T)).isSome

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
