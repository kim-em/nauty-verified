import NautyVerified.Statement.DenseOf
import NautyVerified.Proofs.Top.Nauty
import NautyVerified.Build.DenseBackendRun

/-!
# The end-to-end theorem for dense nauty

Compiling the linked dense Csyntax program produces `Build.denseAsm.program`.
For every valid encoding `ins` of a nonempty coloured graph `G` within the
harness bounds, every behavior of this assembly consistent with `ins`
terminates and writes the text `render (expected G)`: the generators in order,
canonical labelling, orbits, canonical graph and search statistics, one
decimal per line.

The program's only external calls are the trusted block shim's
`nv_sysread(buf, cap)` (`read(0, buf, cap)`) and `nv_syswrite(buf, len)`
(`len` bytes from `buf` to standard output), modelled by `xi`
(`Statement/IOModel.lean`). It sees the shim's buffers only through volatile
byte loads and stores, which the trace records with the global and offset
accessed; `Cells` follows the bytes of those buffers that the trace
determines.

A behaviour is consistent with `ins` (`Consistent ins`) when there is one
input text `s` of `ins` and one way `cs` that `read(2)` can deliver it
(`Chunks s cs`: nonempty chunks of at most `nvCap` bytes whose concatenation
is `s`) such that every finite part of its trace agrees with them, event by
event (`inRun`):

* every `nv_sysread(buf, cap)` returns the length of the next chunk (at most
  `cap`), or 0 once the text is exhausted, and the chunk's bytes are then the
  bytes at `buf`;
* every volatile byte load of a byte the trace has determined (delivered by
  `read` or stored by the program) returns that byte; a load of an unknown
  byte may return anything;
* every other volatile load returns 0 (the only one is of nauty's
  `nauty_kill_request`: nothing asks nauty to stop).

What the behaviour writes (`writes t`) is, for each `nv_syswrite(buf, len)`,
the `len` bytes at `buf` as the program's byte stores last set them. A byte
nothing stored, and any event outside this protocol, contributes `junk`
(256, not a byte), so `writes t = render (expected G)` says every output byte
is justified by the trace.

An input text of `ins` (`InputText ins`) is a sequence of bytes in which the
numbers `ins` appear in order, as C's `scanf("%ld")` reads them:

* before each number, any amount of white space: space, `\t`, `\n`, `\v`,
  `\f`, `\r`;
* each number is an optional `+` or `-`, then one or more decimal digits;
  leading zeros are allowed;
* between two numbers, at least one white-space byte;
* the last number ends at the end of the text or at any byte that is not a
  digit, and nothing after that byte is read.

The values are those of `ins`, which the encoding keeps well inside the range
of `long`. The text `render ins`, one decimal per line, is one such text
(`Proofs.IO.inputText_render`).

Two companion theorems: `densenauty_shim_calls_ok`, every consistent
behaviour calls the shim only as the shim accepts (`SysOK`:
`nv_sysread(nv_inbuf, NV_CAP)` and `nv_syswrite(nv_outbuf, len)` with
`0 ≤ len ≤ NV_CAP`); and `densenauty_reference_exists` (non-vacuity): for
every input text of `ins` and every chunking of it, the binary has a
behaviour consistent with `ins` with that very chunking, terminating with 0
and writing `render (expected G)`.
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Behaviors
open CompCert4Lean.Lib.Integers
open NautyVerified.Proofs.IO (SysOK)
open Hex.GraphIso

theorem densenauty_binary_correct {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN)
    (hk : k ≤ maxN) {ins : List Int} (hins : Encodes G ins) {tp : X86.Asm.program} (hc : Compiled tp) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) :=
  densenauty_binary_correct_of Proofs.Top.main_ok G hn hmax hk hins hc

/-- Every behaviour of the binary consistent with `ins` calls the shim only as
it accepts: `nv_sysread(nv_inbuf, NV_CAP)` and `nv_syswrite(nv_outbuf, len)`
with `0 ≤ len ≤ NV_CAP`. -/
theorem densenauty_shim_calls_ok {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN)
    (hk : k ≤ maxN) {ins : List Int} (hins : Encodes G ins) {tp : X86.Asm.program} (hc : Compiled tp) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧
        SysOK Source.dense.id.nv_inbuf Source.dense.id.nv_outbuf t :=
  densenauty_shim_calls_ok_of Proofs.Top.main_ok G hn hmax hk hins hc

/-- Non-vacuity: for every input text `s` of `ins` and every way `cs` that
`read(2)` can deliver it, the binary has a behaviour that terminates with 0,
agrees with `cs` (so is consistent with `ins`), and writes
`render (expected G)`. -/
theorem densenauty_reference_exists {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN)
    (hk : k ≤ maxN) {ins : List Int} (hins : Encodes G ins) {tp : X86.Asm.program} (hc : Compiled tp) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves (X86.Asm.semantics Build.config xi tp) (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧
      Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      writes t = render (expected G) :=
  densenauty_reference_exists_of Proofs.Top.main_ok G hn hmax hk hins hc

/-- Correctness of the fixed x86-64 program produced from the linked dense nauty source. -/
theorem densenauty_compiled_binary_correct {n k : Nat} (G : Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : Encodes G ins) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi Build.denseAsm.program) beh →
      Consistent ins beh →
        ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) :=
  densenauty_binary_correct G hn hmax hk hins Build.dense_compile_eq

/-- One successful compilation supplies the same correct assembly program for every graph. -/
theorem densenauty_compiles_and_is_correct :
    ∃ tp, Build.compile Source.dense.fresh Source.dense.program = .ok tp ∧
      ∀ {n k : Nat} (G : Colored n k), 0 < n → n ≤ maxN → k ≤ maxN →
        ∀ {ins : List Int}, Encodes G ins →
          ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
            ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) :=
  ⟨Build.denseAsm.program, Build.dense_compile_eq, fun G hn hmax hk _ hins =>
    densenauty_compiled_binary_correct G hn hmax hk hins⟩

end NautyVerified.Statement
