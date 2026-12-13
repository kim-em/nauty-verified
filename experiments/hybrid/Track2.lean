import CellsBridge
import ExternalPipeline

/-!
# Track 2, dense: the end-to-end theorem for the linked hybrid ELF

The artifact is `external/dense-hybrid` from `check.sh`. Its SHA-256 is recorded
in `SHA256SUMS` and in `TRUST.md`. It links two objects:

* the printed and assembled form of `externalTarget`, which is CompCert4Lean's
  output for the dense C sources with `nextelement` declared external;
* the 73-byte `nextelement` routine. `leafExe` is decoded from the bytes at that
  symbol in the linked ELF, and the extracted addresses are checked against the
  ELF in `Programs.lean`.

`densenauty_track2` combines the three facts the end-to-end claim needs:

1. the compiler equation for the program that is printed and linked;
2. whole-program correctness at CompCert Asm. Here the external `nextelement`
   behaves exactly as Kraken executes the linked bytes (`FrameExternal`);
3. the ABI bridge. Each such external step is realized by every native
   execution of the linked bytes from every state related to the CompCert state
   by the trusted `Abi.AtCall`, and that execution ends in `Abi.AtReturn`.
-/

namespace NautyVerified.Hybrid

/-! The artifact: the leaf at its checked address in the dense linked ELF. -/
local instance : Kraken.WellFormedLayout KrakenPilot.leaf := linkedLeafLayout
local instance : Kraken.WellFormedLayout cellsProgram := linkedCellsLayout

local instance denseSentinelFree : SentinelFree where
  outside := by
    unfold Kraken.Executable.directivesAtAddress leafExe
    rw [Kraken.Program.withAddresses_toExecutable]
    decide +kernel

open CompCert4Lean Common.Events Common.Behaviors Common.Globalenvs
open NautyVerified.Statement Hex.GraphIso

/-- Track-2 semantics of the linked dense program: CompCert Asm for the compiled
    callers, with the Kraken-defined external for the linked leaf and the stock
    I/O models for everything else. -/
abbrev track2Semantics := X86.Asm.semantics Build.config frameCalls externalTarget

/-- Every valid dense input: every behaviour of the track-2 program terminates
    with exit status 0, and the bytes it writes are the text of HexGraphIso's `expected G`. -/
theorem densenauty_track2_correct
    {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : Encodes G ins) {beh : program_behavior}
    (runs : program_behaves track2Semantics beh) (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) :=
  densenauty_frame_asm_correct G hn hmax hk hins runs input

/-- The complete track-2 dense statement: compilation, whole-program output,
    and the native realization of every call to the replaced routine. -/
theorem densenauty_track2 :
    compileExternal = .OK externalTarget ∧
    (∀ {n k : Nat} (G : Colored n k), 0 < n → n ≤ maxN → k ≤ maxN →
      ∀ {ins : List _root_.Int}, Encodes G ins → ∀ {beh : program_behavior},
        program_behaves track2Semantics beh → Consistent ins beh →
        ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G)) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.nextelement Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = leafExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 leafExe)
          (fun t => Abi.AtReturn p rs' m' t ∧ t.data.dmem = s.data.dmem) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.refine_cells Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.cellsExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.cellsExe) (fun t => Abi.AtReturn p rs' m' t) s) :=
  ⟨compileExternal_eq, fun G hn hmax hk _ hins _ runs input =>
    densenauty_track2_correct G hn hmax hk hins runs input,
   fun p _ _ _ _ _ pc step s entry call => Abi.leaf_bridge p pc step s entry call,
   fun p _ _ _ _ _ pc step s entry call => Abi.cells_bridge p pc step s entry call⟩

end NautyVerified.Hybrid
