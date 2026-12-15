import CellsBridge
import ExternalPipeline
import TrivBridge
import BcBridge
import IaBridge
import RcBridge
import PsBridge
import PuBridge
import CaBridge

/-!
# Track 2, dense: the end-to-end theorem for the linked hybrid ELF

The artifact is `external/dense-hybrid` from `check.sh`. Its SHA-256 is recorded
in `SHA256SUMS` and in `TRUST.md`. It links the following objects (besides the
replaced routines `refine_cells`, `refine_trivial`, `bestcell_core`, `isautom_core`,
`refine_core`, `permset_core`, `nv_put_core` and `cheapautom`, from asm/, decoded from the ELF in
`CellsPrograms.lean`, `TrivPrograms.lean`, `BcPrograms.lean`, `IaPrograms.lean`,
`RcPrograms.lean`, `PsPrograms.lean`, `PuPrograms.lean` and `CaPrograms.lean`; `refine_core` calls the linked
`refine_cells` and `refine_trivial`, and `RcPrograms.lean` decodes the three, with the bytes between
them, as one contiguous `rcProgram`):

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
local instance : Kraken.WellFormedLayout trivProgram := linkedTrivLayout
local instance : Kraken.WellFormedLayout bcProgram := linkedBcLayout
local instance : Kraken.WellFormedLayout iaProgram := linkedIaLayout
local instance : Kraken.WellFormedLayout rcProgram := linkedRcLayout
local instance : Kraken.WellFormedLayout psProgram := linkedPsLayout
local instance : Kraken.WellFormedLayout puProgram := linkedPuLayout
local instance : Kraken.WellFormedLayout caProgram := linkedCaLayout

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
  (densenauty_frame_asm_correct G hn hmax hk hins runs input).imp fun _ h => ⟨h.1, h.2.1⟩

/-- Every behaviour of the track-2 program consistent with `ins` calls the shim only
    as it accepts: `nv_sysread(nv_inbuf, NV_CAP)` and `nv_syswrite(nv_outbuf, len)`
    with `0 ≤ len ≤ NV_CAP`. -/
theorem densenauty_track2_shim_calls_ok
    {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : Encodes G ins) :
    ∀ beh, program_behaves track2Semantics beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧
        SysOK Source.dense.id.nv_inbuf Source.dense.id.nv_outbuf t := by
  intro beh runs input
  obtain ⟨t, h1, -, h3⟩ := densenauty_frame_asm_correct G hn hmax hk hins runs input
  exact ⟨t, h1, h3⟩

/-- Non-vacuity: for every input text `s` of `ins` and every way `cs` that `read(2)`
    can deliver it, the track-2 program has a behaviour that terminates with 0, agrees
    with `cs` (so is consistent with `ins`), and writes the expected output. -/
theorem densenauty_track2_reference_exists
    {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : Encodes G ins) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves track2Semantics (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧
      Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      writes t = render (expected G) := by
  intro s cs hs hc
  obtain ⟨t, h1, h2, h3, -, h5⟩ := densenauty_frame_asm_reference G hn hmax hk hins s cs hs hc
  exact ⟨t, h1, h2, h3, h5⟩

/-- The bridge conjunct for `refine_trivial`, of the shape of `Abi.cells_bridge`: every
    CompCert Asm step from the entry of the external `refine_trivial` is realized by every
    Kraken execution of the linked bytes `trivProgram` (decoded from the ELF in
    `TrivPrograms.lean`) from every native state related by `Abi.AtCall`, ending in
    `Abi.AtReturn`. `Abi.triv_bridge` (TrivBridge.lean, from the Kraken proof of
    asm/refine_trivial.S) proves it. -/
def TrivBridge : Prop :=
  ∀ (p : Abi.Placement) rs m tr rs' m',
    rs .PC = Genv.symbol_address targetEnv Source.dense.id.refine_trivial Lib.Integers.Ptrofs.zero →
    X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
    ∀ s : MachineState, s.pc = trivProgram.toExecutable.addrOf 0 → Abi.AtCall p rs m s →
      tr = E0 ∧ Eventually (step1 trivProgram.toExecutable) (fun t => Abi.AtReturn p rs' m' t) s

/-- The bridge conjunct for `bestcell_core`, of the shape of `TrivBridge`, for the linked
    bytes `bcProgram` (decoded from the ELF in `BcPrograms.lean`). `Abi.bc_bridge`
    (BcBridge.lean, from the Kraken proof of asm/bestcell_core.S) proves it. -/
def BcBridge : Prop :=
  ∀ (p : Abi.Placement) rs m tr rs' m',
    rs .PC = Genv.symbol_address targetEnv Source.dense.id.bestcell_core Lib.Integers.Ptrofs.zero →
    X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
    ∀ s : MachineState, s.pc = bcProgram.toExecutable.addrOf 0 → Abi.AtCall p rs m s →
      tr = E0 ∧ Eventually (step1 bcProgram.toExecutable) (fun t => Abi.AtReturn p rs' m' t) s

/-- The bridge conjunct for `isautom_core`, of the shape of `TrivBridge`, for the linked
    bytes `iaProgram` (decoded from the ELF in `IaPrograms.lean`). `Abi.ia_bridge`
    (IaBridge.lean, from the Kraken proof of asm/isautom_core.S) proves it. -/
def IaBridge : Prop :=
  ∀ (p : Abi.Placement) rs m tr rs' m',
    rs .PC = Genv.symbol_address targetEnv Source.dense.id.isautom_core Lib.Integers.Ptrofs.zero →
    X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
    ∀ s : MachineState, s.pc = iaProgram.toExecutable.addrOf 0 → Abi.AtCall p rs m s →
      tr = E0 ∧ Eventually (step1 iaProgram.toExecutable) (fun t => Abi.AtReturn p rs' m' t) s

/-- The bridge conjunct for `refine_core`, of the shape of `TrivBridge`, for the linked bytes
    `rcProgram` (`refine_core` with `refine_cells` and `refine_trivial` after it, decoded from
    the ELF in `RcPrograms.lean`), whose executable starts at `refine_core`. `Abi.rc_bridge`
    (RcBridge.lean, from the Kraken proof of asm/refine_core.S) proves it. -/
def RcBridge : Prop :=
  ∀ (p : Abi.Placement) rs m tr rs' m',
    rs .PC = Genv.symbol_address targetEnv Source.dense.id.refine_core Lib.Integers.Ptrofs.zero →
    X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
    ∀ s : MachineState, s.pc = rcProgram.toExecutable.addrOf 0 → Abi.AtCall p rs m s →
      tr = E0 ∧ Eventually (step1 rcProgram.toExecutable) (fun t => Abi.AtReturn p rs' m' t) s

/-- The bridge conjunct for `permset_core`, of the shape of `TrivBridge`, for the linked
    bytes `psProgram` (decoded from the ELF in `PsPrograms.lean`). `Abi.ps_bridge`
    (PsBridge.lean, from the Kraken proof of asm/permset_core.S) proves it. -/
def PsBridge : Prop :=
  ∀ (p : Abi.Placement) rs m tr rs' m',
    rs .PC = Genv.symbol_address targetEnv Source.dense.id.permset_core Lib.Integers.Ptrofs.zero →
    X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
    ∀ s : MachineState, s.pc = psProgram.toExecutable.addrOf 0 → Abi.AtCall p rs m s →
      tr = E0 ∧ Eventually (step1 psProgram.toExecutable) (fun t => Abi.AtReturn p rs' m' t) s

/-- The bridge conjunct for `nv_put_core`, of the shape of `TrivBridge`, for the linked
    bytes `puProgram` (decoded from the ELF in `PuPrograms.lean`). `Abi.pu_bridge`
    (PuBridge.lean, from the Kraken proof of asm/nv_put_core.S) proves it. -/
def PuBridge : Prop :=
  ∀ (p : Abi.Placement) rs m tr rs' m',
    rs .PC = Genv.symbol_address targetEnv Source.dense.id.nv_put_core Lib.Integers.Ptrofs.zero →
    X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
    ∀ s : MachineState, s.pc = puProgram.toExecutable.addrOf 0 → Abi.AtCall p rs m s →
      tr = E0 ∧ Eventually (step1 puProgram.toExecutable) (fun t => Abi.AtReturn p rs' m' t) s

/-- The bridge conjunct for `cheapautom`, of the shape of `TrivBridge`, for the linked
    bytes `caProgram` (decoded from the ELF in `CaPrograms.lean`). `cheapautom` is reached only
    through nauty's dispatch table. `Abi.ca_bridge` (CaBridge.lean, from the Kraken proof of
    asm/cheapautom.S) proves it. -/
def CaBridge : Prop :=
  ∀ (p : Abi.Placement) rs m tr rs' m',
    rs .PC = Genv.symbol_address targetEnv Source.dense.id.cheapautom Lib.Integers.Ptrofs.zero →
    X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
    ∀ s : MachineState, s.pc = caProgram.toExecutable.addrOf 0 → Abi.AtCall p rs m s →
      tr = E0 ∧ Eventually (step1 caProgram.toExecutable) (fun t => Abi.AtReturn p rs' m' t) s

/-- The complete track-2 dense statement, given the `refine_trivial`, `bestcell_core`,
    `isautom_core`, `refine_core`, `permset_core`, `nv_put_core` and `cheapautom` bridges: compilation,
    whole-program output, and the native realization of every call to the replaced routines.
    `densenauty_track2` discharges `triv` with `Abi.triv_bridge`, `bc` with `Abi.bc_bridge`,
    `ia` with `Abi.ia_bridge`, `rc` with `Abi.rc_bridge`, `ps` with `Abi.ps_bridge`, `pu`
    with `Abi.pu_bridge` and `ca` with `Abi.ca_bridge`. -/
theorem densenauty_track2_of (triv : TrivBridge) (bc : BcBridge) (ia : IaBridge) (rc : RcBridge)
    (ps : PsBridge) (pu : PuBridge) (ca : CaBridge) :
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
        tr = E0 ∧ Eventually (step1 Abi.cellsExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    TrivBridge ∧ BcBridge ∧ IaBridge ∧ RcBridge ∧ PsBridge ∧ PuBridge ∧ CaBridge :=
  ⟨compileExternal_eq, fun G hn hmax hk _ hins _ runs input =>
    densenauty_track2_correct G hn hmax hk hins runs input,
   fun p _ _ _ _ _ pc step s entry call => Abi.leaf_bridge p pc step s entry call,
   fun p _ _ _ _ _ pc step s entry call => Abi.cells_bridge p pc step s entry call, triv, bc, ia, rc,
   ps, pu, ca⟩

/-- The complete track-2 dense statement from the Kraken contract of the linked bytes of
    `refine_core`: compilation, whole-program output, and the native realization of every call
    to the nine replaced routines. `densenauty_track2` discharges `native` with
    `RcAsm.rc_native`. -/
theorem densenauty_track2_of_native (native : RcAsm.RcNative Abi.rcExe) :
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
        tr = E0 ∧ Eventually (step1 Abi.cellsExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.refine_trivial Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.trivExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.trivExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.bestcell_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.bcExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.bcExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.isautom_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.iaExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.iaExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.refine_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.rcExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.rcExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.permset_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.psExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.psExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.nv_put_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.puExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.puExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.cheapautom Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.caExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.caExe) (fun t => Abi.AtReturn p rs' m' t) s) :=
  densenauty_track2_of (fun p _ _ _ _ _ pc step s entry call => Abi.triv_bridge p pc step s entry call)
    (fun p _ _ _ _ _ pc step s entry call => Abi.bc_bridge p pc step s entry call)
    (fun p _ _ _ _ _ pc step s entry call => Abi.ia_bridge p pc step s entry call)
    (fun p _ _ _ _ _ pc step s entry call => Abi.rc_bridge_of native p pc step s entry call)
    (fun p _ _ _ _ _ pc step s entry call => Abi.ps_bridge p pc step s entry call)
    (fun p _ _ _ _ _ pc step s entry call => Abi.pu_bridge p pc step s entry call)
    (fun p _ _ _ _ _ pc step s entry call => Abi.ca_bridge p pc step s entry call)

/-- The complete track-2 dense statement: compilation, whole-program output, and the
    native realization of every call to the nine replaced routines. -/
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
        tr = E0 ∧ Eventually (step1 Abi.cellsExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.refine_trivial Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.trivExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.trivExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.bestcell_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.bcExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.bcExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.isautom_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.iaExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.iaExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.refine_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.rcExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.rcExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.permset_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.psExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.psExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.nv_put_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.puExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.puExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.dense.id.cheapautom Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.caExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.caExe) (fun t => Abi.AtReturn p rs' m' t) s) :=
  densenauty_track2_of_native RcAsm.rc_native

end NautyVerified.Hybrid
