import SgBridge
import BsBridge
import SparsePuBridge
import SparsePrograms
import SparsePuPrograms
import SparseIgBridge
import SparseCaBridge

/-!
# Track 2, sparse: the end-to-end theorem for the linked sparse hybrid ELF

This is the counterpart of `Track2.lean` for `sparse-external/sparse-hybrid`.
`SparsePrograms.lean` is generated from that ELF. It decodes the leaf at its
`nextelement` symbol, proves those are exactly the dense leaf's instructions
(`sparseLeafProgram_eq`), and checks the per-instruction addresses of
`sparseLeafLayout` against the ELF. `SgPrograms.lean` decodes `refine_sg_pure`
(`asm/refine_sg.S`) from the same ELF and checks `linkedSgLayout`, and `BsPrograms.lean`
decodes `bestcell_sg_core` (`asm/bestcell_sg_core.S`) and checks `linkedBsLayout`.
`SparsePuPrograms.lean` decodes `nv_put_core` (`asm/nv_put_core.S`) from the same ELF, proves
those are exactly the instructions `puProgram` decoded from the dense ELF
(`sparsePuProgram_eq`), and checks `sparsePuLayout`, their addresses in the sparse ELF.
`IgPrograms.lean` decodes `isautom_sg_core` (`asm/isautom_sg_core.S`) and checks
`linkedIgLayout`. `SparseCaPrograms.lean` decodes `cheapautom_sg` (`asm/cheapautom.S` with its
symbol renamed), proves it is `caBody` behind the label `cheapautom_sg` (`sparseCaProgram_eq`,
the same instructions as the dense `caProgram`) and checks `sparseCaLayout`.

The theorem has no hypotheses. That the linked bytes of `asm/refine_sg.S` realize
`RefineSg.spec` is `sg_realizes` (SgBridge, from the Kraken proof `SgRealize.sg_realize`
and `SgAsm.sg_native`), and that those of `asm/bestcell_sg_core.S` realize
`BestcellSgCore.spec` is `Abi.bs_realizes'` (BsBridge, from `BsRealize.bs_realize` and
`BsAsm.bs_native`), and that those of `asm/nv_put_core.S` realize `PutCore.spec` is
`Abi.pu_realizes'` (PuBridge, from `PuRealize.pu_realize` and `PuAsm.pu_native`, generic in
the layout). That the sparse C proof records each call of `refine_sg_pure` with
`RefineSg.Cert`, each call of `bestcell_sg_core` with `BestcellSgCore.Cert` and each call of
the sparse `nv_put_core` with `PutCore.Cert` is `sgRegistered` (their registry entries in
`Logic.recordedFunctions`).
-/

namespace NautyVerified.Hybrid.Sparse

open CompCert4Lean Common.Events Common.Behaviors Common.Globalenvs
open NautyVerified.Statement Hex.GraphIso Foundation.Numbers.Rocq.Coq

/-! The artifact: the leaf at its checked address in the sparse linked ELF. -/
local instance : Kraken.WellFormedLayout KrakenPilot.leaf := sparseLeafLayout
local instance : Kraken.WellFormedLayout sgProgram := linkedSgLayout
local instance : Kraken.WellFormedLayout bsProgram := linkedBsLayout
local instance : Kraken.WellFormedLayout puProgram := sparsePuLayout
local instance : Kraken.WellFormedLayout igProgram := linkedIgLayout
local instance : Kraken.WellFormedLayout sparseCaProgram := sparseCaLayout

local instance sparseSentinelFree : SentinelFree where
  outside := by
    unfold Kraken.Executable.directivesAtAddress leafExe
    rw [Kraken.Program.withAddresses_toExecutable]
    decide +kernel

/-- The block of the external `nextelement` in the compiled sparse program. -/
def leafBlock := (Genv.find_symbol targetEnv Source.sparse.id.nextelement).getD (posOfNatDirect 1)

set_option maxRecDepth 100000 in
theorem leafAddress : Genv.symbol_address targetEnv Source.sparse.id.nextelement Lib.Integers.Ptrofs.zero =
    .Vptr leafBlock Lib.Integers.Ptrofs.zero := by decide +kernel

set_option maxRecDepth 100000 in
theorem leafDefinition : Genv.find_funct_ptr targetEnv leafBlock = some (.External leafFunction) := by
  rfl

/-- Track-2 semantics of the linked sparse program. -/
abbrev track2Semantics := X86.Asm.semantics Build.config frameCalls externalTarget

/-- Every valid sparse input: every behaviour of the track-2 program terminates
    with exit status 0, and the bytes it writes are the text of `expectedSparse G`. -/
theorem sparsenauty_track2_correct
    {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : SparseEncodes G ins) {beh : program_behavior}
    (runs : program_behaves track2Semantics beh) (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) :=
  (sparsenauty_frame_asm_correct sgRegistered G hn hmax hk hins runs input).imp fun _ h => ⟨h.1, h.2.1⟩

/-- Every behaviour of the track-2 program consistent with `ins` calls the shim only
    as it accepts: `nv_sysread(nv_inbuf, NV_CAP)` and `nv_syswrite(nv_outbuf, len)`
    with `0 ≤ len ≤ NV_CAP`. -/
theorem sparsenauty_track2_shim_calls_ok
    {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : SparseEncodes G ins) :
    ∀ beh, program_behaves track2Semantics beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧
        SysOK Source.sparse.id.nv_inbuf Source.sparse.id.nv_outbuf t := by
  intro beh runs input
  obtain ⟨t, h1, -, h3⟩ := sparsenauty_frame_asm_correct sgRegistered G hn hmax hk hins runs input
  exact ⟨t, h1, h3⟩

/-- Non-vacuity: for every input text `s` of `ins` and every way `cs` that `read(2)`
    can deliver it, the track-2 program has a behaviour that terminates with 0, agrees
    with `cs` (so is consistent with `ins`), and writes the expected output. -/
theorem sparsenauty_track2_reference_exists
    {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : SparseEncodes G ins) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves track2Semantics (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧
      Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      writes t = render (expectedSparse G) := by
  intro s cs hs hc
  obtain ⟨t, h1, h2, h3, -, h5⟩ := sparsenauty_frame_asm_reference sgRegistered G hn hmax hk hins s cs hs hc
  exact ⟨t, h1, h2, h3, h5⟩

set_option maxRecDepth 100000 in
/-- **Bridge for the sparse ELF's `nextelement`.** -/
theorem leaf_bridge (p : Abi.Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.sparse.id.nextelement Lib.Integers.Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = leafExe.addrOf 0) (call : Abi.AtCall p rs m s) :
    tr = E0 ∧
      Eventually (step1 leafExe) (fun t => Abi.AtReturn p rs' m' t ∧ t.data.dmem = s.data.dmem) s := by
  rw [leafAddress] at pc
  refine Abi.external_bridge leafDefinition ?_ rfl rfl Abi.leaf_realizes p pc step s entry call
  intro se vs m t v m' h
  change (if leafName = leafName ∧ leafSignature = leafSignature then FrameExternal
    else if leafName = sgName ∧ leafSignature = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if leafName = bcsgName ∧ leafSignature = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if leafName = puName ∧ leafSignature = puSignature then Footprint.Sem PutCore.spec
    else if leafName = igName ∧ leafSignature = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if leafName = caSgName ∧ leafSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem leafName leafSignature) se vs m t v m' at h
  rwa [ite_eq_left (show leafName = leafName ∧ leafSignature = leafSignature from ⟨rfl, rfl⟩)] at h

/-- The complete track-2 sparse statement: compilation, whole-program output, and the
    native realization of every call to the six replaced routines. -/
theorem sparsenauty_track2 :
    compileExternal = .OK externalTarget ∧
    (∀ {n k : Nat} (G : Sparse.Colored n k), 0 < n → n ≤ maxN → k ≤ maxN →
      ∀ {ins : List _root_.Int}, SparseEncodes G ins → ∀ {beh : program_behavior},
        program_behaves track2Semantics beh → Consistent ins beh →
        ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G)) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.sparse.id.nextelement Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = leafExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 leafExe)
          (fun t => Abi.AtReturn p rs' m' t ∧ t.data.dmem = s.data.dmem) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.sparse.id.refine_sg_pure Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = sgExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 sgExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.sparse.id.bestcell_sg_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.bsExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.bsExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.sparse.id.nv_put_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.puExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.puExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.sparse.id.isautom_sg_core Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.igExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.igExe) (fun t => Abi.AtReturn p rs' m' t) s) ∧
    (∀ (p : Abi.Placement) rs m tr rs' m',
      rs .PC = Genv.symbol_address targetEnv Source.sparse.id.cheapautom_sg Lib.Integers.Ptrofs.zero →
      X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m') →
      ∀ s : MachineState, s.pc = Abi.sparseCaExe.addrOf 0 → Abi.AtCall p rs m s →
        tr = E0 ∧ Eventually (step1 Abi.sparseCaExe) (fun t => Abi.AtReturn p rs' m' t) s) :=
  ⟨compileExternal_eq, fun G hn hmax hk _ hins _ runs input =>
    sparsenauty_track2_correct G hn hmax hk hins runs input,
   fun p _ _ _ _ _ pc step s entry call => leaf_bridge p pc step s entry call,
   fun p _ _ _ _ _ pc step s entry call => sg_bridge sg_realizes p pc step s entry call,
   fun p _ _ _ _ _ pc step s entry call => Abi.bs_bridge p pc step s entry call,
   fun p _ _ _ _ _ pc step s entry call => pu_bridge p pc step s entry call,
   fun p _ _ _ _ _ pc step s entry call => ig_bridge p pc step s entry call,
   fun p _ _ _ _ _ pc step s entry call => ca_bridge p pc step s entry call⟩

end NautyVerified.Hybrid.Sparse
