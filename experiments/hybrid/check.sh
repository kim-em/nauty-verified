#!/usr/bin/env bash
# Build the fixed dense CompCert program, link the replacement, check the
# extracted code in both proof developments, and replay the benchmark corpus.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
c4l=$(realpath "${1:?expected CompCert4Lean checkout, CompCert checkout and output directory}")
compcert=$(realpath "${2:?missing CompCert checkout}")
mkdir -p "${3:?missing output directory}"
out=$(realpath "$3")
cd "$root"
"$root/scripts/build_binary.sh" "$c4l" "$compcert" "$out/original" --check
mkdir -p "$out/external"
lake build NautyVerified.Statement.Final NautyVerified.Proofs.Nextelement.Satisfies nvDenseBench
lake env lean --run "$here/ExternalProgram.lean" "$out/external/asm.json"
python3 "$here/link.py" "$c4l" "$compcert" "$out/original" "$out/external"
elf="$out/external/dense-hybrid"
pilot="$root/experiments/kraken"
pin=7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21
# HYBRID_WORK keeps the module build directory for incremental proof work.
if [[ -n ${HYBRID_WORK:-} ]]; then
    work=$(realpath -m "$HYBRID_WORK")
    rm -rf "$work"; mkdir -p "$work"
else
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
fi
if [[ -n ${KRAKEN_CHECKOUT:-} ]]; then
    checkout=$(realpath "$KRAKEN_CHECKOUT")
else
    checkout="$work/checkout"
    git init -q "$checkout"
    git -C "$checkout" fetch -q --depth=1 https://github.com/AeneasVerif/kraken "$pin"
fi
# Use exact sources for each toolchain. The parser runs on the upstream nightly.
# The same semantics and tactics compile directly with the project's Lean.
for project in parser core; do
    mkdir "$work/$project"
    git -C "$checkout" archive "$pin" | tar -x -C "$work/$project"
done
cp lean-toolchain "$work/core/"
(cd "$work/core" && lake build Kraken.Tactics Kraken.X64.OmniSemantics)
mkdir "$work/modules"
python3 "$here/extract.py" "$elf" > "$work/modules/Decode.lean"
python3 "$here/zero.py" "$elf" > "$work/modules/ZeroDecode.lean"
(
    cd "$work/parser"
    lake build Kraken.X64.Parser Kraken.X64.OmniSemantics
    lake env bash -eu -c '
        cd "$1"
        export LEAN_PATH="$PWD:$LEAN_PATH"
        lean -o ZeroDecode.olean ZeroDecode.lean
        echo "import ZeroDecode
#eval IO.println (reprStr zeroProgram)" | lean --stdin > zero.ast
        { echo "import ZeroDecode"; echo "example : zeroProgram ="; cat zero.ast; echo ":= rfl"; } | lean --stdin
        lean -o Decode.olean Decode.lean
        echo "import Decode
#eval IO.println (reprStr leafProgram)" | lean --stdin > ast
        { echo "import Decode"; echo "example : leafProgram ="; cat ast; echo ":= rfl"; } | lean --stdin
    ' _ "$work/modules"
)
{
    echo "import Kraken.X64.OmniSemantics"
    echo "def leafProgram : Program :="
    cat "$work/modules/ast"
} > "$work/modules/Programs.lean"
python3 "$here/layout.py" "$elf" >> "$work/modules/Programs.lean"
python3 "$here/zero.py" "$elf" --ast "$work/modules/zero.ast" > "$work/modules/LinkedZero.lean"
cp "$pilot"/{Leaf,Scan,StackSlot,Audit}.lean "$work/modules/"
cp "$here"/{ExternalProgram,ClightLeaf,Call,Injection,CompiledCalls,Coupled,Marshal,Mixed,External,ExternalTarget,ExternalFrame,ExternalClight,ExternalPipeline,ExternalCompile,FrameProgram,Abi,Track2,SparseExternalProgram,SparseExternalPipeline,DenseMixed}.lean "$work/modules/"
cp "$here"/{PcStdioRead,PcMainNative,PcMainSource,PcMainInput,SmallGlobal,MainFrame,PcReturnAddress,PcReturnSite,NativeGlobals,NativeStores,NativeFrame,PrologueSites,FrameImage,Dispatch,EntryPoint,Epilogue,RegisterMoves,FrameRegisters,ZeroFill,ZeroAlloc,WordSlots,Spills,PcAlignment,PcErasure,PcErasedDomain,PcScalar,PcScalarArithmetic,PcScalarRegisters,PcScalarDispatch,PcScalarRules,PcScalarBlock,PcScalarCoupled,PcScalarMemory,PcScalarAbstract,PcScalarNativeExit,PcScalarTargetExit,PcScalarFrame,PcScalarWhole}.lean "$work/modules/"
python3 "$here/native_globals.py" "$elf" "$out/external/asm.json" "$out/original/names.json" "$work/modules"
python3 "$here/sites.py" --setup "$elf" "$out/original/asm.json" "$out/original/names.json" > "$work/modules/NativeSetup.lean"
python3 "$here/sites.py" "$elf" "$out/original/asm.json" "$out/original/names.json" > "$work/modules/Sites.lean"
python3 "$here/prologues.py" "$elf" "$out/external/asm.json" "$out/original/names.json" > "$work/modules/LinkedPrologues.lean"
python3 "$here/epilogues.py" "$elf" "$out/external/asm.json" "$out/original/names.json" > "$work/modules/LinkedEpilogues.lean"
python3 "$here/pc_alignment.py" "$out" "$c4l" "$compcert" "$out/pc.json" "$work/modules/LinkedPc.lean"
python3 "$here/pc_scalar_block.py" "$out/pc.json" "$elf" "$work/modules/PcScalarImage.lean"
python3 "$here/pc_return_image.py" "$out/pc.json" "$elf" "$work/modules/PcReturnImage.lean"
python3 "$here/pc_main_prefix.py" "$out/pc.json" "$elf" "$work/modules/PcMainBytes.lean"
python3 "$here/pc_stdio.py" "$elf" "$out/pc.json" "$work/modules/PcStdioImage.lean"
project_path=$(lake env printenv LEAN_PATH)
lean_bin=$(realpath "$(lean --print-prefix)/bin/lean")
(
    cd "$work/modules"
    export LEAN_PATH="$PWD:$work/core/.lake/build/lib/lean:$project_path"
    for mod in ExternalProgram PcAlignment LinkedPc NativeGlobals LinkedDataImage Dispatch; do
        "$lean_bin" -o "$mod.olean" "$mod.lean"
    done
    # The data shards import the same linked image and have independent proofs.
    printf '%s\0' LinkedDataVars*.lean | xargs -0 -P 3 -n 1 bash -ec '
        "$0" -o "${1%.lean}.olean" "$1"
    ' "$lean_bin"
    for mod in PcScalar PcScalarArithmetic PcScalarRegisters LinkedGlobals Programs Scan Leaf StackSlot ClightLeaf Call NativeStores Injection CompiledCalls Coupled Marshal Mixed External ExternalTarget PcScalarDispatch PcScalarRules PcScalarImage PcScalarBlock PcScalarCoupled NativeFrame PrologueSites LinkedPrologues FrameImage RegisterMoves PcErasure PcErasedDomain WordSlots PcScalarMemory PcScalarAbstract PcScalarNativeExit PcScalarTargetExit PcScalarFrame PcScalarWhole Spills FrameRegisters EntryPoint MainFrame SmallGlobal PcReturnAddress PcReturnImage PcReturnSite PcMainBytes PcMainNative PcMainSource PcMainInput PcStdioImage PcStdioRead ZeroFill ZeroAlloc LinkedZero Epilogue LinkedEpilogues ExternalFrame ExternalClight ExternalPipeline ExternalCompile FrameProgram Abi Track2 SparseExternalProgram SparseExternalPipeline NativeSetup Sites DenseMixed Audit; do
        mod=${mod%.lean}
        "$lean_bin" -o "$mod.olean" "$mod.lean"
    done
    "$lean_bin" --stdin <<'LEAN'
import Sites
import NautyVerified.Statement.Final
import DenseMixed
import ExternalCompile
import FrameProgram
import Track2
import SparseExternalPipeline
import LinkedGlobals
import NativeStores
import EntryPoint
import LinkedPc
import PcErasedDomain
import PcStdioRead
import PcMainInput
import PcReturnSite
import SmallGlobal
import MainFrame
import PcScalarWhole
import PcScalarCoupled
import PcScalarBlock
import Spills
import LinkedZero
import FrameRegisters
import LinkedEpilogues
import Dispatch
import Audit
#audit NautyVerified.Hybrid.densenauty_track2
#audit NautyVerified.Hybrid.densenauty_track2_correct
#audit NautyVerified.Hybrid.Abi.leaf_bridge
#audit NautyVerified.Hybrid.Abi.external_bridge
#audit NautyVerified.Hybrid.Abi.leaf_realizes
#audit NautyVerified.Hybrid.Sparse.compileExternal_eq
#print axioms NautyVerified.Hybrid.densenauty_track2
#audit NautyVerified.Hybrid.ZeroFill.linked_addresses
#audit NautyVerified.Hybrid.ZeroFill.linked_instructions
#audit NautyVerified.Hybrid.ZeroFill.linked_zalloc
#audit NautyVerified.Hybrid.ZeroFill.outside
#audit NautyVerified.Hybrid.Stdio.main_reads_word
#audit NautyVerified.Hybrid.MainInput.entry_to_nv_read
#audit NautyVerified.Hybrid.MainInput.checked_bytes
#audit NautyVerified.Hybrid.NativeGlobals.initial_domarkers
#audit NautyVerified.Hybrid.NativeFrame.main_frame_sentinels
#audit NautyVerified.Hybrid.PcReturnAddress.densenauty_calls_nauty
#audit NautyVerified.Hybrid.PcReturnAddress.ordinary_register_call
#audit NautyVerified.Hybrid.PcReturnAddress.ordinary_call
#audit NautyVerified.Hybrid.PcReturnAddress.enter_with_saved_pc
#audit NautyVerified.Hybrid.PcScalar.Dispatch.linked_block_framed
#audit NautyVerified.Hybrid.PcScalar.Dispatch.linked_block
#audit NautyVerified.Hybrid.PcScalar.binary64_agrees
#audit NautyVerified.Hybrid.PcScalar.scalar_registers
#audit NautyVerified.Hybrid.PcScalar.Dispatch.linked_decodable
#audit NautyVerified.Hybrid.PcScalar.Dispatch.run_steps
#audit NautyVerified.Hybrid.PcScalar.Dispatch.compare_below
#audit NautyVerified.Hybrid.PcScalar.Dispatch.linked_arithmetic
#audit NautyVerified.Hybrid.PcScalar.Dispatch.linked_compare_jump
#audit NautyVerified.Hybrid.PcScalar.Dispatch.linked_conversion
#audit NautyVerified.Hybrid.PcAlignment.linked_total
#audit NautyVerified.Hybrid.PcAlignment.linked_domain
#audit NautyVerified.Hybrid.PcAlignment.linked_wellFormed
#audit NautyVerified.Hybrid.PcAlignment.FunctionMap.adjacent
#audit NautyVerified.Hybrid.PcAlignment.linked_erased
#audit NautyVerified.Hybrid.PcAlignment.erased_step
#audit NautyVerified.Hybrid.linked_spill_load_0
#audit NautyVerified.Hybrid.linked_spill_load_1
#audit NautyVerified.Hybrid.linked_spill_load_2
#audit NautyVerified.Hybrid.linked_spill_load_3
#audit NautyVerified.Hybrid.WordSlots.store
#audit NautyVerified.Hybrid.linked_register_moves
#audit NautyVerified.Hybrid.NativeFrame.linked_frame_registers
#audit NautyVerified.Hybrid.NativeFrame.linked_main_entry
#audit NautyVerified.Hybrid.NativeFrame.linked_returns_complete
#audit NautyVerified.Hybrid.NativeFrame.linked_return_offsets_complete
#audit NautyVerified.Hybrid.NativeFrame.linked_returns_checked
#audit NautyVerified.Hybrid.NativeFrame.linked_return_addresses
#audit NautyVerified.Hybrid.NativeFrame.linked_target_return
#audit NautyVerified.Hybrid.NativeFrame.linked_native_return
#audit NautyVerified.Hybrid.NativeFrame.linked_return_preserves_row
#audit NautyVerified.Hybrid.NativeFrame.linked_entry_preserves_row
#audit NautyVerified.Hybrid.NativeGlobals.linked_dispatch
#audit NautyVerified.Hybrid.NativeFrame.linked_target_step
#audit NautyVerified.Hybrid.NativeFrame.linked_addresses
#audit NautyVerified.Hybrid.NativeFrame.linked_frame_slots
#audit NautyVerified.Hybrid.NativeFrame.linked_frames_complete
#audit NautyVerified.Hybrid.NativeFrame.linked_frames_match
#audit NautyVerified.Hybrid.NativeFrame.linked_prologue
#audit NautyVerified.Hybrid.NativeFrame.linked_return_slot
#audit NautyVerified.Hybrid.blockImage_store_word
#audit NautyVerified.Hybrid.NativeGlobals.target_initializes
#audit NautyVerified.Hybrid.NativeGlobals.linked_initial_memory
#audit NautyVerified.Statement.densenauty_compiled_binary_correct
#audit NautyVerified.Hybrid.densenauty_mixed_correct
#audit NautyVerified.Hybrid.compileExternal_eq
#audit NautyVerified.Hybrid.external_backward
#audit NautyVerified.Hybrid.densenauty_external_clight_correct
#audit NautyVerified.Hybrid.densenauty_external_asm_correct
#audit NautyVerified.Hybrid.frameExternal_eq
#audit NautyVerified.Hybrid.densenauty_frame_asm_correct
#audit NautyVerified.Hybrid.external_frame_correct
#audit NautyVerified.Hybrid.external_calls_return
#audit NautyVerified.Hybrid.compiled_direct_calls
#audit NautyVerified.Hybrid.compiled_setup_moves
#audit NautyVerified.Hybrid.linked_calls_match_clight
#audit NautyVerified.Hybrid.linked_setup_call_0
#audit NautyVerified.Hybrid.linked_setup_call_1
#audit NautyVerified.Hybrid.linked_setup_call_2
#audit NautyVerified.Hybrid.linked_setup_call_3
#audit NautyVerified.Hybrid.linked_setup_call_4
#audit NautyVerified.Hybrid.linked_setup_call_5
#audit NautyVerified.Hybrid.linked_setup_call_6
#audit NautyVerified.Hybrid.linked_setup_call_7
#audit NautyVerified.Hybrid.linked_setup_call_8
#audit NautyVerified.Hybrid.linked_setup_call_9
#audit NautyVerified.Hybrid.linked_setup_call_10
#audit NautyVerified.Hybrid.linked_setup_call_11
#audit NautyVerified.Hybrid.linked_setup_call_12
LEAN
)
cp "$work/modules"/{Programs,NativeSetup,Sites,LinkedPrologues,LinkedEpilogues,LinkedDataImage,LinkedGlobals,LinkedZero,LinkedPc,PcScalarImage,PcReturnImage,PcMainBytes,PcStdioImage}.lean "$work/modules"/LinkedDataVars*.lean "$out/"
python3 "$here/replay.py" "$out/original/dense" "$elf"
(cd "$out" && sha256sum original/dense external/dense-hybrid external/asm.json original/asm.json Programs.lean NativeSetup.lean Sites.lean LinkedPrologues.lean LinkedEpilogues.lean LinkedDataImage.lean LinkedDataVars*.lean LinkedGlobals.lean LinkedZero.lean LinkedPc.lean PcScalarImage.lean PcReturnImage.lean PcMainBytes.lean PcStdioImage.lean pc.json | tee SHA256SUMS)
echo "Checked densenauty_track2 (CompCert Asm with the Kraken-defined leaf and the ABI bridge; see TRUST.md) and the listed linked-machine theorems."
