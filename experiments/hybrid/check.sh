#!/usr/bin/env bash
# Build the fixed dense CompCert program, link the replacement, check the
# extracted code in both proof developments, and replay the benchmark corpus.
# Run it with Lake's artifact cache off (env -u LAKE_ARTIFACT_CACHE -u LAKE_CACHE_DIR bash check.sh ...):
# a restore from that cache once left a Kraken parser .olean missing in the work directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
c4l=$(realpath "${1:?expected CompCert4Lean checkout, CompCert checkout and output directory}")
compcert=$(realpath "${2:?missing CompCert checkout}")
mkdir -p "${3:?missing output directory}"
out=$(realpath "$3")
cd "$root"
"$root/scripts/build_binary.sh" "$c4l" "$compcert" "$out/original" --check
"$root/scripts/build_binary.sh" "$c4l" "$compcert" "$out/sparse-original" --sparse --check
mkdir -p "$out/external"
lake build NautyVerified.Statement.Final NautyVerified.Statement.SparseFinal NautyVerified.Logic.Footprint NautyVerified.Logic.SameContents NautyVerified.Build.SparseBackendRun NautyVerified.Proofs.Nextelement.Satisfies NautyVerified.Proofs.Sparse.RefineSg.Spec NautyVerified.Proofs.Sparse.RefineSg.C.Step nvDenseBench
# Export both externalized compiler outputs. The exporters import the
# externalized program modules, which are compiled here first.
json_work=$(mktemp -d)
cp "$here"/{ExternalProgram,ExternalJson,SparseExternalProgram,SparseExternalJson}.lean "$json_work/"
json_path="$json_work:$(lake env printenv LEAN_PATH)"
json_lean=$(realpath "$(lean --print-prefix)/bin/lean")
(cd "$json_work" && export LEAN_PATH="$json_path" &&
    "$json_lean" -o ExternalProgram.olean ExternalProgram.lean &&
    "$json_lean" -o SparseExternalProgram.olean SparseExternalProgram.lean &&
    "$json_lean" --run ExternalJson.lean "$out/external/asm.json" &&
    mkdir -p "$out/sparse-external" &&
    "$json_lean" --run SparseExternalJson.lean "$out/sparse-external/asm.json")
rm -rf "$json_work"
python3 "$here/link.py" "$c4l" "$compcert" "$out/original" "$out/external"
python3 "$here/link.py" "$c4l" "$compcert" "$out/sparse-original" "$out/sparse-external" sparse
sparse_elf="$out/sparse-external/sparse-hybrid"
elf="$out/external/dense-hybrid"
# Static and freestanding (track 1 G1's guards; link.py also checks the runtime's symbols).
for bin in "$elf" "$sparse_elf"; do
    [[ -z $(nm -u "$bin") ]] || { echo "$bin: undefined symbols" >&2; exit 1; }
    if readelf -lW "$bin" | grep -Eq '^\s*(INTERP|TLS|DYNAMIC)\s'; then echo "$bin: dynamic segment" >&2; exit 1; fi
done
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
python3 "$here/extract.py" "$sparse_elf" sparseLeafProgram > "$work/modules/SparseDecode.lean"
# Route (a), the shelved native-main simulation (see ARCHITECTURE.md), is keyed
# to one linked ELF's addresses. The end-to-end theorems do not use it, so it is
# checked only with HYBRID_ROUTE_A=1. Its scripts (zero.py's malloc@plt, ...) assume the
# dynamically linked ELF of check28 and earlier; the ELFs are static since check29a.
route_a=${HYBRID_ROUTE_A:-0}
if [[ $route_a = 1 ]]; then
python3 "$here/zero.py" "$elf" > "$work/modules/ZeroDecode.lean"
fi
python3 "$here/extract.py" "$elf" cellsProgram refine_cells > "$work/modules/CellsDecode.lean"
# refine_trivial's labels are T..., so that they differ from refine_cells' L... in rcProgram.
python3 "$here/extract.py" "$elf" trivProgram refine_trivial T > "$work/modules/TrivDecode.lean"
# refine_core's labels are R...; its calls name refine_cells and refine_trivial.
python3 "$here/extract.py" "$elf" coreProgram refine_core R refine_cells refine_trivial > "$work/modules/CoreDecode.lean"
python3 "$here/extract.py" "$elf" bcProgram bestcell_core > "$work/modules/BcDecode.lean"
python3 "$here/extract.py" "$elf" iaProgram isautom_core > "$work/modules/IaDecode.lean"
python3 "$here/extract.py" "$elf" psProgram permset_core > "$work/modules/PsDecode.lean"
python3 "$here/extract.py" "$elf" puProgram nv_put_core > "$work/modules/PuDecode.lean"
python3 "$here/extract.py" "$sparse_elf" sgProgram refine_sg_pure > "$work/modules/SgDecode.lean"
python3 "$here/extract.py" "$sparse_elf" bsProgram bestcell_sg_core > "$work/modules/BsDecode.lean"
python3 "$here/extract.py" "$sparse_elf" igProgram isautom_sg_core > "$work/modules/IgDecode.lean"
python3 "$here/extract.py" "$sparse_elf" sparsePuProgram nv_put_core > "$work/modules/SparsePuDecode.lean"
# E3/E6: cheapautom and cheapautom_sg are reached only through the dispatch tables. Every data
# word the compiled callers relocate against them must hold the proved routine's address.
python3 "$here/dispatch_entries.py" "$elf" "$out/external/dense.o" cheapautom
python3 "$here/dispatch_entries.py" "$sparse_elf" "$out/sparse-external/sparse.o" cheapautom_sg
python3 "$here/extract.py" "$elf" caProgram cheapautom > "$work/modules/CaDecode.lean"
python3 "$here/extract.py" "$sparse_elf" sparseCaProgram cheapautom_sg > "$work/modules/SparseCaDecode.lean"
(
    cd "$work/parser"
    lake build Kraken.X64.Parser Kraken.X64.OmniSemantics
    lake env bash -eu -c '
        cd "$1"
        export LEAN_PATH="$PWD:$LEAN_PATH"
        if [ -e ZeroDecode.lean ]; then  # route (a) only
        lean -o ZeroDecode.olean ZeroDecode.lean
        echo "import ZeroDecode
#eval IO.println (reprStr zeroProgram)" | lean --stdin > zero.ast
        { echo "import ZeroDecode"; echo "example : zeroProgram ="; cat zero.ast; echo ":= rfl"; } | lean --stdin
        fi
        lean -o Decode.olean Decode.lean
        echo "import Decode
#eval IO.println (reprStr leafProgram)" | lean --stdin > ast
        { echo "import Decode"; echo "example : leafProgram ="; cat ast; echo ":= rfl"; } | lean --stdin
        lean -o SparseDecode.olean SparseDecode.lean
        echo "import SparseDecode
#eval IO.println (reprStr sparseLeafProgram)" | lean --stdin > sparse.ast
        { echo "import SparseDecode"; echo "example : sparseLeafProgram ="; cat sparse.ast; echo ":= rfl"; } | lean --stdin
        lean -o CellsDecode.olean CellsDecode.lean
        echo "import CellsDecode
#eval IO.println (reprStr cellsProgram)" | lean --stdin > cells.ast
        # Kraken'"'"'s Repr omits movsx'"'"'s source width; every movsx in refine_cells is movslq.
        sed -i "s/(Operation\.movsx$/(@Operation.movsx _ Width.W32/" cells.ast
        { echo "import CellsDecode"; echo "set_option maxRecDepth 100000 in"; echo "example : cellsProgram ="; cat cells.ast; echo ":= rfl"; } | lean --stdin
        lean -o TrivDecode.olean TrivDecode.lean
        echo "import TrivDecode
#eval IO.println (reprStr trivProgram)" | lean --stdin > triv.ast
        # As for refine_cells: every movsx in refine_trivial is movslq.
        sed -i "s/(Operation\.movsx$/(@Operation.movsx _ Width.W32/" triv.ast
        { echo "import TrivDecode"; echo "example : trivProgram ="; cat triv.ast; echo ":= rfl"; } | lean --stdin
        lean -o BcDecode.olean BcDecode.lean
        echo "import BcDecode
#eval IO.println (reprStr bcProgram)" | lean --stdin > bc.ast
        # As for refine_cells: every movsx in bestcell_core is movslq.
        sed -i "s/(Operation\.movsx$/(@Operation.movsx _ Width.W32/" bc.ast
        { echo "import BcDecode"; echo "set_option maxRecDepth 100000 in"; echo "example : bcProgram ="; cat bc.ast; echo ":= rfl"; } | lean --stdin
        lean -o IaDecode.olean IaDecode.lean
        echo "import IaDecode
#eval IO.println (reprStr iaProgram)" | lean --stdin > ia.ast
        # As for bestcell_sg_core: every movsx in isautom_core is movslq, and Repr prints some
        # on one line, as "(Operation.movsx (".
        sed -i -e "s/(Operation\.movsx$/(@Operation.movsx _ Width.W32/" \
            -e "s/(Operation\.movsx (/(@Operation.movsx _ Width.W32 (/" ia.ast
        { echo "import IaDecode"; echo "example : iaProgram ="; cat ia.ast; echo ":= rfl"; } | lean --stdin
        lean -o PsDecode.olean PsDecode.lean
        echo "import PsDecode
#eval IO.println (reprStr psProgram)" | lean --stdin > ps.ast
        # As for isautom_core: every movsx in permset_core is movslq.
        sed -i -e "s/(Operation\.movsx$/(@Operation.movsx _ Width.W32/" \
            -e "s/(Operation\.movsx (/(@Operation.movsx _ Width.W32 (/" ps.ast
        { echo "import PsDecode"; echo "example : psProgram ="; cat ps.ast; echo ":= rfl"; } | lean --stdin
        lean -o PuDecode.olean PuDecode.lean
        echo "import PuDecode
#eval IO.println (reprStr puProgram)" | lean --stdin > pu.ast
        # As for isautom_core: the one movsx in nv_put_core is movslq.
        sed -i -e "s/(Operation\.movsx$/(@Operation.movsx _ Width.W32/" \
            -e "s/(Operation\.movsx (/(@Operation.movsx _ Width.W32 (/" pu.ast
        { echo "import PuDecode"; echo "example : puProgram ="; cat pu.ast; echo ":= rfl"; } | lean --stdin
        lean -o SparsePuDecode.olean SparsePuDecode.lean
        echo "import SparsePuDecode
#eval IO.println (reprStr sparsePuProgram)" | lean --stdin > spu.ast
        sed -i -e "s/(Operation\.movsx$/(@Operation.movsx _ Width.W32/" \
            -e "s/(Operation\.movsx (/(@Operation.movsx _ Width.W32 (/" spu.ast
        { echo "import SparsePuDecode"; echo "example : sparsePuProgram ="; cat spu.ast; echo ":= rfl"; } | lean --stdin
        # cheapautom (dense) and cheapautom_sg (sparse) have no movsx.
        lean -o CaDecode.olean CaDecode.lean
        echo "import CaDecode
#eval IO.println (reprStr caProgram)" | lean --stdin > ca.ast
        { echo "import CaDecode"; echo "example : caProgram ="; cat ca.ast; echo ":= rfl"; } | lean --stdin
        lean -o SparseCaDecode.olean SparseCaDecode.lean
        echo "import SparseCaDecode
#eval IO.println (reprStr sparseCaProgram)" | lean --stdin > sca.ast
        { echo "import SparseCaDecode"; echo "example : sparseCaProgram ="; cat sca.ast; echo ":= rfl"; } | lean --stdin
        lean -o CoreDecode.olean CoreDecode.lean
        echo "import CoreDecode
#eval IO.println (reprStr coreProgram)" | lean --stdin > core.ast
        # As for isautom_core: every movsx in refine_core is movslq.
        sed -i -e "s/(Operation\.movsx$/(@Operation.movsx _ Width.W32/" \
            -e "s/(Operation\.movsx (/(@Operation.movsx _ Width.W32 (/" core.ast
        { echo "import CoreDecode"; echo "example : coreProgram ="; cat core.ast; echo ":= rfl"; } | lean --stdin
        lean -o SgDecode.olean SgDecode.lean
        echo "import SgDecode
#eval IO.println (reprStr sgProgram)" | lean --stdin > sg.ast
        # As for refine_cells: every movsx in refine_sg_pure is movslq.
        sed -i "s/(Operation\.movsx$/(@Operation.movsx _ Width.W32/" sg.ast
        { echo "import SgDecode"; echo "set_option maxRecDepth 100000 in"; echo "example : sgProgram ="; cat sg.ast; echo ":= rfl"; } | lean --stdin
        lean -o BsDecode.olean BsDecode.lean
        echo "import BsDecode
#eval IO.println (reprStr bsProgram)" | lean --stdin > bs.ast
        # As for refine_cells: every movsx in bestcell_sg_core is movslq. Its Repr prints some
        # on one line, as "(Operation.movsx (".
        sed -i -e "s/(Operation\.movsx$/(@Operation.movsx _ Width.W32/" \
            -e "s/(Operation\.movsx (/(@Operation.movsx _ Width.W32 (/" bs.ast
        { echo "import BsDecode"; echo "example : bsProgram ="; cat bs.ast; echo ":= rfl"; } | lean --stdin
        lean -o IgDecode.olean IgDecode.lean
        echo "import IgDecode
#eval IO.println (reprStr igProgram)" | lean --stdin > ig.ast
        # As for bestcell_sg_core: every movsx in isautom_sg_core is movslq, printed in both forms.
        sed -i -e "s/(Operation\.movsx$/(@Operation.movsx _ Width.W32/" \
            -e "s/(Operation\.movsx (/(@Operation.movsx _ Width.W32 (/" ig.ast
        { echo "import IgDecode"; echo "example : igProgram ="; cat ig.ast; echo ":= rfl"; } | lean --stdin
    ' _ "$work/modules"
)
{
    echo "import Kraken.X64.OmniSemantics"
    echo "def leafProgram : Program :="
    cat "$work/modules/ast"
} > "$work/modules/Programs.lean"
python3 "$here/layout.py" "$elf" >> "$work/modules/Programs.lean"
{
    echo "import Kraken.X64.OmniSemantics"
    # check35's refine_cells (about 1,900 bytes) needs the same limits as SgPrograms.
    echo "set_option maxRecDepth 100000"
    echo "set_option maxHeartbeats 4000000"
    echo "/-- \`refine_cells\` decoded from the dense hybrid ELF. -/"
    echo "def cellsProgram : Program :="
    cat "$work/modules/cells.ast"
    python3 "$here/layout.py" "$elf" linkedCellsLayout cellsProgram refine_cells
} > "$work/modules/CellsPrograms.lean"
{
    echo "import Kraken.X64.OmniSemantics"
    echo "/-- \`refine_trivial\` decoded from the dense hybrid ELF. -/"
    echo "def trivProgram : Program :="
    cat "$work/modules/triv.ast"
    python3 "$here/layout.py" "$elf" linkedTrivLayout trivProgram refine_trivial
} > "$work/modules/TrivPrograms.lean"
{
    echo "import Kraken.X64.OmniSemantics"
    echo "/-- \`bestcell_core\` decoded from the dense hybrid ELF. -/"
    echo "def bcProgram : Program :="
    cat "$work/modules/bc.ast"
    python3 "$here/layout.py" "$elf" linkedBcLayout bcProgram bestcell_core
} > "$work/modules/BcPrograms.lean"
{
    echo "import Kraken.X64.OmniSemantics"
    echo "/-- \`isautom_core\` decoded from the dense hybrid ELF. -/"
    echo "def iaProgram : Program :="
    cat "$work/modules/ia.ast"
    python3 "$here/layout.py" "$elf" linkedIaLayout iaProgram isautom_core
} > "$work/modules/IaPrograms.lean"
{
    echo "import Kraken.X64.OmniSemantics"
    echo "/-- \`permset_core\` decoded from the dense hybrid ELF. -/"
    echo "def psProgram : Program :="
    cat "$work/modules/ps.ast"
    python3 "$here/layout.py" "$elf" linkedPsLayout psProgram permset_core
} > "$work/modules/PsPrograms.lean"
{
    echo "import Kraken.X64.OmniSemantics"
    echo "/-- \`nv_put_core\` decoded from the dense hybrid ELF. -/"
    echo "def puProgram : Program :="
    cat "$work/modules/pu.ast"
    python3 "$here/layout.py" "$elf" linkedPuLayout puProgram nv_put_core
} > "$work/modules/PuPrograms.lean"
# refine_core with refine_cells and refine_trivial, contiguous as linked (E6): rc_programs.py
# copies the two gaps from the ELF and fails unless the order is core < cells < triv; Lean checks
# every address, including the three symbol starts.
{
    echo "import CellsPrograms"
    echo "import TrivPrograms"
    echo "set_option maxRecDepth 100000"
    echo "/-- \`refine_core\` decoded from the dense hybrid ELF. -/"
    echo "def coreProgram : Program :="
    cat "$work/modules/core.ast"
    python3 "$here/rc_programs.py" "$elf"
} > "$work/modules/RcPrograms.lean"
{
    echo "import Programs"
    echo "/-- The leaf decoded from the sparse hybrid ELF. -/"
    echo "def sparseLeafProgram : Program :="
    cat "$work/modules/sparse.ast"
    echo "/-- The sparse ELF links exactly the dense leaf's instructions. -/"
    echo "theorem sparseLeafProgram_eq : sparseLeafProgram = leafProgram := rfl"
    python3 "$here/layout.py" "$sparse_elf" sparseLeafLayout
} > "$work/modules/SparsePrograms.lean"
{
    echo "import Kraken.X64.OmniSemantics"
    # refine_sg_pure has about 1,000 instructions, about seven times refine_cells.
    echo "set_option maxRecDepth 100000"
    echo "set_option maxHeartbeats 4000000"
    echo "/-- \`refine_sg_pure\` decoded from the sparse hybrid ELF. -/"
    echo "def sgProgram : Program :="
    cat "$work/modules/sg.ast"
    python3 "$here/layout.py" "$sparse_elf" linkedSgLayout sgProgram refine_sg_pure
} > "$work/modules/SgPrograms.lean"
{
    echo "import Kraken.X64.OmniSemantics"
    echo "/-- \`bestcell_sg_core\` decoded from the sparse hybrid ELF. -/"
    echo "def bsProgram : Program :="
    cat "$work/modules/bs.ast"
    python3 "$here/layout.py" "$sparse_elf" linkedBsLayout bsProgram bestcell_sg_core
} > "$work/modules/BsPrograms.lean"
{
    echo "import Kraken.X64.OmniSemantics"
    echo "/-- \`isautom_sg_core\` decoded from the sparse hybrid ELF. -/"
    echo "def igProgram : Program :="
    cat "$work/modules/ig.ast"
    python3 "$here/layout.py" "$sparse_elf" linkedIgLayout igProgram isautom_sg_core
} > "$work/modules/IgPrograms.lean"
{
    echo "import PuPrograms"
    echo "/-- \`nv_put_core\` decoded from the sparse hybrid ELF. -/"
    echo "def sparsePuProgram : Program :="
    cat "$work/modules/spu.ast"
    echo "/-- The sparse ELF links exactly the dense ELF's \`nv_put_core\` instructions. -/"
    echo "theorem sparsePuProgram_eq : sparsePuProgram = puProgram := rfl"
    python3 "$here/layout.py" "$sparse_elf" sparsePuLayout puProgram nv_put_core
} > "$work/modules/SparsePuPrograms.lean"
# cheapautom: the proof is about caBody (CaBody.lean, the decoded instructions after the entry
# label); each ELF's decode is caBody behind its own label, by rfl.
cp "$here/CaBody.lean" "$work/modules/"
{
    echo "import CaBody"
    echo "/-- \`cheapautom\` decoded from the dense hybrid ELF. -/"
    echo "def caProgram : Program :="
    cat "$work/modules/ca.ast"
    echo "/-- The dense ELF links the proved instructions \`caBody\` behind the label \`cheapautom\`. -/"
    echo "theorem caProgram_eq : caProgram = .label \"cheapautom\" :: caBody := rfl"
    python3 "$here/layout.py" "$elf" linkedCaLayout caProgram cheapautom
} > "$work/modules/CaPrograms.lean"
{
    echo "import CaPrograms"
    echo "/-- \`cheapautom_sg\` decoded from the sparse hybrid ELF. -/"
    echo "def sparseCaProgram : Program :="
    cat "$work/modules/sca.ast"
    echo "/-- The sparse ELF links the same instructions \`caBody\` behind the label \`cheapautom_sg\`. -/"
    echo "theorem sparseCaProgram_eq : sparseCaProgram = .label \"cheapautom_sg\" :: caBody := rfl"
    python3 "$here/layout.py" "$sparse_elf" sparseCaLayout sparseCaProgram cheapautom_sg
} > "$work/modules/SparseCaPrograms.lean"
cp "$pilot"/{Leaf,Scan,StackSlot,Audit}.lean "$work/modules/"
cp "$here"/{PassCongr,ExternalProgram,ClightLeaf,Call,Injection,CompiledCalls,Coupled,Marshal,Mixed,External,ExternalTarget,ExternalFrame,ExternalClight,ExternalPipeline,ExternalCompile,FrameProgram,Abi,Track2,SparseExternalProgram,SparseExternalPipeline,SparseCalls,SparseExternalClight,SparseExternalCompile,SgBridge,SparsePuBridge,SparseTrack2,DenseMixed,RegisterMoves,SameClight,SameXi,SameCalls,CellsBridge}.lean "$work/modules/"
# The Kraken proof of refine_cells (asm/refine_cells.S) and its bridge.
cp "$here"/{CellsMem,CellsBytes,CellsCount,CellsFlags,CellsState,CellsStep,CellsBlocksA,CellsBlocksB,CellsBlocksC,CellsBlocksD,CellsImgOps,CellsCountLoop,CellsLoopA,CellsLoopB,CellsEnds,CellsPair,CellsSplitBlk,CellsTwoBlk,CellsTwo,CellsSplit,CellsRelink,CellsNative,CellsSpec,CellsOuter,CellsSpecProof,CellsAsm,CellsImage,CellsRealize}.lean "$work/modules/"
# The Kraken proof of refine_sg_pure (asm/refine_sg.S), in dependency order. SgBridge
# instantiates Abi.external_bridge with it.
sg_modules=(SgBytes SgNative SgState SgStep SgSpec SgSpecProof SgModel SgParts SgArith SgBlocksA SgExit SgBlocksB SgEntry SgBlocksC SgImgOps SgSelect SgBlocksD SgHitsT SgBlocksE SgHitsN SgBlocksF SgSort SgBmPure SgBmHits SgBmMem SgBmBlocks SgBmBlocks2 SgBmBits SgBm SgBlocksG SgTDiv SgTCell SgBlocksH SgNCell SgBlocksI SgBlocksJ SgBlocksK SgBlocksL SgSortI SgPart SgSortQ SgSortL SgSortP SgSortS SgFrag SgFragT SgNExtra SgNDiv SgAsm SgImage SgRealize)
for mod in "${sg_modules[@]}"; do cp "$here/$mod.lean" "$work/modules/"; done
# The Kraken proof of refine_trivial (asm/refine_trivial.S), in dependency order. It builds on
# the refine_cells modules (CellsStep, CellsNative). TrivBridge instantiates
# Abi.external_bridge with it.
triv_modules=(TrivStep TrivBlocksA TrivBlocksB TrivBlocksC TrivBlocksD TrivState TrivLoops TrivSplit TrivOuter TrivSpec TrivNative TrivSpecProof TrivAsm TrivRealize TrivBridge)
for mod in "${triv_modules[@]}"; do cp "$here/$mod.lean" "$work/modules/"; done
# The Kraken proof of bestcell_core (asm/bestcell_core.S), in dependency order. It builds on
# the refine_cells modules (CellsStep, CellsNative, CellsBytes, CellsImage). BcBridge
# instantiates Abi.external_bridge with it.
bc_modules=(BcBits BcModel BcState BcStep BcNative BcSpec BcSpecProof BcBlocksA BcBlocksB BcBlocksC BcBlocksQ BcLoops BcRow BcPair BcQ BcOuter BcWindowA BcWindowB BcVModel BcWindowC BcBlocksV BcVertex BcWindow BcAsm BcRealize BcBridge)
for mod in "${bc_modules[@]}"; do cp "$here/$mod.lean" "$work/modules/"; done
# The Kraken proof of isautom_core (asm/isautom_core.S), in dependency order. It builds on the
# refine_cells modules (CellsStep, CellsNative, CellsImage). IaBridge instantiates
# Abi.external_bridge with it.
ia_modules=(IaBits IaNative IaStep IaBlocks IaState IaLoops IaSpec IaSpecProof IaAsm IaRealize IaBridge)
for mod in "${ia_modules[@]}"; do cp "$here/$mod.lean" "$work/modules/"; done
# The Kraken proof of permset_core (asm/permset_core.S), in dependency order. It builds on the
# refine_cells modules (CellsStep, CellsNative, CellsBytes, CellsImage) and IaBits (clz_eq_clzOf,
# clear_eq). PsBridge instantiates Abi.external_bridge with it.
ps_modules=(PsBits PsNative PsStep PsBlocks PsState PsLoops PsSpec PsSpecProof PsAsm PsRealize PsBridge)
for mod in "${ps_modules[@]}"; do cp "$here/$mod.lean" "$work/modules/"; done
# The Kraken proof of nv_put_core (asm/nv_put_core.S), in dependency order. It builds on the
# refine_cells modules (CellsStep, CellsNative, CellsBytes, CellsImage) and on
# NautyVerified.Proofs.PutCore.{Model,Spec}. PuBridge instantiates Abi.external_bridge with it.
pu_modules=(PuArith PuStep PuState PuBlocks PuLoops PuNative PuSpec PuSpecProof PuAsm PuRealize PuBridge)
for mod in "${pu_modules[@]}"; do cp "$here/$mod.lean" "$work/modules/"; done
# The Kraken proof of cheapautom (asm/cheapautom.S, both programs), in dependency order. It
# builds on CellsStep, CellsNative, CellsFlags, CellsImage and NautyVerified.Proofs.CheapautomLeaf
# (Model, Spec, Hex). CaLinked instantiates it for caProgram and sparseCaProgram; CaBridge and
# SparseCaBridge instantiate Abi.external_bridge with it.
ca_modules=(CaStep CaBlocks CaState CaLoops CaNative CaAsm CaLift CaRealize CaLinked CaBridge)
for mod in "${ca_modules[@]}" SparseCaBridge; do cp "$here/$mod.lean" "$work/modules/"; done
# The Kraken proof of refine_core (asm/refine_core.S) over rcProgram, in dependency order. It
# builds on the refine_cells and refine_trivial modules (CellsAsm, TrivAsm, whose contracts it
# instantiates at the callees' places in rcProgram). RcBridge instantiates Abi.external_bridge
# with it.
rc_modules=(RcStep RcMem RcBlocksA RcBlocksA2 RcBlocksB RcBlocksC RcBlocksD RcLoopsA RcPrologue RcLoopsB RcCompose RcCall RcInner RcNorm RcFrame RcFrames RcNative RcState RcLoopMem RcInnerMem RcEntry RcCallLoop RcCallImg RcTails RcImg RcBlocksI RcTailsI RcPick RcSteps RcInv RcFront RcTriv RcCells RcMid RcLoop RcExit RcInit RcStart RcRealize RcBridge)
for mod in "${rc_modules[@]}"; do cp "$here/$mod.lean" "$work/modules/"; done
# The Kraken proof of bestcell_sg_core (asm/bestcell_sg_core.S), in dependency order. It builds
# on the refine_cells and refine_sg_pure modules (CellsStep, CellsNative, CellsBytes, SgBytes,
# SgImage). BsBridge instantiates Abi.external_bridge with it.
bs_modules=(BsModel BsNative BsState BsStep BsSpec BsSpecProof BsBlocksA BsBlocksB BsLoops BsHits BsCount BsCell BsCellLoop BsAsm BsRealize BsBridge)
for mod in "${bs_modules[@]}"; do cp "$here/$mod.lean" "$work/modules/"; done
# The Kraken proof of isautom_sg_core (asm/isautom_sg_core.S, sparse), in dependency order. It
# builds on SgImage and NautyVerified.Proofs.Sparse.IsautomSgCore (Model, Spec). SparseIgBridge
# instantiates Abi.external_bridge with it.
ig_modules=(IgStep IgState IgBlocksA IgBlocksB IgBlocksC IgLoops IgRow IgSpec IgOuter IgNative IgSpecProof IgAsm IgRealize)
for mod in "${ig_modules[@]}" SparseIgBridge; do cp "$here/$mod.lean" "$work/modules/"; done
# Route (a) (see above), only with HYBRID_ROUTE_A=1.
if [[ $route_a = 1 ]]; then
python3 "$here/zero.py" "$elf" --ast "$work/modules/zero.ast" > "$work/modules/LinkedZero.lean"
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
fi
project_path=$(lake env printenv LEAN_PATH)
lean_bin=$(realpath "$(lean --print-prefix)/bin/lean")
loop_modules=(PassCongr ExternalProgram Programs CellsPrograms TrivPrograms RcPrograms BcPrograms IaPrograms PsPrograms PuPrograms Scan Leaf StackSlot ClightLeaf Call Injection CompiledCalls Marshal SameClight SameXi Mixed External ExternalTarget RegisterMoves ExternalFrame SameCalls ExternalClight ExternalPipeline ExternalCompile FrameProgram Abi CellsMem CellsBytes CellsCount CellsFlags CellsState CellsStep CellsBlocksA CellsBlocksB CellsBlocksC CellsBlocksD CellsImgOps CellsCountLoop CellsLoopA CellsLoopB CellsEnds CellsPair CellsSplitBlk CellsTwoBlk CellsTwo CellsSplit CellsRelink CellsNative CellsSpec CellsOuter CellsSpecProof CellsAsm CellsImage CellsRealize CellsBridge "${triv_modules[@]}" "${bc_modules[@]}" "${ia_modules[@]}" "${ps_modules[@]}" "${pu_modules[@]}" CaBody CaPrograms SparseCaPrograms "${ca_modules[@]}" "${rc_modules[@]}" Track2 SparseExternalProgram SparseExternalPipeline SparsePrograms SgPrograms SparseCalls SparseExternalClight SparseExternalCompile "${sg_modules[@]}" SgBridge BsPrograms "${bs_modules[@]}" SparsePuPrograms SparsePuBridge IgPrograms "${ig_modules[@]}" SparseIgBridge SparseCaBridge SparseTrack2 DenseMixed Audit)
(
    cd "$work/modules"
    export LEAN_PATH="$PWD:$work/core/.lake/build/lib/lean:$project_path"
    # Opt-in olean cache (HYBRID_OLEAN_CACHE=DIR; olean_cache.py, TRUST.md): every module's key covers
    # lean's version, every external .olean, its source and its import closure. A hit copies an .olean
    # that an earlier passing clean-checkout run compiled from the same bytes; hits and misses are logged.
    if [[ -n ${HYBRID_OLEAN_CACHE:-} ]]; then
        LEAN_BIN="$lean_bin" python3 "$here/olean_cache.py" keys "$work/olean-keys.txt" "${loop_modules[@]}"
    fi
    for mod in "${loop_modules[@]}"; do
        if [[ -n ${HYBRID_OLEAN_CACHE:-} ]]; then
            key=$(awk -v m="$mod" '$1 == m { print $2; exit }' "$work/olean-keys.txt")
            if [[ -n $key && -f $HYBRID_OLEAN_CACHE/$key.olean ]]; then
                cp "$HYBRID_OLEAN_CACHE/$key.olean" "$mod.olean"
                echo "olean cache hit: $mod $key $(sha256sum < "$mod.olean" | cut -c1-64)"
                continue
            fi
            echo "olean cache miss: $mod $key"
        fi
        "$lean_bin" -o "$mod.olean" "$mod.lean"
    done
    "$lean_bin" --stdin <<'LEAN'
import NautyVerified.Statement.Final
import DenseMixed
import Track2
import SparseTrack2
import NautyVerified.Logic.Footprint
import NautyVerified.Proofs.RefineCells.Satisfies
import NautyVerified.Proofs.Bestcell.CoreSat
import NautyVerified.Proofs.Isautom.Satisfies
import NautyVerified.Proofs.Isautom.CoreFoot
import NautyVerified.Proofs.Refine.Wrapper
import NautyVerified.Proofs.RefineCore.C.CertSat
import NautyVerified.Proofs.PermsetCore.C.Satisfies
import NautyVerified.Proofs.PutCore.C.Satisfies
import NautyVerified.Proofs.PutCore.C.Call
import NautyVerified.Proofs.Cheapautom.Satisfies
import NautyVerified.Proofs.CheapautomLeaf.Cert
import NautyVerified.Proofs.Sparse.IsautomSgCore.C.Satisfies
import NautyVerified.Proofs.Sparse.Bestcell.CoreSat
import SameClight
import Audit
#audit NautyVerified.Hybrid.densenauty_track2
#audit NautyVerified.Hybrid.Footprint.properties
#audit NautyVerified.Hybrid.SameContents.SameState.star
#audit NautyVerified.Hybrid.SameContents.Frame.star
#audit NautyVerified.Hybrid.densenauty_track2_correct
#audit NautyVerified.Hybrid.Abi.leaf_bridge
#audit NautyVerified.Hybrid.Abi.external_bridge
#audit NautyVerified.Hybrid.Abi.leaf_realizes
#audit NautyVerified.Hybrid.Abi.cells_bridge
#audit NautyVerified.Hybrid.Abi.cells_realizes
#audit NautyVerified.Hybrid.CellsAsm.cells_native
#audit NautyVerified.Hybrid.CellsRealize.cells_realize
#audit NautyVerified.Proofs.RefineCells.refineCells_satisfies
#audit NautyVerified.Hybrid.Abi.triv_bridge
#audit NautyVerified.Hybrid.Abi.triv_realizes
#audit NautyVerified.Hybrid.TrivAsm.triv_native
#audit NautyVerified.Hybrid.TrivRealize.triv_realize
#audit NautyVerified.Hybrid.Abi.bc_bridge
#audit NautyVerified.Hybrid.Abi.bc_realizes
#audit NautyVerified.Hybrid.BcAsm.bc_native
#audit NautyVerified.Hybrid.BcRealize.bc_realize
#audit NautyVerified.Proofs.Bestcell.bestcellCore_satisfies
#audit NautyVerified.Hybrid.Abi.ia_bridge
#audit NautyVerified.Hybrid.Abi.ia_realizes
#audit NautyVerified.Hybrid.IaAsm.ia_native
#audit NautyVerified.Hybrid.IaRealize.ia_realize
#audit NautyVerified.Proofs.Isautom.isautomCore_satisfies
#audit NautyVerified.Proofs.Isautom.cert_core
#audit NautyVerified.Hybrid.Abi.ps_bridge
#audit NautyVerified.Hybrid.Abi.ps_realizes
#audit NautyVerified.Hybrid.PsAsm.ps_native
#audit NautyVerified.Hybrid.PsRealize.ps_realize
#audit NautyVerified.Hybrid.Abi.pu_bridge
#audit NautyVerified.Hybrid.Abi.pu_realizes
#audit NautyVerified.Hybrid.PuAsm.pu_native
#audit NautyVerified.Hybrid.PuRealize.pu_realize
#audit NautyVerified.Proofs.PutCore.denseCore_satisfies
#audit NautyVerified.Proofs.PutCore.sparseCore_satisfies
#audit NautyVerified.Proofs.PutCore.denseCall_satisfies
#audit NautyVerified.Proofs.PutCore.sparseCall_satisfies
#audit NautyVerified.Hybrid.Abi.ca_bridge
#audit NautyVerified.Hybrid.Abi.ca_realizes
#audit NautyVerified.Hybrid.Abi.ca_realizes_dense
#audit NautyVerified.Hybrid.Abi.ca_realizes_sparse
#audit NautyVerified.Hybrid.CaAsm.ca_native
#audit NautyVerified.Hybrid.CaAsm.ca_lift
#audit NautyVerified.Hybrid.CaRealize.ca_realize
#audit NautyVerified.CheapautomLeaf.result_hex
#audit NautyVerified.Proofs.CheapautomLeaf.record
#audit NautyVerified.Proofs.Cheapautom.cheapautom_satisfies
#audit NautyVerified.Proofs.PermsetCore.permsetCore_satisfies
#audit NautyVerified.Hybrid.Abi.rc_bridge
#audit NautyVerified.Hybrid.Abi.rc_realizes
#audit NautyVerified.Hybrid.RcAsm.rc_native
#audit NautyVerified.Hybrid.RcRealize.rc_realize
#audit NautyVerified.Proofs.Refine.refineCore_satisfies
#audit NautyVerified.Proofs.Refine.refine_satisfies_of
#audit NautyVerified.Hybrid.Sparse.compileExternal_eq
#audit NautyVerified.Hybrid.Sparse.sparsenauty_frame_asm_correct
#audit NautyVerified.Hybrid.Sparse.sparsenauty_track2_correct
#audit NautyVerified.Hybrid.Sparse.leaf_bridge
#audit NautyVerified.Hybrid.Sparse.hybrid_respects
#audit NautyVerified.Hybrid.Sparse.frameCalls_eq
#audit NautyVerified.Hybrid.Sparse.sparsenauty_external_clight_correct
#audit NautyVerified.Hybrid.Sparse.sg_bridge
#audit NautyVerified.Hybrid.Sparse.sg_realizes
#audit NautyVerified.Hybrid.Abi.bs_bridge
#audit NautyVerified.Hybrid.Abi.bs_realizes
#audit NautyVerified.Hybrid.BsAsm.bs_native
#audit NautyVerified.Hybrid.BsRealize.bs_realize
#audit NautyVerified.Proofs.Sparse.Bestcell.bestcellSgCore_satisfies
#audit NautyVerified.Hybrid.Sparse.pu_bridge
#audit NautyVerified.Hybrid.Sparse.ca_bridge
#audit NautyVerified.Hybrid.Sparse.ig_bridge
#audit NautyVerified.Hybrid.Abi.ig_realizes
#audit NautyVerified.Hybrid.IgAsm.ig_native
#audit NautyVerified.Hybrid.IgRealize.ig_realize
#audit NautyVerified.Proofs.IsautomSgCore.isautomSgCore_satisfies
#audit NautyVerified.Hybrid.Sparse.sparsenauty_track2
#print axioms NautyVerified.Hybrid.Sparse.sparsenauty_track2
#print axioms NautyVerified.Hybrid.densenauty_track2
#audit NautyVerified.Statement.densenauty_compiled_binary_correct
#audit NautyVerified.Hybrid.densenauty_mixed_correct
#audit NautyVerified.Hybrid.compileExternal_eq
#audit NautyVerified.Hybrid.external_backward
#audit NautyVerified.Hybrid.densenauty_external_clight_correct
#audit NautyVerified.Hybrid.densenauty_external_asm_correct
#audit NautyVerified.Hybrid.frameExternal_eq
#audit NautyVerified.Hybrid.densenauty_frame_asm_correct
#audit NautyVerified.Hybrid.external_frame_correct
#audit NautyVerified.Hybrid.densenauty_track2_shim_calls_ok
#audit NautyVerified.Hybrid.densenauty_track2_reference_exists
#audit NautyVerified.Hybrid.Sparse.sparsenauty_track2_shim_calls_ok
#audit NautyVerified.Hybrid.Sparse.sparsenauty_track2_reference_exists
#audit NautyVerified.Statement.densenauty_shim_calls_ok
#audit NautyVerified.Statement.densenauty_reference_exists
#audit NautyVerified.Statement.sparsenauty_shim_calls_ok
#audit NautyVerified.Statement.sparsenauty_reference_exists
LEAN
)
if [[ $route_a = 1 ]]; then
(
    cd "$work/modules"
    export LEAN_PATH="$PWD:$work/core/.lake/build/lib/lean:$project_path"
    for mod in PcAlignment LinkedPc NativeGlobals LinkedDataImage Dispatch; do
        "$lean_bin" -o "$mod.olean" "$mod.lean"
    done
    # The data shards import the same linked image and have independent proofs.
    printf '%s\0' LinkedDataVars*.lean | xargs -0 -P 3 -n 1 bash -ec '
        "$0" -o "${1%.lean}.olean" "$1"
    ' "$lean_bin"
    for mod in PcScalar PcScalarArithmetic PcScalarRegisters LinkedGlobals NativeStores Coupled PcScalarDispatch PcScalarRules PcScalarImage PcScalarBlock PcScalarCoupled NativeFrame PrologueSites LinkedPrologues FrameImage PcErasure PcErasedDomain WordSlots PcScalarMemory PcScalarAbstract PcScalarNativeExit PcScalarTargetExit PcScalarFrame PcScalarWhole Spills FrameRegisters EntryPoint MainFrame SmallGlobal PcReturnAddress PcReturnImage PcReturnSite PcMainBytes PcMainNative PcMainSource PcMainInput PcStdioImage PcStdioRead ZeroFill ZeroAlloc LinkedZero Epilogue LinkedEpilogues NativeSetup Sites; do
        "$lean_bin" -o "$mod.olean" "$mod.lean"
    done
    "$lean_bin" --stdin <<'LEAN'
import Sites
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
fi
cp "$work/modules"/{Programs,CellsPrograms,TrivPrograms,RcPrograms,BcPrograms,IaPrograms,PsPrograms,PuPrograms,SparsePrograms,SgPrograms,BsPrograms,SparsePuPrograms,CaPrograms,SparseCaPrograms,IgPrograms}.lean "$out/"
# E6: the rcProgram checked above (gap bytes, routine sizes, every address, the three symbol
# starts) is still exactly that of the shipped ELF.
python3 "$here/rc_programs.py" "$elf" --verify "$out/RcPrograms.lean"
if [[ $route_a = 1 ]]; then
    cp "$work/modules"/{NativeSetup,Sites,LinkedPrologues,LinkedEpilogues,LinkedDataImage,LinkedGlobals,LinkedZero,LinkedPc,PcScalarImage,PcReturnImage,PcMainBytes,PcStdioImage}.lean "$work/modules"/LinkedDataVars*.lean "$out/"
fi
python3 "$here/replay.py" "$out/original/dense" "$elf" --sparse "$out/sparse-original/sparse" "$sparse_elf"
# Both hybrids must reproduce every fixture byte for byte, exit 0 and write nothing to stderr.
fixture_tmp="$out/fixtures-tmp"; rm -rf "$fixture_tmp"; mkdir -p "$fixture_tmp"
for g in "$root"/tests/fixtures/*.json; do
    name=$(basename "$g" .json)
    for kind in dense sparse; do
        if [[ $kind = dense ]]; then bin=$elf; rec=$name.out; else bin=$sparse_elf; rec=$name.sparse.out; fi
        status=0
        python3 "$root/scripts/graph_input.py" --$kind "$g" > "$fixture_tmp/in"
        "$bin" < "$fixture_tmp/in" > "$fixture_tmp/out" 2> "$fixture_tmp/err" || status=$?
        { [[ $status = 0 && ! -s $fixture_tmp/err ]] && cmp -s "$fixture_tmp/out" "$root/tests/fixtures/$rec"; } ||
            { echo "$kind hybrid FAIL $name (exit $status)" >&2; exit 1; }
    done
done
rm -rf "$fixture_tmp"
echo "dense and sparse hybrids: all $(ls "$root"/tests/fixtures/*.json | wc -l) fixtures match (exit 0, empty stderr)"
# Repository-wide trust check over every constant of the hybrid modules.
"$root/scripts/check_trust.sh" --hybrid "$work"
hashed=(original/dense external/dense-hybrid external/dense-static.json sparse-external/sparse-static.json external/asm.json original/asm.json sparse-original/sparse sparse-external/sparse-hybrid sparse-external/asm.json sparse-original/asm.json Programs.lean CellsPrograms.lean TrivPrograms.lean RcPrograms.lean BcPrograms.lean IaPrograms.lean PsPrograms.lean PuPrograms.lean SparsePrograms.lean SgPrograms.lean BsPrograms.lean SparsePuPrograms.lean CaPrograms.lean SparseCaPrograms.lean IgPrograms.lean)
if [[ $route_a = 1 ]]; then
    hashed+=(NativeSetup.lean Sites.lean LinkedPrologues.lean LinkedEpilogues.lean LinkedDataImage.lean LinkedGlobals.lean LinkedZero.lean LinkedPc.lean PcScalarImage.lean PcReturnImage.lean PcMainBytes.lean PcStdioImage.lean pc.json)
    for f in "$out"/LinkedDataVars*.lean; do hashed+=("$(basename "$f")"); done
fi
(cd "$out" && sha256sum "${hashed[@]}" | tee SHA256SUMS)
echo "Checked densenauty_track2 and Sparse.sparsenauty_track2 (CompCert Asm with the Kraken-defined leaf, refine_cells, refine_trivial, bestcell_core, isautom_core, permset_core, nv_put_core, cheapautom and refine_core (dense) and refine_sg_pure, bestcell_sg_core, nv_put_core, isautom_sg_core and cheapautom_sg (sparse) and the ABI bridges; see TRUST.md) and the listed linked-machine theorems."
# Fill the olean cache only here, after every check passed, and only from a clean checkout.
if [[ -n ${HYBRID_OLEAN_CACHE:-} && ${HYBRID_OLEAN_CACHE_FILL:-0} = 1 ]]; then
    if [[ -z $(git -C "$root" status --porcelain --ignored=no | { grep -v '^?? .lake' || true; }) ]]; then
        (cd "$work/modules" && python3 "$here/olean_cache.py" fill "$work/olean-keys.txt")
    else
        echo "olean cache not filled: the checkout's porcelain is not empty"
    fi
fi
