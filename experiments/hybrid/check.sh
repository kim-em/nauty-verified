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
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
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
(
    cd "$work/parser"
    lake build Kraken.X64.Parser Kraken.X64.OmniSemantics
    lake env bash -eu -c '
        cd "$1"
        export LEAN_PATH="$PWD:$LEAN_PATH"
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
cp "$pilot"/{Leaf,Scan,StackSlot,Audit}.lean "$work/modules/"
cp "$here"/{ExternalProgram,ClightLeaf,Call,Injection,CompiledCalls,Coupled,Marshal,Mixed,External,ExternalTarget,ExternalFrame,ExternalClight,ExternalPipeline,ExternalCompile,FrameProgram,DenseMixed}.lean "$work/modules/"
python3 "$here/sites.py" "$elf" "$out/original/asm.json" "$out/original/names.json" > "$work/modules/Sites.lean"
project_path=$(lake env printenv LEAN_PATH)
lean_bin=$(realpath "$(lean --print-prefix)/bin/lean")
(
    cd "$work/modules"
    export LEAN_PATH="$PWD:$work/core/.lake/build/lib/lean:$project_path"
    for mod in ExternalProgram Programs Scan Leaf StackSlot ClightLeaf Call Injection CompiledCalls Coupled Marshal Mixed External ExternalTarget ExternalFrame ExternalClight ExternalPipeline ExternalCompile FrameProgram Sites DenseMixed Audit; do
        "$lean_bin" -o "$mod.olean" "$mod.lean"
    done
    "$lean_bin" --stdin <<'LEAN'
import Sites
import NautyVerified.Statement.Final
import DenseMixed
import ExternalCompile
import FrameProgram
import Audit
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
#audit NautyVerified.Hybrid.linked_calls_match_clight
LEAN
)
cp "$work/modules"/{Programs,Sites}.lean "$out/"
python3 "$here/replay.py" "$out/original/dense" "$elf"
(cd "$out" && sha256sum original/dense external/dense-hybrid external/asm.json original/asm.json Programs.lean Sites.lean | tee SHA256SUMS)
