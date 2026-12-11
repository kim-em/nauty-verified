#!/usr/bin/env bash
# Verify the linked isautom routine against HexGraphIso.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
if [[ $# -ne 1 ]]; then
    echo "usage: $0 LINKED_ELF" >&2
    exit 2
fi
binary=$(realpath "$1")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$binary" "$work/linked.elf"

pin=7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21
if [[ -n ${KRAKEN_CHECKOUT:-} ]]; then
    kraken=$(cd "$KRAKEN_CHECKOUT" && pwd)
else
    kraken="$work/kraken"
    git init -q "$kraken"
    git -C "$kraken" fetch -q --depth=1 https://github.com/AeneasVerif/kraken "$pin"
    git -C "$kraken" checkout -q --detach FETCH_HEAD
fi
[[ $(git -C "$kraken" rev-parse HEAD) = "$pin" ]]
git -C "$kraken" diff --quiet HEAD --
(cd "$kraken" && lake build Kraken.Tactics Kraken.X64.Parser Kraken.X64.OmniSemantics)

python3 "$here/autom_extract.py" "$work/linked.elf" > "$work/AutomProgram.lean"
cp "$here"/Autom*.lean "$here/../../kraken/Audit.lean" "$work/"

hex="$work/hex"
mkdir "$hex"
cp "$kraken/lean-toolchain" "$hex/"
echo 'name = "standalone-automorphism-reference"' > "$hex/lakefile.toml"
for lib in HexBasic HexMatrix HexPermGroup HexGraph HexGraphIso; do
    pkg=$lib
    if [[ $lib = HexGraph || $lib = HexGraphIso ]]; then pkg=hex-graph-iso; fi
    ln -s "$root/.lake/packages/$pkg/$lib" "$hex/$lib"
    if [[ -f "$root/.lake/packages/$pkg/$lib.lean" ]]; then
        ln -s "$root/.lake/packages/$pkg/$lib.lean" "$hex/$lib.lean"
    fi
    printf '\n[[lean_lib]]\nname = "%s"\n' "$lib" >> "$hex/lakefile.toml"
done
(cd "$hex" && lake build HexGraphIso.Nauty.Cert.Translator)
(cd "$kraken" && lake env bash -euc '
    cd "$1"
    export LEAN_PATH="$PWD:$PWD/hex/.lake/build/lib/lean:$LEAN_PATH"
    for mod in Audit AutomProgram AutomWord AutomMachine AutomReference AutomLoop AutomFlow AutomRow AutomWords AutomStart AutomGraph AutomRows AutomCall AutomCorrect AutomStack; do
        lean -j1 -o "$mod.olean" "$mod.lean" > lean.log 2>&1 || { cat lean.log >&2; exit 1; }
    done
    lean --stdin <<LEAN
import Audit
import AutomStack
#audit NautyVerified.Standalone.Autom.linked_isautom_from_memory
#audit NautyVerified.Standalone.linked_isautom_hex
#audit NautyVerified.Standalone.linked_isautom_correct
#audit NautyVerified.Standalone.autom_bit_loop
#audit NautyVerified.Standalone.autom_next_word
#audit NautyVerified.Standalone.autom_row_guard
#audit NautyVerified.Standalone.autom_triangle_index
#audit NautyVerified.Standalone.autom_triangle_shift
#audit NautyVerified.Standalone.autom_triangle_load
#audit NautyVerified.Standalone.Autom.triangle_matches_hex
#audit NautyVerified.Standalone.Autom.directed_matches_triangle
#audit NautyVerified.Standalone.Autom.acceptance_checkAutom
LEAN
' _ "$work")
cmp "$work/linked.elf" "$binary"
sha256sum "$binary"
echo "$binary: verified linked isautom from the SysV entry through return against HexGraphIso."
