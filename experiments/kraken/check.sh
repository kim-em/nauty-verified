#!/usr/bin/env bash
# Run this experiment without altering the parent Lake workspace.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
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
if [[ -n ${KRAKEN_BIN_DIR:-} ]]; then
    for opt in O2 Os; do
        mkdir "$work/$opt"
        cp "$KRAKEN_BIN_DIR/$opt/dense" "$work/$opt/dense"
        sha256sum "$work/$opt/dense"
    done
else
    "$here/build.sh" "$work"
fi
python3 "$here/extract.py" "$work" > "$work/Programs.lean"
for graph in "$root"/tests/fixtures/*.json; do
    python3 "$root/scripts/graph_input.py" --dense "$graph" > "$work/input"
    for opt in O2 Os; do
        "$work/$opt/dense" < "$work/input" | cmp - "${graph%.json}.out"
    done
done
# Rebuild the pinned, unmodified HexGraphIso reference under Kraken's Lean.
# Lake puts all generated files in the temporary project's .lake directory.
(cd "$root" && lake build HexGraphIso.Nauty.Cert.Translator)
hex="$work/hex"
mkdir -p "$hex"
cp "$kraken/lean-toolchain" "$hex/"
echo 'name = "kraken-hex-reference"' > "$hex/lakefile.toml"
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
cp "$here"/{Audit,Cases,Scan,RowSpec,ReplayCore,Replay,Leaf,StackSlot,Caller,Isautom,Outer,Rows,Frame,Return,Correct,Bridge,HexSpec}.lean "$work/"
# The two pure files contain the word specification used by the parent project.
# Only their import environment differs between the two Lean toolchains.
spec=NautyVerified/Proofs/Nextelement
mkdir -p "$work/$spec"
sed '1cimport Std' "$root/$spec/Bits.lean" > "$work/$spec/Bits.lean"
cp "$root/$spec/Spec.lean" "$work/$spec/"
(cd "$kraken" && lake env bash -euc '
    cd "$1"
    export LEAN_PATH="$PWD:$PWD/hex/.lake/build/lib/lean:$LEAN_PATH"
    for mod in "$2/Bits" "$2/Spec" Programs Audit RowSpec Scan Leaf StackSlot Caller Isautom Outer Rows Frame Return Correct HexSpec Bridge Cases; do
        if ! lean -o "$mod.olean" "$mod.lean" > "$1/lean.log" 2>&1; then
            cat "$1/lean.log" >&2
            exit 1
        fi
    done
    lean --stdin <<CHECK
import Audit
import Bridge
#audit KrakenPilot.nextelement_correct
#audit KrakenPilot.call_nextelement
#audit KrakenPilot.compiledRows
#audit KrakenPilot.isautom_correct
#audit KrakenPilot.linked_isautom_refines_hex
#audit KrakenPilot.linked_empty_refines_hex
CHECK
    lean -o ReplayCore.olean ReplayCore.lean
    lean --run Replay.lean > replay.out
' _ "$work" "$spec")
mkdir "$work/ref"
cp "$here"/{Audit,Cases,RowSpec,HexSpec,Reference}.lean "$work/ref/"
(cd "$root" && lake build NautyVerified.Proofs.Nextelement.Spec && lake env bash -euc '
    cd "$1"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    for mod in Audit RowSpec HexSpec Cases; do lean -o "$mod.olean" "$mod.lean"; done
    lean --stdin <<CHECK
import Audit
import HexSpec
#audit KrakenPilot.hex_iff_word_rows
CHECK
    lean --run Reference.lean > expected
' _ "$work/ref")
awk '{print; print}' "$work/ref/expected" | cmp - "$work/replay.out"
fixtures=("$root"/tests/fixtures/*.json)
echo "Both builds passed the proofs and axiom audits."
echo "Each build passed ${#fixtures[@]} native fixtures and $(wc -l < "$work/ref/expected") Kraken/reference comparisons."
