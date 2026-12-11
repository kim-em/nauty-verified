#!/usr/bin/env bash
# Verify the linked nv_policy_before_target routine against HexGraphIso.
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

python3 "$here/extract_policy.py" --split-support "$work/linked.elf" > "$work/SplitProgram.lean"
python3 "$here/extract_policy.py" "$work/linked.elf" > "$work/PolicyProgram.lean"
cp "$here"/{SplitMachine,SplitMemory,PolicyReference,PolicyMachine,PolicyCorrect,PolicyMemory}.lean \
    "$here/../../kraken/Audit.lean" "$work/"

hex="$work/hex"
mkdir "$hex"
cp "$kraken/lean-toolchain" "$hex/"
echo 'name = "standalone-policy-reference"' > "$hex/lakefile.toml"
for lib in HexBasic HexMatrix HexPermGroup HexGraph HexGraphIso; do
    pkg=$lib
    if [[ $lib = HexGraph || $lib = HexGraphIso ]]; then pkg=hex-graph-iso; fi
    ln -s "$root/.lake/packages/$pkg/$lib" "$hex/$lib"
    if [[ -f "$root/.lake/packages/$pkg/$lib.lean" ]]; then
        ln -s "$root/.lake/packages/$pkg/$lib.lean" "$hex/$lib.lean"
    fi
    printf '\n[[lean_lib]]\nname = "%s"\n' "$lib" >> "$hex/lakefile.toml"
done
(cd "$hex" && lake build HexGraphIso.Nauty.Search.State)
(cd "$kraken" && lake env bash -euc '
    cd "$1"
    export LEAN_PATH="$PWD:$PWD/hex/.lake/build/lib/lean:$LEAN_PATH"
    for mod in Audit SplitProgram SplitMachine SplitMemory PolicyProgram PolicyReference PolicyMachine PolicyCorrect PolicyMemory; do
        lean -o "$mod.olean" "$mod.lean" > lean.log 2>&1 || { cat lean.log >&2; exit 1; }
    done
    lean --stdin <<LEAN
import Audit
import PolicyMemory
#audit NautyVerified.Standalone.policyHint_target_guard
#audit NautyVerified.Standalone.policyHint_target_value
#audit NautyVerified.Standalone.policyHint_chooseTarget
#audit NautyVerified.Standalone.policy_first_matches
#audit NautyVerified.Standalone.policy_other_matches
#audit NautyVerified.Standalone.policy_other_entry_matches
LEAN
' _ "$work")
cmp "$work/linked.elf" "$binary"
sha256sum "$binary"
echo "$binary: linked target-policy callback passed the first-path and off-path proofs."
