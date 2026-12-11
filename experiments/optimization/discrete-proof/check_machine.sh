#!/usr/bin/env bash
# Check the linked instruction fragment with the pinned Kraken semantics.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
whole=()
if [[ ${1:-} == --whole ]]; then
    whole=(--whole)
    shift
fi
if [[ $# -ne 1 ]]; then
    echo "usage: $0 [--whole] LINKED_DISCRETE_ELF" >&2
    exit 2
fi
binary=$(realpath "$1")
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
python3 "$here/extract_machine.py" "${whole[@]}" "$work/linked.elf" > "$work/DiscreteProgram.lean"
cp "$here"/{DiscreteMachine,DiscreteMachineReference,DiscreteRoot,DiscreteWord,DiscreteBits,DiscreteRows,DiscreteSearch,DiscreteRoutine,DiscreteRoutineReference}.lean "$here/../../kraken/Audit.lean" "$work/"
(cd "$kraken" && lake build Kraken.Tactics Kraken.X64.Parser Kraken.X64.OmniSemantics)
# Build the same HexGraphIso sources under Kraken's pinned Lean toolchain.
hex="$work/hex"
mkdir "$hex"
cp "$kraken/lean-toolchain" "$hex/"
echo 'name = "discrete-hex-reference"' > "$hex/lakefile.toml"
for lib in HexBasic HexMatrix HexPermGroup HexGraph HexGraphIso; do
    pkg=$lib
    if [[ $lib = HexGraph || $lib = HexGraphIso ]]; then pkg=hex-graph-iso; fi
    ln -s "$root/.lake/packages/$pkg/$lib" "$hex/$lib"
    if [[ -f "$root/.lake/packages/$pkg/$lib.lean" ]]; then
        ln -s "$root/.lake/packages/$pkg/$lib.lean" "$hex/$lib.lean"
    fi
    printf '\n[[lean_lib]]\nname = "%s"\n' "$lib" >> "$hex/lakefile.toml"
done
(cd "$hex" && lake --log-level=error build HexGraphIso.Nauty.Invariant.Leaves HexGraphIso.Nauty.Search.Search HexGraphIso.Nauty.Cert.CanonForm HexGraphIso.Nauty.Spec.SpecIso HexGraphIso.LabelArray)
(cd "$kraken" && lake env bash -euc '
    cd "$1"
    export LEAN_PATH="$PWD:$PWD/hex/.lake/build/lib/lean:$LEAN_PATH"
    for mod in Audit DiscreteProgram DiscreteMachine DiscreteRoot DiscreteMachineReference; do
        lean -o "$mod.olean" "$mod.lean" > lean.log 2>&1 || { cat lean.log >&2; exit 1; }
    done
    lean --stdin <<LEAN
import Audit
import DiscreteMachineReference
#audit DiscreteMachine.discrete_prefix
#audit DiscreteMachine.linked_discrete_prefix
#audit DiscreteMachine.linked_prefix_refines_reference
LEAN
    if [[ $2 == --whole ]]; then
        for mod in DiscreteWord DiscreteBits DiscreteRows DiscreteSearch DiscreteRoutine DiscreteRoutineReference; do
            lean -o "$mod.olean" "$mod.lean" > lean.log 2>&1 || { cat lean.log >&2; exit 1; }
        done
        lean --stdin <<LEAN
import Audit
import DiscreteBits
import DiscreteRoutineReference
#audit DiscreteMachine.load_append_bit
#audit DiscreteMachine.execute_word
#audit DiscreteMachine.word_control
#audit DiscreteMachine.canonical_word_bit
#audit DiscreteMachine.setup_search
#audit DiscreteMachine.setup_row
#audit DiscreteMachine.execute_rows
#audit DiscreteMachine.canonStores_word
#audit DiscreteMachine.execute_rows_readback
#audit DiscreteMachine.restore_return
#audit DiscreteMachine.linked_discrete_return
#audit DiscreteMachine.linked_return_refines_reference
LEAN
    fi
' _ "$work" "${whole[*]}")
cmp "$work/linked.elf" "$binary"
sha256sum "$binary"
if [[ ${#whole[@]} -gt 0 ]]; then
    echo "$binary: linked discrete routine through RET passed the Kraken proof and axiom audit."
else
    echo "$binary: linked partition scan and root statistics passed the Kraken proof and axiom audit."
fi
