#!/usr/bin/env bash
# Check the singleton partition primitive in the supplied linked ELF.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
full=false
if [[ ${1:-} = --full-search ]]; then full=true; shift; fi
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
python3 "$here/extract_split.py" "$work/linked.elf" > "$work/SplitProgram.lean"
if $full; then
    python3 "$here/autom_extract.py" "$work/linked.elf" > "$work/AutomProgram.lean"
    python3 "$here/extract_recover.py" "$work/linked.elf" > "$work/RecoverProgram.lean"
    python3 "$here/extract_policy.py" "$work/linked.elf" > "$work/PolicyProgram.lean"
    python3 "$here/extract_search.py" "$work/linked.elf" "$work" > "$work/LinkedSearch.lean"
    mkdir -p "$work/NautyVerified/Spec"
    cp "$root"/NautyVerified/Spec/{Set,Setwords,WordCmp,Orbjoin,Fmptn,Testcanlab,RefineFuel,Cycle,Updatecan,Processnode}.lean "$work/NautyVerified/Spec/"
    cp "$here"/{AutomWord,AutomReference,AutomMachine,AutomLoop,AutomFlow,AutomRow,AutomWords,AutomStart,AutomGraph,AutomRows,AutomCall,AutomCorrect,AutomStack,SearchAutom,LeafClassify,CanonicalLeaf,CanonicalBits,CanonicalRow,CanonicalScan,CanonicalRows,CanonicalCall,CanonicalEqual,LeafScatter,LeafMax,CanonicalAdmit,NodeTarget,Prune,LongPrune,CountPass,CountBins,SearchLayout,SearchCorrect,RecoverMachine,RecoverCorrect,RecoverSearch,Counter,SearchCounters,PolicyReference,PolicyMachine,PolicyCorrect,PolicyMemory,SearchPolicy,NontrivialCount,NontrivialReference,DenseRows,NontrivialBucket,NontrivialClear,RefineEnd,RefinePicker,TrivialPolicy,RefineController,RefineWalk,NontrivialPlace,NontrivialBounds,NontrivialEntry,EmitDispatch,SearchCount,SweepMachine,SweepDispatch,SweepSearch}.lean "$work/"
fi
cp "$here"/{SplitMachine,SplitMemory,SplitReference,SplitCorrect,SplitCall}.lean "$here/../../kraken/Audit.lean" "$work/"
(cd "$kraken" && lake build Kraken.Tactics Kraken.X64.Parser Kraken.X64.OmniSemantics)

# Compile the repository's HexGraphIso reference under the Kraken toolchain.
hex="$work/hex"
mkdir "$hex"
cp "$kraken/lean-toolchain" "$hex/"
echo 'name = "standalone-split-reference"' > "$hex/lakefile.toml"
for lib in HexBasic HexMatrix HexPermGroup HexGraph HexGraphIso; do
    pkg=$lib
    if [[ $lib = HexGraph || $lib = HexGraphIso ]]; then pkg=hex-graph-iso; fi
    ln -s "$root/.lake/packages/$pkg/$lib" "$hex/$lib"
    if [[ -f "$root/.lake/packages/$pkg/$lib.lean" ]]; then
        ln -s "$root/.lake/packages/$pkg/$lib.lean" "$hex/$lib.lean"
    fi
    printf '\n[[lean_lib]]\nname = "%s"\n' "$lib" >> "$hex/lakefile.toml"
done
reference=(HexGraphIso.Nauty.Search.Refine)
if $full; then reference=(HexGraphIso.Nauty.Search.Search HexGraphIso.Nauty.Cert.Translator HexGraphIso.Nauty.Invariant.OrbitComplete); fi
(cd "$hex" && lake build "${reference[@]}")
(cd "$kraken" && lake env bash -euc '
    cd "$1"
    export LEAN_PATH="$PWD:$PWD/hex/.lake/build/lib/lean:$LEAN_PATH"
    modules=(Audit SplitProgram SplitMachine SplitMemory SplitReference SplitCorrect SplitCall)
    if "$2"; then modules+=(AutomProgram AutomWord AutomReference AutomMachine AutomLoop AutomFlow AutomRow AutomWords AutomStart AutomGraph AutomRows AutomCall AutomCorrect AutomStack PolicyProgram RecoverProgram RecoverMachine RecoverCorrect SearchLayout SearchCode*.lean LinkedSearch SearchCorrect RecoverSearch Counter SearchCounters PolicyReference PolicyMachine PolicyCorrect PolicyMemory SearchPolicy NontrivialCount NontrivialReference DenseRows NodeTarget SearchAutom NontrivialBucket NontrivialClear NontrivialEntry NontrivialBounds RefineEnd RefinePicker TrivialPolicy NautyVerified/Spec/RefineFuel RefineController RefineWalk NontrivialPlace SearchCount SweepMachine SweepDispatch LeafClassify NautyVerified/Spec/{Set,Setwords,WordCmp,Orbjoin,Fmptn,Testcanlab} CanonicalLeaf CanonicalBits CanonicalRow CanonicalScan CanonicalRows CanonicalCall CanonicalEqual NautyVerified/Spec/{Cycle,Updatecan,Processnode} LeafScatter LeafMax CanonicalAdmit Prune LongPrune CountPass CountBins EmitDispatch SweepSearch); fi
    for mod in "${modules[@]}"; do
        mod=${mod%.lean}
        lean -o "$mod.olean" "$mod.lean" > lean.log 2>&1 || { cat lean.log >&2; exit 1; }
    done
    lean --stdin <<LEAN
import Audit
import SplitCall
#audit NautyVerified.Standalone.splitCellLoop_fuel
#audit NautyVerified.Standalone.linked_split_cell_correct
#audit NautyVerified.Standalone.linked_refine_split_call_correct
LEAN
    if "$2"; then
        lean --stdin <<LEAN
import Audit
import SearchCorrect
import RecoverSearch
import SearchCounters
import SweepSearch
import SearchCount
import NontrivialClear
import NontrivialBounds
import NontrivialPlace
import RefineEnd
import RefinePicker
import EmitDispatch
import AutomRow
import SearchAutom
import AutomFlow
import Prune
import LeafClassify
import CanonicalAdmit
import CanonicalEqual
import LongPrune
import CountPass
import CountBins
import CanonicalCall
import CanonicalRow
import TrivialPolicy
import RefineWalk
import RefineController
import CanonicalLeaf
import NodeTarget
import SearchPolicy
#audit NautyVerified.Standalone.Sweep.search_child_dispatch
#audit NautyVerified.Standalone.Sweep.search_child_continuation
#audit NautyVerified.Standalone.Sweep.search_backjump
#audit NautyVerified.Standalone.Sweep.search_backjump_returns_to_parent
#audit NautyVerified.Standalone.Sweep.search_child_starts_node
#audit NautyVerified.Standalone.Sweep.search_parent_receives_backjump
#audit NautyVerified.Standalone.Sweep.search_backjump_matches_sweep
#audit NautyVerified.Standalone.NodeTarget.node_target_empty
#audit NautyVerified.Standalone.CountPass.linked_count_arrays
#audit NautyVerified.Standalone.CountPass.linked_histogram
#audit NautyVerified.Standalone.CountPass.linked_counts
#audit NautyVerified.Standalone.CountPass.frequency_countsOf
#audit NautyVerified.Standalone.LongPrune.longprune_correct
#audit NautyVerified.Standalone.LeafScatter.accepted_canonical
#audit NautyVerified.Standalone.CanonCompare.canonical_classification
#audit NautyVerified.Standalone.CanonCompare.classify_compare_call
#audit NautyVerified.Standalone.CanonCompare.candidate_classification
#audit NautyVerified.Standalone.TrivialPolicy.trivialCell_correct
#audit NautyVerified.Standalone.TrivialPolicy.trivialSplit_correct
#audit NautyVerified.Standalone.RefineWalk.NativePartition.step
#audit NautyVerified.Standalone.RefineWalk.next_cell
#audit NautyVerified.Standalone.RefineWalk.cells_of_body
#audit NautyVerified.Standalone.RefineWalk.trivial_suffix
#audit NautyVerified.Standalone.RefineWalk.nontrivial_suffix
#audit NautyVerified.Standalone.RefineController.header_guard
#audit NautyVerified.Standalone.RefineController.loop_of_pass
#audit NautyVerified.Standalone.RefineController.finish
#audit NautyVerified.Standalone.CanonCompare.mismatch_classification
#audit NautyVerified.Standalone.LeafClassify.expensive_classification
#audit NautyVerified.Standalone.Prune.intersect_word
#audit NautyVerified.Standalone.Prune.shortprune_correct
#audit NautyVerified.Standalone.Prune.word_inter
#audit NautyVerified.Standalone.RefineEnd.linked_splitter_end
#audit NautyVerified.Standalone.RefineEnd.linked_cell_end
#audit NautyVerified.Standalone.Picker.linked_dispatch
#audit NautyVerified.Standalone.Picker.linked_outer_pick
#audit NautyVerified.Standalone.Picker.linked_erase
#audit NautyVerified.Standalone.Picker.circular_pickSplit
#audit NautyVerified.Standalone.linked_refine_place_counted_vertex
#audit NautyVerified.Standalone.linked_refine_copy_counted_vertex
#audit NautyVerified.Standalone.linked_refine_update_count_bounds
#audit NautyVerified.Standalone.linked_refine_advance_count_cell
#audit NautyVerified.Standalone.Autom.acceptance_checkAutom
#audit NautyVerified.Standalone.search_isautom_colored
#audit NautyVerified.Standalone.search_isautom_hex
#audit NautyVerified.Standalone.autom_bit_loop
#audit NautyVerified.Standalone.autom_triangle_load
#audit NautyVerified.Standalone.autom_next_word
#audit NautyVerified.Standalone.Emission.linked_dispatch
#audit NautyVerified.Standalone.Emission.linked_arguments
#audit NautyVerified.Standalone.clearBuckets_zero
#audit NautyVerified.Standalone.linked_refine_clear_buckets
#audit NautyVerified.Standalone.denseRowWord_mem
#audit NautyVerified.Standalone.search_count_cell_vertex
#audit NautyVerified.Standalone.linked_refine_count_cardInter
#audit NautyVerified.Standalone.linked_refine_count_words
#audit NautyVerified.Standalone.linked_refine_count_bits
#audit NautyVerified.Standalone.policyHint_chooseTarget
#audit NautyVerified.Standalone.search_canupdates
#audit NautyVerified.Standalone.search_policy_first
#audit NautyVerified.Standalone.search_policy_other
#audit NautyVerified.Standalone.LinkedSearch.linked_recover_instructions
#audit NautyVerified.Standalone.search_recover_ptn_correct
#audit NautyVerified.Standalone.LinkedSearch.linked_policy_instructions
#audit NautyVerified.Standalone.LinkedSearch.linked_autom_instructions
#audit NautyVerified.Standalone.LinkedSearch.autom_execution
#audit NautyVerified.Standalone.LinkedSearch.policy_execution
#audit NautyVerified.Standalone.LinkedSearch.instruction_addresses
#audit NautyVerified.Standalone.LinkedSearch.linked_split_instructions
#audit NautyVerified.Standalone.LinkedSearch.linked_refine_instructions
#audit NautyVerified.Standalone.search_split_correct
#audit NautyVerified.Standalone.search_refine_split_call_correct
LEAN
    fi
' _ "$work" "$full")
cmp "$work/linked.elf" "$binary"
sha256sum "$binary"
if $full; then
    echo "$binary: checked search layout and the listed component theorems. Whole-search refinement remains open."
else
    echo "$binary: checked linked nv_refine CALL and the exact HexGraphIso split."
fi
