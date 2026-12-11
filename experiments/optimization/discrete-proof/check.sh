#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
here=experiments/optimization/discrete-proof
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

. c/flags.sh
clang $NAUTY_FLAGS -I c/nauty-2.9.3 experiments/optimization/offsets.c -o "$work/offsets"
"$work/offsets" > "$work/stats-offsets.h"
clang -I "$work" -c experiments/optimization/discrete.S -o "$work/discrete.o"
python3 "$here/check_bytes.py" "$work/discrete.o" "$@"
lake env lean -o "$work/Audit.olean" experiments/kraken/Audit.lean
lake env lean -o "$work/DiscreteWord.olean" "$here/DiscreteWord.lean"
lake --log-level=error build +NautyVerified.Statement.Harness
lake env lean -o "$work/DiscreteRoot.olean" "$here/DiscreteRoot.lean"
LEAN_PATH="$work:$(lake env printenv LEAN_PATH)" lean -o "$work/DiscreteReference.olean" "$here/DiscreteReference.lean"
LEAN_PATH="$work:$(lake env printenv LEAN_PATH)" lean --stdin <<'LEAN'
import Audit
import DiscreteWord
import DiscreteReference
#audit NautyVerified.Optimization.DiscreteWord.storeOperand_correct
#audit NautyVerified.Optimization.DiscreteReference.run_discrete
#audit NautyVerified.Optimization.DiscreteReference.expected_canon_discrete
#audit NautyVerified.Optimization.DiscreteReference.canon_adj_discrete
LEAN
echo "Discrete row-word and reference-output theorems passed the axiom audit."
