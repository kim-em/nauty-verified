#!/bin/sh
# Trust check. Builds the proof library, then verifies in its import
# closure that no NautyVerified module declares an axiom, that every
# constant declared in a NautyVerified module depends only on propext,
# Classical.choice and Quot.sound (ruling out sorry, native_decide, and
# axioms added by metaprograms or dependencies), and that the end-to-end
# theorems exist under their documented names. See scripts/check_trust.lean.
#
# Usage: scripts/check_trust.sh [--hybrid WORK_DIR]
# With --hybrid, WORK_DIR is the HYBRID_WORK directory of a completed
# experiments/hybrid/check.sh run. Its modules (track 2, which depend on the
# linked ELFs and on Kraken) are checked by the same rules.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
lake build NautyVerified
if [ "${1:-}" = --hybrid ]; then
  work=$(cd "${2:?missing hybrid work directory}" && pwd)
  LEAN_PATH="$work/modules:$work/core/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)" \
    exec "$(lake env sh -c 'command -v lean')" --run scripts/check_trust.lean --hybrid "$work/modules"
fi
exec lake env lean --run scripts/check_trust.lean
