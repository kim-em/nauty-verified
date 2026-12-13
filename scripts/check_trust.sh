#!/bin/sh
# Trust check. Builds the proof library, then verifies in its import
# closure that no NautyVerified module declares an axiom, that every
# constant declared in a NautyVerified module depends only on propext,
# Classical.choice and Quot.sound (ruling out sorry, native_decide, and
# axioms added by metaprograms or dependencies), and that the end-to-end
# theorems exist under their documented names. See scripts/check_trust.lean.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
lake build NautyVerified
lake env lean --run scripts/check_trust.lean
# Track 4 (the gcc ELF proved in Kraken) is a separate Lake project; its check is
# experiments/verified-opt/track4/check_trust.sh. Set TRACK4=1 to run it too.
if [ "${TRACK4:-0}" = 1 ]; then
  bash experiments/verified-opt/track4/check_trust.sh
fi
