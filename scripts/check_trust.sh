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
exec lake env lean --run scripts/check_trust.lean
