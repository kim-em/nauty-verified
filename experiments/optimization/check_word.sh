#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build NautyVerified.Proofs.Refine.Pop
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake env lean -o "$work/Audit.olean" experiments/kraken/Audit.lean
lake env lean -o "$work/Popcount.olean" experiments/optimization/Popcount.lean
LEAN_PATH="$work:$(lake env printenv LEAN_PATH)" lean --stdin <<'LEAN'
import Audit
import Popcount
#audit NautyVerified.Optimization.swar_correct
LEAN
echo "All-input population count proof passed the axiom audit."
