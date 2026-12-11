#!/usr/bin/env bash
# Check the full linked search layout and its embedded execution proofs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
exec "$here/check_split.sh" --full-search "$@"
