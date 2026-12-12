#!/usr/bin/env bash
# Compare the track-4 ELFs with the stock CompCert binaries byte for byte on
# every repository fixture (tests/fixtures/*.json), and with the recorded
# golden outputs.
# Usage: check_fixtures.sh TRACK4_DIR STOCK_DENSE_BINARY STOCK_SPARSE_BINARY
set -uo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
t4=$1; stock_dense=$2; stock_sparse=$3
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0; count=0
for g in "$root"/tests/fixtures/*.json; do
  name=$(basename "$g" .json)
  for kind in dense sparse; do
    stock=$stock_dense; rec=$name.out
    [ $kind = sparse ] && { stock=$stock_sparse; rec=$name.sparse.out; }
    python3 "$root/scripts/graph_input.py" --$kind "$g" > "$tmp/in"
    "$t4/$kind" < "$tmp/in" > "$tmp/t4" || { echo "FAIL $name $kind: exit $?"; fail=1; continue; }
    "$stock" < "$tmp/in" > "$tmp/stock"
    if cmp -s "$tmp/t4" "$tmp/stock" && cmp -s "$tmp/t4" "$root/tests/fixtures/$rec"; then
      count=$((count+1))
    else
      echo "FAIL $name $kind"; fail=1
    fi
  done
done
echo "$count fixture runs identical to stock CompCert and the golden outputs"
exit $fail
