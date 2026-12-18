#!/usr/bin/env bash
# Render the manual to static HTML: run manual/Main.lean in the interpreter,
# passing the remaining arguments (e.g. `--output _out`; the site is then in
# `_out/html-multi`). Run after `lake build NautyVerifiedManual
# NautyVerifiedManual.Theme`.
#
# Verso parses Markdown docstrings with MD4Lean, whose `MD4Lean.parse` is
# implemented in C in MD4Lean's shared library. `lean --run` does not load the
# shared libraries of precompiled imports, so without `--load-dynlib` the
# render fails with "Could not find native implementation of external
# declaration 'MD4Lean.parse'".
set -euo pipefail
cd "$(dirname "$0")/.."

# Builds MD4Lean's shared library if needed and prints its path.
lib="$(lake query @MD4Lean/MD4Lean:shared)"
test -f "$lib" || { echo "render_manual.sh: no shared library at '$lib'" >&2; exit 1; }

# `lake lean` rather than `lake env lean`: with Lake's artifact cache
# (LAKE_ARTIFACT_CACHE=true) the oleans live in the cache, not under
# .lake/build, and only `lake lean` puts them on the search path. It appends
# the file name after our arguments, so the script is named again after
# `--run`; Main ignores the trailing copy.
exec lake lean manual/Main.lean -- --load-dynlib="$lib" --run manual/Main.lean "$@"
