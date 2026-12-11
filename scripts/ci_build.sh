#!/bin/sh
# Memory-bounded build for CI's 4-core, 16 GB hosted runner.
#
# Some modules need up to 15 GB of memory, and Lake builds up to one module
# per core at a time, so an unrestricted build runs out of memory and the
# runner is shut down. LEAN_NUM_THREADS limits how many modules Lake builds
# at once. This script first builds each module listed in
# scripts/ci-heavy-modules.txt with nothing else running, then builds the
# rest two at a time. The heavy modules are built in dependency order, so
# no other heavy module is built alongside one of them.
#
# Run `python3 scripts/ci_heavy_modules.py` to regenerate the list after
# adding expensive modules.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

# Order the heavy modules so that each one comes after its imports: a
# module's transitive imports form a strict subset of its dependents' imports.
order=$(python3 - <<'EOF'
import os, re
def imports(mod):
    path = mod.replace('.', '/') + '.lean'
    if not os.path.exists(path):
        return []
    return [m for m in re.findall(r'^(?:public )?import (\S+)', open(path).read(), re.M)
            if m.startswith('NautyVerified')]
closure = {}
def deps(mod):
    if mod not in closure:
        closure[mod] = set()
        for m in imports(mod):
            closure[mod] |= {m} | deps(m)
    return closure[mod]
heavy = [l.split('#')[0].strip() for l in open('scripts/ci-heavy-modules.txt')]
heavy = [m for m in heavy if m]
for m in sorted(heavy, key=lambda m: len(deps(m))):
    print(m)
EOF
)

for m in $order; do
  echo "::group::lake build $m"
  lake build "$m"
  echo "::endgroup::"
done
lake build
