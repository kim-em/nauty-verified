"""build.py VARIANT CANDIDATE OUT [--flat] [--base B]: build an ELF with the weighted allocator
(or the stock one with --flat) via explore.build, work dir under .lake/rap/work-<name>."""
import sys, os
from pathlib import Path
R = Path("/local/home/kmorrsn/nauty-verified.worktrees/opt-track1")
sys.path.insert(0, str(R / "experiments/optimization"))
import explore
from c_source import CANDIDATES, SPARSE_CANDIDATES

variant, cand, out = sys.argv[1], sys.argv[2], Path(sys.argv[3])
flat = "--flat" in sys.argv
base = sys.argv[sys.argv.index("--base") + 1] if "--base" in sys.argv else "8"
cap = sys.argv[sys.argv.index("--cap") + 1] if "--cap" in sys.argv else "6"
code = (R / "experiments/optimization/rap/Weighted.lean.in").read_text()
code = code.replace("8 ^ (min depth 6)", f"{base} ^ (min depth {cap})")
explore.passes_compile = lambda spec: code
table = CANDIDATES if variant == "dense" else SPARSE_CANDIDATES
unit = "naugraph" if variant == "dense" else "nausparse"
work = R / ".lake/rap" / ("work-" + out.name)
work.mkdir(parents=True)
sha = explore.build(variant, {unit: table[cand]}, (R / ".lake/CompCert").resolve(),
                    [R / ".lake/guard-headers"], work, out, "" if flat else "rap")
print(out / variant, sha)
