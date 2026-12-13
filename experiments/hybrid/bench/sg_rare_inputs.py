"""Test scaffolding (sg_model_test.sh): writes sparse_main inputs that drive refine_sg_pure
through its rare paths. A cell B of `nb` vertices (colour 0) and a cell A of `na` vertices
(colour 1); b is joined to a random subset of A whose size is drawn from `weights`. The
first splitter is A (the last queue entry, no singleton among the first ten), so B splits
by |N(b) ∩ A|: three or more fragments give the extra-fragment path, and an extra part
of >= 11 (>= 320) members partitions (with the median of nine).

usage: sg_rare_inputs.py OUT_DIR"""
from pathlib import Path
import random
import sys


def graph(nb, na, weights, seed):
    rng = random.Random(seed)
    n = nb + na
    adj = [[] for _ in range(n)]
    for b in range(nb):
        k = rng.choices(range(len(weights)), weights)[0]
        for a in rng.sample(range(na), min(k, na)):
            adj[b].append(nb + a)
            adj[nb + a].append(b)
    for v in range(n):
        rng.shuffle(adj[v])
    out = [n] + [0] * nb + [1] * na + [len(r) for r in adj] + [x for r in adj for x in r]
    return "\n".join(map(str, out)) + "\n"


def main():
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    cases = {
        "rare-med9": (1000, 4, [1, 1, 1, 1, 1], 1),
        "rare-med9-skew": (1200, 6, [5, 1, 1, 3, 1, 1, 8], 2),
        "rare-part": (200, 5, [1, 1, 1, 1, 1, 1], 3),
        "rare-ins": (30, 5, [1, 1, 1, 1, 1, 1], 4),
        "rare-eq": (700, 3, [1, 0, 0, 6], 5),
    }
    for name, (nb, na, w, seed) in cases.items():
        (out / f"{name}.in").write_text(graph(nb, na, w, seed))


if __name__ == "__main__":
    main()
