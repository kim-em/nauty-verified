"""Compare complete output from the standalone and stock dense harnesses."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import chain
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "experiments/threeway"))
from run import load_cases


def generated_cases():
    rng = random.Random(8944)
    for n in [1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 22, 63, 64, 65, 66, 90, 127, 128, 129, 300]:
        for trial in range(30):
            colours = 1 if trial % 2 else rng.randint(1, n)
            labels = [rng.randrange(colours) for _ in range(n)]
            edges = [
                (i, j) for i in range(n) for j in range(i + (trial % 4 != 0), n)
                if trial % 3 == 1 or (trial % 3 == 2 and rng.randrange(5) == 0)
            ]
            data = " ".join(map(str, [n, *labels, len(edges), *chain.from_iterable(edges)]))
            yield f"generated-{n}-{trial}", (data + "\n").encode(), None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="stock dense executable using the harness protocol")
    parser.add_argument(
        "--standalone", type=Path, default=ROOT / ".lake/guard-work/standalone-dense",
        help="standalone executable using the same harness protocol"
    )
    args = parser.parse_args()
    executables = [args.stock.resolve(), args.standalone.resolve()]
    cases = load_cases() + list(generated_cases())

    def check(case):
        name, data, expected = case
        stock, standalone = [
            subprocess.run([exe], input=data, capture_output=True, check=True, timeout=20).stdout
            for exe in executables
        ]
        if expected is not None and stock != expected:
            raise ValueError(f"{name}: stock output differs from the fixture")
        if standalone != stock:
            raise ValueError(f"{name}: standalone output differs from stock")

    with ThreadPoolExecutor(max_workers=8) as pool:
        for _ in pool.map(check, cases):
            pass

    print(f"{len(cases)} complete dense-harness comparisons passed.")


if __name__ == "__main__":
    main()
