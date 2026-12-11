"""Run six round-balanced, interleaved entrants using the existing prepared-search timer."""
import argparse
import csv
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
bench = here.parent / "threeway"
sys.path.insert(0, str(bench))
from run import EXES, ROOT, main

if __name__ == "__main__":
    out = ROOT / ".lake/optimization"
    entrants = {**EXES, **{key: out / key for key in ["c", "hybrid", "asm-kernel"]}}
    options = argparse.ArgumentParser(add_help=False)
    mode = options.add_mutually_exclusive_group()
    mode.add_argument("--replicate", action="store_true")
    mode.add_argument("--tuned", action="store_true")
    mode.add_argument("--kraken", action="store_true")
    mode.add_argument("--discrete", action="store_true")
    selection, rest = options.parse_known_args()
    if selection.replicate:
        entrants = {key: entrants[key] for key in ["nauty", "hybrid", "asm-kernel"]}
    if selection.tuned:
        entrants = {"nauty": EXES["nauty"], "hybrid": entrants["hybrid"], "tuned": out/"tuned"}
    if selection.kraken:
        entrants = {"nauty": EXES["nauty"], "asm-kernel": out/"asm-kernel", "kraken-kernel": out/"kraken-kernel"}
    if selection.discrete:
        from check_rewrite import discrete_cases
        main({"nauty": EXES["nauty"], "discrete": out/"discrete", "hex": EXES["hex"]},
             rounds=6, target_ns=3_000_000, argv=[*rest, "--suite", "discrete"],
             extra_suites={"discrete": lambda: list(discrete_cases())})
        sys.exit(0)
    reference = {}
    for suite in ["results", "published"]:
        with (bench / suite / "cases.csv").open() as manifest:
            reference.update((r["case"], r) for r in csv.DictReader(manifest))
    main(entrants, rounds=6, target_ns=3_000_000, reference=reference, argv=rest)
