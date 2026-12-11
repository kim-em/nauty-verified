#!/usr/bin/env python3
"""Compare full assembly refinement state with a separately built nauty oracle."""
import ctypes as c
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCES = ROOT / "c/nauty-2.9.3"


def dense_rows(n, rng):
    words = (n + 63) // 64
    rows = (c.c_uint64 * (n * words))()
    density = rng.choice((0, 0.03, 0.25, 0.5, 0.95, 1))
    for i in range(n):
        for j in range(i, n):
            if rng.random() < density:
                rows[i * words + j // 64] |= 1 << (63 - j % 64)
                rows[j * words + i // 64] |= 1 << (63 - i % 64)
    return rows


def run_refine(fn, rows, label, ptn, act, cells, level):
    n = len(label)
    m = (n + 63) // 64
    lab_array = (c.c_int * n)(*label)
    ptn_array = (c.c_int * n)(*ptn)
    active = (c.c_uint64 * m)(*act)
    counts = (c.c_int * n)()
    numcells = c.c_int(cells)
    code = c.c_int(-1)
    fn(rows, lab_array, ptn_array, level, c.byref(numcells), counts,
       active, c.byref(code), m, n)
    return list(lab_array), list(ptn_array), list(active), numcells.value, code.value


def compare(stock, asm):
    for fn in stock.refine, asm.nv_refine:
        I = c.POINTER(c.c_int)
        W = c.POINTER(c.c_uint64)
        fn.restype = None
        fn.argtypes = (W, I, I, c.c_int, I, I, W, I, c.c_int, c.c_int)
    for fn in stock.targetcell, asm.nv_targetcell:
        fn.restype = c.c_int
        fn.argtypes = (W, I, I, c.c_int, c.c_int, c.c_int, c.c_int, c.c_int, c.c_int)
    for fn in stock.breakout, asm.nv_breakout:
        fn.restype = None
        fn.argtypes = (I, I, c.c_int, c.c_int, c.c_int, W, c.c_int)
    for fn in stock.cheapautom, asm.nv_cheapautom:
        fn.restype = c.c_int
        fn.argtypes = (I, c.c_int, c.c_int, c.c_int)
    asm.nv_recover_ptn.restype = None
    asm.nv_recover_ptn.argtypes = (I, c.c_int, c.c_int, c.c_int)
    rng = random.Random(62504)
    total = 0
    individualizations = 0
    for n in (1, 2, 3, 4, 5, 8, 17, 33, 63, 64, 65, 66, 127, 128, 129):
        for trial in range(100):
            rows = dense_rows(n, rng)
            level = rng.randrange(1, n + 1)
            label = rng.sample(range(n), n)
            ends = (
                [n - 1] if trial % 5 == 0 else
                sorted(rng.sample(range(n - 1), rng.randrange(n)) + [n - 1])
            )
            ptn = [level + 1] * n
            active = [0] * ((n + 63) // 64)
            start = 0
            for end in ends:
                ptn[end] = rng.randrange(level + 1)
                if trial % 5 == 0 or rng.random() < 0.7:
                    active[start // 64] |= 1 << (63 - start % 64)
                start = end + 1
            expected = run_refine(stock.refine, rows, label, ptn, active, len(ends), level)
            actual = run_refine(asm.nv_refine, rows, label, ptn, active, len(ends), level)
            if expected != actual:
                raise AssertionError(f"n={n}, trial={trial}: {expected=} {actual=}")
            total += 1
            refined_label, refined_ptn, refined_active, refined_numcells, _ = actual
            m = (n + 63) // 64
            lab_array = (c.c_int * n)(*refined_label)
            ptn_array = (c.c_int * n)(*refined_ptn)
            hint = rng.choice((-1, rng.randrange(n)))
            tc_level = rng.choice((level, level - 1))
            args = (rows, lab_array, ptn_array, level, tc_level, 0, hint, m, n)
            target = stock.targetcell(*args)
            assert asm.nv_targetcell(*args) == target, (n, trial, target)
            for digraph in (0, 1):
                args = (ptn_array, level, digraph, n)
                assert asm.nv_cheapautom(*args) == stock.cheapautom(*args), (n, trial, digraph)
            if refined_numcells != n:
                end = next(i for i in range(target, n) if refined_ptn[i] <= level)
                vertex = refined_label[rng.randrange(target, end + 1)]
                outputs = []
                for breakout in stock.breakout, asm.nv_breakout:
                    lab_array = (c.c_int * n)(*refined_label)
                    ptn_array = (c.c_int * n)(*refined_ptn)
                    active_array = (c.c_uint64 * m)(*refined_active)
                    breakout(lab_array, ptn_array, level + 1, target, vertex, active_array, m)
                    outputs.append((list(lab_array), list(ptn_array), list(active_array)))
                assert outputs[0] == outputs[1], (n, trial, target, vertex)
                individualizations += 1
                before_recovery = outputs[1][1]
                inf = n + 2
                asm.nv_recover_ptn(ptn_array, level, n, inf)
                assert list(ptn_array) == [x if x <= level else inf for x in before_recovery]

    print(f"{total} full refinement states and target-cell choices matched, "
          f"plus {individualizations} individualizations.")


def main():
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        asm = folder / "asm.so"
        stock = folder / "stock.so"
        subprocess.run(["clang", "-shared", "-Wl,-z,defs", HERE / "refine.S", HERE / "partition.S", "-o", asm],
                       check=True)
        units = [SOURCES / f"{name}.c" for name in
                 ("nauty", "nautil", "naugraph", "schreier", "naurng")]
        subprocess.run(["clang", "-shared", "-fPIC", "-O2", "-DWORDSIZE=64",
                        "-DHAVE_HWLZCNT=0", "-DHAVE_HWPOPCNT=0",
                        *units, "-o", stock], check=True)
        compare(c.CDLL(str(stock)), c.CDLL(str(asm)))


if __name__ == "__main__":
    main()
