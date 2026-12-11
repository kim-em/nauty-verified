"""Differential checks for the two independent assembly routines."""
import ctypes
import itertools
import os
from pathlib import Path
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / ".lake/optimization"
BASE = ROOT / ".lake/threeway/O2/baseline"
HEX = ROOT / ".lake/build/bin/nvDenseBench"


def discrete_cases():
    rng = random.Random(614)
    for n in [1, 2, 3, 4, 5, 31, 63, 64, 65, 127, 128, 129]:
        for trial in range(6):
            colours = list(range(n))
            rng.shuffle(colours)
            edges = [(i, j) for i, j in itertools.combinations(range(n), 2)
                     if trial == 1 or (trial > 1 and rng.randrange(trial) == 0)]
            data = "".join(f"{x}\n" for x in [n, *colours, len(edges),
                    *(v for edge in edges for v in edge)]).encode()
            yield f"discrete-{n}-{trial}", data, None


def discrete_search():
    count = 0
    for name, data, _ in discrete_cases():
        def output(cmd):
            return subprocess.run(cmd, input=data, capture_output=True, check=True,
                                  env={**os.environ, "LEAN_NUM_THREADS": "1"}).stdout
        native = output([OUT / "discrete"])
        if native != output([OUT / "discrete-kraken"]) or native != output([BASE]) or native != output([HEX, "1"]):
            raise ValueError(f"discrete search differs on {name}")
        count += 1
    for label in ["discrete", "discrete-kraken"]:
        reject = subprocess.run([OUT / label], input=b"2\n0\n0\n0\n", capture_output=True)
        if reject.returncode != 77 or reject.stdout:
            raise ValueError(f"{label} did not decline the non-discrete partition")
    return count


def automorphisms():
    rng = random.Random(731)
    count = 0
    with tempfile.TemporaryDirectory() as tmp:
        kernels = {}
        for variant in ["isautom", "kraken-isautom"]:
            lib = Path(tmp) / f"{variant}.so"
            subprocess.run(["cc", "-shared", OUT / f"{variant}.o", "-o", lib], check=True)
            test = ctypes.CDLL(str(lib)).isautom
            test.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_int),
                             ctypes.c_int, ctypes.c_int, ctypes.c_int]
            kernels[variant] = test
        for directed in [False, True]:
            for n in [0, 1, 2, 3, 4, 5, 63, 64, 65, 127, 128, 129]:
                m = (n+63)//64
                for trial in range(6):
                    edges = set()
                    for i in range(n):
                        for j in range(0 if directed else i+1, n):
                            if trial == 1 or (trial > 1 and rng.randrange(4) == 0):
                                edges.add((i, j))
                                if not directed:
                                    edges.add((j, i))
                    words = (ctypes.c_uint64 * (n*m))()
                    for i, j in edges:
                        words[i*m + j//64] |= 1 << (63 - j%64)
                    shuffle = list(range(n))
                    for perm in itertools.permutations(range(n)) if n <= 5 else [shuffle, list(reversed(shuffle)), rng.sample(shuffle,n)]:
                        perm_data = (ctypes.c_int * n)(*perm)
                        expected = all((perm[i],perm[j]) in edges for i,j in edges)
                        for variant, test in kernels.items():
                            if test(words,perm_data,directed,m,n) != expected:
                                raise ValueError(f"{variant} differs at n={n}, trial={trial}")
                        count += 1
    return count


if __name__ == "__main__":
    print(f"{discrete_search()} complete discrete-search comparisons and "
          f"{automorphisms()} automorphism decisions per kernel passed.")
