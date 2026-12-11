"""Exercise standalone assembly recursion using observation-only policy hooks."""

import ctypes as C
import itertools
import os
from pathlib import Path
import subprocess
import tempfile

Int = C.c_int
Word = C.c_uint64
Ints = C.POINTER(Int)
Words = C.POINTER(Word)


class Node(C.Structure):
    _fields_ = [("target", Words)] + [
        (name, Int)
        for name in (
            "level", "cells", "first", "code", "target_start", "target_size",
            "vertex", "first_vertex", "index", "children",
        )
    ]


class Search(C.Structure):
    pass


Args = (C.POINTER(Search), C.POINTER(Node))
Probe = C.CFUNCTYPE(Int, *Args)
Child = C.CFUNCTYPE(None, *Args, Int)

Search._fields_ = [
    ("graph", Words), ("lab", Ints), ("ptn", Ints), ("active", Words),
    ("count", Ints), ("fixed", Words), ("orbits", Ints), ("policy", C.c_void_p),
    ("n", Int), ("m", Int), ("tc_level", Int), ("digraph", Int),
    ("nodes", Word), ("targets", Word),
    ("before_target", Probe), ("process", Probe), ("after_child", Child),
    ("finish", C.CFUNCTYPE(None, *Args)),
    ("before_child", C.CFUNCTYPE(None, *Args)),
]

INFINITY = 2000000002


def empty_graph_run(search, n, target, *, jump=False, prune=False, orbit=False):
    m = (n + 63) // 64
    k = len(target)
    lab = (Int * n)(*target, *(v for v in range(n) if v not in target))
    ptn = (Int * n)(*([INFINITY] * (k - 1)))
    graph = (Word * (n * m))()
    active = (Word * m)()
    for start in [0, *range(k, n)]:
        active[start // 64] |= 1 << (63 - start % 64)
    fixed = (Word * m)()
    orbits = (Int * n)(*range(n))
    leaves = []
    returns = []
    finishes = []

    @Probe
    def process(context, position):
        node = position.contents
        fixed_set = {
            v for v in range(n) if fixed[v // 64] >> (63 - v % 64) & 1
        }
        if node.cells == n:
            leaves.append((tuple(lab[:k]), node.first, fixed_set, node.level))
            if jump:
                return -123
        if prune and node.level == 1:
            node.target[target[-1] // 64] &= ~(1 << (63 - target[-1] % 64))
        return node.level

    @Child
    def after_child(context, position, result):
        node = position.contents
        returns.append((node.level, node.vertex, result))
        if orbit and node.level == 1 and node.children == 1:
            for vertex in target:
                orbits[vertex] = target[0]

    @C.CFUNCTYPE(None, *Args)
    def finish(context, position):
        node = position.contents
        finishes.append((node.level, node.children, node.index))

    context = Search(
        graph, lab, ptn, active, (Int * n)(), fixed, orbits, None,
        n, m, 100, 0, 0, 0, Probe(), process, after_child, finish,
    )
    result = search(C.byref(context), 1, n - k + 1)
    assert list(fixed) == [0] * m
    if jump:
        assert result == -123
        assert len(leaves) == 1
        assert len(returns) == k - 1
        assert all(level == -123 for _, _, level in returns)
        assert not finishes
        return
    assert result == 0
    assert list(ptn) == [INFINITY] * (k - 1) + [0] * (n - k + 1)
    expected = list(itertools.permutations(target))
    if prune:
        expected = [order for order in expected if order[0] != target[-1]]
    if orbit:
        expected = [order for order in expected if order[0] == target[0]]
        assert finishes[-1] == (1, 1, k)
    assert [leaf[0] for leaf in leaves] == expected
    assert [leaf[1] for leaf in leaves] == [1] + [0] * (len(expected) - 1)
    assert all(level == k and ancestors == set(order[:-1])
               for order, _, ancestors, level in leaves)
    if not prune and not orbit and k == 4:
        assert (context.nodes, context.targets) == (41, 40)


def check_pruning(routines):
    short = routines.nv_shortprune
    short.argtypes = [Words, Words, Int]
    short.restype = None
    target = (Word * 2)(0b1111, 0b1111)
    short(target, (Word * 2)(0b1101, 0b1011), 2)
    assert list(target) == [0b1101, 0b1011]

    long = routines.nv_longprune
    long.argtypes = [Words, Words, Words, Words, Int]
    long.restype = None
    fixed = (Word * 2)(0b0010, 0b1000)
    workspace = (Word * 12)(
        0b0110, 0b1100, 0b1001, 0b1001,
        0b1111, 0b0100, 0b0000, 0b0000,
        0b1010, 0b1110, 0b1110, 0b1011,
    )
    top = C.cast(C.byref(workspace, C.sizeof(workspace)), Words)
    long(target, fixed, workspace, top, 2)
    assert list(target) == [0b1000, 0b1001]


def main():
    directory = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as temp:
        library = Path(temp) / "search.so"
        subprocess.run([
            os.environ.get("CC", "cc"), "-shared", "-fPIC", "-o", str(library),
            *(str(directory / name) for name in ("search.S", "refine.S", "partition.S")),
        ], check=True)
        routines = C.CDLL(str(library))
        search = routines.nv_firstpathnode
        search.argtypes = [C.POINTER(Search), Int, Int]
        search.restype = Int
        empty_graph_run(search, 4, [0, 1, 2, 3])
        empty_graph_run(search, 4, [0, 1, 2, 3], jump=True)
        empty_graph_run(search, 4, [0, 1, 2, 3], prune=True)
        empty_graph_run(search, 4, [0, 1, 2, 3], orbit=True)
        empty_graph_run(search, 65, [0, 63, 64])
        check_pruning(routines)
    print("standalone search recursion checks passed")


if __name__ == "__main__":
    main()
