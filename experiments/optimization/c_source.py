"""Materialize experimental naugraph translation units; keep upstream sources pinned.

Each candidate is a function from the pinned naugraph.c text to the candidate text.
`candidate_source` is the candidate the guard (c_guard.py) checks by default.
"""
from pathlib import Path


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected exactly one occurrence of {old!r}")
    return text.replace(old, new)


def swar_source(original):
    text = original.read_text()
    marker = '#include "nauty.h"'
    # Keep CompCert's generated names for the anonymous stats and dispatch
    # structs identical in every unit by introducing the helper after the header.
    header = Path(__file__).resolve().with_name("popcount.h")
    return replace_once(text, marker, f'{marker}\n#undef POPCOUNT\n#include "{header}"')


def window_source(original):
    """Multiword refine: intersect each row only with the splitter's nonzero word window."""
    text = original.read_text()
    # Declarations of refine (the first `int cnt,bmin,bmax;` is refine's).
    text = text.replace("    int cnt,bmin,bmax;\n", "    int cnt,bmin,bmax,wlo,wn;\n", 1)
    text = replace_once(text,
        "                ADDELEMENT(workset,lab[i]);\n            longcode = MASH(longcode,split2-split1+1);\n",
        "                ADDELEMENT(workset,lab[i]);\n"
        "            for (wlo = 0; workset[wlo] == 0; ++wlo) {}\n"
        "            for (wn = m; workset[wn-1] == 0; --wn) {}\n"
        "            wn -= wlo;\n"
        "            longcode = MASH(longcode,split2-split1+1);\n")
    for indent in ["                ", "                    "]:
        text = replace_once(text,
            f"{indent}set1 = workset;\n{indent}set2 = GRAPHROW(g,lab[i],m);\n{indent}cnt = 0;\n{indent}for (c1 = m; --c1 >= 0;)\n",
            f"{indent}set1 = workset + wlo;\n{indent}set2 = GRAPHROW(g,lab[i],m) + wlo;\n{indent}cnt = 0;\n{indent}for (c1 = wn; --c1 >= 0;)\n")
    return text


def bestcell_window_source(original):
    """Window in refine and in bestcell's cell-joining test."""
    text = window_source(original)
    text = replace_once(text, "    int v1,v2,nnt;\n", "    int v1,v2,nnt,wlo,whi;\n")
    text = replace_once(text,
        "        while (ptn[i] > level);\n        for (v1 = 0; v1 < v2; ++v1)\n",
        "        while (ptn[i] > level);\n"
        "        for (wlo = 0; workset[wlo] == 0; ++wlo) {}\n"
        "        for (whi = m-1; workset[whi] == 0; --whi) {}\n"
        "        for (v1 = 0; v1 < v2; ++v1)\n")
    text = replace_once(text,
        "            setword1 = setword2 = 0;\n            for (i = m; --i >= 0;)\n",
        "            setword1 = setword2 = 0;\n            for (i = whi+1; --i >= wlo;)\n")
    return text


CANDIDATES = {"swar": swar_source, "window": window_source, "window2": bestcell_window_source}
candidate_source = window_source


if __name__ == "__main__":
    import sys
    Path(sys.argv[3]).write_text(CANDIDATES[sys.argv[1]](Path(sys.argv[2])))
