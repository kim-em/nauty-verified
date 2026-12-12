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
    """window, and bestcell's cell-joining test over the same word window of each cell's set.
    The two scans are refine's own (same locals, same statements), so their proofs are shared."""
    text = window_source(original)
    text = replace_once(text, "    int v1,v2,nnt;\n", "    int v1,v2,nnt,wlo,wn;\n")
    text = replace_once(text,
        "        while (ptn[i] > level);\n        for (v1 = 0; v1 < v2; ++v1)\n",
        "        while (ptn[i] > level);\n"
        "        for (wlo = 0; workset[wlo] == 0; ++wlo) {}\n"
        "        for (wn = m; workset[wn-1] == 0; --wn) {}\n"
        "        for (v1 = 0; v1 < v2; ++v1)\n")
    text = replace_once(text,
        "            setword1 = setword2 = 0;\n            for (i = m; --i >= 0;)\n",
        "            setword1 = setword2 = 0;\n            for (i = wn; --i >= wlo;)\n")
    return text


def _region(text, start, end):
    i = text.index(start)
    j = text.index(end, i)
    return i, j


def hoist_source(original):
    """window2, with refine's nontrivial pass reading `workset`, `bucket` and
    `workperm` through locals instead of reloading the globals."""
    text = bestcell_window_source(original)
    text = replace_once(text, "    int cnt,bmin,bmax,wlo,wn;\n",
                        "    int cnt,bmin,bmax,wlo,wn;\n    set *wss;\n    int *bkt,*wpm;\n")
    i, j = _region(text, "        else        /* nontrivial splitting cell */", "    longcode = MASH(longcode,*numcells);")
    body = text[i:j]
    body = body.replace("workset", "wss").replace("bucket[", "bkt[").replace("workperm[", "wpm[")
    body = replace_once(body, "            EMPTYSET(wss,m);\n",
                        "            wss = workset; bkt = bucket; wpm = workperm;\n            EMPTYSET(wss,m);\n")
    return text[:i] + body + text[j:]


TRIVIAL_PASS = """            for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)
            {
                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}
                if (cell1 == cell2) continue;
                c1 = cell1;
                c2 = cell2;
                while (c1 <= c2)
                {
                    labc1 = lab[c1];
                    if (ISELEMENT(gptr,labc1))
                        ++c1;
                    else
                    {
                        lab[c1] = lab[c2];
                        lab[c2] = labc1;
                        --c2;
                    }
                }
                if (c2 >= cell1 && c1 <= cell2)
                {
                    ptn[c2] = level;
                    longcode = MASH(longcode,c2);
                    ++*numcells;
                    if (ISELEMENT(active,cell1) || c2-cell1 >= cell2-c1)
                    {
                        ADDELEMENT(active,c1);
                        if (c1 == cell2) hint = c1;
                    }
                    else
                    {
                        ADDELEMENT(active,cell1);
                        if (c2 == cell1) hint = cell1;
                    }
                }
            }
"""


def trivial_out_source(original):
    """window2, with refine's trivial-splitter pass outlined into a static function, so that
    its loops are register-allocated apart from the rest of refine."""
    text = bestcell_window_source(original)
    fn = ("static long\nrefine_trivial(set *gptr, int *lab, int *ptn, int level, int *numcells,\n"
          "               set *active, int *hintp, long longcode, int n)\n{\n"
          "    int c1,c2,labc1,cell1,cell2,hint;\n\n    hint = *hintp;\n"
          + TRIVIAL_PASS.replace("\n            ", "\n    ").replace("            for (cell1", "    for (cell1", 1)
          + "    *hintp = hint;\n    return longcode;\n}\n\n")
    text = replace_once(text, "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,",
                        fn + "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,")
    i = text.index("            gptr = GRAPHROW(g,lab[split1],M);\n")
    j = i + len("            gptr = GRAPHROW(g,lab[split1],M);\n")
    if text[j:j + len(TRIVIAL_PASS)] != TRIVIAL_PASS:
        raise ValueError("trivial pass not found")
    text = (text[:j] + "            longcode = refine_trivial(gptr,lab,ptn,level,numcells,active,&hint,longcode,n);\n"
            + text[j + len(TRIVIAL_PASS):])
    return text


def bestcell_exit_source(original):
    """window2, with bestcell's word loop stopping once both setwords are nonzero: the test
    after the loop only asks whether both are nonzero."""
    text = bestcell_window_source(original)
    return replace_once(text,
        "                setword2 |= workset[i] & ~gp[i];\n            }\n",
        "                setword2 |= workset[i] & ~gp[i];\n"
        "                if (setword1 != 0 && setword2 != 0) break;\n            }\n")


CANDIDATES = {"swar": swar_source, "window": window_source, "window2": bestcell_window_source,
              "hoist": hoist_source, "trivout": trivial_out_source, "bcexit": bestcell_exit_source}


def sparse_marks_source(original):
    """nausparse.c: refine_sg reads its work arrays and mark arrays through locals,
    and the current mark values through locals refreshed after each reset."""
    text = original.read_text()
    i, j = _region(text, "refine_sg(graph *g, int *lab", "\n}\n")
    body = text[i:j]
    body = replace_once(body, "    size_t *v,vi,ii;\n",
                        "    size_t *v,vi,ii;\n    int *cst,*act,*hts,*hcl;\n    short *vm1,*vm2,mv1,mv2;\n")
    body = replace_once(body, "#define CELLSTART work1\n#define ACTIVE    work2\n#define HITS      work3\n#define HITCELL   work4\n",
                        "    cst = work1; act = work2; hts = work3; hcl = work4;\n")
    body = replace_once(body, "    PREPAREMARKS1(n);\n    PREPAREMARKS2(n);\n",
                        "    PREPAREMARKS1(n);\n    PREPAREMARKS2(n);\n    vm1 = vmark1; vm2 = vmark2;\n    mv1 = vmark1_val; mv2 = vmark2_val;\n")
    for a, b in [("CELLSTART", "cst"), ("ACTIVE", "act"), ("HITCELL", "hcl"), ("HITS", "hts")]:
        body = body.replace(a, b)
    body = body.replace("RESETMARKS1;", "RESETMARKS1; mv1 = vmark1_val;").replace("RESETMARKS2;", "RESETMARKS2; mv2 = vmark2_val;")
    for k in "12":
        body = (body.replace(f"ISNOTMARKED{k}(", f"NVNOTMARKED{k}(").replace(f"ISMARKED{k}(", f"NVMARKED{k}(")
                .replace(f"MARK{k}(", f"NVMARK{k}("))
    macros = "".join(f"#define NVMARK{k}(i) (vm{k}[i] = mv{k})\n#define NVMARKED{k}(i) (vm{k}[i] == mv{k})\n"
                     f"#define NVNOTMARKED{k}(i) (vm{k}[i] != mv{k})\n" for k in "12")
    # The functions after refine_sg keep using the file's own macros.
    tail = "\n#define CELLSTART work1\n#define ACTIVE    work2\n#define HITS      work3\n#define HITCELL   work4\n"
    return text[:i] + macros + body + text[j:j + 3] + tail + text[j + 3:]


SPARSE_CANDIDATES = {"marks": sparse_marks_source}
candidate_source = bestcell_window_source


if __name__ == "__main__":
    import sys
    Path(sys.argv[3]).write_text(CANDIDATES[sys.argv[1]](Path(sys.argv[2])))
