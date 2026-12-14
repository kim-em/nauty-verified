"""Materialize experimental naugraph translation units; keep upstream sources pinned.

Each candidate is a function from the pinned naugraph.c text to the candidate text.
`candidate_source` is the candidate the guard (c_guard.py) checks by default, and
`sparse_candidate_source` the one it checks with `--sparse`.
"""
from pathlib import Path


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected exactly one occurrence of {old!r}")
    return text.replace(old, new)


def swar_source(original):
    text = _text(original)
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


def hoist_source(original, base=None):
    """window2 (or `base`), with refine's nontrivial pass reading `workset`, `bucket` and
    `workperm` through locals instead of reloading the globals."""
    text = (base or bestcell_window_source)(original)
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


def trivial_out2_source(original):
    """window2, with refine's trivial-splitter pass outlined into a static function that takes
    `hint` and `longcode` by value and returns both packed in one long: `hint` above bit 15,
    `longcode` (already reduced by MASH to 15 bits) below. No local of refine is
    address-taken."""
    text = bestcell_window_source(original)
    fn = ("static long\nrefine_trivial(set *gptr, int *lab, int *ptn, int level, int *numcells,\n"
          "               set *active, int hint, long longcode, int n)\n{\n"
          "    int c1,c2,labc1,cell1,cell2;\n\n"
          + TRIVIAL_PASS.replace("\n            ", "\n    ").replace("            for (cell1", "    for (cell1", 1)
          + "    return (long)hint * 32768 + longcode;\n}\n\n")
    text = replace_once(text, "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,",
                        fn + "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,")
    text = replace_once(text, "    int cnt,bmin,bmax,wlo,wn;\n    long longcode;\n",
                        "    int cnt,bmin,bmax,wlo,wn;\n    long longcode,packed;\n")
    i = text.index("            gptr = GRAPHROW(g,lab[split1],M);\n")
    j = i + len("            gptr = GRAPHROW(g,lab[split1],M);\n")
    if text[j:j + len(TRIVIAL_PASS)] != TRIVIAL_PASS:
        raise ValueError("trivial pass not found")
    text = (text[:j] + "            packed = refine_trivial(gptr,lab,ptn,level,numcells,active,hint,longcode,n);\n"
            "            hint = packed / 32768;\n            longcode = packed % 32768;\n"
            + text[j + len(TRIVIAL_PASS):])
    return text


def trivial_out3_source(original, place="before"):
    """window2, with refine's trivial-splitter pass outlined into a static function. The callee
    gets refine's own argument and state temporaries (so the pass's body, including the
    `gptr` computation, is the same statement as in refine) and returns `hint` and
    `longcode` packed in one long: `hint` above bit 15, `longcode` (below 2^15 after the
    preceding MASH) below. No local of refine is address-taken."""
    text = bestcell_window_source(original)
    pass_body = "            gptr = GRAPHROW(g,lab[split1],M);\n" + TRIVIAL_PASS
    body = pass_body.replace("\n            ", "\n    ").replace("            gptr", "    gptr", 1)
    fn = ("static long\nrefine_trivial(graph *g, int *lab, int *ptn, int level, int *numcells,\n"
          "       int *count, set *active, int *code, int m, int n, int split1,\n"
          "       long longcode, int hint, int maxpos)\n{\n"
          "    int c1,c2,labc1,cell1,cell2;\n    set *gptr;\n\n"
          + body + "    return (long)hint * 32768 + longcode;\n}\n\n")
    if place == "before":
        text = replace_once(text, "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,",
                            fn + "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,")
    else:
        proto = fn[:fn.index("\n{\n")] + ";\n\n"
        text = replace_once(text, "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,",
                            proto + "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,")
        if place == "after":
            text = replace_once(text, "#endif /* else case of MAXM==1 */\n",
                                "#endif /* else case of MAXM==1 */\n\n" + fn.rstrip("\n") + "\n")
        else:
            text = text.rstrip("\n") + "\n\n" + fn.rstrip("\n") + "\n"
    text = replace_once(text, "    int cnt,bmin,bmax,wlo,wn;\n    long longcode;\n",
                        "    int cnt,bmin,bmax,wlo,wn;\n    long longcode,packed;\n")
    text = replace_once(text, pass_body,
        "            packed = refine_trivial(g,lab,ptn,level,numcells,count,active,code,M,n,\n"
        "                                    split1,longcode,hint,maxpos);\n"
        "            hint = packed / 32768;\n            longcode = packed % 32768;\n")
    return text


def trivial_out3a_source(original):
    """trivout3 with `refine_trivial` defined after `refine` (forward-declared before it). The
    accepted candidate: placed before `refine`, the same code loses about 2% of cycles to
    layout."""
    return trivial_out3_source(original, "after")

NONTRIVIAL_LOOP_START = "            for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n            {\n                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n                if (cell1 == cell2) continue;\n                i = cell1;\n"
NONTRIVIAL_LOOP_END = "        }\n    }\n\n    longcode = MASH(longcode,*numcells);\n"

CELLS_STRUCT = """/* The state of refine's nontrivial-splitter cell loop (refine_cells). workset, bucket and
   workperm are naugraph.c's own work arrays, which refine_cells reads through the statics. */
struct nv_cells
{
    graph *g;
    int *lab,*ptn,*numcells,*count;
    set *active,*workset;
    int *bucket,*workperm;
    int level,m,n,wlo,wn;
    int hint,maxpos;
    long longcode;
};

static void refine_cells(struct nv_cells *a);

"""


def cells_out_source(original, struct_place="local", base=None):
    """trivout3a, with refine's nontrivial-splitter cell loop (after the splitter set and its
    word window are built) outlined into static void refine_cells(struct nv_cells *a). The
    callee loads the fields into locals with refine's names, runs the loop unchanged, and
    stores longcode, hint and maxpos back. struct_place: "local" (a struct in refine's
    frame) or "global" (a static struct)."""
    text = (base or trivial_out3a_source)(original)
    a = text.index(NONTRIVIAL_LOOP_START)
    b = text.index(NONTRIVIAL_LOOP_END, a)
    loop = text[a:b]
    if text.find(NONTRIVIAL_LOOP_START, b) >= 0 and text.index(NONTRIVIAL_LOOP_START, b) < text.index("#endif /* else case of MAXM==1 */"):
        raise ValueError("second nontrivial loop before the end of refine")
    body = loop.replace("\n            ", "\n    ").replace("            for (cell1", "    for (cell1", 1)
    fn = ("static void\nrefine_cells(struct nv_cells *a)\n{\n"
          "    graph *g;\n    int *lab,*ptn,*numcells,*count;\n    set *active;\n"
          "    int level,m,n,wlo,wn,hint,maxpos,maxcell;\n    long longcode;\n"
          "    int i,c1,c2,cell1,cell2,cnt,bmin,bmax;\n    setword x;\n    set *set1,*set2;\n\n"
          "    g = a->g; lab = a->lab; ptn = a->ptn; numcells = a->numcells; count = a->count;\n"
          "    active = a->active; level = a->level; m = a->m; n = a->n; wlo = a->wlo; wn = a->wn;\n"
          "    hint = a->hint; maxpos = a->maxpos; longcode = a->longcode;\n\n"
          + body +
          "    a->longcode = longcode; a->hint = hint; a->maxpos = maxpos;\n}\n")
    ref = "a." if struct_place == "local" else "nv_cells_arg."
    call = (f"            {ref}g = g; {ref}lab = lab; {ref}ptn = ptn; {ref}numcells = numcells;\n"
            f"            {ref}count = count; {ref}active = active; {ref}workset = workset;\n"
            f"            {ref}bucket = bucket; {ref}workperm = workperm; {ref}level = level;\n"
            f"            {ref}m = M; {ref}n = n; {ref}wlo = wlo; {ref}wn = wn; {ref}hint = hint;\n"
            f"            {ref}maxpos = maxpos; {ref}longcode = longcode;\n"
            f"            refine_cells(&{ref[:-1]});\n"
            f"            longcode = {ref}longcode; hint = {ref}hint; maxpos = {ref}maxpos;\n")
    text = text[:a] + call + text[b:]
    if struct_place == "local":
        text = replace_once(text, "    long longcode,packed;\n    set *gptr;\n", "    long longcode,packed;\n    set *gptr;\n    struct nv_cells a;\n")
        decl = CELLS_STRUCT
    else:
        decl = CELLS_STRUCT + "static struct nv_cells nv_cells_arg;\n\n"
    k = text.find("static long\nrefine_trivial(graph *g")  # the forward declaration
    if k < 0:
        k = text.index("void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,")
    text = text[:k] + decl + text[k:]
    text = replace_once(text, "#endif /* else case of MAXM==1 */\n",
                        "#endif /* else case of MAXM==1 */\n\n" + fn.rstrip("\n") + "\n")
    return text



ISAUTOM_LOOP = """        while ((pos = nextelement(pg,M,pos)) >= 0)
        {
            posp = perm[pos];
            if (!ISELEMENT(pgp,posp)) return FALSE;
        }
"""


def isautom_words_source(original, base=None):
    """trivout3a, with isautom walking each row's setwords itself (TAKEBIT) instead of calling
    nextelement once per element."""
    text = (base or trivial_out3a_source)(original)
    text = replace_once(text, "    set *pgp;\n    int posp,i;\n",
                        "    set *pgp;\n    int posp,i;\n    int w,b;\n    setword setwd;\n")
    return replace_once(text, ISAUTOM_LOOP, """        if (pos < 0)
        {
            w = 0;
            setwd = pg[0];
        }
        else
        {
            w = SETWD(pos);
            setwd = pg[w] & BITMASK(SETBT(pos));
        }
        for (;;)
        {
            while (setwd)
            {
                TAKEBIT(b,setwd);
                posp = perm[TIMESWORDSIZE(w) + b];
                if (!ISELEMENT(pgp,posp)) return FALSE;
            }
            if (++w == M) break;
            setwd = pg[w];
        }
""")


def isautom_words2_source(original):
    """isautomw without the leftbit table: the first element of a setword by binary search on
    shifts, and the element cleared with BITMASK, so isautom references no new global (a
    FIRSTBITNZ would add naugraph's own static copy of leftbit and renumber the blocks)."""
    text = isautom_words_source(original)
    text = replace_once(text, "    int w,b;\n    setword setwd;\n", "    int w,b;\n    setword setwd,x;\n")
    return replace_once(text, """                TAKEBIT(b,setwd);
""", """                x = setwd;
                b = 0;
                if ((x & 0xFFFFFFFF00000000UL) == 0) { b = 32; x <<= 32; }
                if ((x & 0xFFFF000000000000UL) == 0) { b += 16; x <<= 16; }
                if ((x & 0xFF00000000000000UL) == 0) { b += 8; x <<= 8; }
                if ((x & 0xF000000000000000UL) == 0) { b += 4; x <<= 4; }
                if ((x & 0xC000000000000000UL) == 0) { b += 2; x <<= 2; }
                if ((x & 0x8000000000000000UL) == 0) b += 1;
                setwd &= BITMASK(b);
""")


CANDIDATES = {"swar": swar_source, "window": window_source, "window2": bestcell_window_source,
              "hoist": hoist_source, "trivout": trivial_out_source, "bcexit": bestcell_exit_source,
              "trivout2": trivial_out2_source, "trivout3": trivial_out3_source,
              "trivout3a": trivial_out3a_source,
              "isautomw": isautom_words_source,
              "isautomw2": isautom_words2_source,
              "trivout3e": lambda o: trivial_out3_source(o, "end"),
              "cellsout": cells_out_source, "cellsoutg": lambda o: cells_out_source(o, "global"),
              "cellsonlyg": lambda o: cells_out_source(o, "global", bestcell_window_source)}


def _text(original):
    return original if isinstance(original, str) else original.read_text()


def sparse_marks_source(original):
    """nausparse.c: refine_sg reads its work arrays and mark arrays through locals,
    and the current mark values through locals refreshed after each reset."""
    text = _text(original)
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


def sparse_hitlist_source(original):
    """nausparse.c: bestcell_sg's second pass over each cell's edges visits only the distinct
    non-trivial cells the first pass hit, recorded in a list (`stack`) kept in HITS's unused
    upper half (at most nnt <= n/2 cells are ever hit). The new locals reuse names nausparse.c
    already has (`stack`, `hitcells`, `h`), so the identifier table, and with it the global
    block numbering, stays stock's."""
    text = original.read_text()
    i, j = _region(text, "bestcell_sg(graph *g, int *lab", "\n}\n")
    body = text[i:j]
    body = replace_once(body, "    int *work1b;\n", "    int *work1b,*stack;\n    int hitcells,h;\n")
    body = replace_once(body, "    work1b = work1 + (n/2);\n", "    work1b = work1 + (n/2);\n    stack = work3 + (n/2);\n")
    body = replace_once(body, """        for (j = 0; j < di; ++j)
        {
            k = NNTCELL[e[vi+j]];
            if (k != n) ++HITS[k];
        }
        for (j = 0; j < di; ++j)
        {
            k = NNTCELL[e[vi+j]];
            if (k != n)
            {
                if (HITS[k] > 0 && HITS[k] < SIZE[k]) ++COUNT[i];
                HITS[k] = 0;
            }
        }
""", """        hitcells = 0;
        for (j = 0; j < di; ++j)
        {
            k = NNTCELL[e[vi+j]];
            if (k != n)
            {
                if (HITS[k] == 0) stack[hitcells++] = k;
                ++HITS[k];
            }
        }
        for (h = 0; h < hitcells; ++h)
        {
            k = stack[h];
            if (HITS[k] < SIZE[k]) ++COUNT[i];
            HITS[k] = 0;
        }
""")
    return text[:i] + body + text[j:]


SG_HITS_LOOP = """            RESETMARKS1;
            hitcells = 0;
            do
            {
                vi = v[lab[isplit]];
                di = d[lab[isplit]];
                for (ii = 0; ii < di; ++ii)
                {
                    j = e[vi+ii];
                    k = CELLSTART[j];
                    if (k != n)
                    {
                        if (ISNOTMARKED1(k))
                        {
                            MARK1(k);
                            HITCELL[hitcells++] = k;
                            do
                            {
                                HITS[lab[k]] = 0;
                            } while (ptn[k++] > level);
                        }
                        ++HITS[j];
                    }
                }
            } while (ptn[isplit++] > level);
"""


def sparse_hits_out_source(original, hoist=False, pointer=False, names=False):
    """hitlist, with refine_sg's non-trivial-splitter hit loop outlined into
    `static int refine_sg_hits(...)` (defined after refine_sg), returning `hitcells`. With
    `hoist`, the callee reads the work and mark arrays and the mark value through locals; with
    `pointer`, it walks each row with a pointer (`pointer="count"`: and counts the degree down,
    so no pointer comparison). `names`: the locals reuse spellings nausparse.c already has."""
    text = sparse_hitlist_source(original)
    body = SG_HITS_LOOP.replace("\n            ", "\n    ").replace("            RESETMARKS1", "    RESETMARKS1", 1)
    decl = "    int j,k,hitcells,di;\n    size_t vi,ii;\n"
    if hoist:
        decl += "    int *cst,*hts,*hcl;\n    short *vm,mv;\n"
        body = body.replace("    hitcells = 0;\n",
                            "    hitcells = 0;\n    cst = CELLSTART; hts = HITS; hcl = HITCELL;\n"
                            "    vm = vmark1; mv = vmark1_val;\n", 1)
        body = (body.replace("CELLSTART[", "cst[").replace("HITCELL[", "hcl[").replace("HITS[", "hts[")
                .replace("ISNOTMARKED1(k)", "vm[k] != mv").replace("MARK1(k);", "vm[k] = mv;"))
    if pointer == "count":
        decl = decl.replace("    size_t vi,ii;\n", "") + "    int *ep;\n"
        body = replace_once(body, """        vi = v[lab[isplit]];
        di = d[lab[isplit]];
        for (ii = 0; ii < di; ++ii)
        {
            j = e[vi+ii];
""", """        ep = e + v[lab[isplit]];
        for (di = d[lab[isplit]]; di > 0; --di)
        {
            j = *ep;
            ++ep;
""")
    elif pointer:
        decl += "    int *ep,*eend;\n"
        body = replace_once(body, """        vi = v[lab[isplit]];
        di = d[lab[isplit]];
        for (ii = 0; ii < di; ++ii)
        {
            j = e[vi+ii];
""", """        ep = e + v[lab[isplit]];
        eend = ep + d[lab[isplit]];
        for (; ep < eend; ++ep)
        {
            j = *ep;
""")
    if names:
        import re
        for a, b in [("cst", "cd"), ("hts", "wt"), ("hcl", "cls"), ("vm", "sh"), ("mv", "s"), ("ep", "ei")]:
            decl = re.sub(rf"\b{a}\b", b, decl)
            body = re.sub(rf"\b{a}\b", b, body)
    sig = "static int\nrefine_sg_hits(int *lab, int *ptn, int level, int n, size_t *v, int *d, int *e, int isplit)"
    fn = sig + "\n{\n" + decl + "\n" + body + "    return hitcells;\n}\n"
    text = replace_once(text, "void\nrefine_sg(graph *g, int *lab", sig + ";\n\nvoid\nrefine_sg(graph *g, int *lab")
    text = replace_once(text, SG_HITS_LOOP, "            hitcells = refine_sg_hits(lab,ptn,level,n,v,d,e,isplit);\n")
    i, j = _region(text, "void\nrefine_sg(graph *g, int *lab", "\n}\n")
    return text[:j + 3] + "\n" + fn + text[j + 3:]


SG_TRIV_LOOP = """            RESETMARKS1;
            RESETMARKS2;
            hitcells = 0;
            splitv = lab[isplit];
            vi = v[splitv];
            di = d[splitv];
            for (ii = 0; ii < di; ++ii)
            {
                j = e[vi+ii];
                MARK2(j);
                k = CELLSTART[j];
                if (k != n && ISNOTMARKED1(k))
                {
                    MARK1(k);
                    HITCELL[hitcells++] = k;
                }
            }
"""

SG_TRIV_FN = """static int
refine_sg_trivhits(int *lab, int n, size_t *v, int *d, int *e, int isplit)
{
    int j,k,hitcells,splitv;
    int *cst,*hcl,*ep,*eend;
    short *vm1,*vm2,mv1,mv2;

    RESETMARKS1;
    RESETMARKS2;
    hitcells = 0;
    cst = CELLSTART; hcl = HITCELL;
    vm1 = vmark1; mv1 = vmark1_val; vm2 = vmark2; mv2 = vmark2_val;
    splitv = lab[isplit];
    ep = e + v[splitv];
    eend = ep + d[splitv];
    for (; ep < eend; ++ep)
    {
        j = *ep;
        vm2[j] = mv2;
        k = cst[j];
        if (k != n)
        {
            if (vm1[k] != mv1)
            {
                vm1[k] = mv1;
                hcl[hitcells++] = k;
            }
        }
    }
    return hitcells;
}
"""

SG_START_LOOP = """    for (i = 0; i < n; )
    {
     /* Just here, i is a cell starting position */
        if (ptn[i] <= level)
        {
            CELLSTART[lab[i]] = n;
            ++i;
        }
        else
        {
            j = i;
            do
            {
                CELLSTART[lab[i]] = j;
            } while (ptn[i++] > level);
        }
    }
"""

SG_START_FN = """static void
refine_sg_starts(int *lab, int *ptn, int level, int n)
{
    int i,j;
    int *cst;

    cst = CELLSTART;
    for (i = 0; i < n; )
    {
        if (ptn[i] <= level)
        {
            cst[lab[i]] = n;
            ++i;
        }
        else
        {
            j = i;
            do
            {
                cst[lab[i]] = j;
            } while (ptn[i++] > level);
        }
    }
}
"""


def _add_after_refine_sg(text, sig, fn):
    text = replace_once(text, "void\nrefine_sg(graph *g, int *lab", sig + ";\n\nvoid\nrefine_sg(graph *g, int *lab")
    i, j = _region(text, "void\nrefine_sg(graph *g, int *lab", "\n}\n")
    return text[:j + 3] + "\n" + fn + text[j + 3:]


def sparse_triv_out_source(original, base=None):
    text = (base or sparse_hitlist_source)(original)
    text = replace_once(text, SG_TRIV_LOOP, "            hitcells = refine_sg_trivhits(lab,n,v,d,e,isplit);\n")
    return _add_after_refine_sg(text, SG_TRIV_FN[:SG_TRIV_FN.index("\n{")], SG_TRIV_FN)


def sparse_starts_out_source(original, base=None):
    text = (base or sparse_hitlist_source)(original)
    text = replace_once(text, SG_START_LOOP, "    refine_sg_starts(lab,ptn,level,n);\n")
    return _add_after_refine_sg(text, SG_START_FN[:SG_START_FN.index("\n{")], SG_START_FN)



SG_HITS_FN = """static int
refine_sg_hits(int *lab, int *ptn, int level, int n, size_t *v, int *d, int *e, int isplit)
{
    int j,k,hitcells,di;
    int *cst,*hts,*hcl,*ep;
    short *vm,mv;

    hitcells = 0;
    cst = CELLSTART; hts = HITS; hcl = HITCELL;
    vm = vmark1; mv = vmark1_val;
    do
    {
        ep = e + v[lab[isplit]];
        for (di = d[lab[isplit]]; di > 0; --di)
        {
            j = *ep;
            ++ep;
            k = cst[j];
            if (k != n)
            {
                if (vm[k] != mv)
                {
                    vm[k] = mv;
                    hcl[hitcells++] = k;
                    do
                    {
                        hts[lab[k]] = 0;
                    } while (ptn[k++] > level);
                }
                ++hts[j];
            }
        }
    } while (ptn[isplit++] > level);
    return hitcells;
}
"""

SG_TRIVHITS_FN = """static int
refine_sg_trivhits(int *lab, int n, size_t *v, int *d, int *e, int isplit)
{
    int j,k,hitcells,di,splitv;
    int *cst,*hcl,*ep;
    short *vm1,*vm2,mv1,mv2;

    hitcells = 0;
    cst = CELLSTART; hcl = HITCELL;
    vm1 = vmark1; mv1 = vmark1_val; vm2 = vmark2; mv2 = vmark2_val;
    splitv = lab[isplit];
    ep = e + v[splitv];
    for (di = d[splitv]; di > 0; --di)
    {
        j = *ep;
        ++ep;
        vm2[j] = mv2;
        k = cst[j];
        if (k != n)
        {
            if (vm1[k] != mv1)
            {
                vm1[k] = mv1;
                hcl[hitcells++] = k;
            }
        }
    }
    return hitcells;
}
"""


def sparse_loops_out_source(original, hits=True, triv=True):
    """hitlist, with refine_sg's two neighbour loops outlined (the marks are reset in
    refine_sg): the non-trivial splitter's hit loop into `refine_sg_hits` and the trivial
    splitter's into `refine_sg_trivhits`. Both read the work and mark arrays and the mark
    values through locals and walk each row with a pointer, counting the degree down."""
    text = sparse_hitlist_source(original)
    if triv:
        text = replace_once(text, SG_TRIV_LOOP, """            RESETMARKS1;
            RESETMARKS2;
            hitcells = refine_sg_trivhits(lab,n,v,d,e,isplit);
""")
        text = _add_after_refine_sg(text, SG_TRIVHITS_FN[:SG_TRIVHITS_FN.index("\n{")], SG_TRIVHITS_FN)
    if hits:
        text = replace_once(text, SG_HITS_LOOP, """            RESETMARKS1;
            hitcells = refine_sg_hits(lab,ptn,level,n,v,d,e,isplit);
""")
        text = _add_after_refine_sg(text, SG_HITS_FN[:SG_HITS_FN.index("\n{")], SG_HITS_FN)
    return text


BC_LOOP = """        hitcells = 0;
        for (j = 0; j < di; ++j)
        {
            k = NNTCELL[e[vi+j]];
            if (k != n)
            {
                if (HITS[k] == 0) stack[hitcells++] = k;
                ++HITS[k];
            }
        }
        for (h = 0; h < hitcells; ++h)
        {
            k = stack[h];
            if (HITS[k] < SIZE[k]) ++COUNT[i];
            HITS[k] = 0;
        }
"""

BC_COUNT_FN = """static int
bestcell_sg_count(int *e, size_t vi, int di, int n, int *nn, int *hts, int *stack, int *sz)
{
    int k,hitcells,h,cnt;
    int *ep;

    hitcells = 0;
    ep = e + vi;
    for (; di > 0; --di)
    {
        k = nn[*ep];
        ++ep;
        if (k != n)
        {
            if (hts[k] == 0) stack[hitcells++] = k;
            ++hts[k];
        }
    }
    cnt = 0;
    for (h = 0; h < hitcells; ++h)
    {
        k = stack[h];
        if (hts[k] < sz[k]) ++cnt;
        hts[k] = 0;
    }
    return cnt;
}
"""


def _add_after_bestcell_sg(text, sig, fn):
    text = replace_once(text, "static int\nbestcell_sg(graph *g, int *lab",
                        sig + ";\n\nstatic int\nbestcell_sg(graph *g, int *lab")
    i, j = _region(text, "static int\nbestcell_sg(graph *g, int *lab", "\n}\n")
    return text[:j + 3] + "\n" + fn + text[j + 3:]


def sparse_bc_out_source(original, base=None):
    """loopsout, with bestcell_sg's per-cell hit count outlined into `bestcell_sg_count`,
    which reads the arrays through its parameters and walks the row with a pointer. Its
    parameters and locals reuse names nausparse.c already has, so only the function's own
    name is a new identifier."""
    text = (base or sparse_loops_out_source)(original)
    text = replace_once(text, BC_LOOP,
                        "        COUNT[i] = bestcell_sg_count(e,vi,di,n,NNTCELL,HITS,stack,SIZE);\n")
    return _add_after_bestcell_sg(text, BC_COUNT_FN[:BC_COUNT_FN.index("\n{")], BC_COUNT_FN)


SORT_SMALL_FN = """
static void
sortints_small(int *x, int n)
{
    int i,j,t;

    if (n >= 11)
    {
        sortints(x,n);
        return;
    }
    for (i = 1; i < n; ++i)
    {
        t = x[i];
        for (j = i; x[j-1] > t; )
        {
            x[j] = x[j-1];
            if (--j == 0) break;
        }
        x[j] = t;
    }
}
"""


def sparse_sort_small_source(original, base=None):
    """loopsout, with refine_sg's two `sortints(HITCELL,hitcells)` calls going through
    `sortints_small`, which insertion-sorts short arrays itself (sortints' own cutoff, 11)
    and leaves longer ones to sortints."""
    text = (base or sparse_loops_out_source)(original)
    inst = '#define SORT_NAME sortints\n#define SORT_TYPE1 int\n#include "sorttemplates.c"\n'
    text = replace_once(text, inst, inst + SORT_SMALL_FN)
    call = "if (hitcells > 1) sortints(HITCELL,hitcells);"
    if text.count(call) != 2:
        raise ValueError("expected refine_sg's two HITCELL sorts")
    return text.replace(call, "if (hitcells > 1) sortints_small(HITCELL,hitcells);")


SPARSE_CANDIDATES = {"marks": sparse_marks_source, "hitlist": sparse_hitlist_source,
                     "hlmarks": lambda o: sparse_marks_source(sparse_hitlist_source(o)),
                     "hitsout": sparse_hits_out_source,
                     "hitsouth": lambda o: sparse_hits_out_source(o, hoist=True),
                     "hitsoutp": lambda o: sparse_hits_out_source(o, hoist=True, pointer=True),
                     "hitsoutc": lambda o: sparse_hits_out_source(o, hoist=True, pointer="count", names=True),
                     "trivout": sparse_triv_out_source,
                     "startsout": sparse_starts_out_source,
                     "sgout2": lambda o: sparse_triv_out_source(
                         o, base=lambda q: sparse_hits_out_source(q, hoist=True, pointer=True)),
                     "loopsout": sparse_loops_out_source,
                     "bcout": sparse_bc_out_source,
                     "sortsmall": sparse_sort_small_source,
                     "hitsout2": lambda o: sparse_loops_out_source(o, triv=False),
                     "trivout2": lambda o: sparse_loops_out_source(o, hits=False),
                     "sgout3": lambda o: sparse_starts_out_source(o, base=lambda p: sparse_triv_out_source(
                         p, base=lambda q: sparse_hits_out_source(q, hoist=True, pointer=True)))}
SG_CS_LOOP = """    for (i = 0; i < n; )
    {
     /* Just here, i is a cell starting position */
        if (ptn[i] <= level)
        {
            CELLSTART[lab[i]] = n;
            ++i;
        }
        else
        {
            j = i;
            do
            {
                CELLSTART[lab[i]] = j;
            } while (ptn[i++] > level);
        }
    }
"""

SG_CS_FN = """static void
refine_sg_cellstart(int *lab, int *ptn, int level, int n, int *cs)
{
    int i,j;

    for (i = 0; i < n; )
    {
        if (ptn[i] <= level)
        {
            cs[lab[i]] = n;
            ++i;
        }
        else
        {
            j = i;
            do
            {
                cs[lab[i]] = j;
            } while (ptn[i++] > level);
        }
    }
}
"""


def sparse_cs_out_source(original, base=None):
    """loopsout, with refine_sg's CELLSTART set-up loop outlined into `refine_sg_cellstart`."""
    text = (base or sparse_loops_out_source)(original)
    text = replace_once(text, SG_CS_LOOP, "    refine_sg_cellstart(lab,ptn,level,n,CELLSTART);\n")
    return _add_after_refine_sg(text, SG_CS_FN[:SG_CS_FN.index("\n{")], SG_CS_FN)


SG_TSPLIT_LOOP = """                k = 0;
                do
                {
                    lj = lab[j];
                    if (ISMARKED2(lj))
                        HITS[k++] = lj;
                    else
                        lab[v2++] = lj;
                } while (ptn[j++] > level);

                longcode = MASH(longcode,k);
                v3 = v2;
                while (--k >= 0)
                {
                    j = HITS[k];
                    CELLSTART[j] = v2;
                    lab[v3++] = j;
                }
"""

SG_TSPLIT_FN = """static int refine_sg_tk;

static int
refine_sg_tsplit(int *lab, int *ptn, int level, int v1)
{
    int j,k,lj,v2,v3;
    int *cst,*hts;
    short *vm2,mv2;

    cst = CELLSTART; hts = HITS; vm2 = vmark2; mv2 = vmark2_val;
    j = v2 = v1;
    k = 0;
    do
    {
        lj = lab[j];
        if (vm2[lj] == mv2)
            hts[k++] = lj;
        else
            lab[v2++] = lj;
    } while (ptn[j++] > level);
    refine_sg_tk = k;
    v3 = v2;
    while (--k >= 0)
    {
        j = hts[k];
        cst[j] = v2;
        lab[v3++] = j;
    }
    return v2;
}
"""


def sparse_tsplit_out_source(original, base=None):
    """loopsout, with the trivial splitter's per-cell division outlined (exploratory: the
    marked count comes back through a static)."""
    text = (base or sparse_loops_out_source)(original)
    text = replace_once(text, SG_TSPLIT_LOOP, """                v2 = refine_sg_tsplit(lab,ptn,level,v1);
                k = refine_sg_tk;
                longcode = MASH(longcode,k);
                v3 = v2 + k;
""")
    sig = "static int refine_sg_tk;\n\nstatic int\nrefine_sg_tsplit(int *lab, int *ptn, int level, int v1)"
    text = replace_once(text, "void\nrefine_sg(graph *g, int *lab", sig + ";\n\nvoid\nrefine_sg(graph *g, int *lab")
    i, j = _region(text, "void\nrefine_sg(graph *g, int *lab", "\n}\n")
    return text[:j + 3] + "\n" + SG_TSPLIT_FN.replace("static int refine_sg_tk;\n\n", "") + text[j + 3:]


SG_NT_LOOP = """                v1 = HITCELL[i];
                w1 = HITS[lab[v1]];
                longcode = MASH(longcode,v1);

                v2 = v1+1;
                while (ptn[v2-1] > level && HITS[lab[v2]] == w1) ++v2;

                if (ptn[v2-1] <= level) continue;
                w2 = NAUTY_INFINITY;
                v3 = j = v2;
    
                do
                {
                    lj = lab[j];
                    w3 = HITS[lj];
                    if (w3 == w1)
                    {
                        lab[j] = lab[v3];
                        lab[v3] = lab[v2];
                        lab[v2] = lj;
                        ++v2;
                        ++v3;
                    }
                    else if (w3 == w2)
                    {
                        lab[j] = lab[v3];
                        lab[v3] = lj;
                        ++v3;
                    }
                    else if (w3 < w1)
                    {
                        lab[j] = lab[v2];
                        lab[v2] = lab[v1];
                        lab[v1] = lj;
                        v3 = v2 + 1;
                        v2 = v1 + 1;
                        w2 = w1;
                        w1 = w3;
                    }
                    else if (w3 < w2)
                    {
                        lab[j] = lab[v2];
                        lab[v2] = lj;
                        v3 = v2 + 1;
                        w2 = w3;
                    }
                } while (ptn[j++] > level);
"""

SG_NT_FN = """static int refine_sg_nt[3];

static int
refine_sg_split(int *lab, int *ptn, int level, int v1)
{
    int j,lj,v2,v3,w1,w2,w3;
    int *hts;

    hts = HITS;
    w1 = hts[lab[v1]];
    v2 = v1+1;
    while (ptn[v2-1] > level && hts[lab[v2]] == w1) ++v2;
    if (ptn[v2-1] <= level) return -1;
    w2 = NAUTY_INFINITY;
    v3 = j = v2;
    do
    {
        lj = lab[j];
        w3 = hts[lj];
        if (w3 == w1)
        {
            lab[j] = lab[v3];
            lab[v3] = lab[v2];
            lab[v2] = lj;
            ++v2;
            ++v3;
        }
        else if (w3 == w2)
        {
            lab[j] = lab[v3];
            lab[v3] = lj;
            ++v3;
        }
        else if (w3 < w1)
        {
            lab[j] = lab[v2];
            lab[v2] = lab[v1];
            lab[v1] = lj;
            v3 = v2 + 1;
            v2 = v1 + 1;
            w2 = w1;
            w1 = w3;
        }
        else if (w3 < w2)
        {
            lab[j] = lab[v2];
            lab[v2] = lj;
            v3 = v2 + 1;
            w2 = w3;
        }
    } while (ptn[j++] > level);
    refine_sg_nt[0] = w1;
    refine_sg_nt[1] = v2;
    refine_sg_nt[2] = v3;
    return j;
}
"""


def sparse_nt_out_source(original, base=None):
    """loopsout, with the non-trivial splitter's per-cell three-way division outlined
    (exploratory: w1, v2, v3 come back through a static array)."""
    text = (base or sparse_loops_out_source)(original)
    text = replace_once(text, SG_NT_LOOP, """                v1 = HITCELL[i];
                longcode = MASH(longcode,v1);
                j = refine_sg_split(lab,ptn,level,v1);
                if (j < 0) continue;
                w1 = refine_sg_nt[0];
                v2 = refine_sg_nt[1];
                v3 = refine_sg_nt[2];
""")
    sig = "static int refine_sg_nt[3];\n\nstatic int\nrefine_sg_split(int *lab, int *ptn, int level, int v1)"
    text = replace_once(text, "void\nrefine_sg(graph *g, int *lab", sig + ";\n\nvoid\nrefine_sg(graph *g, int *lab")
    i, j = _region(text, "void\nrefine_sg(graph *g, int *lab", "\n}\n")
    return text[:j + 3] + "\n" + SG_NT_FN.replace("static int refine_sg_nt[3];\n\n", "") + text[j + 3:]


SPARSE_CANDIDATES.update({
    "csout": sparse_cs_out_source,
    "tsplitout": sparse_tsplit_out_source,
    "ntout": sparse_nt_out_source,
    "ctnout": lambda o: sparse_nt_out_source(o, base=lambda p: sparse_tsplit_out_source(
        p, base=sparse_cs_out_source)),
})


SG_RUN_OLD = """                v2 = v1+1;
                while (ptn[v2-1] > level && HITS[lab[v2]] == w1) ++v2;
"""

SG_RUN_FN = """static int
refine_sg_run(int *lab, int *ptn, int level, int *hts, int v2, int w1)
{
    while (ptn[v2-1] > level && hts[lab[v2]] == w1) ++v2;
    return v2;
}
"""


def sparse_run_out_source(original, base=None):
    """loopsout, with the nontrivial splitter's scan over a cell's first fragment outlined
    into `refine_sg_run`."""
    text = (base or sparse_loops_out_source)(original)
    text = replace_once(text, SG_RUN_OLD,
                        "                v2 = refine_sg_run(lab,ptn,level,HITS,v1+1,w1);\n")
    return _add_after_refine_sg(text, SG_RUN_FN[:SG_RUN_FN.index("\n{")], SG_RUN_FN)


def sparse_run_brk_source(original, base=None):
    """loopsout, with the nontrivial splitter's first-fragment scan written without `&&`."""
    text = (base or sparse_loops_out_source)(original)
    return replace_once(text, SG_RUN_OLD, """                v2 = v1+1;
                while (ptn[v2-1] > level)
                {
                    if (HITS[lab[v2]] != w1) break;
                    ++v2;
                }
""")


SPARSE_CANDIDATES.update({"runout": sparse_run_out_source, "runbrk": sparse_run_brk_source})


SORTINTS_INST = '#define SORT_OF_SORT 1\n#define SORT_NAME sortints\n#define SORT_TYPE1 int\n#include "sorttemplates.c"\n'

SHELL_KNUTH_FN = """static void
sortints(int *x, int n)
{
    int i,j,h,v;

    h = 1;
    while (h < n / 3) h = 3 * h + 1;
    for (; h > 0; h = h / 3)
    {
        for (i = h; i < n; ++i)
        {
            v = x[i];
            for (j = i; j >= h && x[j-h] > v; j -= h)
                x[j] = x[j-h];
            x[j] = v;
        }
    }
}
"""

SHELL_CIURA_FN = """static void
sortints(int *x, int n)
{
    int i,j,h,v;

    if (n > 1750) { h = 1; while (h < n / 3) h = 3 * h + 1; }
    else if (n > 701) h = 701;
    else if (n > 301) h = 301;
    else if (n > 132) h = 132;
    else if (n > 57) h = 57;
    else if (n > 23) h = 23;
    else if (n > 10) h = 10;
    else if (n > 4) h = 4;
    else h = 1;
    for (;;)
    {
        for (i = h; i < n; ++i)
        {
            v = x[i];
            for (j = i; j >= h && x[j-h] > v; j -= h)
                x[j] = x[j-h];
            x[j] = v;
        }
        if (h == 1) break;
        if (h > 701) h = h / 3;
        else if (h == 701) h = 301;
        else if (h == 301) h = 132;
        else if (h == 132) h = 57;
        else if (h == 57) h = 23;
        else if (h == 23) h = 10;
        else if (h == 10) h = 4;
        else h = 1;
    }
}
"""

INS_FN = """static void
sortints(int *x, int n)
{
    int i,j,v;

    for (i = 1; i < n; ++i)
    {
        v = x[i];
        for (j = i; j > 0 && x[j-1] > v; --j)
            x[j] = x[j-1];
        x[j] = v;
    }
}
"""


def sparse_sortints_source(fn, base=None):
    def f(original):
        text = (base or sparse_loops_out_source)(original)
        return replace_once(text, SORTINTS_INST, fn)
    return f


SPARSE_CANDIDATES.update({"shellk": sparse_sortints_source(SHELL_KNUTH_FN),
                          "shellc": sparse_sortints_source(SHELL_CIURA_FN),
                          "insall": sparse_sortints_source(INS_FN)})


def _sortints_template():
    t = (Path(__file__).resolve().parents[2] / "c/nauty-2.9.3/sorttemplates.c").read_text()
    i = t.index("#if SORT_OF_SORT == 1\n") + len("#if SORT_OF_SORT == 1\n")
    j = t.index("#endif", i)
    body = t[i:j]
    body = body.replace("SORT_FUNCTYPE\nSORT_NAME(SORT_TYPE1 *x, int n)", "static void\nsortints(int *x, int n)")
    return body.replace("SORT_TYPE1", "int")


QS_PART_OLD = """            while (xb <= xc && *xb <= v)
            {
                if (*xb == v)
                {
                    *xb = *xa; *xa = v; ++xa;
                }
                ++xb;
            }
            while (xc >= xb && *xc >= v)
            {
                if (*xc == v)
                {
                    *xc = *xd; *xd = v; --xd;
                }
                --xc;
            }
"""

QS_PART_NEW = """            while (xb <= xc)
            {
                if (*xb > v) break;
                if (*xb == v)
                {
                    *xb = *xa; *xa = v; ++xa;
                }
                ++xb;
            }
            while (xc >= xb)
            {
                if (*xc < v) break;
                if (*xc == v)
                {
                    *xc = *xd; *xd = v; --xd;
                }
                --xc;
            }
"""


def sortints_qsbrk_fn():
    return replace_once(_sortints_template(), QS_PART_OLD, QS_PART_NEW)


SPARSE_CANDIDATES.update({"qsbrk": lambda o: sparse_sortints_source(sortints_qsbrk_fn())(o)})


QS_START_OLD = """    top = 0;
    if (n > 1)
"""

QS_START_NEW = """    if (n < SORT_MINPARTITION)
    {
        for (i = 1; i < n; ++i)
        {
            tmp1 = x[i];
            for (j = i; x[j-1] > tmp1; )
            {
                x[j] = x[j-1];
                if (--j == 0) break;
            }
            x[j] = tmp1;
        }
        return;
    }

    top = 0;
    if (n > 1)
"""


SPARSE_CANDIDATES.update({
    "qsbrk2": lambda o: sparse_sortints_source(replace_once(sortints_qsbrk_fn(), QS_START_OLD, QS_START_NEW))(o),
    "qssmall": lambda o: sparse_sortints_source(replace_once(_sortints_template(), QS_START_OLD, QS_START_NEW))(o)})


def trivial_shift_source(original, base=None):
    """isautomw2, with refine_trivial testing membership by a shift of the row word instead of
    an AND with the bit table (one load fewer in its partition loop)."""
    text = (base or isautom_words2_source)(original)
    i, j = _region(text, "refine_trivial(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n, int split1,\n       long longcode, int hint, int maxpos)\n{", "\n}\n")
    body = replace_once(text[i:j], "            if (ISELEMENT(gptr,labc1))\n",
                        "            if ((gptr[SETWD(labc1)] << SETBT(labc1)) & 0x8000000000000000UL)\n")
    return text[:i] + body + text[j:]


CANDIDATES["trivshift"] = trivial_shift_source


def trivial_scan_source(original, base=None, pointer=False):
    """isautomw2, with refine_trivial's cell-end scan as a do-while (one conditional branch per
    element instead of a test and a jump); `pointer` walks ptn by pointer."""
    text = (base or isautom_words2_source)(original)
    i, j = _region(text, "refine_trivial(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n, int split1,\n       long longcode, int hint, int maxpos)\n{", "\n}\n")
    body = text[i:j]
    if pointer:
        body = replace_once(body, "    set *gptr;\n", "    set *gptr;\n    int *pp;\n")
        new = "        pp = ptn + cell1;\n        while (*pp > level) ++pp;\n        cell2 = (int)(pp - ptn);\n"
    else:
        new = "        cell2 = cell1 - 1;\n        do ++cell2; while (ptn[cell2] > level);\n"
    body = replace_once(body, "        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n", new)
    return text[:i] + body + text[j:]


CANDIDATES["trivscan"] = trivial_scan_source
CANDIDATES["trivscanp"] = lambda o: trivial_scan_source(o, pointer=True)


def cell_list_source(original, base=None):
    """EXPLORATION: refine (m > 1) keeps a linked list of the non-singleton cells in a new
    global `cnext` (cnext[n] is the head), so the trivial and nontrivial passes visit only those
    cells instead of scanning all of ptn. Built once per refine call, spliced after each split."""
    text = (base or isautom_words2_source)(original)
    text = replace_once(text, "DYNALLSTAT(int,bucket,bucket_sz);\n",
                        "DYNALLSTAT(int,bucket,bucket_sz);\nDYNALLSTAT(int,cnext,cnext_sz);\n")
    i, j = _region(text, "refine(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n)\n{", "#endif /* else case of MAXM==1 */")
    body = text[i:j]
    body = replace_once(body, "    int maxcell,maxpos,hint;\n", "    int maxcell,maxpos,hint;\n    int prev,nxt,q,r;\n")
    body = replace_once(body, '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n',
        '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n'
        '    DYNALLOC1(int,cnext,cnext_sz,n+1,"refine");\n'
        '    prev = n;\n'
        '    for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n    {\n'
        '        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n'
        '        if (cell1 != cell2) { cnext[prev] = cell1; prev = cell1; }\n    }\n'
        '    cnext[prev] = n;\n')
    body = replace_once(body,
        "            for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n            {\n                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n                if (cell1 == cell2) continue;\n",
        "            for (prev = n, cell1 = cnext[n]; cell1 < n; cell1 = nxt)\n            {\n                nxt = cnext[cell1];\n                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n")
    body = replace_once(body,
        "                    longcode = MASH(longcode,bmin+cell1);\n                    continue;\n",
        "                    longcode = MASH(longcode,bmin+cell1);\n                    prev = cell1;\n                    continue;\n")
    body = replace_once(body,
        "                    DELELEMENT(active,maxpos);\n                }\n            }\n",
        "                    DELELEMENT(active,maxpos);\n                }\n"
        "                q = prev;\n"
        "                for (c1 = cell1; c1 <= cell2; c1 = r + 1)\n                {\n"
        "                    for (r = c1; ptn[r] > level; ++r) {}\n"
        "                    if (r != c1) { cnext[q] = c1; q = c1; }\n                }\n"
        "                cnext[q] = nxt;\n                prev = q;\n            }\n")
    text = text[:i] + body + text[j:]
    i, j = _region(text, "refine_trivial(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n, int split1,\n       long longcode, int hint, int maxpos)\n{", "\n}\n")
    body = text[i:j]
    body = replace_once(body, "    set *gptr;\n", "    set *gptr;\n    int prev,nxt,q;\n")
    body = replace_once(body,
        "    for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n    {\n        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n        if (cell1 == cell2) continue;\n",
        "    for (prev = n, cell1 = cnext[n]; cell1 < n; cell1 = nxt)\n    {\n        nxt = cnext[cell1];\n        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n")
    body = replace_once(body,
        "                if (c2 == cell1) hint = cell1;\n            }\n        }\n",
        "                if (c2 == cell1) hint = cell1;\n            }\n"
        "            q = prev;\n"
        "            if (c2 > cell1) { cnext[q] = cell1; q = cell1; }\n"
        "            if (cell2 > c1) { cnext[q] = c1; q = c1; }\n"
        "            cnext[q] = nxt;\n            prev = q;\n        }\n"
        "        else prev = cell1;\n")
    return text[:i] + body + text[j:]


CANDIDATES["celllist"] = cell_list_source


def cell_list_triv_source(original, base=None, prune=True):
    """EXPLORATION: only refine's trivial pass walks a list of cells. `cnext[c]` is the next
    listed cell start after c; cell 0 is always listed and every non-singleton cell is.
    `refine_cells` rebuilds the list from ptn at refine's entry and after each nontrivial
    split; the trivial pass links in the second fragment of each split and (with `prune`)
    unlinks singleton cells it meets."""
    text = (base or isautom_words2_source)(original)
    text = replace_once(text, "DYNALLSTAT(int,bucket,bucket_sz);\n",
                        "DYNALLSTAT(int,bucket,bucket_sz);\nDYNALLSTAT(int,cnext,cnext_sz);\n")
    text = replace_once(text, "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n)\n{",
        "static void\nrefine_cells(int *ptn, int level, int n)\n{\n    int c,e,p;\n\n"
        "    p = 0;\n    for (c = 0; c < n; c = e + 1)\n    {\n"
        "        for (e = c; ptn[e] > level; ++e) {}\n"
        "        if (c != e && c != 0) { cnext[p] = c; p = c; }\n    }\n"
        "    cnext[p] = n;\n}\n\n"
        "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n)\n{")
    i, j = _region(text, "refine(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n)\n{", "#endif /* else case of MAXM==1 */")
    body = text[i:j]
    body = replace_once(body, '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n',
        '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n'
        '    DYNALLOC1(int,cnext,cnext_sz,n,"refine");\n    refine_cells(ptn,level,n);\n')
    body = replace_once(body,
        "                    DELELEMENT(active,maxpos);\n                }\n            }\n",
        "                    DELELEMENT(active,maxpos);\n                }\n            }\n"
        "            refine_cells(ptn,level,n);\n")
    text = text[:i] + body + text[j:]
    i, j = _region(text, "refine_trivial(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n, int split1,\n       long longcode, int hint, int maxpos)\n{", "\n}\n")
    body = text[i:j]
    body = replace_once(body, "    set *gptr;\n", "    set *gptr;\n    int prev,nxt;\n")
    skip = ("        if (cell1 == cell2)\n        {\n            if (cell1 != 0) cnext[prev] = nxt;\n            continue;\n        }\n"
            if prune else "        if (cell1 == cell2) continue;\n")
    body = replace_once(body,
        "    for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n    {\n        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n        if (cell1 == cell2) continue;\n",
        "    prev = 0;\n    for (cell1 = 0; cell1 < n; cell1 = nxt)\n    {\n        nxt = cnext[cell1];\n        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n" + skip)
    body = replace_once(body,
        "                if (c2 == cell1) hint = cell1;\n            }\n        }\n",
        "                if (c2 == cell1) hint = cell1;\n            }\n"
        "            cnext[cell1] = c1;\n            cnext[c1] = nxt;\n            prev = c1;\n        }\n"
        "        else prev = cell1;\n")
    return text[:i] + body + text[j:]


CANDIDATES["cltriv"] = cell_list_triv_source
CANDIDATES["cltrivnp"] = lambda o: cell_list_triv_source(o, prune=False)


def cell_list_work_source(original, base=None, prune=True):
    """EXPLORATION: `cltriv` with the list kept in refine's existing scratch array `workperm`
    (the nontrivial pass clobbers it, and the list is rebuilt after that pass anyway), read
    through a local pointer in the trivial pass. No new global or allocation."""
    text = cell_list_triv_source(original, base, prune)
    text = replace_once(text, "DYNALLSTAT(int,cnext,cnext_sz);\n", "")
    text = replace_once(text, '    DYNALLOC1(int,cnext,cnext_sz,n,"refine");\n', "")
    i, j = _region(text, "refine_cells(int *ptn, int level, int n)\n{", "\n}\n")
    text = text[:i] + text[i:j].replace("cnext[", "workperm[") + text[j:]
    i, j = _region(text, "refine_trivial(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n, int split1,\n       long longcode, int hint, int maxpos)\n{", "\n}\n")
    body = text[i:j].replace("cnext[", "cn[")
    body = replace_once(body, "    int prev,nxt;\n", "    int prev,nxt,*cn;\n")
    body = replace_once(body, "    prev = 0;\n", "    cn = workperm;\n    prev = 0;\n")
    return text[:i] + body + text[j:]


CANDIDATES["clw"] = cell_list_work_source
CANDIDATES["clwnp"] = lambda o: cell_list_work_source(o, prune=False)


def cell_list_count_source(original, base=None):
    """refine (m > 1) keeps a list of cells in its `count` work array: count[c] is the next
    listed cell start after the listed cell start c, or n. Cell 0 is always listed and every
    non-singleton cell is, so both passes walk the list instead of scanning all of ptn.
    The list is built on entry; a pass unlinks the singleton cells it meets and links in the
    fragments of each split. The nontrivial pass uses count[cell1..cell2] for the hit counts,
    so it re-links the cell's fragments after its placement."""
    text = (base or isautom_words2_source)(original)
    i, j = _region(text, "refine(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n)\n{", "#endif /* else case of MAXM==1 */")
    body = text[i:j]
    body = replace_once(body, "    int maxcell,maxpos,hint;\n", "    int maxcell,maxpos,hint;\n    int prev,next;\n")
    body = replace_once(body, '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n',
        '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n'
        '    count[0] = n;\n'
        '    prev = 0;\n'
        '    for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n    {\n'
        '        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n'
        '        if (cell1 != cell2 && cell1 != 0)\n        {\n'
        '            count[cell1] = n;\n            count[prev] = cell1;\n            prev = cell1;\n        }\n    }\n')
    body = replace_once(body,
        "            for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n            {\n                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n                if (cell1 == cell2) continue;\n",
        "            prev = 0;\n"
        "            for (cell1 = 0; cell1 < n; cell1 = next)\n            {\n                next = count[cell1];\n"
        "                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n"
        "                if (cell1 == cell2)\n                {\n                    if (cell1 != 0) count[prev] = next;\n                    continue;\n                }\n")
    body = replace_once(body,
        "                    longcode = MASH(longcode,bmin+cell1);\n                    continue;\n",
        "                    longcode = MASH(longcode,bmin+cell1);\n                    count[cell1] = next;\n                    prev = cell1;\n                    continue;\n")
    body = replace_once(body,
        "                    DELELEMENT(active,maxpos);\n                }\n            }\n",
        "                    DELELEMENT(active,maxpos);\n                }\n"
        "                count[cell1] = next;\n"
        "                prev = cell1;\n"
        "                for (c1 = cell1; c1 <= cell2; c1 = c2 + 1)\n                {\n"
        "                    for (c2 = c1; ptn[c2] > level; ++c2) {}\n"
        "                    if (c1 != c2 && c1 != cell1)\n                    {\n"
        "                        count[c1] = next;\n                        count[prev] = c1;\n                        prev = c1;\n                    }\n                }\n"
        "            }\n")
    text = text[:i] + body + text[j:]
    i, j = _region(text, "refine_trivial(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n, int split1,\n       long longcode, int hint, int maxpos)\n{", "\n}\n")
    body = text[i:j]
    body = replace_once(body, "    set *gptr;\n", "    set *gptr;\n    int prev,next;\n")
    body = replace_once(body,
        "    for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n    {\n        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n        if (cell1 == cell2) continue;\n",
        "    prev = 0;\n    for (cell1 = 0; cell1 < n; cell1 = next)\n    {\n        next = count[cell1];\n"
        "        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n"
        "        if (cell1 == cell2)\n        {\n            if (cell1 != 0) count[prev] = next;\n            continue;\n        }\n")
    body = replace_once(body,
        "                if (c2 == cell1) hint = cell1;\n            }\n        }\n",
        "                if (c2 == cell1) hint = cell1;\n            }\n"
        "            count[c1] = next;\n            count[cell1] = c1;\n            prev = c1;\n        }\n"
        "        else prev = cell1;\n")
    return text[:i] + body + text[j:]


CANDIDATES["clcount"] = cell_list_count_source


def cell_list_source2(original, base=None):
    """refine (m > 1) keeps a list of cells in its `count` work array: count[c] is the next
    listed cell start after the listed cell start c, or n. Cell 0 is always listed and every
    non-singleton cell is, so both passes walk the list instead of scanning all of ptn.
    The list is built on entry. A pass unlinks the singleton cells it meets and links in the
    fragments of each split. The nontrivial pass uses count[cell1..cell2] for its counts, so
    after the (unchanged) cell body, run once inside `do ... while (0)` so that its `continue`
    still ends it, it re-links the cell's fragments. Conditions are nested ifs, so SimplExpr
    adds no temporaries."""
    text = (base or isautom_words2_source)(original)
    i, j = _region(text, "refine(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n)\n{", "#endif /* else case of MAXM==1 */")
    body = text[i:j]
    body = replace_once(body, "    int maxcell,maxpos,hint;\n", "    int maxcell,maxpos,hint;\n    int prev,next;\n")
    body = replace_once(body, '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n',
        '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n'
        '    count[0] = n;\n'
        '    prev = 0;\n'
        '    for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n    {\n'
        '        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n'
        '        if (cell1 != cell2)\n            if (cell1 != 0)\n            {\n'
        '                count[cell1] = n;\n                count[prev] = cell1;\n                prev = cell1;\n            }\n    }\n')
    body = replace_once(body,
        "            for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n            {\n                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n                if (cell1 == cell2) continue;\n",
        "            prev = 0;\n"
        "            for (cell1 = 0; cell1 < n; cell1 = next)\n            {\n                next = count[cell1];\n"
        "                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n"
        "                if (cell1 == cell2)\n                {\n                    if (cell1 != 0) count[prev] = next;\n                    continue;\n                }\n"
        "                do\n                {\n")
    body = replace_once(body,
        "                    DELELEMENT(active,maxpos);\n                }\n            }\n",
        "                    DELELEMENT(active,maxpos);\n                }\n"
        "                } while (0);\n"
        "                count[cell1] = next;\n"
        "                prev = cell1;\n"
        "                for (c1 = cell1; c1 <= cell2; c1 = c2 + 1)\n                {\n"
        "                    for (c2 = c1; ptn[c2] > level; ++c2) {}\n"
        "                    if (c1 != c2)\n                        if (c1 != cell1)\n                        {\n"
        "                            count[c1] = next;\n                            count[prev] = c1;\n                            prev = c1;\n                        }\n                }\n"
        "            }\n")
    text = text[:i] + body + text[j:]
    i, j = _region(text, "refine_trivial(graph *g, int *lab, int *ptn, int level, int *numcells,\n       int *count, set *active, int *code, int m, int n, int split1,\n       long longcode, int hint, int maxpos)\n{", "\n}\n")
    body = text[i:j]
    body = replace_once(body, "    set *gptr;\n", "    set *gptr;\n    int prev,next;\n")
    body = replace_once(body,
        "    for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n    {\n        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n        if (cell1 == cell2) continue;\n",
        "    prev = 0;\n    for (cell1 = 0; cell1 < n; cell1 = next)\n    {\n        next = count[cell1];\n"
        "        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n"
        "        if (cell1 == cell2)\n        {\n            if (cell1 != 0) count[prev] = next;\n            continue;\n        }\n")
    body = replace_once(body,
        "                if (c2 == cell1) hint = cell1;\n            }\n        }\n",
        "                if (c2 == cell1) hint = cell1;\n            }\n        }\n"
        "        prev = cell1;\n"
        "        if (c2 >= cell1)\n            if (c1 <= cell2)\n            {\n"
        "                count[c1] = next;\n                count[cell1] = c1;\n                prev = c1;\n            }\n")
    return text[:i] + body + text[j:]


CANDIDATES["clist"] = cell_list_source2


def bestcell_one_word_source(original, base=None):
    """clist, with bestcell's pair test done without the word loop when the cell's window is
    one word."""
    text = (base or cell_list_source2)(original)
    return replace_once(text,
        "            setword1 = setword2 = 0;\n            for (i = wn; --i >= wlo;)\n            {\n"
        "                setword1 |= workset[i] & gp[i];\n                setword2 |= workset[i] & ~gp[i];\n            }\n",
        "            if (wn - wlo == 1)\n            {\n                setword1 = workset[wlo] & gp[wlo];\n"
        "                setword2 = workset[wlo] & ~gp[wlo];\n            }\n            else\n            {\n"
        "            setword1 = setword2 = 0;\n            for (i = wn; --i >= wlo;)\n            {\n"
        "                setword1 |= workset[i] & gp[i];\n                setword2 |= workset[i] & ~gp[i];\n            }\n"
        "            }\n")


def refine_one_word_source(original, base=None):
    """clist, with refine's count of a vertex done without the word loop when the splitter's
    window is one word."""
    text = (base or cell_list_source2)(original)
    old = ("                    cnt = 0;\n                    for (c1 = wn; --c1 >= 0;)\n"
           "                        if ((x = ((*set1++) & (*set2++))) != 0)\n"
           "                            cnt += POPCOUNT(x);\n")
    new = ("                    cnt = 0;\n                    if (wn == 1)\n                    {\n"
           "                        if ((x = ((*set1) & (*set2))) != 0)\n"
           "                            cnt = POPCOUNT(x);\n                    }\n                    else\n"
           "                    for (c1 = wn; --c1 >= 0;)\n"
           "                        if ((x = ((*set1++) & (*set2++))) != 0)\n"
           "                            cnt += POPCOUNT(x);\n")
    if text.count(old) != 1:
        raise ValueError("refine count loop")
    text = text.replace(old, new)
    old0 = ("                cnt = 0;\n                for (c1 = wn; --c1 >= 0;)\n"
            "                    if ((x = ((*set1++) & (*set2++))) != 0)\n"
            "                        cnt += POPCOUNT(x);\n")
    new0 = ("                cnt = 0;\n                if (wn == 1)\n                {\n"
            "                    if ((x = ((*set1) & (*set2))) != 0)\n"
            "                        cnt = POPCOUNT(x);\n                }\n                else\n"
            "                for (c1 = wn; --c1 >= 0;)\n"
            "                    if ((x = ((*set1++) & (*set2++))) != 0)\n"
            "                        cnt += POPCOUNT(x);\n")
    return replace_once(text, old0, new0)


CANDIDATES["bc1w"] = bestcell_one_word_source
CANDIDATES["ref1w"] = refine_one_word_source
CANDIDATES["both1w"] = lambda o: bestcell_one_word_source(o, base=refine_one_word_source)


def refine_small_splitter_source(original, base=None, k=4):
    """clist, with refine's count of a vertex done by testing the splitter's members in its
    row when the splitter has fewer than k members, instead of a popcount over the window."""
    text = (base or cell_list_source2)(original)
    for ind in (" " * 16, " " * 20):
        old = (f"{ind}set1 = workset + wlo;\n{ind}set2 = GRAPHROW(g,lab[i],m) + wlo;\n{ind}cnt = 0;\n"
               f"{ind}for (c1 = wn; --c1 >= 0;)\n{ind}    if ((x = ((*set1++) & (*set2++))) != 0)\n"
               f"{ind}        cnt += POPCOUNT(x);\n")
        new = (f"{ind}cnt = 0;\n{ind}if (split2 - split1 < {k})\n{ind}{{\n"
               f"{ind}    set2 = GRAPHROW(g,lab[i],m);\n"
               f"{ind}    for (c1 = split1; c1 <= split2; ++c1)\n"
               f"{ind}        if (ISELEMENT(set2,lab[c1])) ++cnt;\n{ind}}}\n{ind}else\n{ind}{{\n"
               f"{ind}set1 = workset + wlo;\n{ind}set2 = GRAPHROW(g,lab[i],m) + wlo;\n"
               f"{ind}for (c1 = wn; --c1 >= 0;)\n{ind}    if ((x = ((*set1++) & (*set2++))) != 0)\n"
               f"{ind}        cnt += POPCOUNT(x);\n{ind}}}\n")
        text = replace_once(text, old, new)
    return text


for _k in (2, 3, 5, 9):
    CANDIDATES[f"smallw{_k}"] = (lambda kk: lambda o: refine_small_splitter_source(o, k=kk))(_k)


# Earlier near-misses on top of the current defaults, re-measured under the trio configuration.
CANDIDATES.update({"w2swar": lambda o: swar_source(isautom_words2_source(o)),
                   "w2hoist": lambda o: hoist_source(o, base=isautom_words2_source)})
SPARSE_CANDIDATES.update({
    "bcmarks": lambda o: sparse_marks_source(sparse_bc_out_source(o)),
    "bcqsbrk": lambda o: sparse_sortints_source(sortints_qsbrk_fn(), base=sparse_bc_out_source)(o)})


# Loop shapes CompCert compiles well: a counted loop as `if (c) do ... while (c)`, one
# conditional branch per iteration instead of a test at the top and a jump at the bottom.
CHEAP_LOOP_OLD = """    k = n;
    nnt = 0;
    for (i = 0; i < n; ++i)
    {
        --k;
        if (ptn[i] > level)
        {
            ++nnt;
            while (ptn[++i] > level) {}
        }
    }
"""
CHEAP_LOOP_NEW = """    k = n;
    nnt = 0;
    i = 0;
    if (n > 0)
        do
        {
            --k;
            if (ptn[i] > level)
            {
                ++nnt;
                do ++i; while (ptn[i] > level);
            }
            ++i;
        } while (i < n);
"""


def cheap_loop_source(original, base=None):
    """clist, with cheapautom's cell loop as do-whiles. The sparse program's `cheapautom_sg` gets
    the same text (`sparse_sg_loops_source`), so the two keep one Clight and one proof."""
    return replace_once((base or cell_list_source2)(original), CHEAP_LOOP_OLD, CHEAP_LOOP_NEW)


def sparse_sg_loops_source(original, base=None):
    """bcout, with the counted loops of `isautom_sg`, `cheapautom_sg`, `refine_sg_trivhits` and
    `bestcell_sg_count` as do-whiles. isautom_sg's mark loops also walk the row by pointer and
    read `vmark1`/`vmark1_val` once per vertex through locals. The locals take names from the
    stock dense key table (`denseStock.keys`) and `vi`/`vpi` stay, so no sparse-only key moves
    in the identifier numbering."""
    text = (base or sparse_bc_out_source)(original)
    text = replace_once(text, """    int i,pi,di;
    size_t vi,vpi,j;

    SG_VDE(g,v,d,e);
""", """    int i,pi,di;
    size_t vi,vpi;
    int *wp;
    short *mark,tv;

    SG_VDE(g,v,d,e);
""")
    text = replace_once(text, """        for (j = 0; j < di; ++j) MARK1(p[e[vi+j]]);
        for (j = 0; j < di; ++j) if (ISNOTMARKED1(e[vpi+j])) return FALSE;
""", """        if (di > 0)
        {
            mark = vmark1; tv = vmark1_val;
            wp = e + vi;
            do { mark[p[*wp]] = tv; ++wp; } while (--di > 0);
            wp = e + vpi; di = d[pi];
            do { if (mark[*wp] != tv) return FALSE; ++wp; } while (--di > 0);
        }
""")
    text = replace_once(text, CHEAP_LOOP_OLD, CHEAP_LOOP_NEW)
    text = replace_once(text, """    for (di = d[splitv]; di > 0; --di)
    {
        j = *ep;
        ++ep;
        vm2[j] = mv2;
        k = cst[j];
        if (k != n)
        {
            if (vm1[k] != mv1)
            {
                vm1[k] = mv1;
                hcl[hitcells++] = k;
            }
        }
    }
""", """    di = d[splitv];
    if (di > 0)
        do
        {
            j = *ep;
            ++ep;
            vm2[j] = mv2;
            k = cst[j];
            if (k != n)
            {
                if (vm1[k] != mv1)
                {
                    vm1[k] = mv1;
                    hcl[hitcells++] = k;
                }
            }
        } while (--di > 0);
""")
    text = replace_once(text, """    for (; di > 0; --di)
    {
        k = nn[*ep];
        ++ep;
        if (k != n)
        {
            if (hts[k] == 0) stack[hitcells++] = k;
            ++hts[k];
        }
    }
    cnt = 0;
    for (h = 0; h < hitcells; ++h)
    {
        k = stack[h];
        if (hts[k] < sz[k]) ++cnt;
        hts[k] = 0;
    }
""", """    if (di > 0)
        do
        {
            k = nn[*ep];
            ++ep;
            if (k != n)
            {
                if (hts[k] == 0) stack[hitcells++] = k;
                ++hts[k];
            }
        } while (--di > 0);
    cnt = 0;
    h = 0;
    if (hitcells > 0)
        do
        {
            k = stack[h];
            if (hts[k] < sz[k]) ++cnt;
            hts[k] = 0;
        } while (++h < hitcells);
""")
    return text


CANDIDATES["clistca"] = cheap_loop_source
SPARSE_CANDIDATES["sgloops"] = sparse_sg_loops_source

def _pair_count(ind):
    """The per-member count of `pair_count_source` at indentation `ind`."""
    s = " " * ind
    return f"""{s}cnt = 0;
{s}if (split2 == split1 + 1)
{s}{{
{s}    set2 = GRAPHROW(g,lab[i],m);
{s}    if (ISELEMENT(set2,v1)) ++cnt;
{s}    if (v2 != v1)
{s}        if (ISELEMENT(set2,v2)) ++cnt;
{s}}}
{s}else
{s}{{
{s}    set1 = workset + wlo;
{s}    set2 = GRAPHROW(g,lab[i],m) + wlo;
{s}    for (c1 = wn; --c1 >= 0;)
{s}        if ((x = ((*set1++) & (*set2++))) != 0)
{s}            cnt += POPCOUNT(x);
{s}}}
"""


def _word_count(ind):
    s = " " * ind
    return f"""{s}set1 = workset + wlo;
{s}set2 = GRAPHROW(g,lab[i],m) + wlo;
{s}cnt = 0;
{s}for (c1 = wn; --c1 >= 0;)
{s}    if ((x = ((*set1++) & (*set2++))) != 0)
{s}        cnt += POPCOUNT(x);
"""


def pair_count_source(original, base=None):
    """clistca, with `refine`'s per-member count specialised to a two-position splitter
    (`split2 == split1 + 1`): the members `v1 = lab[split1]` and `v2 = lab[split2]`, read
    before the pass, are tested in the row directly instead of intersecting the word
    window. `v2 != v1` guards the second test: the proof's `lab` invariant does not give
    distinct entries. `v1`/`v2` are stock dense key names."""
    text = (base or cheap_loop_source)(original)
    text = replace_once(text, """    int cnt,bmin,bmax,wlo,wn;
    long longcode,packed;
""", """    int cnt,bmin,bmax,wlo,wn;
    int v1,v2;
    long longcode,packed;
""")
    text = replace_once(text, """            wn -= wlo;
            longcode = MASH(longcode,split2-split1+1);
""", """            wn -= wlo;
            v1 = lab[split1];
            v2 = lab[split2];
            longcode = MASH(longcode,split2-split1+1);
""")
    text = replace_once(text, _word_count(16), _pair_count(16))
    text = replace_once(text, _word_count(20), _pair_count(20))
    return text


CANDIDATES["clpair"] = pair_count_source


BC_PAIR_OLD = """    for (v2 = 1; v2 < nnt; ++v2)
    {
        EMPTYSET(workset,m);
        i = workperm[v2] - 1;
        do
        {
            ++i;
            ADDELEMENT(workset,lab[i]);
        }
        while (ptn[i] > level);
        for (wlo = 0; workset[wlo] == 0; ++wlo) {}
        for (wn = m; workset[wn-1] == 0; --wn) {}
        for (v1 = 0; v1 < v2; ++v1)
        {"""

BC_PAIR_NEW = """    for (v2 = 1; v2 < nnt; ++v2)
    {
        i = workperm[v2];
        if (ptn[i+1] <= level)
        {
            wlo = lab[i];
            wn = lab[i+1];
            for (v1 = 0; v1 < v2; ++v1)
            {
                gp = GRAPHROW(g,lab[workperm[v1]],m);
                if (ISELEMENT(gp,wlo) != ISELEMENT(gp,wn))
                {
                    ++bucket[v1];
                    ++bucket[v2];
                }
            }
        }
        else
        {
        EMPTYSET(workset,m);
        i = workperm[v2] - 1;
        do
        {
            ++i;
            ADDELEMENT(workset,lab[i]);
        }
        while (ptn[i] > level);
        for (wlo = 0; workset[wlo] == 0; ++wlo) {}
        for (wn = m; workset[wn-1] == 0; --wn) {}
        for (v1 = 0; v1 < v2; ++v1)
        {"""

BC_PAIR_TAIL_OLD = """                ++bucket[v1];
                ++bucket[v2];
            }
        }
    }

    /* find first greatest bucket value */"""

BC_PAIR_TAIL_NEW = """                ++bucket[v1];
                ++bucket[v2];
            }
        }
        }
    }

    /* find first greatest bucket value */"""


def bestcell_pair_source(original, base=None):
    """clpair, with bestcell testing a two-member cell `{lab[i], lab[i+1]}` against each row by
    two `ISELEMENT`s instead of building its set and scanning the word window. The row splits
    the cell exactly when it holds one of the two members and not the other, which needs no
    distinctness: if they are equal, both tests agree and the cell is not split, as with the
    set `{lab[i]}`. A cell starting at `i` has `ptn[i] > level`, so `i+1 < n`."""
    text = (base or pair_count_source)(original)
    text = replace_once(text, BC_PAIR_OLD, BC_PAIR_NEW)
    text = replace_once(text, BC_PAIR_TAIL_OLD, BC_PAIR_TAIL_NEW)
    return text


CANDIDATES["bcpair"] = bestcell_pair_source

BC_REP_CLEAR_OLD = """    for (i = nnt; --i >= 0;) bucket[i] = 0;
"""

BC_REP_CLEAR_NEW = """    for (i = nnt; --i >= 0;) bucket[i] = 0;
    for (i = 0; i < nnt; ++i) workperm[nnt+i] = lab[workperm[i]];
"""

BC_REP_TEST_OLD = """            wlo = lab[i];
            wn = lab[i+1];
            for (v1 = 0; v1 < v2; ++v1)
            {
                gp = GRAPHROW(g,lab[workperm[v1]],m);
                if (ISELEMENT(gp,wlo) != ISELEMENT(gp,wn))"""

BC_REP_TEST_NEW = """            wlo = lab[i];
            wn = lab[i+1];
            setword1 = 63 - SETBT(wlo);
            setword2 = 63 - SETBT(wn);
            wlo = SETWD(wlo);
            wn = SETWD(wn);
            for (v1 = 0; v1 < v2; ++v1)
            {
                gp = GRAPHROW(g,workperm[nnt+v1],m);
                if (((gp[wlo] >> setword1) ^ (gp[wn] >> setword2)) & 1)"""

BC_REP_WIN_OLD = """        for (v1 = 0; v1 < v2; ++v1)
        {
            gp = GRAPHROW(g,lab[workperm[v1]],m);"""

BC_REP_WIN_NEW = """        for (v1 = 0; v1 < v2; ++v1)
        {
            gp = GRAPHROW(g,workperm[nnt+v1],m);"""


def bestcell_rep_source(original, base=None):
    """bcpair, with bestcell keeping each nontrivial cell's representative `lab[workperm[v1]]`
    in `workperm[nnt+v1]` (there are at most `n/2` nontrivial cells, so it fits), and testing
    a two-member cell `{a, b}` by one shift-and-xor: bit `a` of the row is bit `63 - (a & 63)`
    of word `a >> 6`, so the row splits the cell exactly when
    `((gp[a>>6] >> (63-(a&63))) ^ (gp[b>>6] >> (63-(b&63)))) & 1` is set."""
    text = (base or bestcell_pair_source)(original)
    text = replace_once(text, BC_REP_CLEAR_OLD, BC_REP_CLEAR_NEW)
    text = replace_once(text, BC_REP_TEST_OLD, BC_REP_TEST_NEW)
    text = replace_once(text, BC_REP_WIN_OLD, BC_REP_WIN_NEW)
    return text


CANDIDATES["bcrep"] = bestcell_rep_source
candidate_source = bestcell_rep_source

SG_SCAN = """if (hitcells > 1)
            {
                if (hitcells >= (n >> 4))
                {
                    k = 0;
                    lj = vmark1_val;
                    for (j = 0; j < n; ++j)
                        if (vmark1[j] == lj)
                        {
                            HITCELL[k] = j;
                            ++k;
                        }
                }
                else sortints(HITCELL,hitcells);
            }"""


def sparse_sg_scan_source(original, base=None):
    """sgloops, with `refine_sg` putting the touched cells in order by a scan of `vmark1`
    instead of `sortints` when there are at least `n >> 4` of them. The touched cells are
    exactly the vertices with the current mark, so the scan writes them in increasing order.
    The mark is read once into `lj` (free at both sites) rather than once per vertex.
    The scan's `HITCELL[k] = j; ++k;` needs no SimplExpr temporary, so the numbering of the
    later temporaries is unchanged."""
    text = (base or sparse_sg_loops_source)(original)
    for call in ("""            hitcells = refine_sg_trivhits(lab,n,v,d,e,isplit);

            """, """            hitcells = refine_sg_hits(lab,ptn,level,n,v,d,e,isplit);
    
            """):
        text = replace_once(text, call + "if (hitcells > 1) sortints(HITCELL,hitcells);",
                            call + SG_SCAN)
    return text


SPARSE_CANDIDATES["sgscan"] = sparse_sg_scan_source

sparse_candidate_source = sparse_sg_scan_source


if __name__ == "__main__":
    import sys
    Path(sys.argv[3]).write_text(CANDIDATES[sys.argv[1]](Path(sys.argv[2])))


def _in_region(text, start, end, edits, start_last=False):
    """Apply `replace_once` edits to the text between the markers `start` and `end`."""
    a = text.rindex(start) if start_last else text.index(start)
    b = text.index(end, a)
    region = text[a:b]
    for old, new in edits:
        region = replace_once(region, old, new)
    return text[:a] + region + text[b:]


def cell_end_source(original, base=None):
    """bcrep, with `refine` keeping the last position of every cell starting at `c` in
    `posp[c]`, where `posp = bucket + (n + 2)` (bucket is allocated with `2n + 2` entries
    instead of `n + 2`). The entry scan records every cell's end. The trivial pass and the
    nontrivial pass read a listed cell's end from `posp` instead of scanning `ptn`. The
    trivial split records both fragments' ends, the nontrivial bucket loop records each
    fragment's end, and the re-link loop walks the fragments by `posp`. The splitter's own
    end is still found by a scan, because an active position need not be a cell start.
    The pointer is called `posp` because naugraph.c already has that identifier (in
    isautom), so no identifier is added and the program's numbering is unchanged."""
    text = (base or bestcell_rep_source)(original)
    text = replace_once(text, "static TLS_ATTR int bucket[MAXN+2];",
                        "static TLS_ATTR int bucket[2*MAXN+2];")
    text = _in_region(text, "void\nrefine(graph *g", "static long\nrefine_trivial(", [
        ("    int prev,next;\n", "    int prev,next;\n    int *posp;\n"),
        ('    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n',
         '    DYNALLOC1(int,bucket,bucket_sz,2*n+2,"refine");\n#endif\n    posp = bucket + (n + 2);\n'),
        ("        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n        if (cell1 != cell2)\n",
         "        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n        posp[cell1] = cell2;\n"
         "        if (cell1 != cell2)\n"),
        ("                next = count[cell1];\n                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n",
         "                next = count[cell1];\n                cell2 = posp[cell1];\n"),
        ("                        if (c2 <= cell2) ptn[c2-1] = level;\n",
         "                        if (c2 <= cell2) ptn[c2-1] = level;\n                        posp[c1] = c2-1;\n"),
        ("                    for (c2 = c1; ptn[c2] > level; ++c2) {}\n",
         "                    c2 = posp[c1];\n"),
    ])
    text = _in_region(text, "static long\nrefine_trivial(", "return (long)hint * 32768 + longcode;\n}", [
        ("    int prev,next;\n", "    int prev,next;\n    int *posp;\n"),
        ("    prev = 0;\n", "    posp = bucket + (n + 2);\n    prev = 0;\n"),
        ("        next = count[cell1];\n        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n",
         "        next = count[cell1];\n        cell2 = posp[cell1];\n"),
        ("            ptn[c2] = level;\n",
         "            ptn[c2] = level;\n            posp[cell1] = c2;\n            posp[c1] = cell2;\n"),
    ], start_last=True)
    return text


CANDIDATES["cellend"] = cell_end_source
candidate_source = cell_end_source

BC_PRUNE_OLD = """    for (i = 0; i < nnt; ++i)
    {
        vi = v[lab[START[i]]];
        di = d[lab[START[i]]];

        COUNT[i] = bestcell_sg_count(e,vi,di,n,NNTCELL,HITS,stack,SIZE);
    }

     /* find first greatest bucket value */

    j = 0;
    maxcnt = COUNT[0];
    for (i = 1; i < nnt; ++i)
        if (COUNT[i] > maxcnt)
        {
            j = i;
            maxcnt = COUNT[i];
        }
"""

BC_PRUNE_NEW = """    j = 0;
    maxcnt = -1;
    for (i = 0; i < nnt; ++i)
    {
        if (maxcnt >= nnt) break;
        k = lab[START[i]];
        di = d[k];
        if (di > maxcnt)
        {
            vi = v[k];
            k = bestcell_sg_count(e,vi,di,n,NNTCELL,HITS,stack,SIZE);
            if (k > maxcnt)
            {
                j = i;
                maxcnt = k;
            }
        }
    }
"""


def sparse_bestcell_prune_source(original, base=None):
    """sgscan, with bestcell_sg choosing the first cell of largest count in the counting loop
    and counting only cells that could beat the best so far. A cell's count is the number of
    distinct nontrivial cells its representative's edges hit, so it is at most the
    representative's degree `di` and at most `nnt`. A cell with `di <= maxcnt` is skipped,
    and the loop stops once `maxcnt >= nnt`; replacement needs a strictly larger count, so the
    first maximum is unchanged. `k` is an existing, previously unused local."""
    text = (base or sparse_sg_scan_source)(original)
    return replace_once(text, BC_PRUNE_OLD, BC_PRUNE_NEW)


SPARSE_CANDIDATES["bcprune"] = sparse_bestcell_prune_source
sparse_candidate_source = sparse_bestcell_prune_source

CHEAP_EXIT_OLD = """                do ++i; while (ptn[i] > level);
            }
            ++i;
        } while (i < n);
"""
CHEAP_EXIT_NEW = """                do ++i; while (ptn[i] > level);
                if (i + 1 + k - n > nnt + 1 && i + 1 + k - n > 4) return FALSE;
            }
            ++i;
        } while (i < n);
"""


def cheap_exit(text, name):
    """cheapautom (`name`) returns FALSE as soon as its final test must fail. At the check,
    `i + 1 + k - n` is the number of vertices seen minus the number of cells seen. It never
    decreases, nor does it minus `nnt`, and it ends equal to `k`. So once it exceeds both
    `nnt + 1` and 4, the final `k <= nnt + 1 || k <= 4` is false."""
    return _in_region(text, name + "(int *ptn, int level, boolean digraph, int n)", "\n}\n",
                      [(CHEAP_EXIT_OLD, CHEAP_EXIT_NEW)])


def cheap_exit_source(original, base=None):
    """cellend, with cheapautom's early exit (see `cheap_exit`)."""
    return cheap_exit((base or cell_end_source)(original), "\ncheapautom")


def sparse_cheap_exit_source(original, base=None):
    """bcprune, with cheapautom_sg's early exit (see `cheap_exit`)."""
    return cheap_exit((base or sparse_bestcell_prune_source)(original), "\ncheapautom_sg")


CANDIDATES["chexit"] = cheap_exit_source
SPARSE_CANDIDATES["chexit"] = sparse_cheap_exit_source
candidate_source = cheap_exit_source
sparse_candidate_source = sparse_cheap_exit_source


def popcount_loop(text):
    """Count bits by clearing the lowest set bit: gcc (>= 9) recognises the loop as popcount
    and emits `popcnt` under -mpopcnt. Used in refine's multiword count loops, where the word
    is known to be nonzero. refine1 keeps the table POPCOUNT: it is not hot on the corpus
    (changing it too measured the same), and keeping a use of `bytecount` keeps the unit's
    globals, and so every identifier and block, as they are."""
    a = "cnt += POPCOUNT(x);"
    if text.count(a) != 2:
        raise ValueError("popcount_loop: unexpected POPCOUNT sites")
    return text.replace(a, "do { x &= x - 1; ++cnt; } while (x != 0);")


def popcount_loop_source(original, base=None):
    """chexit, with refine's POPCOUNT as a bit-clearing loop (gcc runtime)."""
    return popcount_loop((base or cheap_exit_source)(original))


CANDIDATES["popc"] = popcount_loop_source
candidate_source = popcount_loop_source


_TRV_SHL = "((long)(gptr[SETWD(labc1)] << SETBT(labc1)) < 0)"


def _trv_loop(ind):
    return (f"{ind}c1 = cell1;\n{ind}c2 = cell2;\n{ind}labc1 = lab[c1];\n{ind}for (;;)\n{ind}{{\n"
            f"{ind}    if {_TRV_SHL}\n{ind}    {{\n{ind}        if (++c1 > c2) break;\n"
            f"{ind}        labc1 = lab[c1];\n{ind}    }}\n{ind}    else\n{ind}    {{\n"
            f"{ind}        i = lab[c2];\n{ind}        lab[c1] = i;\n{ind}        lab[c2] = labc1;\n"
            f"{ind}        labc1 = i;\n{ind}        if (--c2 < c1) break;\n{ind}    }}\n{ind}}}\n")


def trivial_partition(text):
    """The trivial-splitter partition loop (refine_trivial and refine1) keeps lab[c1] in
    `labc1` across a swap instead of reloading it, exits from inside the loop, and tests
    membership by shifting the row word so that the vertex's bit is the sign bit (track 3's
    test). `i`, already an identifier of the unit, is the swap temporary."""
    old = ("{i}c1 = cell1;\n{i}c2 = cell2;\n{i}while (c1 <= c2)\n{i}{{\n{i}    labc1 = lab[c1];\n"
           "{i}    if ({m}(gptr,labc1))\n{i}        ++c1;\n{i}    else\n{i}    {{\n"
           "{i}        lab[c1] = lab[c2];\n{i}        lab[c2] = labc1;\n{i}        --c2;\n{i}    }}\n{i}}}\n")
    for ind, mac in (("        ", "ISELEMENT"), ("                ", "ISELEMENT1")):
        o = old.format(i=ind, m=mac)
        if text.count(o) != 1:
            raise ValueError("trivial_partition: unexpected partition loop")
        text = text.replace(o, _trv_loop(ind))
    d = "    int c1,c2,labc1,cell1,cell2;\n    set *gptr;\n    int prev,next;"
    if text.count(d) != 1:
        raise ValueError("trivial_partition: unexpected refine_trivial locals")
    return text.replace(d, "    int i,c1,c2,labc1,cell1,cell2;\n    set *gptr;\n    int prev,next;")


def trivial_partition_source(original, base=None):
    """popc, with the trivial partition loop of `trivial_partition` (gcc runtime)."""
    return trivial_partition((base or popcount_loop_source)(original))


CANDIDATES["trv"] = trivial_partition_source
candidate_source = trivial_partition_source

def bucket_tally(text):
    """refine's nontrivial pass: the per-member loop keeps only bmin and bmax (in registers)
    and stores count[i]; the bucket tally (zero bucket[bmin..bmax], then ++bucket[count[i]])
    runs after it, and only for a cell that splits (bmin != bmax). The old loop's
    `++bucket[cnt]` was a store-to-load chain through memory on every member."""
    i = text.index("\nrefine(graph *g")
    j = text.index("\nrefine_trivial(graph *g", i)
    body = text[i:j]
    old1 = ("                count[i] = bmin = bmax = cnt;\n                bucket[cnt] = 1;\n"
            "                while (++i <= cell2)")
    new1 = "                count[i] = bmin = bmax = cnt;\n                while (++i <= cell2)"
    old2 = ("                    while (bmin > cnt) bucket[--bmin] = 0;\n"
            "                    while (bmax < cnt) bucket[++bmax] = 0;\n"
            "                    ++bucket[cnt];\n                    count[i] = cnt;\n                }\n"
            "                if (bmin == bmax)\n                {\n"
            "                    longcode = MASH(longcode,bmin+cell1);\n                    continue;\n"
            "                }\n")
    new2 = ("                    if (cnt < bmin) bmin = cnt;\n"
            "                    if (cnt > bmax) bmax = cnt;\n"
            "                    count[i] = cnt;\n                }\n"
            "                if (bmin == bmax)\n                {\n"
            "                    longcode = MASH(longcode,bmin+cell1);\n                    continue;\n"
            "                }\n"
            "                for (i = bmin; i <= bmax; ++i) bucket[i] = 0;\n"
            "                for (i = cell1; i <= cell2; ++i) ++bucket[count[i]];\n")
    if body.count(old1) != 1 or body.count(old2) != 1:
        raise ValueError("bucket_tally: unexpected refine cell loop")
    body = body.replace(old1, new1).replace(old2, new2)
    return text[:i] + body + text[j:]


def bucket_tally_source(original, base=None):
    """trv, with refine's bucket tally after the count loop (gcc runtime)."""
    return bucket_tally((base or trivial_partition_source)(original))


CANDIDATES["tly"] = bucket_tally_source
candidate_source = bucket_tally_source

def isautom_lowbit(text):
    """isautom visits a word's members from the lowest machine bit (the largest position b)
    instead of finding the leading one by a binary search: b = 63 - popcount((w & -w) - 1),
    with the popcount as a bit-clearing loop (gcc emits `popcnt`), and the member is cleared
    by `w &= w - 1`. The set of members checked is the same; only the order within a word
    changes, and isautom's result does not depend on it."""
    old = ("                x = setwd;\n                b = 0;\n"
           "                if ((x & 0xFFFFFFFF00000000UL) == 0) { b = 32; x <<= 32; }\n"
           "                if ((x & 0xFFFF000000000000UL) == 0) { b += 16; x <<= 16; }\n"
           "                if ((x & 0xFF00000000000000UL) == 0) { b += 8; x <<= 8; }\n"
           "                if ((x & 0xF000000000000000UL) == 0) { b += 4; x <<= 4; }\n"
           "                if ((x & 0xC000000000000000UL) == 0) { b += 2; x <<= 2; }\n"
           "                if ((x & 0x8000000000000000UL) == 0) b += 1;\n"
           "                setwd &= BITMASK(b);\n")
    new = ("                x = (setwd & (0 - setwd)) - 1;\n                b = 63;\n"
           "                while (x != 0) { x &= x - 1; --b; }\n"
           "                setwd &= setwd - 1;\n")
    if text.count(old) != 1:
        raise ValueError("isautom_lowbit: unexpected isautom bit search")
    return text.replace(old, new)


def isautom_lowbit_source(original, base=None):
    """tly, with isautom's lowest-bit-first member walk (gcc runtime)."""
    return isautom_lowbit((base or bucket_tally_source)(original))


CANDIDATES["iso"] = isautom_lowbit_source
candidate_source = isautom_lowbit_source

def bestcell_sg_run(text):
    """bestcell_sg_count adds runs: consecutive neighbours in the same nonsingleton cell are
    counted in a register (`h`, with the run's cell in `cnt`) and added to HITS once per run,
    instead of `++hts[k]` per neighbour, a store-to-load chain through memory when the run
    repeats (the common case, as track 3 measured). The first neighbour of a cell still
    pushes it when its HITS entry is 0."""
    old = ("    hitcells = 0;\n    ep = e + vi;\n    if (di > 0)\n        do\n        {\n"
           "            k = nn[*ep];\n            ++ep;\n            if (k != n)\n            {\n"
           "                if (hts[k] == 0) stack[hitcells++] = k;\n                ++hts[k];\n"
           "            }\n        } while (--di > 0);\n    cnt = 0;\n")
    new = ("    hitcells = 0;\n    ep = e + vi;\n    cnt = n;\n    h = 0;\n    if (di > 0)\n        do\n"
           "        {\n            k = nn[*ep];\n            ++ep;\n            if (k != n)\n            {\n"
           "                if (k == cnt) ++h;\n                else\n                {\n"
           "                    if (cnt != n) hts[cnt] += h;\n"
           "                    if (hts[k] == 0) stack[hitcells++] = k;\n"
           "                    cnt = k;\n                    h = 1;\n                }\n"
           "            }\n        } while (--di > 0);\n    if (cnt != n) hts[cnt] += h;\n    cnt = 0;\n")
    if text.count(old) != 1:
        raise ValueError("bestcell_sg_run: unexpected bestcell_sg_count")
    return text.replace(old, new)


def sparse_bestcell_run_source(original, base=None):
    """chexit (sparse), with bestcell_sg_count's run counts (gcc runtime)."""
    return bestcell_sg_run((base or sparse_cheap_exit_source)(original))


SPARSE_CANDIDATES["bcr"] = sparse_bestcell_run_source
sparse_candidate_source = sparse_bestcell_run_source

def pair_rows(text):
    """refine's nontrivial pass, two-position splitter: each member `labc1 = lab[i]` is
    tested at bit labc1 of the splitter's rows `gptr = GRAPHROW(g,v1,m)` and
    `set1 = GRAPHROW(g,v2,m)` by the shift-to-sign test, instead of testing row lab[i] at
    bits v1 and v2. The rows are set in the pair branch itself (gcc hoists the invariant
    address arithmetic), so the proof needs no fact about them across members. This reads
    the same bits because the graph is undirected (the proof's `GSymm`), and both tests are
    unconditional because v1 = lab[split1] and v2 = lab[split2] differ (`LabInj`: lab is a
    permutation). `gptr`, `set1` and `labc1` are refine's existing locals."""
    i = text.index("\nrefine(graph *g")
    j = text.index("\nrefine_trivial(graph *g", i)
    body = text[i:j]
    for ind in ("                    ", "                        "):
        old = (f"\n{ind}set2 = GRAPHROW(g,lab[i],m);\n{ind}if (ISELEMENT(set2,v1)) ++cnt;\n"
               f"{ind}if (v2 != v1)\n{ind}    if (ISELEMENT(set2,v2)) ++cnt;\n")
        new = (f"\n{ind}gptr = GRAPHROW(g,v1,m);\n{ind}set1 = GRAPHROW(g,v2,m);\n"
               f"{ind}labc1 = lab[i];\n"
               f"{ind}if ((long)(gptr[SETWD(labc1)] << SETBT(labc1)) < 0) ++cnt;\n"
               f"{ind}if ((long)(set1[SETWD(labc1)] << SETBT(labc1)) < 0) ++cnt;\n")
        if body.count(old) != 1:
            raise ValueError("pair_rows: unexpected pair test")
        body = body.replace(old, new)
    return text[:i] + body + text[j:]


def pair_rows_source(original, base=None):
    """iso, with refine's pair test reading the splitter's rows (gcc runtime)."""
    return pair_rows((base or isautom_lowbit_source)(original))


CANDIDATES["p2h"] = pair_rows_source
candidate_source = pair_rows_source
