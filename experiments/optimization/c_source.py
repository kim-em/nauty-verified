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



# Track 2 (experiments/hybrid): refine_cells in the form its assembly replaces.
CELLS_PURE_MACROS = """/* refine_cells reads no global tables: set bits by shifts, POPCOUNT by SWAR
   (or the popcnt instruction in the gcc stand-in, with -DNV_HWPOP). */
#define NV_BIT(pos) (((setword)1 << (WORDSIZE-1)) >> SETBT(pos))
#define NV_ADD(s,pos) ((s)[SETWD(pos)] |= NV_BIT(pos))
#define NV_DEL(s,pos) ((s)[SETWD(pos)] &= ~NV_BIT(pos))
#define NV_IS(s,pos) (((s)[SETWD(pos)] & NV_BIT(pos)) != 0)
#ifdef NV_HWPOP
#define NV_POP(x) __builtin_popcountl(x)
#else
#define NV_POP(x) (nv_t = (x) - (((x) >> 1) & 0x5555555555555555UL), \\
    nv_t = (nv_t & 0x3333333333333333UL) + ((nv_t >> 2) & 0x3333333333333333UL), \\
    nv_t = (nv_t + (nv_t >> 4)) & 0x0F0F0F0F0F0F0F0FUL, \\
    (int)((nv_t * 0x0101010101010101UL) >> 56))
#endif

"""


CELLS_PURE_FN = """long
refine_cells(struct nv_cells *a)
{
    graph *g;
    int *lab,*ptn,*numcells,*count,*bucket,*workperm;
    set *active,*workset,*set1,*set2;
    int level,m,n,wlo,wn,hint,maxpos,maxcell;
    long longcode;
    int i,c1,c2,cell1,cell2,cnt,bmin,bmax;
    setword x,nv_t;

    g = a->g; lab = a->lab; ptn = a->ptn; numcells = a->numcells; count = a->count;
    active = a->active; workset = a->workset; bucket = a->bucket; workperm = a->workperm;
    level = a->level; m = a->m; n = a->n; wlo = a->wlo; wn = a->wn;
    hint = a->hint; maxpos = a->maxpos; longcode = a->longcode;

    for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)
    {
        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}
        if (cell1 == cell2) continue;
        bmin = n + 1;
        bmax = 0;
        for (i = cell1; i <= cell2; ++i)
        {
            set1 = workset + wlo;
            set2 = GRAPHROW(g,lab[i],m) + wlo;
            cnt = 0;
            for (c1 = wn; --c1 >= 0;)
            {
                x = (*set1++) & (*set2++);
                cnt += NV_POP(x);
            }
            count[i] = cnt;
            if (cnt < bmin) bmin = cnt;
            if (cnt > bmax) bmax = cnt;
        }
        if (bmin == bmax)
        {
            longcode = MASH(longcode,bmin+cell1);
            continue;
        }
        for (i = bmin; i <= bmax; ++i) bucket[i] = 0;
        for (i = cell1; i <= cell2; ++i) ++bucket[count[i]];
        c1 = cell1;
        maxcell = -1;
        for (i = bmin; i <= bmax; ++i)
            if (bucket[i])
            {
                c2 = c1 + bucket[i];
                bucket[i] = c1;
                longcode = MASH(longcode,i+c1);
                if (c2-c1 > maxcell)
                {
                    maxcell = c2-c1;
                    maxpos = c1;
                }
                if (c1 != cell1)
                {
                    NV_ADD(active,c1);
                    if (c2-c1 == 1) hint = c1;
                    ++*numcells;
                }
                if (c2 <= cell2) ptn[c2-1] = level;
                c1 = c2;
            }
        for (i = cell1; i <= cell2; ++i)
            workperm[bucket[count[i]]++] = lab[i];
        for (i = cell1; i <= cell2; ++i) lab[i] = workperm[i];
        if (!NV_IS(active,cell1))
        {
            NV_ADD(active,cell1);
            NV_DEL(active,maxpos);
        }
    }
    a->hint = hint; a->maxpos = maxpos;
    return longcode;
}"""


def cells_pure(original, base="cellsout"):
    """trivout3a with the nontrivial cell loop outlined as refine_cells, in the form track 2
    replaces (experiments/hybrid): a global function that reaches every array through the
    struct, reads no global tables (set bits by shifts, popcount by SWAR) and makes no calls.
    Each cell's counts and their range come first, so the bucket is filled only for a cell
    that splits. refine zeroes count, workperm and bucket on entry and, before each call,
    stores each word of active back to itself, so the arrays the function writes hold plain
    bytes. It returns longcode (a long, so the replacement returns it in RAX) and stores hint
    and maxpos back."""
    text = CANDIDATES[base](original)
    a = text.index("static void\nrefine_cells(struct nv_cells *a)")
    b = text.index("\n}\n", a) + 2
    text = text[:a] + CELLS_PURE_MACROS + CELLS_PURE_FN + text[b:]
    text = replace_once(text, "workset, bucket and\n   workperm are naugraph.c's own work arrays, which refine_cells reads through the statics. */",
                        "refine_cells reaches every\n   array it reads or writes through the struct. */")
    text = replace_once(text, '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n',
                        '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n\n'
                        '    for (i = 0; i < n; ++i)\n    {\n        count[i] = 0;\n        workperm[i] = 0;\n'
                        '        bucket[i] = 0;\n    }\n    bucket[n] = 0;\n    bucket[n+1] = 0;\n')
    # Just before the call, active's words are stored back to themselves, so they hold
    # plain bytes (a word holding a long's fragments is stored back as the long's bytes).
    for ref in ("nv_cells_arg", "a"):
        text = text.replace(f"            refine_cells(&{ref});\n            longcode = {ref}.longcode; ",
                            "            for (i = 0; i < M; ++i) active[i] = active[i];\n"
                            f"            longcode = refine_cells(&{ref});\n            ")
    return text.replace("static void refine_cells(struct nv_cells *a);", "long refine_cells(struct nv_cells *a);")


def cells_pure_global(original):
    """cellspure with the struct a static global (track 1's cellsoutg). This is c/opt/naugraph.c
    on opt/track2, where refine_cells is replaced by assembly (experiments/hybrid)."""
    return cells_pure(original, "cellsoutg")


CANDIDATES = {"swar": swar_source, "window": window_source, "window2": bestcell_window_source,
              "hoist": hoist_source, "trivout": trivial_out_source, "bcexit": bestcell_exit_source,
              "trivout2": trivial_out2_source, "trivout3": trivial_out3_source,
              "trivout3a": trivial_out3a_source,
              "trivout3e": lambda o: trivial_out3_source(o, "end"),
              "cellsout": cells_out_source, "cellsoutg": lambda o: cells_out_source(o, "global"),
              "cellsonlyg": lambda o: cells_out_source(o, "global", bestcell_window_source),
              "cellspure": cells_pure, "cellspureg": cells_pure_global}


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


def sparse_hitlist_source(original):
    """nausparse.c: bestcell_sg's second pass over each cell's edges visits only the distinct
    non-trivial cells the first pass hit, recorded in a list kept in HITS's unused upper half
    (at most nnt <= n/2 cells are ever hit)."""
    text = original.read_text()
    i, j = _region(text, "bestcell_sg(graph *g, int *lab", "\n}\n")
    body = text[i:j]
    body = replace_once(body, "    int *work1b;\n", "    int *work1b,*hitlist;\n    int nhit,h;\n")
    body = replace_once(body, "    work1b = work1 + (n/2);\n", "    work1b = work1 + (n/2);\n    hitlist = work3 + (n/2);\n")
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
""", """        nhit = 0;
        for (j = 0; j < di; ++j)
        {
            k = NNTCELL[e[vi+j]];
            if (k != n)
            {
                if (HITS[k] == 0) hitlist[nhit++] = k;
                ++HITS[k];
            }
        }
        for (h = 0; h < nhit; ++h)
        {
            k = hitlist[h];
            if (HITS[k] < SIZE[k]) ++COUNT[i];
            HITS[k] = 0;
        }
""")
    return text[:i] + body + text[j:]


SPARSE_CANDIDATES = {"marks": sparse_marks_source, "hitlist": sparse_hitlist_source}
candidate_source = cells_pure_global


if __name__ == "__main__":
    import sys
    Path(sys.argv[3]).write_text(CANDIDATES[sys.argv[1]](Path(sys.argv[2])))
