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
    text = (CANDIDATES[base] if isinstance(base, str) else base)(original)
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


def cells_pure_w2(original):
    """cellspureg on isautomw2 (track 1's dense frame 9). This is c/opt/naugraph.c on
    opt/track2, where refine_cells is replaced by assembly (experiments/hybrid)."""
    return cells_pure(original, lambda o: cells_out_source(o, "global", isautom_words2_source))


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
              "cellsonlyg": lambda o: cells_out_source(o, "global", bestcell_window_source),
              "cellspure": cells_pure, "cellspureg": cells_pure_global}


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

candidate_source = cell_list_source2
sparse_candidate_source = sparse_bc_out_source
# Track 2 (opt/track2): the current dense C with refine_cells in the form its assembly replaces.
CANDIDATES["w2cellspureg"] = cells_pure_w2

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



if __name__ == "__main__":
    import sys
    Path(sys.argv[3]).write_text(CANDIDATES[sys.argv[1]](Path(sys.argv[2])))


# Track 2 on clist (track 1's dense frame on opt/track1 a88f156): refine_cells walks the
# cell list kept in count (count[c] is the start of the next nonsingleton cell after c, or n,
# for c = 0 and each nonsingleton cell start) and keeps it up to date.
CLIST_PASS_START = "            prev = 0;\n            for (cell1 = 0; cell1 < n; cell1 = next)\n"
CLIST_PASS_END = "        }\n    }\n\n    longcode = MASH(longcode,*numcells);\n"

CELLS_LIST_FN = """long
refine_cells(struct nv_cells *a)
{
    graph *g;
    int *lab,*ptn,*numcells,*count,*bucket,*workperm;
    set *active,*workset,*set1,*set2;
    int level,m,n,wlo,wn,hint,maxpos,maxcell;
    long longcode;
    int i,c1,c2,cell1,cell2,cnt,bmin,bmax,prev,next;
    setword x,nv_t;

    g = a->g; lab = a->lab; ptn = a->ptn; numcells = a->numcells; count = a->count;
    active = a->active; workset = a->workset; bucket = a->bucket; workperm = a->workperm;
    level = a->level; m = a->m; n = a->n; wlo = a->wlo; wn = a->wn;
    hint = a->hint; maxpos = a->maxpos; longcode = a->longcode;

    prev = 0;
    for (cell1 = 0; cell1 < n; cell1 = next)
    {
        next = count[cell1];
        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}
        if (cell1 == cell2)
        {
            if (cell1 != 0) count[prev] = next;
            continue;
        }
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
            count[cell1] = next;
            prev = cell1;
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
        count[cell1] = next;
        prev = cell1;
        for (c1 = cell1; c1 <= cell2; c1 = c2 + 1)
        {
            for (c2 = c1; ptn[c2] > level; ++c2) {}
            if (c1 != c2 && c1 != cell1)
            {
                count[c1] = next;
                count[prev] = c1;
                prev = c1;
            }
        }
    }
    a->hint = hint; a->maxpos = maxpos;
    return longcode;
}
"""


def cells_list_source(clist_text):
    """clist naugraph.c (track 1, opt/track1 a88f156) with refine's whole list-walking
    nontrivial pass outlined as the global `long refine_cells(struct nv_cells *a)`, in the
    form track 2 replaces with assembly: the same struct and conventions as cellspure (no
    global tables, SWAR popcount, each cell's counts and range first, refine zeroing count,
    workperm and bucket on entry and storing active's words back to themselves before the
    call). An unsplit cell's single subcell is cell1 itself, so it skips the relinking scan."""
    text = clist_text
    a = text.index(CLIST_PASS_START)
    b = text.index(CLIST_PASS_END, a)
    ref = "nv_cells_arg."
    call = (f"            {ref}g = g; {ref}lab = lab; {ref}ptn = ptn; {ref}numcells = numcells;\n"
            f"            {ref}count = count; {ref}active = active; {ref}workset = workset;\n"
            f"            {ref}bucket = bucket; {ref}workperm = workperm; {ref}level = level;\n"
            f"            {ref}m = M; {ref}n = n; {ref}wlo = wlo; {ref}wn = wn; {ref}hint = hint;\n"
            f"            {ref}maxpos = maxpos; {ref}longcode = longcode;\n"
            "            for (i = 0; i < M; ++i) active[i] = active[i];\n"
            f"            longcode = refine_cells(&nv_cells_arg);\n"
            f"            hint = {ref}hint; maxpos = {ref}maxpos;\n")
    text = text[:a] + call + text[b:]
    decl = (CELLS_STRUCT.replace("workset, bucket and\n   workperm are naugraph.c's own work arrays, which refine_cells reads through the statics. */",
                                 "refine_cells reaches every\n   array it reads or writes through the struct. */")
            .replace("static void refine_cells(struct nv_cells *a);", "long refine_cells(struct nv_cells *a);")
            + "static struct nv_cells nv_cells_arg;\n\n")
    k = text.find("static long\nrefine_trivial(graph *g")
    if k < 0:
        k = text.index("void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,")
    text = text[:k] + decl + text[k:]
    text = replace_once(text, "#endif /* else case of MAXM==1 */\n",
                        "#endif /* else case of MAXM==1 */\n\n" + CELLS_PURE_MACROS + CELLS_LIST_FN)
    text = replace_once(text, '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n    count[0] = n;\n',
                        '    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n#endif\n\n'
                        '    for (i = 0; i < n; ++i)\n    {\n        count[i] = 0;\n        workperm[i] = 0;\n'
                        '        bucket[i] = 0;\n    }\n    bucket[n] = 0;\n    bucket[n+1] = 0;\n    count[0] = n;\n')
    return text


def cells_list_clist(original):
    """cellslist on clist (track 1's dense frame, opt/track1 a88f156). This is c/opt/naugraph.c
    on opt/track2, where refine_cells is replaced by assembly (asm/refine_cells.S)."""
    return cells_list_source(cell_list_source2(original))


CANDIDATES["clistcells"] = cells_list_clist
candidate_source = cells_list_clist


# Track 2 (experiments/hybrid): nausparse.c's refine_sg with everything after its prologue and
# distance split outlined as `long refine_sg_pure(struct nv_sg *a)` (the sg_pure form), the
# routine asm/refine_sg.S replaces 1:1. See experiments/hybrid/bench/sg_pure.py.
SG_STRUCT = """struct nv_sg {
    int *lab,*ptn;            /* 0 8 */
    set *active;              /* 16 */
    size_t *v;                /* 24 */
    int *d,*e;                /* 32 40 */
    int *cst,*act,*hits,*hcl; /* 48 56 64 72: CELLSTART ACTIVE HITS HITCELL */
    short *vm1,*vm2;          /* 80 88 */
    size_t vm1sz,vm2sz,elen;  /* 96 104 112 */
    long longcode;            /* 120 */
    int level,n,m,nactive;    /* 128 132 136 140 */
    int init,numcells,mv1,mv2;/* 144 148 152 156 */
    int stk[80];              /* 160: sortindirect's (offset, length) stack */
    long bm[64];              /* 480: the asm's bitmap sort scratch; size 992 */
};
static struct nv_sg nv_sg_arg;
static int nv_sg_e0[1];      /* e when the graph has no edges: regions are nonempty */
long refine_sg_pure(struct nv_sg *a);
"""

SG_PURE_FN = r"""#define NV_SGBIT(x) (((setword)1 << (WORDSIZE-1)) >> SETBT(x))
#define NV_SGADD(x) active[SETWD(x)] |= NV_SGBIT(x)
#define NV_SGDEL(x) active[SETWD(x)] &= ~NV_SGBIT(x)
#define NV_SGIS(x) ((active[SETWD(x)] & NV_SGBIT(x)) != 0)
#define NV_SGMED3(a,b,c) \
 ((a) <= (b) ? ((b) <= (c) ? (b) : (c) <= (a) ? (a) : (c)) \
             : ((a) <= (c) ? (a) : (c) <= (b) ? (b) : (c)))

long
refine_sg_pure(struct nv_sg *a)
{
    int *lab,*ptn,*d,*e,*cst,*act,*hits,*hcl,*ep,*stk;
    set *active;
    size_t *v,ij,vm1sz,vm2sz;
    short *vm1,*vm2;
    int level,n,nactive,numcells,mv1,mv2;
    long longcode;
    int i,j,k,l,v1,v2,v3,w1,w2,w3,lj,isplit,hitcells,di,size,bigsize,bigpos,trivsplit,x;
    int h,si,sj,sv;
    int top,x0,nn,xa,xb,xc,xd,xh,xl,sa,sd,ba,dc,s,t1,t2,pv,p1,p2,p3;

    lab = a->lab; ptn = a->ptn; active = a->active; v = a->v; d = a->d; e = a->e;
    cst = a->cst; act = a->act; hits = a->hits; hcl = a->hcl; stk = a->stk;
    vm1 = a->vm1; vm2 = a->vm2; vm1sz = a->vm1sz; vm2sz = a->vm2sz;
    level = a->level; n = a->n; nactive = a->nactive; numcells = a->numcells;
    mv1 = a->mv1; mv2 = a->mv2; longcode = a->longcode;

    if (a->init)
    {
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

    while (nactive > 0 && numcells < n)
    {
        for (i = 0; i < nactive && i < 10; ++i)
            if (ptn[act[i]] <= level) break;

        if (i < nactive && i < 10)
        {
            trivsplit = 1;
            isplit = act[i];
            act[i] = act[--nactive];
        }
        else
        {
            isplit = act[--nactive];
            trivsplit = ptn[isplit] <= level;
        }

        NV_SGDEL(isplit);
        longcode = MASH(longcode,isplit);

        if (mv1++ >= 32000)
        {
            for (ij = 0; ij < vm1sz; ++ij) vm1[ij] = 0;
            mv1 = 1;
        }
        hitcells = 0;
        if (trivsplit)
        {
            if (mv2++ >= 32000)
            {
                for (ij = 0; ij < vm2sz; ++ij) vm2[ij] = 0;
                mv2 = 1;
            }
            x = lab[isplit];
            ep = e + v[x];
            for (di = d[x]; di > 0; --di)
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
        }
        else
        {
            do
            {
                x = lab[isplit];
                ep = e + v[x];
                for (di = d[x]; di > 0; --di)
                {
                    j = *ep;
                    ++ep;
                    k = cst[j];
                    if (k != n)
                    {
                        if (vm1[k] != mv1)
                        {
                            vm1[k] = mv1;
                            hcl[hitcells++] = k;
                            do
                            {
                                hits[lab[k]] = 0;
                            } while (ptn[k++] > level);
                        }
                        ++hits[j];
                    }
                }
            } while (ptn[isplit++] > level);
        }

        /* shellsort HITCELL[0..hitcells-1] (distinct values) */
        h = 1;
        while (h < hitcells / 3) h = 3 * h + 1;
        for (; h > 0; h = h / 3)
        {
            for (si = h; si < hitcells; ++si)
            {
                sv = hcl[si];
                for (sj = si; sj >= h && hcl[sj-h] > sv; sj -= h)
                    hcl[sj] = hcl[sj-h];
                hcl[sj] = sv;
            }
        }

        longcode = MASH(longcode,hitcells);

        if (trivsplit)
        {
            for (i = 0; i < hitcells; ++i)
            {
                j = v1 = v2 = hcl[i];
                longcode = MASH(longcode,v2);
                k = 0;
                do
                {
                    lj = lab[j];
                    if (vm2[lj] == mv2)
                        hits[k++] = lj;
                    else
                        lab[v2++] = lj;
                } while (ptn[j++] > level);

                longcode = MASH(longcode,k);
                v3 = v2;
                while (--k >= 0)
                {
                    j = hits[k];
                    cst[j] = v2;
                    lab[v3++] = j;
                }

                if (v2 != v3 && v2 != v1)
                {
                    ++numcells;
                    if (v2 == v1+1) cst[lab[v1]] = n;
                    if (v3 == v2+1) cst[lab[v2]] = n;
                    ptn[v2-1] = level;
                    longcode = MASH(longcode,v2);
                    if (v2-v1 <= v3-v2 && !NV_SGIS(v1))
                    {
                        NV_SGADD(v1);
                        act[nactive++] = v1;
                    }
                    else
                    {
                        NV_SGADD(v2);
                        act[nactive++] = v2;
                    }
                }
            }
        }
        else
        {
            for (i = 0; i < hitcells; ++i)
            {
                v1 = hcl[i];
                w1 = hits[lab[v1]];
                longcode = MASH(longcode,v1);

                v2 = v1+1;
                while (ptn[v2-1] > level && hits[lab[v2]] == w1) ++v2;

                if (ptn[v2-1] <= level) continue;
                w2 = NAUTY_INFINITY;
                v3 = j = v2;

                do
                {
                    lj = lab[j];
                    w3 = hits[lj];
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

                longcode = MASH(longcode,w1);
                longcode = MASH(longcode,v2);
                if (j != v2)
                {
                    if (v2 == v1+1)
                        cst[lab[v1]] = n;

                    if (v3 == v2+1)
                        cst[lab[v2]] = n;
                    else
                        for (k = v2; k < v3; ++k)
                            cst[lab[k]] = v2;
                    ++numcells;
                    ptn[v2-1] = level;

                    if (j == v3)
                    {
                        if (v2-v1 <= v3-v2 && !NV_SGIS(v1))
                        {
                            NV_SGADD(v1);
                            act[nactive++] = v1;
                        }
                        else
                        {
                            NV_SGADD(v2);
                            act[nactive++] = v2;
                        }
                    }
                    else
                    {
                        longcode = MASH(longcode,v3);

                        /* sortindirect(lab+v3,hits,j-v3), sorttemplates.c's algorithm */
                        top = 0;
                        if (j - v3 > 1)
                        {
                            stk[0] = v3;
                            stk[1] = j - v3;
                            top = 1;
                        }
                        while (top > 0)
                        {
                            --top;
                            x0 = stk[2*top];
                            nn = stk[2*top+1];

                            if (nn < 11)
                            {
                                for (si = 1; si < nn; ++si)
                                {
                                    t1 = lab[x0+si];
                                    t2 = hits[t1];
                                    for (sj = si; hits[lab[x0+sj-1]] > t2; )
                                    {
                                        lab[x0+sj] = lab[x0+sj-1];
                                        if (--sj == 0) break;
                                    }
                                    lab[x0+sj] = t1;
                                }
                                continue;
                            }

                            if (nn < 320)
                            {
                                p1 = hits[lab[x0]]; p2 = hits[lab[x0+nn/2]]; p3 = hits[lab[x0+nn-1]];
                                pv = NV_SGMED3(p1,p2,p3);
                            }
                            else
                            {
                                p1 = hits[lab[x0]]; p2 = hits[lab[x0+1]]; p3 = hits[lab[x0+2]];
                                sa = NV_SGMED3(p1,p2,p3);
                                p1 = hits[lab[x0+nn/2-1]]; p2 = hits[lab[x0+nn/2]]; p3 = hits[lab[x0+nn/2+1]];
                                sd = NV_SGMED3(p1,p2,p3);
                                p1 = hits[lab[x0+nn-3]]; p2 = hits[lab[x0+nn-2]]; p3 = hits[lab[x0+nn-1]];
                                s = NV_SGMED3(p1,p2,p3);
                                pv = NV_SGMED3(sa,sd,s);
                            }

                            xa = xb = x0; xc = xd = x0+(nn-1);
                            for (;;)
                            {
                                while (xb <= xc && hits[lab[xb]] <= pv)
                                {
                                    if (hits[lab[xb]] == pv)
                                    {
                                        t1 = lab[xa]; lab[xa] = lab[xb]; lab[xb] = t1; ++xa;
                                    }
                                    ++xb;
                                }
                                while (xc >= xb && hits[lab[xc]] >= pv)
                                {
                                    if (hits[lab[xc]] == pv)
                                    {
                                        t1 = lab[xc]; lab[xc] = lab[xd]; lab[xd] = t1; --xd;
                                    }
                                    --xc;
                                }
                                if (xb > xc) break;
                                t1 = lab[xb]; lab[xb] = lab[xc]; lab[xc] = t1;
                                ++xb;
                                --xc;
                            }

                            sa = xa - x0;
                            ba = xb - xa;
                            if (ba > sa) s = sa; else s = ba;
                            for (xl = x0, xh = xb-s; s > 0; --s)
                            {
                                t1 = lab[xl]; lab[xl] = lab[xh]; lab[xh] = t1; ++xl; ++xh;
                            }
                            sd = xd - x0;
                            dc = xd - xc;
                            if (dc > nn-1-sd) s = nn-1-sd; else s = dc;
                            for (xl = xb, xh = x0 + (nn-s); s > 0; --s)
                            {
                                t1 = lab[xl]; lab[xl] = lab[xh]; lab[xh] = t1; ++xl; ++xh;
                            }

                            if (ba > dc)
                            {
                                if (ba > 1)
                                {
                                    stk[2*top] = x0; stk[2*top+1] = ba; ++top;
                                }
                                if (dc > 1)
                                {
                                    stk[2*top] = x0+(nn-dc); stk[2*top+1] = dc; ++top;
                                }
                            }
                            else
                            {
                                if (dc > 1)
                                {
                                    stk[2*top] = x0+(nn-dc); stk[2*top+1] = dc; ++top;
                                }
                                if (ba > 1)
                                {
                                    stk[2*top] = x0; stk[2*top+1] = ba; ++top;
                                }
                            }
                        }

                        act[nactive++] = v2;
                        NV_SGADD(v2);
                        if (v2-v1 >= v3-v2)
                        {
                            bigpos = -1;
                            bigsize = v2-v1;
                        }
                        else
                        {
                            bigpos = nactive-1;
                            bigsize = v3-v2;
                            longcode = MASH(longcode,bigsize);
                        }
                        for (k = v3-1; k < j-1;)
                        {
                            ptn[k] = level;
                            ++numcells;
                            l = k+1;
                            NV_SGADD(l);
                            act[nactive++] = l;
                            w3 = hits[lab[l]];
                            longcode = MASH(longcode,w3);
                            for (k = l; k < j-1
                                        && hits[lab[k+1]] == w3; ++k)
                                cst[lab[k+1]] = l;
                            size = k-l+1;
                            if (size == 1)
                                cst[lab[l]] = n;
                            else
                            {
                                cst[lab[l]] = l;
                                if (size > bigsize)
                                {
                                    bigsize = size;
                                    bigpos = nactive-1;
                                }
                            }
                        }

                        if (bigpos >= 0 && !NV_SGIS(v1))
                        {
                            NV_SGDEL(act[bigpos]);
                            NV_SGADD(v1);
                            act[bigpos] = v1;
                        }
                    }
                }
            }
        }
    }

    longcode = MASH(longcode,numcells);
    a->numcells = numcells; a->mv1 = mv1; a->mv2 = mv2;
    return longcode;
}

"""

SG_CS_START = "     /* Set CELLSTART[i] = starting point in lab[] of nontrivial cell\n"
SG_DIST_START = "    if (level <= 2 && nactive == 1 && ptn[ACTIVE[0]] <= level\n                   && *numcells <= n/8)\n    {\n"
SG_LOOP_START = "     /* Iterate until complete */\n"
SG_END = "    longcode = MASH(longcode,*numcells);\n    *code = CLEANUP(longcode);\n}\n"

SG_CALL = """    nv_sg_arg.lab = lab; nv_sg_arg.ptn = ptn; nv_sg_arg.active = active;
    nv_sg_arg.v = v; nv_sg_arg.d = d; nv_sg_arg.e = e;
    nv_sg_arg.cst = CELLSTART; nv_sg_arg.act = ACTIVE; nv_sg_arg.hits = HITS; nv_sg_arg.hcl = HITCELL;
    nv_sg_arg.vm1 = vmark1; nv_sg_arg.vm2 = vmark2;
    nv_sg_arg.vm1sz = vmark1_sz; nv_sg_arg.vm2sz = vmark2_sz;
    nv_sg_arg.elen = ((sparsegraph*)g)->nde;
    nv_sg_arg.longcode = longcode;
    nv_sg_arg.level = level; nv_sg_arg.n = n; nv_sg_arg.m = m; nv_sg_arg.nactive = nactive;
    nv_sg_arg.numcells = *numcells; nv_sg_arg.mv1 = vmark1_val; nv_sg_arg.mv2 = vmark2_val;
    if (nv_sg_arg.elen == 0) { nv_sg_arg.e = nv_sg_e0; nv_sg_arg.elen = 1; }
    for (i = 0; i < m; ++i) active[i] = active[i];
    longcode = refine_sg_pure(&nv_sg_arg);
    *numcells = nv_sg_arg.numcells;
    vmark1_val = nv_sg_arg.mv1; vmark2_val = nv_sg_arg.mv2;
    *code = CLEANUP(longcode);
}
"""


def sg_pure(text):
    """The refine_sg of `text` (the sparse candidate source) in the sg_pure form."""
    a = text.index(SG_CS_START)
    b = text.index(SG_DIST_START, a)
    c = text.index(SG_LOOP_START, b)
    z = text.index(SG_END, c)
    cellstart = text[a:b]
    dist = text[b:c]
    # The distance split: build CELLSTART first (as the original order does), then split.
    dist_body = dist[len(SG_DIST_START):]
    assert dist_body.rstrip().endswith("}")
    dist_body = dist_body.rstrip()[:-1]
    new = (SG_DIST_START + "    " + cellstart.replace("\n    ", "\n        ").rstrip() + "\n" + dist_body.rstrip()
           + "\n        nv_sg_arg.init = 0;\n    }\n    else\n        nv_sg_arg.init = 1;\n\n" + SG_CALL)
    text = text[:a] + new + text[z + len(SG_END):]
    i = text.index("void\nrefine_sg(graph *g, int *lab, int *ptn, int level, int *numcells,")
    return text[:i] + SG_STRUCT + "\n" + SG_PURE_FN + text[i:]




def sparse_sg_pure_source(original):
    """bcout (sparse_bc_out_source) in the sg_pure form. This is c/opt/nausparse.c on
    opt/track2, where refine_sg_pure is replaced by assembly (asm/refine_sg.S)."""
    return sg_pure(sparse_bc_out_source(original))


SPARSE_CANDIDATES["sgpure"] = sparse_sg_pure_source
sparse_candidate_source = sparse_sg_pure_source


def cells_list_bcpair(original):
    """clistcells with track 1's changes outside refine_cells (opt/track1 634fa6f): cheapautom's
    do-while cell loop (clistca) and bestcell's two-member cells (bcpair). clpair is not taken:
    it rewrites the count loop that refine_cells (asm/refine_cells.S) replaces. This is
    c/opt/naugraph.c on opt/track2."""
    text = cells_list_source(cheap_loop_source(original))
    text = replace_once(text, BC_PAIR_OLD, BC_PAIR_NEW)
    return replace_once(text, BC_PAIR_TAIL_OLD, BC_PAIR_TAIL_NEW)


def sparse_sg_pure_loops_source(original):
    """sgpure on track 1's sgloops (opt/track1 634fa6f): isautom_sg, cheapautom_sg and
    bestcell_sg_count as do-whiles (and the now-unused refine_sg_trivhits). sgscan is not taken:
    it rewrites the hit-cell sort inside refine_sg_pure (asm/refine_sg.S). This is
    c/opt/nausparse.c on opt/track2."""
    return sg_pure(sparse_sg_loops_source(original))


CANDIDATES["cellsbp"] = cells_list_bcpair
candidate_source = cells_list_bcpair
SPARSE_CANDIDATES["sgpureloops"] = sparse_sg_pure_loops_source
sparse_candidate_source = sparse_sg_pure_loops_source


def cells_list_rep(original):
    """cellsbp with track 1's bcrep (opt/track1 3f3fa77): bestcell keeps each nontrivial cell's
    representative in `workperm[nnt+v1]` and tests a two-member cell by one shift-and-xor.
    This is c/opt/naugraph.c on opt/track2."""
    text = cells_list_bcpair(original)
    text = replace_once(text, BC_REP_CLEAR_OLD, BC_REP_CLEAR_NEW)
    text = replace_once(text, BC_REP_TEST_OLD, BC_REP_TEST_NEW)
    return replace_once(text, BC_REP_WIN_OLD, BC_REP_WIN_NEW)


CANDIDATES["cellsrep"] = cells_list_rep
candidate_source = cells_list_rep


# Track 2: refine's singleton-splitter pass refine_trivial takes the struct nv_triv, the
# interface asm/refine_trivial.S implements, as refine_cells takes nv_cells.
TRIV_PROTO_OLD = """static long
refine_trivial(graph *g, int *lab, int *ptn, int level, int *numcells,
       int *count, set *active, int *code, int m, int n, int split1,
       long longcode, int hint, int maxpos);
"""

TRIV_PROTO_NEW = """/* The state of refine's singleton-splitter pass (refine_trivial). bucket is not used by the
   pass; it is there for a variant that keeps each cell's end in bucket + (n+2). */
struct nv_triv
{
    graph *g;
    int *lab,*ptn,*numcells,*count;
    set *active;
    int *bucket;
    int level,m,n,split1,hint;
    long longcode;
};

long refine_trivial(struct nv_triv *a);

"""

TRIV_CALL_OLD = """            packed = refine_trivial(g,lab,ptn,level,numcells,count,active,code,M,n,
                                    split1,longcode,hint,maxpos);
            hint = packed / 32768;
            longcode = packed % 32768;
"""

TRIV_CALL_NEW = """            nv_triv_arg.g = g; nv_triv_arg.lab = lab; nv_triv_arg.ptn = ptn; nv_triv_arg.numcells = numcells;
            nv_triv_arg.count = count; nv_triv_arg.active = active; nv_triv_arg.bucket = bucket;
            nv_triv_arg.level = level; nv_triv_arg.m = M; nv_triv_arg.n = n; nv_triv_arg.split1 = split1;
            nv_triv_arg.hint = hint; nv_triv_arg.longcode = longcode;
            for (i = 0; i < M; ++i) active[i] = active[i];
            longcode = refine_trivial(&nv_triv_arg);
            hint = nv_triv_arg.hint;
"""

# refine_cells' and refine_trivial's argument structs share one static block: nv_cells_arg and
# nv_triv_arg name the two members of the union nv_arg.
NV_ARG_OLD = "static struct nv_cells nv_cells_arg;\n\n"
NV_ARG_NEW = ("union nv_args\n{\n    struct nv_cells cells;\n    struct nv_triv triv;\n};\n\n"
              "static union nv_args nv_arg;\n#define nv_cells_arg (nv_arg.cells)\n"
              "#define nv_triv_arg (nv_arg.triv)\n")

TRIV_FN_OLD_HEAD = """static long
refine_trivial(graph *g, int *lab, int *ptn, int level, int *numcells,
       int *count, set *active, int *code, int m, int n, int split1,
       long longcode, int hint, int maxpos)
{
    int c1,c2,labc1,cell1,cell2;
    set *gptr;
    int prev,next;

"""

TRIV_FN_NEW_HEAD = """long
refine_trivial(struct nv_triv *a)
{
    graph *g;
    int *lab,*ptn,*numcells,*count;
    set *active;
    int level,m,n,split1,hint;
    long longcode;
    int c1,c2,labc1,cell1,cell2;
    set *gptr;
    int prev,next;

    g = a->g; lab = a->lab; ptn = a->ptn; numcells = a->numcells; count = a->count;
    active = a->active; level = a->level; m = a->m; n = a->n; split1 = a->split1;
    hint = a->hint; longcode = a->longcode;

"""


def cells_list_triv(original):
    """cellsrep with refine_trivial taking `struct nv_triv *` (the interface of
    asm/refine_trivial.S) through the static nv_triv_arg, like refine_cells. nv_triv_arg and
    nv_cells_arg are the two members of one static union, so refine keeps a single argument
    block (the proofs' `CellsOk` and write sets are unchanged). refine stores the
    fields and active's words back to themselves before the call, refine_trivial writes hint
    back and returns longcode (no packing), and tests and sets bits by shifts (NV_IS, NV_ADD)
    instead of the bit table."""
    text = cells_list_rep(original)
    text = replace_once(text, NV_ARG_OLD, "")
    text = replace_once(text, TRIV_PROTO_OLD, TRIV_PROTO_NEW + NV_ARG_NEW)
    text = replace_once(text, "    long longcode,packed;\n", "    long longcode;\n")
    text = replace_once(text, TRIV_CALL_OLD, TRIV_CALL_NEW)
    a = text.index(TRIV_FN_OLD_HEAD)
    b = text.index("    return (long)hint * 32768 + longcode;\n}\n", a)
    body = text[a + len(TRIV_FN_OLD_HEAD):b]
    body = replace_once(body, "if (ISELEMENT(gptr,labc1))", "if (NV_IS(gptr,labc1))")
    body = replace_once(body, "if (ISELEMENT(active,cell1) ||", "if (NV_IS(active,cell1) ||")
    body = replace_once(body, "ADDELEMENT(active,c1);", "NV_ADD(active,c1);")
    body = replace_once(body, "ADDELEMENT(active,cell1);", "NV_ADD(active,cell1);")
    return (text[:a] + TRIV_FN_NEW_HEAD + body + "    a->hint = hint;\n    return longcode;\n}\n"
            + text[b + len("    return (long)hint * 32768 + longcode;\n}\n"):])


CANDIDATES["cellstriv"] = cells_list_triv
candidate_source = cells_list_triv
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


def cells_list_cellend(original):
    """cellstriv with track 1's cellend (opt/track1 6c00f21): `refine` keeps each cell's end in
    `posp = bucket + (n + 2)` (bucket has `2n + 2` entries). refine's zero loop also zeroes the
    posp region, so the region holds plain ints before the entry scan records every cell's
    end. refine_trivial reaches posp through `a->bucket`; refine_cells reads a listed cell's
    end from posp, records each bucket fragment's end, and re-links the fragments by posp."""
    text = cells_list_triv(original)
    text = replace_once(text, "static TLS_ATTR int bucket[MAXN+2];",
                        "static TLS_ATTR int bucket[2*MAXN+2];")
    text = replace_once(text, "/* The state of refine's singleton-splitter pass (refine_trivial). bucket is not used by the\n"
                        "   pass; it is there for a variant that keeps each cell's end in bucket + (n+2). */",
                        "/* The state of refine's singleton-splitter pass (refine_trivial). The pass reads and updates\n"
                        "   each cell's end in bucket + (n+2) (posp). */")
    text = _in_region(text, "void\nrefine(graph *g", "long\nrefine_cells(struct nv_cells *a)\n{", [
        ("    int prev,next;\n", "    int prev,next;\n    int *posp;\n"),
        ('    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine");\n',
         '    DYNALLOC1(int,bucket,bucket_sz,2*n+2,"refine");\n'),
        ("        bucket[i] = 0;\n    }\n    bucket[n] = 0;\n    bucket[n+1] = 0;\n",
         "        bucket[i] = 0;\n        bucket[n+2+i] = 0;\n    }\n    bucket[n] = 0;\n    bucket[n+1] = 0;\n"
         "    posp = bucket + (n + 2);\n"),
        ("        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n        if (cell1 != cell2)\n",
         "        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n        posp[cell1] = cell2;\n"
         "        if (cell1 != cell2)\n"),
    ])
    text = _in_region(text, "long\nrefine_cells(struct nv_cells *a)\n{", "\n}\n", [
        ("    int i,c1,c2,cell1,cell2,cnt,bmin,bmax,prev,next;\n",
         "    int i,c1,c2,cell1,cell2,cnt,bmin,bmax,prev,next;\n    int *posp;\n"),
        ("    hint = a->hint; maxpos = a->maxpos; longcode = a->longcode;\n",
         "    hint = a->hint; maxpos = a->maxpos; longcode = a->longcode;\n    posp = bucket + (n + 2);\n"),
        ("        next = count[cell1];\n        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n",
         "        next = count[cell1];\n        cell2 = posp[cell1];\n"),
        ("                if (c2 <= cell2) ptn[c2-1] = level;\n",
         "                if (c2 <= cell2) ptn[c2-1] = level;\n                posp[c1] = c2-1;\n"),
        ("            for (c2 = c1; ptn[c2] > level; ++c2) {}\n", "            c2 = posp[c1];\n"),
    ])
    text = _in_region(text, "long\nrefine_trivial(struct nv_triv *a)\n{", "\n}\n", [
        ("    int prev,next;\n", "    int prev,next;\n    int *posp;\n"),
        ("    gptr = GRAPHROW(g,lab[split1],M);\n",
         "    gptr = GRAPHROW(g,lab[split1],M);\n    posp = a->bucket + (n + 2);\n"),
        ("        next = count[cell1];\n        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n",
         "        next = count[cell1];\n        cell2 = posp[cell1];\n"),
        ("            ptn[c2] = level;\n",
         "            ptn[c2] = level;\n            posp[cell1] = c2;\n            posp[c1] = cell2;\n"),
    ])
    return text


def cells_list_chexit(original):
    """cells_list_cellend with track 1's chexit (opt/track1 ecf5808): cheapautom's early exit.
    This is c/opt/naugraph.c on opt/track2."""
    return cheap_exit(cells_list_cellend(original), "\ncheapautom")


def sparse_pure_chexit_source(original):
    """sgpureloops with track 1's bcprune (opt/track1 6c00f21) and chexit (ecf5808):
    bestcell_sg counts only cells that could beat the best so far, and cheapautom_sg returns
    FALSE once its final test must fail. This is c/opt/nausparse.c on opt/track2."""
    text = sparse_bestcell_prune_source(original, base=sparse_sg_pure_loops_source)
    return cheap_exit(text, "\ncheapautom_sg")


CANDIDATES["cellsend"] = cells_list_cellend
CANDIDATES["cellschexit"] = cells_list_chexit
SPARSE_CANDIDATES["purechexit"] = sparse_pure_chexit_source
candidate_source = cells_list_chexit
sparse_candidate_source = sparse_pure_chexit_source


# Track 2: bestcell_sg's counting body is bestcell_sg_core, which takes the struct nv_bcsg (the
# interface of asm/bestcell_sg_core.S) through the static nv_bcsg_arg.
BCSG_OLD_HEAD = """static int
bestcell_sg(graph *g, int *lab, int *ptn, int level,
                                          int tc_level, int m, int n)
{
    int nnt;
    int *d,*e;
    int i,k,di;
    int *work1b,*stack;
    int hitcells,h;
    int maxcnt;
    size_t *v,vi,j;

    SG_VDE(g,v,d,e);

"""

BCSG_OLD_ALLOC_END = """#endif
    work1b = work1 + (n/2);
"""

BCSG_STRUCT = """/* The state of bestcell_sg's count (bestcell_sg_core). bestcell_sg_core reaches every
   array it reads or writes through the struct; e has elen entries (nv_sg_e0 and 1 for a
   graph without edges, so that every region is nonempty). */
struct nv_bcsg {
    size_t *v;                /* 0 */
    int *d,*e,*lab,*ptn;      /* 8 16 24 32 */
    int *w1,*w2,*w3,*w4;      /* 40 48 56 64: work1 to work4 */
    size_t elen;              /* 72 */
    int level,n;              /* 80 84 */
};
static struct nv_bcsg nv_bcsg_arg;
long bestcell_sg_core(struct nv_bcsg *a);

"""

BCSG_NEW_HEAD = """static int
bestcell_sg(graph *g, int *lab, int *ptn, int level,
                                          int tc_level, int m, int n)
{
    int *d,*e;
    size_t *v;

    SG_VDE(g,v,d,e);

"""

BCSG_NEW_ALLOC_END = """#endif

    nv_bcsg_arg.v = v; nv_bcsg_arg.d = d; nv_bcsg_arg.e = e;
    nv_bcsg_arg.lab = lab; nv_bcsg_arg.ptn = ptn;
    nv_bcsg_arg.w1 = work1; nv_bcsg_arg.w2 = work2; nv_bcsg_arg.w3 = work3; nv_bcsg_arg.w4 = work4;
    nv_bcsg_arg.elen = ((sparsegraph*)g)->nde;
    nv_bcsg_arg.level = level; nv_bcsg_arg.n = n;
    if (nv_bcsg_arg.elen == 0) { nv_bcsg_arg.e = nv_sg_e0; nv_bcsg_arg.elen = 1; }
    return (int)bestcell_sg_core(&nv_bcsg_arg);
}

long
bestcell_sg_core(struct nv_bcsg *a)
{
    int nnt;
    int *d,*e,*lab,*ptn,*work1,*work2,*work3,*work4;
    int i,k,di,level,n;
    int *work1b,*stack;
    int maxcnt;
    size_t *v,vi,j;

    v = a->v; d = a->d; e = a->e; lab = a->lab; ptn = a->ptn;
    work1 = a->w1; work2 = a->w2; work3 = a->w3; work4 = a->w4;
    level = a->level; n = a->n;
    work1b = work1 + (n/2);
"""


def sparse_bcsg_source(original):
    """purechexit with bestcell_sg's body after its four DYNALLOC1s outlined into
    bestcell_sg_core, which takes `struct nv_bcsg *` (the interface of asm/bestcell_sg_core.S)
    through the static nv_bcsg_arg. bestcell_sg keeps SG_VDE and the DYNALLOC1s, stores the
    fields (e = nv_sg_e0 and elen = 1 for a graph without edges, as for nv_sg_arg) and returns
    bestcell_sg_core's result. bestcell_sg_core loads the fields into locals (work1 to work4
    shadow the statics, so START, SIZE, NNTCELL, HITS and COUNT keep their meaning) and runs
    the old body, still calling the static bestcell_sg_count. No array is cleared: the work
    arrays hold ints up to their capacities (WorkInts, HitsOk). This is c/opt/nausparse.c on
    opt/track2."""
    text = sparse_pure_chexit_source(original)
    a = text.index(BCSG_OLD_HEAD)
    b = text.index(BCSG_OLD_ALLOC_END, a)
    alloc = text[a + len(BCSG_OLD_HEAD):b]
    fwd = "static int\nbestcell_sg_count(int *e, size_t vi, int di, int n, int *nn, int *hts, int *stack, int *sz);\n\n"
    text = replace_once(text, fwd, fwd + BCSG_STRUCT)
    a = text.index(BCSG_OLD_HEAD)
    b = text.index(BCSG_OLD_ALLOC_END, a)
    text = text[:a] + BCSG_NEW_HEAD + alloc + BCSG_NEW_ALLOC_END + text[b + len(BCSG_OLD_ALLOC_END):]
    return text


SPARSE_CANDIDATES["bcsg"] = sparse_bcsg_source
sparse_candidate_source = sparse_bcsg_source


# Track 2: isautom_sg's loop is isautom_sg_core, which takes the struct nv_iasg (the interface
# of asm/isautom_sg_core.S) through the static nv_iasg_arg.
IASG_OLD = """boolean
isautom_sg(graph *g, int *p, boolean digraph, int m, int n)
{
    int *d,*e;
    size_t *v;
    int i,pi,di;
    size_t vi,vpi;
    int *wp;
    short *mark,tv;

    SG_VDE(g,v,d,e);

    PREPAREMARKS1(n);

    for (i = 0; i < n; ++i)
    if (p[i] != i || digraph)
    {
        pi = p[i];
        di = d[i];
        if (d[pi] != di) return FALSE;

        vi = v[i];
        vpi = v[pi];
        RESETMARKS1;
        if (di > 0)
        {
            mark = vmark1; tv = vmark1_val;
            wp = e + vi;
            do { mark[p[*wp]] = tv; ++wp; } while (--di > 0);
            wp = e + vpi; di = d[pi];
            do { if (mark[*wp] != tv) return FALSE; ++wp; } while (--di > 0);
        }
    }

    return TRUE;
}
"""

IASG_E0 = "static int nv_sg_e0[1];      /* e when the graph has no edges: regions are nonempty */\n"

IASG_NEW = """/* The state of isautom_sg's loop (isautom_sg_core). isautom_sg_core reaches every array it
   reads or writes through the struct; mark and val are vmark1 and vmark1_val, and e has elen
   entries (nv_sg_e0 and 1 for a graph without edges, so that every region is nonempty). */
struct nv_iasg {
    size_t *v;                /* 0 */
    int *d,*e,*p;             /* 8 16 24 */
    short *mark;              /* 32: vmark1 */
    size_t marksz;            /* 40: vmark1_sz */
    int digraph,n;            /* 48 52 */
    int val;                  /* 56: vmark1_val */
    size_t elen;              /* 64; size 72 */
};
static struct nv_iasg nv_iasg_arg;
""" + IASG_E0 + """long isautom_sg_core(struct nv_iasg *a);

boolean
isautom_sg(graph *g, int *p, boolean digraph, int m, int n)
{
    long r;
    preparemarks1(n);
    SG_VDE(g,nv_iasg_arg.v,nv_iasg_arg.d,nv_iasg_arg.e);
    nv_iasg_arg.elen = ((sparsegraph*)g)->nde;
    if (nv_iasg_arg.elen == 0) { nv_iasg_arg.e = nv_sg_e0; nv_iasg_arg.elen = 1; }
    nv_iasg_arg.p = p; nv_iasg_arg.mark = vmark1; nv_iasg_arg.marksz = vmark1_sz;
    nv_iasg_arg.digraph = digraph; nv_iasg_arg.n = n; nv_iasg_arg.val = vmark1_val;
    r = isautom_sg_core(&nv_iasg_arg);
    vmark1_val = (short)nv_iasg_arg.val;
    return (boolean)r;
}

long
isautom_sg_core(struct nv_iasg *a)
{
    size_t *v; int *d,*e,*p; short *mark; size_t marksz,ij,vi,vpi;
    int digraph,n,val,i,pi,di; int *wp; short tv;
    v = a->v; d = a->d; e = a->e; p = a->p; mark = a->mark; marksz = a->marksz;
    digraph = a->digraph; n = a->n; val = a->val;
    for (i = 0; i < n; ++i)
    if (p[i] != i || digraph)
    {
        pi = p[i]; di = d[i];
        if (d[pi] != di) { a->val = val; return 0; }
        vi = v[i]; vpi = v[pi];
        if (val >= 32000) { for (ij = 0; ij < marksz; ++ij) mark[ij] = 0; val = 1; } else ++val;
        if (di > 0)
        {
            tv = (short)val; wp = e + vi;
            do { mark[p[*wp]] = tv; ++wp; } while (--di > 0);
            wp = e + vpi; di = d[pi];
            do { if (mark[*wp] != tv) { a->val = val; return 0; } ++wp; } while (--di > 0);
        }
    }
    a->val = val; return 1;
}
"""


def sparse_iasg_source(original):
    """bcsg with isautom_sg's loop outlined into isautom_sg_core, which takes
    `struct nv_iasg *` (the interface of asm/isautom_sg_core.S) through the static
    nv_iasg_arg. isautom_sg keeps preparemarks1 (PREPAREMARKS1), stores the fields (e =
    nv_sg_e0 and elen = 1 for a graph without edges, as for nv_sg_arg; mark, marksz and val
    are vmark1, vmark1_sz and vmark1_val), calls isautom_sg_core and stores val back into
    vmark1_val. isautom_sg_core runs the old loop on the fields, with RESETMARKS1 on its local
    val and every exit storing val into the struct. The definition of nv_sg_e0 moves up to
    the struct, before isautom_sg. This is c/opt/nausparse.c on opt/track2."""
    text = sparse_bcsg_source(original)
    text = replace_once(text, IASG_E0, "")
    return replace_once(text, IASG_OLD, IASG_NEW)


SPARSE_CANDIDATES["iasg"] = sparse_iasg_source
sparse_candidate_source = sparse_iasg_source


# Track 2: bestcell's body is bestcell_core, which takes the struct nv_bc (the interface of
# asm/bestcell_core.S) through the static nv_bc_arg, a third member of the union nv_arg.
BC_STRUCT = """/* The state of bestcell's cell scan (bestcell_core). bestcell_core reaches every array it
   reads or writes through the struct. */
struct nv_bc
{
    graph *g;
    int *lab,*ptn,*workperm;
    set *workset;
    int *bucket;
    int level,m,n;
};

long bestcell_core(struct nv_bc *a);

"""

BC_FN_OLD_HEAD = """static int
bestcell(const graph *g, const int *lab, const int *ptn, int level,
         int tc_level, int m, int n)
{
    int i;
    set *gp;
    setword setword1,setword2;
    int v1,v2,nnt,wlo,wn;

#if !MAXN 
    DYNALLOC1(int,workperm,workperm_sz,n,"bestcell"); 
    DYNALLOC1(set,workset,workset_sz,m,"bestcell"); 
    DYNALLOC1(int,bucket,bucket_sz,n+2,"bestcell"); 
#endif

"""

BC_FN_NEW_HEAD = """static int
bestcell(const graph *g, const int *lab, const int *ptn, int level,
         int tc_level, int m, int n)
{

#if !MAXN 
    DYNALLOC1(int,workperm,workperm_sz,n,"bestcell"); 
    DYNALLOC1(set,workset,workset_sz,m,"bestcell"); 
    DYNALLOC1(int,bucket,bucket_sz,n+2,"bestcell"); 
#endif

    nv_bc_arg.g = g; nv_bc_arg.lab = lab; nv_bc_arg.ptn = ptn; nv_bc_arg.workperm = workperm;
    nv_bc_arg.workset = workset; nv_bc_arg.bucket = bucket;
    nv_bc_arg.level = level; nv_bc_arg.m = m; nv_bc_arg.n = n;
    EMPTYSET(workset,m);
    return (int)bestcell_core(&nv_bc_arg);
}

long
bestcell_core(struct nv_bc *a)
{
    graph *g;
    int *lab,*ptn,*workperm,*bucket;
    set *workset;
    int level,m,n;
    int i;
    int *wp,*b;
    set *gp;
    setword setword1,setword2;
    int v1,v2,nnt,wlo,wn;

    g = a->g; lab = a->lab; ptn = a->ptn; workperm = a->workperm; workset = a->workset;
    bucket = a->bucket; level = a->level; m = a->m; n = a->n;
    wp = workperm; b = bucket;
    for (i = 0; i < n - 3; i += 4)
    {
        *(long *)(wp + i) = 0; *(long *)(wp + i + 2) = 0;
        *(long *)(b + i) = 0; *(long *)(b + i + 2) = 0;
    }
    for (; i < n; ++i) { wp[i] = 0; b[i] = 0; }

"""


def cells_list_bc(original):
    """cellschexit with bestcell's body outlined into bestcell_core, which takes
    `struct nv_bc *` (the interface of asm/bestcell_core.S) through the static nv_bc_arg, the
    third member of the union nv_arg (whose block and 112 bytes are unchanged). bestcell keeps
    its three DYNALLOC1s, stores the fields, clears workset (EMPTYSET) and returns
    bestcell_core's result. workperm and bucket hold ints up to their capacities
    (Alloc.IntsOk, DenseRep.DenseInts), so every region bestcell_core reads holds plain bytes
    (a store-back `workset[i] = workset[i]` would need every word defined, which is why
    workset is still cleared here). bestcell_core loads the fields into locals, first zeroes
    workperm[0..n) and bucket[0..n) (check39 BZ, moved from bestcell: four ints of each per
    pass by two 8-byte stores through `long *`, whose bytes CompCert encodes as plain zeros,
    then one int of each; bucket[n], bucket[n+1] are not touched), runs bestcell's former
    body and sets bits by shifts (NV_ADD) instead of the bit table. cells_list_ia builds on
    it."""
    text = cells_list_chexit(original)
    text = replace_once(text, "long refine_trivial(struct nv_triv *a);\n\n",
                        "long refine_trivial(struct nv_triv *a);\n\n" + BC_STRUCT)
    text = replace_once(text, "    struct nv_triv triv;\n};\n",
                        "    struct nv_triv triv;\n    struct nv_bc bc;\n};\n")
    text = replace_once(text, "#define nv_triv_arg (nv_arg.triv)\n",
                        "#define nv_triv_arg (nv_arg.triv)\n#define nv_bc_arg (nv_arg.bc)\n")
    a = text.index(BC_FN_OLD_HEAD)
    b = text.index("    return (int)workperm[v1];\n}\n", a)
    body = text[a + len(BC_FN_OLD_HEAD):b]
    body = replace_once(body, "ADDELEMENT(workset,lab[i]);", "NV_ADD(workset,lab[i]);")
    return text[:a] + BC_FN_NEW_HEAD + body + text[b:]


CANDIDATES["cellsbc"] = cells_list_bc
candidate_source = cells_list_bc


# Track 2: isautom's body is isautom_core (the interface of asm/isautom_core.S), a leaf with
# isautom's own arguments that tests bits by shifts (NV_IS) instead of reading the bit table.
IA_NV_OLD = """/* refine_cells reads no global tables: set bits by shifts, POPCOUNT by SWAR
   (or the popcnt instruction in the gcc stand-in, with -DNV_HWPOP). */
#define NV_BIT(pos) (((setword)1 << (WORDSIZE-1)) >> SETBT(pos))
#define NV_ADD(s,pos) ((s)[SETWD(pos)] |= NV_BIT(pos))
#define NV_DEL(s,pos) ((s)[SETWD(pos)] &= ~NV_BIT(pos))
#define NV_IS(s,pos) (((s)[SETWD(pos)] & NV_BIT(pos)) != 0)
"""

IA_NV_NEW = """/* refine_cells reads no global tables: set bits by shifts (NV_BIT, NV_ADD, NV_DEL, NV_IS,
   above isautom_core), POPCOUNT by SWAR (or the popcnt instruction in the gcc stand-in, with
   -DNV_HWPOP). */
"""

IA_NV_DEFS = """/* isautom_core, refine_cells, refine_trivial and bestcell_core read no global tables: they
   set and test bits by shifts. */
#define NV_BIT(pos) (((setword)1 << (WORDSIZE-1)) >> SETBT(pos))
#define NV_ADD(s,pos) ((s)[SETWD(pos)] |= NV_BIT(pos))
#define NV_DEL(s,pos) ((s)[SETWD(pos)] &= ~NV_BIT(pos))
#define NV_IS(s,pos) (((s)[SETWD(pos)] & NV_BIT(pos)) != 0)

"""

IA_OLD_HEAD = """boolean
isautom(graph *g, int *perm, boolean digraph, int m, int n)
{
"""

IA_NEW_HEAD = """long
isautom_core(graph *g, int *perm, int digraph, int m, int n)
{
"""

IA_WRAPPER = """boolean
isautom(graph *g, int *perm, boolean digraph, int m, int n)
{
    return (boolean)isautom_core(g,perm,digraph,m,n);
}
"""


def cells_list_ia(original):
    """cellsbc with isautom's body outlined into the non-static leaf
    `long isautom_core(graph *g, int *perm, int digraph, int m, int n)` (the interface of
    asm/isautom_core.S), which returns TRUE or FALSE and tests bits by shifts (NV_IS, whose
    definitions move above it) instead of the bit table, so that it reads only g and perm.
    isautom, in the dispatch table, returns (boolean)isautom_core(g,perm,digraph,m,n). cells_list_rc
    builds on it."""
    text = cells_list_bc(original)
    text = replace_once(text, IA_NV_OLD, IA_NV_NEW)
    a = text.index(IA_OLD_HEAD)
    b = text.index("    return TRUE;\n}\n", a) + len("    return TRUE;\n}\n")
    body = text[a + len(IA_OLD_HEAD):b]
    body = replace_once(body, "if (!ISELEMENT(pgp,posp)) return FALSE;",
                        "if (!NV_IS(pgp,posp)) return FALSE;")
    c = text.rindex("/*****", 0, text.index("*  isautom(g,perm,digraph,m,n) = TRUE"))
    return (text[:c] + IA_NV_DEFS + text[c:a] + IA_NEW_HEAD + body + "\n" + IA_WRAPPER
            + text[b:])


CANDIDATES["cellsia"] = cells_list_ia
candidate_source = cells_list_ia


# Track 2: refine's body after its allocations is refine_core (the interface of
# asm/refine_core.S), which takes `struct nv_ref *`. The struct (416 bytes) holds refine's
# arguments and work arrays (read-only fields, 0 .. 84) and a scratch region [88, 416): the
# asm's save area and the two callee structs, which refine_core fills before each call of
# refine_trivial (&r->triv, offset 328) or refine_cells (&r->cells, offset 216) and zeroes
# before it returns, so that its footprint is that of the asm.
RC_STRUCT = """/* The state of refine after its allocations (refine_core). The fields up to n are read
   only; save, cells and triv are scratch: refine_core fills cells and triv before each call
   of refine_cells or refine_trivial (asm/refine_core.S keeps its caller's registers in save),
   and the scratch is all zero when refine_core returns. */
struct nv_ref
{
    graph *g;
    int *lab,*ptn,*numcells,*count;
    set *active,*workset;
    int *bucket,*workperm;
    int level,m,n,pad;
    long save[16];
    struct nv_cells cells;
    struct nv_triv triv;
};

int refine_core(struct nv_ref *r);

"""

RC_OLD_HEAD = """void
refine(graph *g, int *lab, int *ptn, int level, int *numcells,
       int *count, set *active, int *code, int m, int n)
{

#if MAXM==1
    refine1(g,lab,ptn,level,numcells,count,active,code,m,n);
}
#else

"""

RC_OLD_ALLOC = """#if !MAXN
    DYNALLOC1(int,workperm,workperm_sz,n,"refine");
    DYNALLOC1(set,workset,workset_sz,m,"refine");
    DYNALLOC1(int,bucket,bucket_sz,2*n+2,"refine");
#endif

"""

RC_OLD_TAIL = """    longcode = MASH(longcode,*numcells);
    *code = CLEANUP(longcode);
}
#endif /* else case of MAXM==1 */
"""

RC_CORE_HEAD = """int
refine_core(struct nv_ref *r)
{
    graph *g;
    int *lab,*ptn,*numcells,*count;
    set *active;
    int level,m,n;
"""

RC_CORE_LOADS = """    long *zp;
    int zi;

    g = r->g; lab = r->lab; ptn = r->ptn; numcells = r->numcells; count = r->count;
    active = r->active;
    level = r->level; m = r->m; n = r->n;

"""

RC_CORE_TAIL = """    longcode = MASH(longcode,*numcells);
    zp = r->save;
    for (zi = 0; zi < 41; ++zi) zp[zi] = 0;
    return CLEANUP(longcode);
}

"""

RC_WRAPPER = """void
refine(graph *g, int *lab, int *ptn, int level, int *numcells,
       int *count, set *active, int *code, int m, int n)
{

#if MAXM==1
    refine1(g,lab,ptn,level,numcells,count,active,code,m,n);
}
#else

    struct nv_ref nv_ref_arg;
    long *zp;
    int zi;

#if !MAXN
    DYNALLOC1(int,workperm,workperm_sz,n,"refine");
    DYNALLOC1(set,workset,workset_sz,m,"refine");
    DYNALLOC1(int,bucket,bucket_sz,2*n+2,"refine");
#endif

    zp = nv_ref_arg.save;
    for (zi = 0; zi < 41; ++zi) zp[zi] = 0;
    nv_ref_arg.g = g; nv_ref_arg.lab = lab; nv_ref_arg.ptn = ptn; nv_ref_arg.numcells = numcells;
    nv_ref_arg.count = count; nv_ref_arg.active = active; nv_ref_arg.workset = workset;
    nv_ref_arg.bucket = bucket; nv_ref_arg.workperm = workperm;
    nv_ref_arg.level = level; nv_ref_arg.m = M; nv_ref_arg.n = n;
    *code = refine_core(&nv_ref_arg);
}
#endif /* else case of MAXM==1 */
"""


def cells_list_rc(original):
    """cellsia with refine's body after its three DYNALLOC1s outlined into the non-static
    `int refine_core(struct nv_ref *r)` (the interface of asm/refine_core.S). refine_core
    loads the fields g .. n except workset, bucket and workperm into locals of refine's
    names (the body uses the DYNALLSTAT globals workset, bucket and workperm, which the
    wrapper stores into those fields, as refine's body did), runs refine's former body with the callee structs r->triv and
    r->cells in place of nv_arg's members, copies active and workset to themselves word by
    word once before the main loop (in place of active's copies before each inner call), zeroes the scratch save .. triv (41 words) and
    returns CLEANUP(longcode). refine keeps its allocations, zeroes the scratch of its local
    struct nv_ref, stores the fields and sets *code = refine_core(&nv_ref_arg). nv_arg keeps
    its three members (bestcell uses nv_bc_arg). cells_list_ps builds on it."""
    text = cells_list_ia(original)
    a = text.index(RC_OLD_HEAD)
    c = text.index(RC_OLD_ALLOC, a)
    decls = text[a + len(RC_OLD_HEAD):c]
    d = c + len(RC_OLD_ALLOC)
    e = text.index(RC_OLD_TAIL, d)
    body = text[d:e]
    body = body.replace("nv_triv_arg.", "r->triv.").replace("&nv_triv_arg", "&r->triv")
    body = body.replace("nv_cells_arg.", "r->cells.").replace("&nv_cells_arg", "&r->cells")
    # active and workset are copied word by word to themselves once, before the main loop
    # (so that both hold plain bytes from there on), instead of active before each inner call.
    copy = "            for (i = 0; i < M; ++i) active[i] = active[i];\n"
    assert body.count(copy) == 2
    body = body.replace(copy, "")
    body = replace_once(body, "    while (*numcells < n",
                        "    for (i = 0; i < M; ++i) { active[i] = active[i]; workset[i] = workset[i]; }\n"
                        "    while (*numcells < n")
    s = text.index("union nv_args\n")
    core = RC_CORE_HEAD + decls + RC_CORE_LOADS + body + RC_CORE_TAIL
    return (text[:s] + RC_STRUCT + text[s:a] + core + RC_WRAPPER
            + text[e + len(RC_OLD_TAIL):])


CANDIDATES["cellsrc"] = cells_list_rc
candidate_source = cells_list_rc


# Track 2: testcanlab and updatecan call permset_core (the interface of asm/permset_core.S),
# a leaf that is nautil's permset with perm's length n as an argument and bits set by shifts
# (NV_ADD) instead of the bit tables. nautil's permset is unchanged.
PS_CORE = """/*****************************************************************************
*                                                                            *
*  permset_core(set1,set2,m,n,perm) is nautil's permset(set1,set2,m,perm):   *
*  set2 = {perm[i] | i in set1}, where set1 has no element >= n and perm     *
*  has n entries.  It reads no global table.                                 *
*                                                                            *
*****************************************************************************/

long
permset_core(set *set1, set *set2, int m, int n, int *perm)
{
    int w,b,pos;
    setword setw,x;

    for (w = 0; w < m; ++w) set2[w] = 0;
    for (w = 0; w < m; ++w)
    {
        setw = set1[w];
        while (setw)
        {
            x = setw;
            b = 0;
            if ((x & 0xFFFFFFFF00000000UL) == 0) { b = 32; x <<= 32; }
            if ((x & 0xFFFF000000000000UL) == 0) { b += 16; x <<= 16; }
            if ((x & 0xFF00000000000000UL) == 0) { b += 8; x <<= 8; }
            if ((x & 0xF000000000000000UL) == 0) { b += 4; x <<= 4; }
            if ((x & 0xC000000000000000UL) == 0) { b += 2; x <<= 2; }
            if ((x & 0x8000000000000000UL) == 0) b += 1;
            setw &= BITMASK(b);
            pos = perm[TIMESWORDSIZE(w) + b];
            NV_ADD(set2,pos);
        }
    }
    return 0;
}

"""


def cells_list_ps(original):
    """cellsrc with the non-static leaf `long permset_core(set *set1, set *set2, int m, int n,
    int *perm)` (the interface of asm/permset_core.S) before testcanlab: nautil's permset
    with perm's length n as an argument (used only by the specification), the first bit of
    each word found by isautom_core's six-step search and set2's bits set by NV_ADD, so that
    it reads no global table; it returns 0. testcanlab and updatecan call
    permset_core(GRAPHROW(g,lab[i],M),...,M,n,workperm) instead of permset; nautil's permset
    is unchanged. This is c/opt/naugraph.c on opt/track2."""
    text = cells_list_rc(original)
    head = text.rindex("/*****", 0, text.index("*  testcanlab(g,canong,lab,samerows,m,n) compares"))
    text = text[:head] + PS_CORE + text[head:]
    text = replace_once(text, "*  GLOBALS ACCESSED: workset<rw>,permset(),workperm<rw>                      *",
                        "*  GLOBALS ACCESSED: workset<rw>,permset_core(),workperm<rw>                 *")
    text = replace_once(text, "        permset(GRAPHROW(g,lab[i],M),workset,M,workperm);",
                        "        permset_core(GRAPHROW(g,lab[i],M),workset,M,n,workperm);")
    text = replace_once(text, "*  GLOBALS ACCESSED: permset(),workperm<rw>                                  *",
                        "*  GLOBALS ACCESSED: permset_core(),workperm<rw>                             *")
    text = replace_once(text, "        permset(GRAPHROW(g,lab[i],M),ph,M,workperm);",
                        "        permset_core(GRAPHROW(g,lab[i],M),ph,M,n,workperm);")
    return text


CANDIDATES["cellsps"] = cells_list_ps
candidate_source = cells_list_ps


# Track 2: nv_io.c's nv_put_ints converts runs of numbers in [0, 9999] with nv_put_core (the
# interface of asm/nv_put_core.S) into the private buffer nv_pis and copies them into nv_outbuf
# with volatile byte stores. The flush check and the conversion of any other number are
# nv_put_ints's original code. nv_put, nv_read, nv_read_ints and nv_flush are unchanged.
NV_PUT_INTS_OLD = """/* nv_put's body for each of a[0..n). */
int nv_put_ints(int pos, int *a, long n) {
  unsigned long w, t;
  int len, i;
  long x, j;
  for (j = 0; j < n; j++) {
    x = a[j];
    if (pos > NV_CAP - 24) {
      nv_syswrite(nv_outbuf, pos);
      pos = 0;
    }
    if (x < 0) {
"""

NV_PUT_INTS_OLD_TAIL = """    pos = pos + len + 1;
  }
  return pos;
}
"""

NV_PUT_CORE = """/* The decimal text of a[j], a[j+1], ... (each number's digits without leading zeros, then
   '\\n') into buf, for numbers in [0, 9999]: it stops before the first a[j+k] outside [0, 9999],
   at j + k = n, or once pos plus the text's length exceeds NV_CAP - 24. Each number is the
   word v, whose low bytes are its text and the rest zero, stored as 8 bytes. Requires
   0 <= j < n, 0 <= a[j] <= 9999, 0 <= pos <= NV_CAP - 24 and buf of NV_CAP bytes; returns
   (k << 32) | len (the count and the text's length). */
long nv_put_core(int *a, long n, long j, long pos, unsigned char *buf) {
  unsigned long w, hi, m, t, v;
  long k, len, z8, b;
  k = 0;
  len = 0;
  for (;;) {
    w = (unsigned long)(long)a[j + k];
    if (w > 9999UL) break;
    hi = (w * 5243UL) >> 19;
    m = (w << 16) + hi - hi * 6553600UL;
    t = ((m * 103UL) >> 10) & 0x000F000FUL;
    v = (m << 8) + t - t * 2560UL;
    z8 = 8 * ((w < 1000UL) + (w < 100UL) + (w < 10UL));
    v = (v + 0x0A30303030UL) >> z8;
    for (b = 0; b < 8; b++)
      buf[len + b] = (unsigned char)(v >> (8 * b));
    len = len + 5 - z8 / 8;
    k++;
    if (pos + len > NV_CAP - 24) break;
    if (j + k >= n) break;
  }
  return (k << 32) | len;
}

static unsigned char nv_pis[NV_CAP];

/* nv_put's body for each of a[0..n); runs of numbers in [0, 9999] go through nv_put_core
   and are copied from nv_pis into nv_outbuf, one volatile byte store per byte. */
int nv_put_ints(int pos, int *a, long n) {
  unsigned long w, t;
  int len, i;
  long x, j, r, m;
  volatile unsigned char *o;
  unsigned char *p, *e;
  j = 0;
  while (j < n) {
    x = a[j];
    if (pos > NV_CAP - 24) {
      nv_syswrite(nv_outbuf, pos);
      pos = 0;
    }
    if ((unsigned long)x <= 9999UL) {
      r = nv_put_core(a, n, j, (long)pos, nv_pis);
      m = r & 4294967295L;
      j = j + (r >> 32);
      o = nv_outbuf + pos;
      p = nv_pis;
      e = nv_pis + (m & ~3L);
      while (p < e) {
        o[0] = p[0];
        o[1] = p[1];
        o[2] = p[2];
        o[3] = p[3];
        o = o + 4;
        p = p + 4;
      }
      e = nv_pis + m;
      while (p < e) {
        *o = *p;
        o++;
        p++;
      }
      pos = (int)(pos + m);
      continue;
    }
    if (x < 0) {
"""

NV_PUT_INTS_NEW_TAIL = """    pos = pos + len + 1;
    j++;
  }
  return pos;
}
"""


def nv_io_put_core(original):
    """c/harness/nv_io.c with nv_put_ints's loop calling nv_put_core (the interface of
    asm/nv_put_core.S, defined before it) for each run of numbers in [0, 9999], then copying
    the run's text from the static nv_pis into nv_outbuf four volatile bytes at a time and the
    rest one at a time (every byte of nv_outbuf[pos .. pos + len) is stored once, in order).
    The loop is a while loop over j; the flush check and the code for a number outside
    [0, 9999] are the original's (that code now ends with j++). This is c/opt/nv_io.c on
    opt/track2."""
    text = _text(original)
    a = text.index(NV_PUT_INTS_OLD)
    b = text.index(NV_PUT_INTS_OLD_TAIL, a)
    body = text[a + len(NV_PUT_INTS_OLD):b]
    return (text[:a] + NV_PUT_CORE + body + NV_PUT_INTS_NEW_TAIL
            + text[b + len(NV_PUT_INTS_OLD_TAIL):])


NV_IO_CANDIDATES = {"stock": _text, "putcore": nv_io_put_core}
nv_io_candidate_source = nv_io_put_core


# Track 2, check36: a fast path in nv_read and in each iteration of nv_read_ints's loop. When
# len - pos >= 12 and nv_inbuf[pos] is a digit, it reads the digits at pos + 1, ..., pos + 10
# up to the first non-digit at pos + i (a nested if per digit, no loop and no goto); for
# 1 <= i <= 10 the number is taken (value v, new position pos + i + 1), otherwise the original
# code runs from the unchanged entry state. The fast path never calls nv_sysread and never
# stores to nv_inbuf.
NV_IO_FAST_COMMENT = """/* Fast path, in nv_read and for each number of nv_read_ints. It applies when
   len - pos >= 12 and nv_inbuf[pos] is a digit. It reads nv_inbuf[pos + k] for k = 0, 1, ...
   up to the first non-digit at pos + i, accumulating v = 10 v + d as the original does.
   If 1 <= i <= 10, the number is taken: its value is v and the new position is pos + i + 1,
   so the terminator byte (any non-digit) is consumed, as in the original. Otherwise the
   original code runs from the unchanged entry state (pos, len, v = 0): when the first byte
   is not a digit (white space, a sign or a bad byte), or when pos..pos+10 are all digits
   (11 or more digits). It may re-read bytes the fast path loaded. Every byte read is in
   [pos, pos + 11), inside [pos, len).
   I/O ASSERTION (constraint (c)): the fast path never calls nv_sysread. So these functions
   make exactly the nv_sysread calls the original makes, with the same arguments, at the
   same points. An eager refill would make the result depend on input after the last
   number, which Tokens leaves arbitrary. Every access to nv_inbuf is a volatile byte load
   at an offset in [pos, len) of the current chunk; there are no stores to nv_inbuf. */
"""


def _nv_fast_ladder(b):
    """The digit ladder for q[1..10] (the indentation of the frozen check36 text), with the
    `if ((unsigned int)d <= 9U) {` block's body at indentation b."""
    s = " " * b + "v = (unsigned long)d;\n"
    s += " " * b + "d = q[1] - 48;\n"
    for k in range(1, 11):
        ind = " " * (b + 4 * (k - 1))
        s += ind + f"if ((unsigned int)d > 9U) i = {k};\n"
        s += ind + "else {\n"
        s += ind + "  v = v * 10 + (unsigned long)d;\n"
        if k < 10:
            s += ind + f"    d = q[{k + 1}] - 48;\n"
    s += " " * (b + 20) + "i = 0;\n"
    for k in range(10, 0, -1):
        s += " " * (b + 4 * (k - 1)) + "}\n"
    return s


def _nv_fast_head(b):
    """`if (len - pos >= 12) {`, its first load and the digit test, at indentation b."""
    return (" " * b + "if (len - pos >= 12) {\n"
            + " " * b + "  q = nv_inbuf + pos;\n"
            + " " * b + "  d = q[0] - 48;\n"
            + " " * b + "  if ((unsigned int)d <= 9U) {\n"
            + _nv_fast_ladder(b + 4))


NV_READ_OLD_HEAD = """long nv_read(long st) {
  unsigned long u, v;
  long pos, len;
  int c, k;
  u = (unsigned long)st;
  pos = (long)((u >> 32) & 65535UL);
  len = (long)(u >> 48);
"""

NV_READ_NEW_HEAD = ("""long nv_read(long st) {
  unsigned long u, v;
  long pos, len, i;
  int c, k, d;
  volatile unsigned char *q;
  u = (unsigned long)st;
  pos = (long)((u >> 32) & 65535UL);
  len = (long)(u >> 48);
  /* fast path (see above) */
""" + _nv_fast_head(2) + """      if (i > 0)
        return (long)(((unsigned long)len << 48) | ((unsigned long)(pos + i + 1) << 32) | (v & 4294967295UL));
    }
  }
""")

NV_READ_INTS_OLD_HEAD = """long nv_read_ints(long st, int *a, long n) {
  unsigned long u, v;
  long pos, len, j;
  int c, k;
  u = (unsigned long)st;
  pos = (long)((u >> 32) & 65535UL);
  len = (long)(u >> 48);
  for (j = 0; j < n; j++) {
"""

NV_READ_INTS_NEW_HEAD = ("""long nv_read_ints(long st, int *a, long n) {
  unsigned long u, v;
  long pos, len, j, i;
  volatile unsigned char *q;
  int c, k, d;
  u = (unsigned long)st;
  pos = (long)((u >> 32) & 65535UL);
  len = (long)(u >> 48);
  j = 0;
  while (j < n) {
    /* fast path (see above) */
""" + _nv_fast_head(4) + """        if (i > 0) {
          a[j] = (int)v;
          j++;
          pos = pos + i + 1;
          continue;
        }
      }
    }
    /* slow path: one number, the original code verbatim */
""")

NV_READ_INTS_OLD_TAIL = """    a[j] = (int)v;
  }
  return (long)(((unsigned long)len << 48) | ((unsigned long)pos << 32));
}
"""

NV_READ_INTS_NEW_TAIL = """    a[j] = (int)v;
    j++;
  }
  return (long)(((unsigned long)len << 48) | ((unsigned long)pos << 32));
}
"""


def nv_io_fast_read(original):
    """nv_io_put_core with the check36 fast path (see NV_IO_FAST_COMMENT) at the top of nv_read
    and of each iteration of nv_read_ints's loop, which becomes a while loop over j (the
    original per-number code, now ending with j++, is the slow path). This is c/opt/nv_io.c
    for check36."""
    text = nv_io_put_core(original)
    text = replace_once(text, NV_READ_OLD_HEAD, NV_IO_FAST_COMMENT + NV_READ_NEW_HEAD)
    text = replace_once(text, NV_READ_INTS_OLD_HEAD, NV_READ_INTS_NEW_HEAD)
    return replace_once(text, NV_READ_INTS_OLD_TAIL, NV_READ_INTS_NEW_TAIL)


NV_IO_CANDIDATES["fastread"] = nv_io_fast_read
nv_io_candidate_source = nv_io_fast_read


# Track 2, check39 (CE3): dense_main's edge loop as one call of nv_read_edges, a static function
# of c/opt/dense_main.c. For each of the ne edges it reads the two endpoints, each by the check36
# fast path (NV_IO_FAST_COMMENT, the same ladder text as nv_read's) or, when the fast path does
# not apply, by a call of nv_read on the cursor (pos, len) with the number bits 0 (nv_read reads
# only bits 32..63), and then makes the same ADDONEEDGE(g, a, b, m) as the original loop. It
# makes exactly the nv_sysread calls of the original (only through nv_read), never stores to
# nv_inbuf, and every byte it loads itself is a volatile byte load in [pos, len) of the current
# chunk. The cursor it returns has the original's pos and len (bits 32..63); its bits 0..31,
# which main never reads after the loop, are 0. Sparse is untouched (sparse_main.c keeps
# nv_read_ints).
DENSE_MAIN_EDGES_COMMENT = """/* nv_read_edges(st, g, m, ne): the edge loop of main, for (i = 0; i < ne; ++i)
   { a = nv_read; b = nv_read; ADDONEEDGE(g, a, b, m); }, with each number read by nv_read's
   fast path (see c/opt/nv_io.c) inline and otherwise by nv_read itself, called on the cursor
   (pos, len). The fast path loads only nv_inbuf[pos .. pos + 11) inside [pos, len), by volatile
   byte loads, never calls nv_sysread and never stores to nv_inbuf; so the nv_sysread calls are
   exactly the original's. Returns the cursor (pos, len) with bits 0..31 zero. */
"""


def _edges_number(var):
    """One endpoint: the fast path (ladder of nv_io_fast_read), else nv_read on the cursor."""
    return ("    i = 0;\n"
            + _nv_fast_head(4)
            + "      }\n"
            + "    }\n"
            + "    if (i > 0) {\n"
            + f"      {var} = (int)v;\n"
            + "      pos = pos + i + 1;\n"
            + "    } else {\n"
            + "      st = nv_read((long)(((unsigned long)len << 48) | ((unsigned long)pos << 32)));\n"
            + f"      {var} = (int)st;\n"
            + "      u = (unsigned long)st;\n"
            + "      pos = (long)((u >> 32) & 65535UL);\n"
            + "      len = (long)(u >> 48);\n"
            + "    }\n")


DENSE_MAIN_EDGES_FN = (DENSE_MAIN_EDGES_COMMENT
    + "static long nv_read_edges(long st, graph *g, int m, int ne) {\n"
    + "  unsigned long u, v;\n"
    + "  long pos, len, i;\n"
    + "  int d, j, a, b;\n"
    + "  volatile unsigned char *q;\n"
    + "  u = (unsigned long)st;\n"
    + "  pos = (long)((u >> 32) & 65535UL);\n"
    + "  len = (long)(u >> 48);\n"
    + "  for (j = 0; j < ne; ++j) {\n"
    + _edges_number("a")
    + _edges_number("b")
    + "    ADDONEEDGE(g, a, b, m);\n"
    + "  }\n"
    + "  return (long)(((unsigned long)len << 48) | ((unsigned long)pos << 32));\n"
    + "}\n\n")

DENSE_MAIN_OLD_INCLUDES = """#include "nauty.h"
#include "nv_io.h"
"""
DENSE_MAIN_NEW_INCLUDES = """#include "nauty.h"
#include "nv_io.h"
#include "nv_sys.h"
"""
DENSE_MAIN_OLD_MAIN = "int main(void) {\n"
DENSE_MAIN_OLD_LOOP = """  for (i = 0; i < ne; ++i) {
    int a, b;
    st = nv_read(st);
    a = (int)st;
    st = nv_read(st);
    b = (int)st;
    ADDONEEDGE(g, a, b, m);
  }
"""
DENSE_MAIN_NEW_LOOP = "  st = nv_read_edges(st, g, m, ne);\n"


def dense_main_read_edges(original):
    """c/harness/dense_main.c with main's edge loop replaced by nv_read_edges (see
    DENSE_MAIN_EDGES_COMMENT), defined just before main. This is c/opt/dense_main.c for
    check39."""
    text = _text(original)
    text = replace_once(text, DENSE_MAIN_OLD_INCLUDES, DENSE_MAIN_NEW_INCLUDES)
    text = replace_once(text, DENSE_MAIN_OLD_MAIN, DENSE_MAIN_EDGES_FN + DENSE_MAIN_OLD_MAIN)
    return replace_once(text, DENSE_MAIN_OLD_LOOP, DENSE_MAIN_NEW_LOOP)


DENSE_MAIN_CANDIDATES = {"stock": _text, "edges": dense_main_read_edges}
dense_main_candidate_source = dense_main_read_edges
