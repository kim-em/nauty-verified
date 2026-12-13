"""bcsg_split.py SRC OUT: c/opt/nausparse.c with bestcell_sg split into a wrapper (keeps the four DYNALLOC1s,
fills struct nv_bcsg) and long bestcell_sg_core(struct nv_bcsg *) (the rest of bestcell_sg, with
bestcell_sg_count). With -DBCSG_C the C core is compiled in; otherwise it is external (the asm).

struct nv_bcsg: v 0, d 8, e 16, lab 24, ptn 32, w1 40, w2 48, w3 56, w4 64, elen 72, level 80, n 84; size 88.
w1 = START [0, n/2) and SIZE [n/2, n), w2 = NNTCELL, w3 = HITS [0, n/2) and stack [n/2, n), w4 = COUNT.
elen = nde, or 1 with e = nv_bcsg_e0 when the graph has no edges (regions are nonempty)."""
import sys
s = open(sys.argv[1]).read()
a = s.index("static int\nbestcell_sg_count(int *e, size_t vi")
b = s.index("    return cnt;\n}\n", a) + len("    return cnt;\n}\n")
new = r'''struct nv_bcsg {
    size_t *v;                /* 0 */
    int *d,*e;                /* 8 16 */
    int *lab,*ptn;            /* 24 32 */
    int *w1,*w2,*w3,*w4;      /* 40 48 56 64 */
    size_t elen;              /* 72 */
    int level,n;              /* 80 84 */
};
static struct nv_bcsg nv_bcsg_arg;
static int nv_bcsg_e0[1];
long bestcell_sg_core(struct nv_bcsg *a);

#ifdef BCSG_C
static int
bestcell_sg_count(int *e, size_t vi, int di, int n, int *nn, int *hts, int *stack, int *sz);

long
bestcell_sg_core(struct nv_bcsg *a)
{
    size_t *v = a->v;
    int *d = a->d, *e = a->e, *lab = a->lab, *ptn = a->ptn;
    int *work1 = a->w1, *work2 = a->w2, *work3 = a->w3, *work4 = a->w4;
    int level = a->level, n = a->n;
    int nnt;
    int i,k,di;
    int *work1b,*stack;
    int maxcnt;
    size_t vi,j;

    work1b = work1 + (n/2);
    stack = work3 + (n/2);
#define START    work1
#define SIZE     work1b
#define NNTCELL  work2
#define HITS     work3
#define COUNT    work4

    i = nnt = 0;

    while (i < n)
    {
        if (ptn[i] > level)
        {
            START[nnt] = i;
            j = i;
            do
                NNTCELL[lab[j]] = nnt;
            while (ptn[j++] > level);
            SIZE[nnt] = j-i;
            ++nnt;
            i = j;
        }
        else
        {
            NNTCELL[lab[i]] = n;
            ++i;
        }
    }

    if (nnt == 0) return n;

    for (i = 0; i < nnt; ++i) HITS[i] = COUNT[i] = 0;

    j = 0;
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

    return START[j];
#undef START
#undef SIZE
#undef NNTCELL
#undef HITS
#undef COUNT
}

static int
bestcell_sg_count(int *e, size_t vi, int di, int n, int *nn, int *hts, int *stack, int *sz)
{
    int k,hitcells,h,cnt;
    int *ep;

    hitcells = 0;
    ep = e + vi;
    if (di > 0)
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
    return cnt;
}
#endif

static int
bestcell_sg(graph *g, int *lab, int *ptn, int level,
                                          int tc_level, int m, int n)
{
    int *d,*e;
    size_t *v;

    SG_VDE(g,v,d,e);

#if !MAXN
    DYNALLOC1(int,work1,work1_sz,n,"bestcell_sg");
    DYNALLOC1(int,work2,work2_sz,n,"bestcell_sg");
    DYNALLOC1(int,work3,work3_sz,n,"bestcell_sg");
    DYNALLOC1(int,work4,work4_sz,n,"bestcell_sg");
#endif
    nv_bcsg_arg.v = v; nv_bcsg_arg.d = d; nv_bcsg_arg.e = e;
    nv_bcsg_arg.lab = lab; nv_bcsg_arg.ptn = ptn;
    nv_bcsg_arg.w1 = work1; nv_bcsg_arg.w2 = work2; nv_bcsg_arg.w3 = work3; nv_bcsg_arg.w4 = work4;
    nv_bcsg_arg.elen = ((sparsegraph*)g)->nde;
    nv_bcsg_arg.level = level; nv_bcsg_arg.n = n;
    if (nv_bcsg_arg.elen == 0) { nv_bcsg_arg.e = nv_bcsg_e0; nv_bcsg_arg.elen = 1; }
    return (int)bestcell_sg_core(&nv_bcsg_arg);
}
'''
s = s[:a] + new + s[b:]
open(sys.argv[2], "w").write(s)
