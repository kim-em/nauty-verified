/*****************************************************************************
*                                                                            *
*  Graph-specific auxiliary source file for version 2.9 of nauty.            *
*                                                                            *
*   Subject to conditions and disclaimers in the file COPYRIGHT.             *
*                                                                            *
*   CHANGE HISTORY                                                           *
*       16-Nov-00 : initial creation out of nautil.c                         *
*       22-Apr-01 : added aproto line for Magma                              *
*                   EXTDEFS is no longer required                            *
*                   removed dynamic allocation from refine1()                *
*       21-Nov-01 : use NAUTYREQUIRED in naugraph_check()                    *
*       23-Nov-06 : add targetcell(); make bestcell() local                  *
*       10-Dec-06 : remove BIGNAUTY                                          *
*       10-Nov-09 : remove shortish and permutation types                    *
*       23-May-10 : add densenauty()                                         *
*       15-Jan-12 : add TLS_ATTR attributes                                  *
*       23-Jan-13 : add some parens to make icc happy                        *
*       15-Oct-19 : fix default size of dnwork[] to match densenauty()       *
*        6-Apr-21 : increase work space in densenauty()                      *
*                                                                            *
*****************************************************************************/

#define ONE_WORD_SETS
#include "nauty.h"

    /* macros for hash-codes: */
#define MASH(l,i) ((((l) ^ 065435) + (i)) & 077777)
    /* : expression whose long value depends only on long l and int/long i.
     Anything goes, preferably non-commutative. */

#define CLEANUP(l) ((int)((l) % 077777))
    /* : expression whose value depends on long l and is less than 077777
     when converted to int then short.  Anything goes. */

#if  MAXM==1
#define M 1
#else
#define M m
#endif

/* aproto: header new_nauty_protos.h */

dispatchvec dispatch_graph =
  {isautom,testcanlab,updatecan,refine,refine1,cheapautom,targetcell,
   naugraph_freedyn,naugraph_check,NULL,NULL};

#if !MAXN
DYNALLSTAT(set,workset,workset_sz);
DYNALLSTAT(int,workperm,workperm_sz);
DYNALLSTAT(int,bucket,bucket_sz);
DYNALLSTAT(set,dnwork,dnwork_sz);
#else
static TLS_ATTR set workset[MAXM];   /* used for scratch work */
static TLS_ATTR int workperm[MAXN];
static TLS_ATTR int bucket[2*MAXN+2];
static TLS_ATTR set dnwork[2*500*MAXM];
#endif

/* isautom_core, refine_cells, refine_trivial and bestcell_core read no global tables: they
   set and test bits by shifts. */
#define NV_BIT(pos) (((setword)1 << (WORDSIZE-1)) >> SETBT(pos))
#define NV_ADD(s,pos) ((s)[SETWD(pos)] |= NV_BIT(pos))
#define NV_DEL(s,pos) ((s)[SETWD(pos)] &= ~NV_BIT(pos))
#define NV_IS(s,pos) (((s)[SETWD(pos)] & NV_BIT(pos)) != 0)

/*****************************************************************************
*                                                                            *
*  isautom(g,perm,digraph,m,n) = TRUE iff perm is an automorphism of g       *
*  (i.e., g^perm = g).  Symmetry is assumed unless digraph = TRUE.           *
*                                                                            *
*****************************************************************************/

long
isautom_core(graph *g, int *perm, int digraph, int m, int n)
{
    set *pg;
    int pos;
    set *pgp;
    int posp,i;
    int w,b;
    setword setwd,x;

    for (pg = g, i = 0; i < n; pg += M, ++i)
    {
        pgp = GRAPHROW(g,perm[i],M);
        pos = (digraph ? -1 : i);

        if (pos < 0)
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
                x = setwd;
                b = 0;
                if ((x & 0xFFFFFFFF00000000UL) == 0) { b = 32; x <<= 32; }
                if ((x & 0xFFFF000000000000UL) == 0) { b += 16; x <<= 16; }
                if ((x & 0xFF00000000000000UL) == 0) { b += 8; x <<= 8; }
                if ((x & 0xF000000000000000UL) == 0) { b += 4; x <<= 4; }
                if ((x & 0xC000000000000000UL) == 0) { b += 2; x <<= 2; }
                if ((x & 0x8000000000000000UL) == 0) b += 1;
                setwd &= BITMASK(b);
                posp = perm[TIMESWORDSIZE(w) + b];
                if (!NV_IS(pgp,posp)) return FALSE;
            }
            if (++w == M) break;
            setwd = pg[w];
        }
    }
    return TRUE;
}

boolean
isautom(graph *g, int *perm, boolean digraph, int m, int n)
{
    return (boolean)isautom_core(g,perm,digraph,m,n);
}

/*****************************************************************************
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

/*****************************************************************************
*                                                                            *
*  testcanlab(g,canong,lab,samerows,m,n) compares g^lab to canong,           *
*  using an ordering which is immaterial since it's only used here.  The     *
*  value returned is -1,0,1 if g^lab <,=,> canong.  *samerows is set to      *
*  the number of rows (0..n) of canong which are the same as those of g^lab. *
*                                                                            *
*  GLOBALS ACCESSED: workset<rw>,permset_core(),workperm<rw>                 *
*                                                                            *
*****************************************************************************/

int
testcanlab(graph *g, graph *canong, int *lab, int *samerows, int m, int n)
{
    int i,j;
    set *ph;

#if !MAXN
    DYNALLOC1(int,workperm,workperm_sz,n,"testcanlab");
    DYNALLOC1(set,workset,workset_sz,m,"testcanlab");
#endif

    for (i = 0; i < n; ++i) workperm[lab[i]] = i;

    for (i = 0, ph = canong; i < n; ++i, ph += M)
    {
        permset_core(GRAPHROW(g,lab[i],M),workset,M,n,workperm);
        for (j = 0; j < M; ++j)
            if (workset[j] < ph[j])
            {
                *samerows = i;
                return -1;
            }
            else if (workset[j] > ph[j])
            {
                *samerows = i;
                return 1;
            }
    }

    *samerows = n;
    return 0;
}

/*****************************************************************************
*                                                                            *
*  updatecan(g,canong,lab,samerows,m,n) sets canong = g^lab, assuming        *
*  the first samerows of canong are ok already.                              *
*                                                                            *
*  GLOBALS ACCESSED: permset_core(),workperm<rw>                             *
*                                                                            *
*****************************************************************************/

void
updatecan(graph *g, graph *canong, int *lab, int samerows, int m, int n)
{
    int i;
    set *ph;

#if !MAXN
    DYNALLOC1(int,workperm,workperm_sz,n,"updatecan");
#endif

    for (i = 0; i < n; ++i) workperm[lab[i]] = i;

    for (i = samerows, ph = GRAPHROW(canong,samerows,M);
                                               i < n; ++i, ph += M)
        permset_core(GRAPHROW(g,lab[i],M),ph,M,n,workperm);
}

/*****************************************************************************
*                                                                            *
*  refine(g,lab,ptn,level,numcells,count,active,code,m,n) performs a         *
*  refinement operation on the partition at the specified level of the       *
*  partition nest (lab,ptn).  *numcells is assumed to contain the number of  *
*  cells on input, and is updated.  The initial set of active cells (alpha   *
*  in the paper) is specified in the set active.  Precisely, x is in active  *
*  iff the cell starting at index x in lab is active.                        *
*  The resulting partition is equitable if active is correct (see the paper  *
*  and the Guide).                                                           *
*  *code is set to a value which depends on the fine detail of the           *
*  algorithm, but which is independent of the labelling of the graph.        *
*  count is used for work space.                                             *
*                                                                            *
*  GLOBALS ACCESSED:  workset<w>,bit<r>,nextelement(),bucket<w>,workperm<w>  *
*                                                                            *
*****************************************************************************/

/* The state of refine's nontrivial-splitter cell loop (refine_cells). refine_cells reaches every
   array it reads or writes through the struct. */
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

long refine_cells(struct nv_cells *a);

/* The state of refine's singleton-splitter pass (refine_trivial). The pass reads and updates
   each cell's end in bucket + (n+2) (posp). */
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

/* The state of bestcell's cell scan (bestcell_core). bestcell_core reaches every array it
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

/* The state of refine after its allocations (refine_core). The fields up to n are read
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

union nv_args
{
    struct nv_cells cells;
    struct nv_triv triv;
    struct nv_bc bc;
};

static union nv_args nv_arg;
#define nv_cells_arg (nv_arg.cells)
#define nv_triv_arg (nv_arg.triv)
#define nv_bc_arg (nv_arg.bc)

int
refine_core(struct nv_ref *r)
{
    graph *g;
    int *lab,*ptn,*numcells,*count;
    set *active;
    int level,m,n;
    int i,c1,c2,labc1;
    setword x;
    set *set1,*set2;
    int split1,split2,cell1,cell2;
    int cnt,bmin,bmax,wlo,wn;
    long longcode;
    set *gptr;
    int maxcell,maxpos,hint;
    int prev,next;
    int *posp;

    long *zp;
    int zi;

    g = r->g; lab = r->lab; ptn = r->ptn; numcells = r->numcells; count = r->count;
    active = r->active;
    level = r->level; m = r->m; n = r->n;

    for (i = 0; i < n; ++i)
    {
        count[i] = 0;
        workperm[i] = 0;
        bucket[i] = 0;
        bucket[n+2+i] = 0;
    }
    bucket[n] = 0;
    bucket[n+1] = 0;
    posp = bucket + (n + 2);
    count[0] = n;
    prev = 0;
    for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)
    {
        for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}
        posp[cell1] = cell2;
        if (cell1 != cell2)
            if (cell1 != 0)
            {
                count[cell1] = n;
                count[prev] = cell1;
                prev = cell1;
            }
    }

    longcode = *numcells;
    split1 = -1;
    hint = 0;
    maxpos = 0;
    for (i = 0; i < M; ++i) { active[i] = active[i]; workset[i] = workset[i]; }
    while (*numcells < n && ((split1 = hint, ISELEMENT(active,split1))
                         || (split1 = nextelement(active,M,split1)) >= 0
                         || (split1 = nextelement(active,M,-1)) >= 0))
    {
        DELELEMENT(active,split1);
        for (split2 = split1; ptn[split2] > level; ++split2) {}
        longcode = MASH(longcode,split1+split2);
        if (split1 == split2)       /* trivial splitting cell */
        {
            r->triv.g = g; r->triv.lab = lab; r->triv.ptn = ptn; r->triv.numcells = numcells;
            r->triv.count = count; r->triv.active = active; r->triv.bucket = bucket;
            r->triv.level = level; r->triv.m = M; r->triv.n = n; r->triv.split1 = split1;
            r->triv.hint = hint; r->triv.longcode = longcode;
            longcode = refine_trivial(&r->triv);
            hint = r->triv.hint;
        }

        else        /* nontrivial splitting cell */
        {
            EMPTYSET(workset,m);
            for (i = split1; i <= split2; ++i)
                ADDELEMENT(workset,lab[i]);
            for (wlo = 0; workset[wlo] == 0; ++wlo) {}
            for (wn = m; workset[wn-1] == 0; --wn) {}
            wn -= wlo;
            longcode = MASH(longcode,split2-split1+1);

            r->cells.g = g; r->cells.lab = lab; r->cells.ptn = ptn; r->cells.numcells = numcells;
            r->cells.count = count; r->cells.active = active; r->cells.workset = workset;
            r->cells.bucket = bucket; r->cells.workperm = workperm; r->cells.level = level;
            r->cells.m = M; r->cells.n = n; r->cells.wlo = wlo; r->cells.wn = wn; r->cells.hint = hint;
            r->cells.maxpos = maxpos; r->cells.longcode = longcode;
            longcode = refine_cells(&r->cells);
            hint = r->cells.hint; maxpos = r->cells.maxpos;
        }
    }

    longcode = MASH(longcode,*numcells);
    zp = r->save;
    for (zi = 0; zi < 41; ++zi) zp[zi] = 0;
    return CLEANUP(longcode);
}

void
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

/* refine_cells reads no global tables: set bits by shifts (NV_BIT, NV_ADD, NV_DEL, NV_IS,
   above isautom_core), POPCOUNT by SWAR (or the popcnt instruction in the gcc stand-in, with
   -DNV_HWPOP). */
#ifdef NV_HWPOP
#define NV_POP(x) __builtin_popcountl(x)
#else
#define NV_POP(x) (nv_t = (x) - (((x) >> 1) & 0x5555555555555555UL), \
    nv_t = (nv_t & 0x3333333333333333UL) + ((nv_t >> 2) & 0x3333333333333333UL), \
    nv_t = (nv_t + (nv_t >> 4)) & 0x0F0F0F0F0F0F0F0FUL, \
    (int)((nv_t * 0x0101010101010101UL) >> 56))
#endif

long
refine_cells(struct nv_cells *a)
{
    graph *g;
    int *lab,*ptn,*numcells,*count,*bucket,*workperm;
    set *active,*workset,*set1,*set2;
    int level,m,n,wlo,wn,hint,maxpos,maxcell;
    long longcode;
    int i,c1,c2,cell1,cell2,cnt,bmin,bmax,prev,next;
    int *posp;
    setword x,nv_t;

    g = a->g; lab = a->lab; ptn = a->ptn; numcells = a->numcells; count = a->count;
    active = a->active; workset = a->workset; bucket = a->bucket; workperm = a->workperm;
    level = a->level; m = a->m; n = a->n; wlo = a->wlo; wn = a->wn;
    hint = a->hint; maxpos = a->maxpos; longcode = a->longcode;
    posp = bucket + (n + 2);

    prev = 0;
    for (cell1 = 0; cell1 < n; cell1 = next)
    {
        next = count[cell1];
        cell2 = posp[cell1];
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
                posp[c1] = c2-1;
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
            c2 = posp[c1];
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

long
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
    int *posp;

    g = a->g; lab = a->lab; ptn = a->ptn; numcells = a->numcells; count = a->count;
    active = a->active; level = a->level; m = a->m; n = a->n; split1 = a->split1;
    hint = a->hint; longcode = a->longcode;

    gptr = GRAPHROW(g,lab[split1],M);
    posp = a->bucket + (n + 2);
    prev = 0;
    for (cell1 = 0; cell1 < n; cell1 = next)
    {
        next = count[cell1];
        cell2 = posp[cell1];
        if (cell1 == cell2)
        {
            if (cell1 != 0) count[prev] = next;
            continue;
        }
        c1 = cell1;
        c2 = cell2;
        while (c1 <= c2)
        {
            labc1 = lab[c1];
            if (NV_IS(gptr,labc1))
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
            posp[cell1] = c2;
            posp[c1] = cell2;
            longcode = MASH(longcode,c2);
            ++*numcells;
            if (NV_IS(active,cell1) || c2-cell1 >= cell2-c1)
            {
                NV_ADD(active,c1);
                if (c1 == cell2) hint = c1;
            }
            else
            {
                NV_ADD(active,cell1);
                if (c2 == cell1) hint = cell1;
            }
        }
        prev = cell1;
        if (c2 >= cell1)
            if (c1 <= cell2)
            {
                count[c1] = next;
                count[cell1] = c1;
                prev = c1;
            }
    }
    a->hint = hint;
    return longcode;
}

/*****************************************************************************
*                                                                            *
*  refine1(g,lab,ptn,level,numcells,count,active,code,m,n) is the same as    *
*  refine(g,lab,ptn,level,numcells,count,active,code,m,n), except that       *
*  m==1 is assumed for greater efficiency.  The results are identical in all *
*  respects.  See refine (above) for the specs.                              *
*                                                                            *
*****************************************************************************/

void
refine1(graph *g, int *lab, int *ptn, int level, int *numcells,
       int *count, set *active, int *code, int m, int n)
{
    int i,c1,c2,labc1;
    setword x;
    int split1,split2,cell1,cell2;
    int cnt,bmin,bmax;
    long longcode;
    set *gptr,workset0;
    int maxcell,maxpos,hint;

#if !MAXN 
    DYNALLOC1(int,workperm,workperm_sz,n,"refine1"); 
    DYNALLOC1(int,bucket,bucket_sz,n+2,"refine1"); 
#endif

    longcode = *numcells;
    split1 = -1;
    maxpos = 0;

    hint = 0;
    while (*numcells < n && ((split1 = hint, ISELEMENT1(active,split1))
                         || (split1 = nextelement(active,1,split1)) >= 0
                         || (split1 = nextelement(active,1,-1)) >= 0))
    {
        DELELEMENT1(active,split1);
        for (split2 = split1; ptn[split2] > level; ++split2) {}
        longcode = MASH(longcode,split1+split2);
        if (split1 == split2)       /* trivial splitting cell */
        {
            gptr = GRAPHROW(g,lab[split1],1);
            for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)
            {
                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}
                if (cell1 == cell2) continue;
                c1 = cell1;
                c2 = cell2;
                while (c1 <= c2)
                {
                    labc1 = lab[c1];
                    if (ISELEMENT1(gptr,labc1))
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
                    if (ISELEMENT1(active,cell1) || c2-cell1 >= cell2-c1)
                    {
                        ADDELEMENT1(active,c1);
                        if (c1 == cell2) hint = c1;
                    }
                    else
                    {
                        ADDELEMENT1(active,cell1);
                        if (c2 == cell1) hint = cell1;
                    }
                }
            }
        }

        else        /* nontrivial splitting cell */
        {
            workset0 = 0;
            for (i = split1; i <= split2; ++i)
                ADDELEMENT1(&workset0,lab[i]);
            longcode = MASH(longcode,split2-split1+1);

            for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)
            {
                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}
                if (cell1 == cell2) continue;
                i = cell1;
                if ((x = workset0 & g[lab[i]]) != 0)
                    cnt = POPCOUNT(x);
                else
                    cnt = 0;
                count[i] = bmin = bmax = cnt;
                bucket[cnt] = 1;
                while (++i <= cell2)
                {
                    if ((x = workset0 & g[lab[i]]) != 0)
                        cnt = POPCOUNT(x);
                    else
                        cnt = 0;
                    while (bmin > cnt) bucket[--bmin] = 0;
                    while (bmax < cnt) bucket[++bmax] = 0;
                    ++bucket[cnt];
                    count[i] = cnt;
                }
                if (bmin == bmax)
                {
                    longcode = MASH(longcode,bmin+cell1);
                    continue;
                }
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
                            ADDELEMENT1(active,c1);
                            if (c2-c1 == 1) hint = c1;
                            ++*numcells;
                        }
                        if (c2 <= cell2) ptn[c2-1] = level;
                        c1 = c2;
                    }
                for (i = cell1; i <= cell2; ++i)
                    workperm[bucket[count[i]]++] = lab[i];
                for (i = cell1; i <= cell2; ++i) lab[i] = workperm[i];
                if (!ISELEMENT1(active,cell1))
                {
                    ADDELEMENT1(active,cell1);
                    DELELEMENT1(active,maxpos);
                }
            }
        }
    }

    longcode = MASH(longcode,*numcells);
    *code = CLEANUP(longcode);
}

/*****************************************************************************
*                                                                            *
*  cheapautom(ptn,level,digraph,n) returns TRUE if the partition at the      *
*  specified level in the partition nest (lab,ptn) {lab is not needed here}  *
*  satisfies a simple sufficient condition for its cells to be the orbits of *
*  some subgroup of the automorphism group.  Otherwise it returns FALSE.     *
*  It always returns FALSE if digraph!=FALSE.                                *
*                                                                            *
*  nauty assumes that this function will always return TRUE for any          *
*  partition finer than one for which it returns TRUE.                       *
*                                                                            *
*****************************************************************************/

boolean
cheapautom(int *ptn, int level, boolean digraph, int n)
{
    int i,k,nnt;

    if (digraph) return FALSE;

    k = n;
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
                if (i + 1 + k - n > nnt + 1 && i + 1 + k - n > 4) return FALSE;
            }
            ++i;
        } while (i < n);

    return (k <= nnt + 1 || k <= 4);
}

/*****************************************************************************
*                                                                            *
*  bestcell(g,lab,ptn,level,tc_level,m,n) returns the index in lab of the    *
*  start of the "best non-singleton cell" for fixing.  If there is no        *
*  non-singleton cell it returns n.                                          *
*  This implementation finds the first cell which is non-trivially joined    *
*  to the greatest number of other cells.                                    *
*                                                                            *
*  GLOBALS ACCESSED: bit<r>,workperm<rw>,workset<rw>,bucket<rw>              *
*                                                                            *
*****************************************************************************/

static int
bestcell(const graph *g, const int *lab, const int *ptn, int level,
         int tc_level, int m, int n)
{
    int i;
    int *zp,*zb;

#if !MAXN 
    DYNALLOC1(int,workperm,workperm_sz,n,"bestcell"); 
    DYNALLOC1(set,workset,workset_sz,m,"bestcell"); 
    DYNALLOC1(int,bucket,bucket_sz,n+2,"bestcell"); 
#endif

    zp = workperm; zb = bucket;
    for (i = 0; i < n - 3; i += 4)
    {
        *(long *)(zp + i) = 0; *(long *)(zp + i + 2) = 0;
        *(long *)(zb + i) = 0; *(long *)(zb + i + 2) = 0;
    }
    for (; i < n; ++i) { zp[i] = 0; zb[i] = 0; }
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
    set *gp;
    setword setword1,setword2;
    int v1,v2,nnt,wlo,wn;

    g = a->g; lab = a->lab; ptn = a->ptn; workperm = a->workperm; workset = a->workset;
    bucket = a->bucket; level = a->level; m = a->m; n = a->n;

   /* find non-singleton cells: put starts in workperm[0..nnt-1] */

    i = nnt = 0;

    while (i < n)
    {
        if (ptn[i] > level)
        {
            workperm[nnt++] = i;
            while (ptn[i] > level) ++i;
        }
        ++i;
    }

    if (nnt == 0) return n;

    /* set bucket[i] to # non-trivial neighbours of n.s. cell i */

    for (i = nnt; --i >= 0;) bucket[i] = 0;
    for (i = 0; i < nnt; ++i) workperm[nnt+i] = lab[workperm[i]];

    for (v2 = 1; v2 < nnt; ++v2)
    {
        i = workperm[v2];
        if (ptn[i+1] <= level)
        {
            wlo = lab[i];
            wn = lab[i+1];
            setword1 = 63 - SETBT(wlo);
            setword2 = 63 - SETBT(wn);
            wlo = SETWD(wlo);
            wn = SETWD(wn);
            for (v1 = 0; v1 < v2; ++v1)
            {
                gp = GRAPHROW(g,workperm[nnt+v1],m);
                if (((gp[wlo] >> setword1) ^ (gp[wn] >> setword2)) & 1)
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
            NV_ADD(workset,lab[i]);
        }
        while (ptn[i] > level);
        for (wlo = 0; workset[wlo] == 0; ++wlo) {}
        for (wn = m; workset[wn-1] == 0; --wn) {}
        for (v1 = 0; v1 < v2; ++v1)
        {
            gp = GRAPHROW(g,workperm[nnt+v1],m);
#if  MAXM==1
            setword1 = *workset & *gp;
            setword2 = *workset & ~*gp;
#else
            setword1 = setword2 = 0;
            for (i = wn; --i >= wlo;)
            {
                setword1 |= workset[i] & gp[i];
                setword2 |= workset[i] & ~gp[i];
            }
#endif
            if (setword1 != 0 && setword2 != 0)
            {
                ++bucket[v1];
                ++bucket[v2];
            }
        }
        }
    }

    /* find first greatest bucket value */

    v1 = 0;
    v2 = bucket[0];
    for (i = 1; i < nnt; ++i)
        if (bucket[i] > v2)
        {
            v1 = i;
            v2 = bucket[i];
        }

    return (int)workperm[v1];
}

/*****************************************************************************
*                                                                            *
*  targetcell(g,lab,ptn,level,tc_level,digraph,hint,m,n) returns the index   *
*  in lab of the next cell to split.                                         *
*  hint is a suggestion for the answer, which is obeyed if it is valid.      *
*  Otherwise we use bestcell() up to tc_level and the first non-trivial      *
*  cell after that.                                                          *
*                                                                            *
*****************************************************************************/

int
targetcell(graph *g, int *lab, int *ptn, int level,
       int tc_level, boolean digraph, int hint, int m, int n)
{
    int i;

    if (hint >= 0 && ptn[hint] > level &&
                     (hint == 0 || ptn[hint-1] <= level))
        return hint;
    else if (level <= tc_level)
        return bestcell(g,lab,ptn,level,tc_level,m,n);
    else
    {
        for (i = 0; i < n && ptn[i] <= level; ++i) {}
        return (i == n ? 0 : i);
    }
}

/*****************************************************************************
*                                                                            *
*  densenauty(g,lab,ptn,orbits,&options,&stats,m,n,h)                        *
*  is a slightly simplified interface to nauty().  It allocates enough       *
*  workspace for 500 automorphisms and checks that the densegraph dispatch   *
*  vector is in use.                                                         *
*                                                                            *
*****************************************************************************/

void
densenauty(graph *g, int *lab, int *ptn, int *orbits,
           optionblk *options, statsblk *stats, int m, int n, graph *h)
{
    int i;
    boolean digraph;
    graph *gi;

    if (options->dispatch != &dispatch_graph)
    {
        fprintf(ERRFILE,"Error: densenauty() needs standard options block\n");
        exit(1);
    }

    digraph = options->digraph;
    if (!digraph)
    {
        for (i = 0, gi = g; i < n; ++i, gi += m)
            if (ISELEMENT(gi,i)) break;

        if (i < n) options->digraph = TRUE;
    }

#if !MAXN
    /* Don't increase 2*500*m in the next line unless you also increase
       the default declaration of dnwork[] earlier. */
    DYNALLOC1(set,dnwork,dnwork_sz,2*500*m,"densenauty malloc");
#endif

    nauty(g,lab,ptn,NULL,orbits,options,stats,dnwork,2*500*m,m,n,h);
    options->digraph = digraph;
}

/*****************************************************************************
*                                                                            *
*  naugraph_check() checks that this file is compiled compatibly with the    *
*  given parameters.   If not, call exit(1).                                 *
*                                                                            *
*****************************************************************************/

void
naugraph_check(int wordsize, int m, int n, int version)
{
    if (wordsize != WORDSIZE)
    {
        fprintf(ERRFILE,"Error: WORDSIZE mismatch in naugraph.c\n");
        exit(1);
    }

#if MAXN
    if (m > MAXM)
    {
        fprintf(ERRFILE,"Error: MAXM inadequate in naugraph.c\n");
        exit(1);
    }

    if (n > MAXN)
    {
        fprintf(ERRFILE,"Error: MAXN inadequate in naugraph.c\n");
        exit(1);
    }
#endif

    if (version < NAUTYREQUIRED)
    {
        fprintf(ERRFILE,"Error: naugraph.c version mismatch\n");
        exit(1);
    }
}

/*****************************************************************************
*                                                                            *
*  naugraph_freedyn() - free the dynamic memory in this module               *
*                                                                            *
*****************************************************************************/

void
naugraph_freedyn(void)
{
#if !MAXN
    DYNFREE(workset,workset_sz);
    DYNFREE(workperm,workperm_sz);
    DYNFREE(bucket,bucket_sz);
    DYNFREE(dnwork,dnwork_sz);
#endif
}
