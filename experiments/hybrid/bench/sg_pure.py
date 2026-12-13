"""Exploration only (never a frame): the "sg_pure" form of nausparse.c's refine_sg, the
routine asm/refine_sg.S replaces 1:1 (the sparse analogue of c_source.cells_pure).

refine_sg keeps its prologue (DYNALLOC1 of the work arrays, PREPAREMARKS1/2, the scan of
`active` into ACTIVE with nextelement, the early exit when nothing is active) and the rare
distance split (level <= 2, one trivial active cell, few cells: it calls distvals and
sortindirect), before which it builds CELLSTART itself. Everything else -- CELLSTART (unless
the distance split built it), the whole main loop with both hit passes inlined, the sorts
and the final MASH -- is the global

    long refine_sg_pure(struct nv_sg *a)

which takes every pointer and scalar from the static struct `nv_sg_arg`, reads no global
(the marks' values and sizes are fields, set bits are shifts), and makes no calls:

  * refine_sg_hits / refine_sg_trivhits are inlined;
  * sortints(HITCELL, hitcells) becomes Knuth's shellsort inline: HITCELL holds distinct
    cell starts, so every sort gives the same result;
  * sortindirect(lab+v3, HITS, j-v3) is sorttemplates.c's algorithm inline (its result
    order among equal keys fixes lab, so it is kept exactly), with its work stack of
    (offset, length) pairs in the struct's `stk` instead of the C stack;
  * RESETMARKS1/2 clear vm1/vm2 through the struct's sizes.

The routine writes back numcells, mv1 and mv2 (refine_sg copies them to *numcells,
vmark1_val and vmark2_val) and returns longcode before CLEANUP.

usage: sg_pure.py [--ident] COMPCERT OUT_DIR | --c FILE

--ident builds the unchanged sparse candidate the same way (the same-pipeline base)."""
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "experiments/optimization"))
from c_source import sparse_candidate_source, replace_once  # noqa: E402

STRUCT = """struct nv_sg {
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
};
static struct nv_sg nv_sg_arg;
long refine_sg_pure(struct nv_sg *a);
"""

PURE_FN = r"""#define NV_SGBIT(x) (((setword)1 << (WORDSIZE-1)) >> SETBT(x))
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

CS_START = "     /* Set CELLSTART[i] = starting point in lab[] of nontrivial cell\n"
DIST_START = "    if (level <= 2 && nactive == 1 && ptn[ACTIVE[0]] <= level\n                   && *numcells <= n/8)\n    {\n"
LOOP_START = "     /* Iterate until complete */\n"
END = "    longcode = MASH(longcode,*numcells);\n    *code = CLEANUP(longcode);\n}\n"

CALL = """    nv_sg_arg.lab = lab; nv_sg_arg.ptn = ptn; nv_sg_arg.active = active;
    nv_sg_arg.v = v; nv_sg_arg.d = d; nv_sg_arg.e = e;
    nv_sg_arg.cst = CELLSTART; nv_sg_arg.act = ACTIVE; nv_sg_arg.hits = HITS; nv_sg_arg.hcl = HITCELL;
    nv_sg_arg.vm1 = vmark1; nv_sg_arg.vm2 = vmark2;
    nv_sg_arg.vm1sz = vmark1_sz; nv_sg_arg.vm2sz = vmark2_sz;
    nv_sg_arg.elen = ((sparsegraph*)g)->elen;
    nv_sg_arg.longcode = longcode;
    nv_sg_arg.level = level; nv_sg_arg.n = n; nv_sg_arg.m = m; nv_sg_arg.nactive = nactive;
    nv_sg_arg.numcells = *numcells; nv_sg_arg.mv1 = vmark1_val; nv_sg_arg.mv2 = vmark2_val;
    longcode = refine_sg_pure(&nv_sg_arg);
    *numcells = nv_sg_arg.numcells;
    vmark1_val = nv_sg_arg.mv1; vmark2_val = nv_sg_arg.mv2;
    *code = CLEANUP(longcode);
}
"""


def sg_pure(text):
    """The refine_sg of `text` (the sparse candidate source) in the sg_pure form."""
    a = text.index(CS_START)
    b = text.index(DIST_START, a)
    c = text.index(LOOP_START, b)
    z = text.index(END, c)
    cellstart = text[a:b]
    dist = text[b:c]
    # The distance split: build CELLSTART first (as the original order does), then split.
    dist_body = dist[len(DIST_START):]
    assert dist_body.rstrip().endswith("}")
    dist_body = dist_body.rstrip()[:-1]
    new = (DIST_START + "    " + cellstart.replace("\n    ", "\n        ").rstrip() + "\n" + dist_body.rstrip()
           + "\n        nv_sg_arg.init = 0;\n    }\n    else\n        nv_sg_arg.init = 1;\n\n" + CALL)
    text = text[:a] + new + text[z + len(END):]
    i = text.index("void\nrefine_sg(graph *g, int *lab, int *ptn, int level, int *numcells,")
    return text[:i] + STRUCT + "\n" + PURE_FN + text[i:]


def main():
    args = sys.argv[1:]
    ident = args[0] == "--ident"
    if ident:
        args = args[1:]
    out_c = sparse_candidate_source(ROOT / "c/nauty-2.9.3/nausparse.c")
    if not ident:
        out_c = sg_pure(out_c)
    if args[0] == "--c":
        Path(args[1]).write_text(out_c)
        return
    from explore import build  # noqa: E402
    compcert, out = Path(args[0]).resolve(), Path(args[1]).resolve()
    with tempfile.TemporaryDirectory() as w:
        print(build("sparse", {"nausparse": lambda p: out_c}, compcert, [ROOT / ".lake/guard-headers"], Path(w), out,
                    "constprop,cse,redundancy"))


if __name__ == "__main__":
    main()
