/* Test scaffolding (bcsg_model_test.sh), included at the end of a scratch copy of
   c/opt/nausparse.c split by bcsg_split.py (bcsg_trace.py), whose bestcell_sg calls
   nv_trace_bcsg instead of bestcell_sg_core and whose bestcell_sg_core counts its paths in
   nv_cov (written only). nv_trace_bcsg dumps a call when it is among the first NV_FIRST
   calls, is sampled (every NV_EVERY-th), or took a rare path (a category with fewer than
   NV_RARE dumps so far), and n <= NV_MAXN. For the first NV_SYNTH calls it also dumps a
   synthetic call on the same contents with every cell a singleton (ptn[i] = level), whose
   results it discards. Records go to $NV_TRACE. The graph (v, d, e) is dumped as
   "G elen n" and 3 hex lines (v's 8n bytes, d's 4n, e's 4 elen) before the first record
   that sees new graph contents. Record format: "R elen level n", 6 hex lines (lab, ptn,
   w1, w2, w3, w4: 4n bytes each), "A ret cov...", the same 6 hex lines after the call,
   "E"; at exit "T calls cov-totals...". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef NV_FIRST
#define NV_FIRST 200
#endif
#ifndef NV_EVERY
#define NV_EVERY 97
#endif
#ifndef NV_RARE
#define NV_RARE 25
#endif
#ifndef NV_MAXN
#define NV_MAXN 4000
#endif
#ifndef NV_SYNTH
#define NV_SYNTH 3
#endif

static FILE *nv_out;
static long nv_calls;
static long nv_dumped[NV_NCOV];
static long nv_tot[NV_NCOV];
static unsigned char *nv_gv, *nv_gd, *nv_ge;
static size_t nv_gn, nv_gel;

static unsigned char *nv_dup(const void *p, size_t len)
{
    unsigned char *q = malloc(len ? len : 1);
    if (len) memcpy(q, p, len);
    return q;
}

static void nv_hex(const unsigned char *p, size_t len)
{
    static const char *h = "0123456789abcdef";
    size_t i;
    for (i = 0; i < len; ++i) { fputc(h[p[i] >> 4], nv_out); fputc(h[p[i] & 15], nv_out); }
    fputc('\n', nv_out);
}

static void nv_report(void)
{
    int c;
    if (!nv_out) return;
    fprintf(nv_out, "T %ld", nv_calls);
    for (c = 0; c < NV_NCOV; ++c) fprintf(nv_out, " %ld", nv_tot[c]);
    fputc('\n', nv_out);
    fclose(nv_out);
    nv_out = NULL;
}

/* One call of bestcell_sg_core on *a, dumped if force or by the sampling rule. */
static long nv_one(struct nv_bcsg *a, int force)
{
    size_t n = (size_t)a->n, el = a->elen, i;
    const unsigned char *ptr[6];
    unsigned char *before[6];
    long cov0[NV_NCOV], ret;
    int c, rare = 0, dump;

    ptr[0] = (void*)a->lab; ptr[1] = (void*)a->ptn;
    ptr[2] = (void*)a->w1; ptr[3] = (void*)a->w2; ptr[4] = (void*)a->w3; ptr[5] = (void*)a->w4;
    for (i = 0; i < 6; ++i) before[i] = nv_dup(ptr[i], 4*n);
    if (a->e == nv_bcsg_e0 && el == 1) nv_cov[13]++;
    if (force) nv_cov[14]++;
    memcpy(cov0, nv_cov, sizeof cov0);
    struct nv_bcsg s0 = *a;

    ret = bestcell_sg_core(a);

    if (a->e == nv_bcsg_e0 && el == 1) cov0[13]--;
    if (force) cov0[14]--;
    for (c = 0; c < NV_NCOV; ++c)
        if (nv_cov[c] != cov0[c])
        {
            ++nv_tot[c];
            if (nv_dumped[c] < NV_RARE) rare = 1;
        }
    dump = n <= NV_MAXN && (force || nv_calls < NV_FIRST || nv_calls % NV_EVERY == 0 || rare);
    if (!force) ++nv_calls;
    if (dump)
    {
        for (c = 0; c < NV_NCOV; ++c) if (nv_cov[c] != cov0[c]) ++nv_dumped[c];
        if (!nv_gv || n != nv_gn || el != nv_gel || memcmp(nv_gv, s0.v, 8*n) != 0
            || memcmp(nv_gd, s0.d, 4*n) != 0 || memcmp(nv_ge, s0.e, 4*el) != 0)
        {
            free(nv_gv); free(nv_gd); free(nv_ge);
            nv_gv = nv_dup(s0.v, 8*n); nv_gd = nv_dup(s0.d, 4*n); nv_ge = nv_dup(s0.e, 4*el);
            nv_gn = n; nv_gel = el;
            fprintf(nv_out, "G %zu %zu\n", el, n);
            nv_hex(nv_gv, 8*n); nv_hex(nv_gd, 4*n); nv_hex(nv_ge, 4*el);
        }
        fprintf(nv_out, "R %zu %d %d\n", s0.elen, s0.level, s0.n);
        for (i = 0; i < 6; ++i) nv_hex(before[i], 4*n);
        fprintf(nv_out, "A %ld", ret);
        for (c = 0; c < NV_NCOV; ++c) fprintf(nv_out, " %ld", nv_cov[c] - cov0[c]);
        fputc('\n', nv_out);
        for (i = 0; i < 6; ++i) nv_hex(ptr[i], 4*n);
        fprintf(nv_out, "E\n");
    }
    for (i = 0; i < 6; ++i) free(before[i]);
    return ret;
}

long nv_trace_bcsg(struct nv_bcsg *a)
{
    if (!nv_out)
    {
        const char *f = getenv("NV_TRACE");
        nv_out = fopen(f ? f : "/dev/null", "w");
        atexit(nv_report);
    }
    if (nv_calls < NV_SYNTH && a->n <= NV_MAXN)
    {
        /* every cell a singleton, on copies of the written arrays */
        size_t n = (size_t)a->n, i;
        struct nv_bcsg s = *a;
        int *p = malloc(4*n ? 4*n : 1);
        for (i = 0; i < n; ++i) p[i] = a->level;
        s.ptn = p;
        s.w1 = (int*)nv_dup(a->w1, 4*n); s.w2 = (int*)nv_dup(a->w2, 4*n);
        s.w3 = (int*)nv_dup(a->w3, 4*n); s.w4 = (int*)nv_dup(a->w4, 4*n);
        nv_one(&s, 1);
        free(p); free(s.w1); free(s.w2); free(s.w3); free(s.w4);
    }
    return nv_one(a, 0);
}
