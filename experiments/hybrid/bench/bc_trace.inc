/* Test scaffolding (bc_model_test.sh), included at the end of a scratch copy of
   c/opt/naugraph.c whose bestcell calls nv_trace_bc instead of bestcell_core and whose
   bestcell_core counts its paths in nv_cov (written only). nv_trace_bc dumps a call when it
   is among the first NV_FIRST calls, is sampled (every NV_EVERY-th), or took a rare path (a
   category with fewer than NV_RARE dumps so far), and n <= NV_MAXN. For the first NV_SYNTH
   calls it also dumps a synthetic call on the same contents with every cell a singleton
   (ptn[i] = level), whose results it discards. Records go to $NV_TRACE. The graph is dumped
   as "G hex" before the first record that sees new graph contents. Record format:
   "R level m n", 5 hex lines (lab, ptn, workperm, workset, bucket's first 4n bytes),
   "A ret cov...", 5 hex lines, "E"; at exit "T calls cov-totals...". */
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
#define NV_MAXN 2100
#endif
#ifndef NV_SYNTH
#define NV_SYNTH 3
#endif

static FILE *nv_out;
static long nv_calls;
static long nv_dumped[NV_NCOV];
static long nv_tot[NV_NCOV];
static unsigned char *nv_g;
static size_t nv_glen;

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

/* One call of bestcell_core on *a, dumped if force or by the sampling rule. */
static long nv_one(struct nv_bc *a, int force)
{
    size_t n = (size_t)a->n, m = (size_t)a->m, i;
    size_t len[5];
    const unsigned char *ptr[5];
    unsigned char *before[5];
    long cov0[NV_NCOV], ret;
    int c, rare = 0, dump;

    len[0] = 4*n; ptr[0] = (void*)a->lab;
    len[1] = 4*n; ptr[1] = (void*)a->ptn;
    len[2] = 4*n; ptr[2] = (void*)a->workperm;
    len[3] = 8*m; ptr[3] = (void*)a->workset;
    len[4] = 4*n; ptr[4] = (void*)a->bucket;
    for (i = 0; i < 5; ++i) before[i] = nv_dup(ptr[i], len[i]);
    memcpy(cov0, nv_cov, sizeof cov0);
    struct nv_bc s0 = *a;

    ret = bestcell_core(a);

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
        size_t glen = 8*m*n;
        for (c = 0; c < NV_NCOV; ++c) if (nv_cov[c] != cov0[c]) ++nv_dumped[c];
        if (!nv_g || glen != nv_glen || memcmp(nv_g, s0.g, glen) != 0)
        {
            free(nv_g); nv_g = nv_dup(s0.g, glen); nv_glen = glen;
            fputs("G ", nv_out); nv_hex(nv_g, glen);
        }
        fprintf(nv_out, "R %d %d %d\n", s0.level, s0.m, s0.n);
        for (i = 0; i < 5; ++i) nv_hex(before[i], len[i]);
        fprintf(nv_out, "A %ld", ret);
        for (c = 0; c < NV_NCOV; ++c) fprintf(nv_out, " %ld", nv_cov[c] - cov0[c]);
        fputc('\n', nv_out);
        for (i = 0; i < 5; ++i) nv_hex(ptr[i], len[i]);
        fprintf(nv_out, "E\n");
    }
    for (i = 0; i < 5; ++i) free(before[i]);
    return ret;
}

long nv_trace_bc(struct nv_bc *a)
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
        size_t n = (size_t)a->n, m = (size_t)a->m, i;
        struct nv_bc s = *a;
        int *p = malloc(4*n ? 4*n : 1);
        for (i = 0; i < n; ++i) p[i] = a->level;
        s.ptn = p;
        s.workperm = (int*)nv_dup(a->workperm, 4*n);
        s.workset = (set*)nv_dup(a->workset, 8*m);
        s.bucket = (int*)nv_dup(a->bucket, 4*n);
        nv_one(&s, 1);
        free(p); free(s.workperm); free(s.workset); free(s.bucket);
    }
    return nv_one(a, 0);
}
