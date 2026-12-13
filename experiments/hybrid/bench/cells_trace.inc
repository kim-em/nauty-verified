/* Test scaffolding (cells_model_test.sh), included at the end of a scratch copy of
   c/opt/naugraph.c whose refine calls nv_trace_cells instead of refine_cells and whose
   refine_cells counts its paths in nv_cov (written only). nv_trace_cells dumps a call when
   it is among the first NV_FIRST calls, is sampled (every NV_EVERY-th), or took a rare path
   (a category with fewer than NV_RARE dumps so far), and n <= NV_MAXN. Records go to
   $NV_TRACE. The graph is dumped as "G hex" before the first record that sees new graph
   contents. Record format: "R level m n wlo wn hint maxpos longcode", 9 hex
   lines (lab, ptn, *numcells, count, active, workset, bucket[0..n+2), workperm,
   posp = bucket + (n+2)), "A ret hint maxpos cov...", 9 hex lines, "E"; at exit
   "T calls cov-totals...". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef NV_FIRST
#define NV_FIRST 40
#endif
#ifndef NV_EVERY
#define NV_EVERY 997
#endif
#ifndef NV_RARE
#define NV_RARE 25
#endif
#ifndef NV_MAXN
#define NV_MAXN 2100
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

long nv_trace_cells(struct nv_cells *a)
{
    size_t n = (size_t)a->n, m = (size_t)a->m, i;
    size_t len[9];
    const unsigned char *ptr[9];
    unsigned char *before[9];
    long cov0[NV_NCOV], ret;
    int c, rare = 0, dump;

    if (!nv_out)
    {
        const char *f = getenv("NV_TRACE");
        nv_out = fopen(f ? f : "/dev/null", "w");
        atexit(nv_report);
    }
    len[0] = 4*n; ptr[0] = (void*)a->lab;
    len[1] = 4*n; ptr[1] = (void*)a->ptn;
    len[2] = 4;   ptr[2] = (void*)a->numcells;
    len[3] = 4*n; ptr[3] = (void*)a->count;
    len[4] = 8*m; ptr[4] = (void*)a->active;
    len[5] = 8*m; ptr[5] = (void*)a->workset;
    len[6] = 4*(n+2); ptr[6] = (void*)a->bucket;
    len[7] = 4*n; ptr[7] = (void*)a->workperm;
    len[8] = 4*n; ptr[8] = (void*)(a->bucket + (n + 2));
    for (i = 0; i < 9; ++i) before[i] = nv_dup(ptr[i], len[i]);
    memcpy(cov0, nv_cov, sizeof cov0);
    struct nv_cells s0 = *a;

    ret = refine_cells(a);

    for (c = 0; c < NV_NCOV; ++c)
        if (nv_cov[c] != cov0[c])
        {
            ++nv_tot[c];
            if (nv_dumped[c] < NV_RARE) rare = 1;
        }
    dump = n <= NV_MAXN && (nv_calls < NV_FIRST || nv_calls % NV_EVERY == 0 || rare);
    ++nv_calls;
    if (dump)
    {
        size_t glen = 8*m*n;
        for (c = 0; c < NV_NCOV; ++c) if (nv_cov[c] != cov0[c]) ++nv_dumped[c];
        if (!nv_g || glen != nv_glen || memcmp(nv_g, s0.g, glen) != 0)
        {
            free(nv_g); nv_g = nv_dup(s0.g, glen); nv_glen = glen;
            fputs("G ", nv_out); nv_hex(nv_g, glen);
        }
        fprintf(nv_out, "R %d %d %d %d %d %d %d %ld\n", s0.level, s0.m, s0.n, s0.wlo, s0.wn,
                s0.hint, s0.maxpos, s0.longcode);
        for (i = 0; i < 9; ++i) nv_hex(before[i], len[i]);
        fprintf(nv_out, "A %ld %d %d", ret, a->hint, a->maxpos);
        for (c = 0; c < NV_NCOV; ++c) fprintf(nv_out, " %ld", nv_cov[c] - cov0[c]);
        fputc('\n', nv_out);
        for (i = 0; i < 9; ++i) nv_hex(ptr[i], len[i]);
        fprintf(nv_out, "E\n");
    }
    for (i = 0; i < 9; ++i) free(before[i]);
    return ret;
}
