/* Test scaffolding (rc_model_test.sh), included at the end of a scratch copy of
   c/opt/naugraph.c whose refine calls nv_rc_pre after its allocations and nv_rc_post at its
   end, and counts its paths in nv_cov (written only). A call is dumped when it is among the
   first NV_FIRST calls, is sampled (every NV_EVERY-th), or took a rare path (a category with
   fewer than NV_RARE dumps so far), and n <= NV_MAXN. Records go to $NV_TRACE. The graph is
   dumped as "G hex" before the first record that sees new graph contents. Record format:
   "R level m n", 8 hex lines (lab, ptn, *numcells, count, active, workset, bucket's 2n+2
   ints, workperm), "A code cov...", the same 8 hex lines after, "E"; at exit
   "T calls cov-totals...". */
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

static FILE *nv_out;
static long nv_calls;
static long nv_dumped[NV_NCOV];
static long nv_tot[NV_NCOV];
static long nv_cov0[NV_NCOV];
static unsigned char *nv_g;
static size_t nv_glen;
static const unsigned char *nv_ptr[8];
static size_t nv_len[8];
static unsigned char *nv_before[8];
static const graph *nv_cg;
static int nv_level, nv_m, nv_n;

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

void nv_rc_pre(graph *g, int *lab, int *ptn, int level, int *numcells, int *count,
               set *active, set *workset, int *bucket, int *workperm, int m, int n)
{
    size_t i;
    if (!nv_out)
    {
        const char *f = getenv("NV_TRACE");
        nv_out = fopen(f ? f : "/dev/null", "w");
        atexit(nv_report);
    }
    nv_cg = g; nv_level = level; nv_m = m; nv_n = n;
    nv_ptr[0] = (void*)lab; nv_len[0] = 4*(size_t)n;
    nv_ptr[1] = (void*)ptn; nv_len[1] = 4*(size_t)n;
    nv_ptr[2] = (void*)numcells; nv_len[2] = 4;
    nv_ptr[3] = (void*)count; nv_len[3] = 4*(size_t)n;
    nv_ptr[4] = (void*)active; nv_len[4] = 8*(size_t)m;
    nv_ptr[5] = (void*)workset; nv_len[5] = 8*(size_t)m;
    nv_ptr[6] = (void*)bucket; nv_len[6] = 4*(2*(size_t)n+2);
    nv_ptr[7] = (void*)workperm; nv_len[7] = 4*(size_t)n;
    for (i = 0; i < 8; ++i) nv_before[i] = nv_dup(nv_ptr[i], nv_len[i]);
    memcpy(nv_cov0, nv_cov, sizeof nv_cov0);
}

void nv_rc_post(int code)
{
    size_t i, glen = 8*(size_t)nv_m*(size_t)nv_n;
    int c, rare = 0, dump;
    for (c = 0; c < NV_NCOV; ++c)
        if (nv_cov[c] != nv_cov0[c])
        {
            ++nv_tot[c];
            if (nv_dumped[c] < NV_RARE) rare = 1;
        }
    dump = nv_n <= NV_MAXN && (nv_calls < NV_FIRST || nv_calls % NV_EVERY == 0 || rare);
    ++nv_calls;
    if (dump)
    {
        for (c = 0; c < NV_NCOV; ++c) if (nv_cov[c] != nv_cov0[c]) ++nv_dumped[c];
        if (!nv_g || glen != nv_glen || memcmp(nv_g, nv_cg, glen) != 0)
        {
            free(nv_g); nv_g = nv_dup(nv_cg, glen); nv_glen = glen;
            fputs("G ", nv_out); nv_hex(nv_g, glen);
        }
        fprintf(nv_out, "R %d %d %d\n", nv_level, nv_m, nv_n);
        for (i = 0; i < 8; ++i) nv_hex(nv_before[i], nv_len[i]);
        fprintf(nv_out, "A %d", code);
        for (c = 0; c < NV_NCOV; ++c) fprintf(nv_out, " %ld", nv_cov[c] - nv_cov0[c]);
        fputc('\n', nv_out);
        for (i = 0; i < 8; ++i) nv_hex(nv_ptr[i], nv_len[i]);
        fprintf(nv_out, "E\n");
    }
    for (i = 0; i < 8; ++i) free(nv_before[i]);
}
