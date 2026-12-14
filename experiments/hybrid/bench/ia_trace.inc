/* Test scaffolding (ia_model_test.sh), included at the end of a scratch copy of
   c/opt/naugraph.c whose isautom calls nv_trace_ia instead of isautom_core and whose
   isautom_core counts its paths in nv_cov (written only; the tracer counts "true" (0),
   "false" (1) and "m>1" (6) itself). nv_trace_ia dumps a call when it is among the first
   NV_FIRST calls, is sampled (every NV_EVERY-th), or took a rare path (a category with fewer
   than NV_RARE dumps so far), and n <= NV_MAXN. For the first NV_SYNTH calls it also dumps
   synthetic calls on the same graph, whose results it discards: digraph = 1 with the same
   perm, the identity and the transposition (0 1) with digraph 0 and 1, and perm with
   digraph = -7. Records go to $NV_TRACE. The graph is dumped as "G hex" before the first
   record that sees new graph contents. Record format: "R digraph m n", 1 hex line (perm),
   "A ret cov...", 2 hex lines (the graph and perm after the call), "E"; at exit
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

/* One call of isautom_core, dumped if force or by the sampling rule. */
static long nv_one(graph *g, int *perm, int digraph, int m, int n, int force)
{
    size_t glen = 8*(size_t)m*(size_t)n, plen = 4*(size_t)n;
    unsigned char *pb = nv_dup(perm, plen), *gb = nv_dup(g, glen);
    long cov0[NV_NCOV], ret;
    int c, rare = 0, dump;

    memcpy(cov0, nv_cov, sizeof cov0);
    ret = isautom_core(g, perm, digraph, m, n);
    if (ret) nv_cov[0]++; else nv_cov[1]++;
    if (m > 1) nv_cov[6]++;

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
        if (!nv_g || glen != nv_glen || memcmp(nv_g, gb, glen) != 0)
        {
            free(nv_g); nv_g = nv_dup(gb, glen); nv_glen = glen;
            fputs("G ", nv_out); nv_hex(nv_g, glen);
        }
        fprintf(nv_out, "R %d %d %d\n", digraph, m, n);
        nv_hex(pb, plen);
        fprintf(nv_out, "A %ld", ret);
        for (c = 0; c < NV_NCOV; ++c) fprintf(nv_out, " %ld", nv_cov[c] - cov0[c]);
        fputc('\n', nv_out);
        nv_hex((unsigned char*)g, glen);
        nv_hex((unsigned char*)perm, plen);
        fprintf(nv_out, "E\n");
    }
    free(pb); free(gb);
    return ret;
}

long nv_trace_ia(graph *g, int *perm, int digraph, int m, int n)
{
    if (!nv_out)
    {
        const char *f = getenv("NV_TRACE");
        nv_out = fopen(f ? f : "/dev/null", "w");
        atexit(nv_report);
    }
    if (nv_calls < NV_SYNTH && n <= NV_MAXN && n > 0)
    {
        int *p = malloc(4*(size_t)n), i;
        nv_one(g, perm, 1, m, n, 1);
        nv_one(g, perm, -7, m, n, 1);
        for (i = 0; i < n; ++i) p[i] = i;
        nv_one(g, p, 0, m, n, 1);
        nv_one(g, p, 1, m, n, 1);
        if (n > 1)
        {
            p[0] = 1; p[1] = 0;
            nv_one(g, p, 0, m, n, 1);
            nv_one(g, p, 1, m, n, 1);
        }
        free(p);
    }
    return nv_one(g, perm, digraph, m, n, 0);
}
