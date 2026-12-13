/* Test scaffolding (sg_model_test.sh), included at the end of a scratch copy of
   c/opt/nausparse.c whose refine_sg calls nv_trace_pure instead of refine_sg_pure and
   whose refine_sg_pure counts its rare paths in nv_cov (the counters are written only;
   the function computes the same). nv_trace_pure dumps a call (struct scalars and the
   thirteen regions before, the returned longcode and the regions after) when it is
   among the first NV_FIRST calls, is sampled (every NV_EVERY-th), or took a rare path
   (a category with fewer than NV_RARE dumps so far). Records go to $NV_TRACE.
   Record format: "R vm1sz vm2sz elen longcode level n m nactive init", 13 hex lines,
   "A ret cov...", 13 hex lines ("-" for a read-only region left unchanged), "E";
   at exit "T calls cov-totals...". */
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
#ifndef NV_MAXE
#define NV_MAXE 200000
#endif
#ifndef NV_MAXN
#define NV_MAXN 1100
#endif

static FILE *nv_out;
static long nv_calls;
static long nv_dumped[NV_NCOV];
static long nv_tot[NV_NCOV];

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

long nv_trace_pure(struct nv_sg *a)
{
    size_t n = (size_t)a->n, m = (size_t)a->m, i;
    size_t len[13];
    const unsigned char *ptr[13];
    unsigned char *before[13];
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
    len[2] = 8*m; ptr[2] = (void*)a->active;
    len[3] = 8*n; ptr[3] = (void*)a->v;
    len[4] = 4*n; ptr[4] = (void*)a->d;
    len[5] = 4*a->elen; ptr[5] = (void*)a->e;
    len[6] = 4*n; ptr[6] = (void*)a->cst;
    len[7] = 4*n; ptr[7] = (void*)a->act;
    len[8] = 4*n; ptr[8] = (void*)a->hits;
    len[9] = 4*n; ptr[9] = (void*)a->hcl;
    len[10] = 2*a->vm1sz; ptr[10] = (void*)a->vm1;
    len[11] = 2*a->vm2sz; ptr[11] = (void*)a->vm2;
    len[12] = 12 + 4*80; ptr[12] = (unsigned char*)a + 148;
    for (i = 0; i < 13; ++i) before[i] = nv_dup(ptr[i], len[i]);
    memcpy(cov0, nv_cov, sizeof cov0);
    struct nv_sg s0 = *a;

    ret = refine_sg_pure(a);

    for (c = 0; c < NV_NCOV; ++c)
        if (nv_cov[c] != cov0[c])
        {
            ++nv_tot[c];
            if (nv_dumped[c] < NV_RARE) rare = 1;
        }
    dump = n <= NV_MAXN && s0.elen <= NV_MAXE && (nv_calls < NV_FIRST || nv_calls % NV_EVERY == 0 || rare);
    ++nv_calls;
    if (dump)
    {
        for (c = 0; c < NV_NCOV; ++c) if (nv_cov[c] != cov0[c]) ++nv_dumped[c];
        fprintf(nv_out, "R %zu %zu %zu %ld %d %d %d %d %d\n", s0.vm1sz, s0.vm2sz, s0.elen,
                s0.longcode, s0.level, s0.n, s0.m, s0.nactive, s0.init);
        for (i = 0; i < 13; ++i) nv_hex(before[i], len[i]);
        fprintf(nv_out, "A %ld", ret);
        for (c = 0; c < NV_NCOV; ++c) fprintf(nv_out, " %ld", nv_cov[c] - cov0[c]);
        fputc('\n', nv_out);
        for (i = 0; i < 13; ++i)
            if ((i == 3 || i == 4 || i == 5) && memcmp(before[i], ptr[i], len[i]) == 0)
                fputs("-\n", nv_out);
            else nv_hex(ptr[i], len[i]);
        fprintf(nv_out, "E\n");
    }
    for (i = 0; i < 13; ++i) free(before[i]);
    return ret;
}
