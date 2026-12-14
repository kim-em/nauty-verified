/* Test scaffolding (ps_model_test.sh), included at the end of a scratch copy of
   c/opt/naugraph.c (ps_trace.py) whose testcanlab (upd = 0) and updatecan (upd = 1) call
   nv_trace_ps instead of permset_core, and whose permset_core counts its paths in nv_cov
   (written only; the tracer counts "m>1" (0), "empty" set1 (1), "dirty" set2 (2) and
   "updatecan" (3) itself). nv_trace_ps dumps a call when it is among the first NV_FIRST
   calls, is sampled (every NV_EVERY-th), or took a rare path (a category with fewer than
   NV_RARE dumps so far), and n <= NV_MAXN. For the first NV_SYNTH calls it also dumps
   synthetic calls into a scratch set2, whose results it discards: set2 filled with 0xa5,
   and set1 = {0 .. n-1} with a random permutation of [0, n). Every call is also run through
   nautil's permset into a scratch set, compared with permset_core's set2 ("P same").
   Records go to $NV_TRACE. Record format: "R m n upd", 3 hex lines (set1, set2, perm at
   entry), "A ret cov...", 3 hex lines (set1, set2, perm after the call), "P same", "E"; at
   exit "T calls cov-totals... mismatches". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef NV_FIRST
#define NV_FIRST 2000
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
#ifndef NV_SYNTH
#define NV_SYNTH 3
#endif

static FILE *nv_out;
static long nv_calls, nv_mismatch;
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
    fprintf(nv_out, " %ld\n", nv_mismatch);
    fclose(nv_out);
    nv_out = NULL;
}

/* One call of permset_core, dumped if force or by the sampling rule. */
static long nv_one(set *set1, set *set2, int m, int n, int *perm, int upd, int force)
{
    size_t slen = 8*(size_t)m, plen = 4*(size_t)n;
    unsigned char *s1 = nv_dup(set1, slen), *s2 = nv_dup(set2, slen), *pb = nv_dup(perm, plen);
    set *ref = malloc(slen ? slen : 1);
    long cov0[NV_NCOV], ret;
    int c, rare = 0, dump, same, w, empty = 1, dirty = 0;

    for (w = 0; w < m; ++w) { if (set1[w]) empty = 0; if (set2[w]) dirty = 1; }
    memcpy(cov0, nv_cov, sizeof cov0);
    ret = permset_core(set1, set2, m, n, perm);
    if (m > 1) nv_cov[0]++;
    if (empty) nv_cov[1]++;
    if (dirty) nv_cov[2]++;
    if (upd) nv_cov[3]++;
    permset(set1, ref, m, perm);
    same = memcmp(ref, set2, slen) == 0;
    if (!same) ++nv_mismatch;

    for (c = 0; c < NV_NCOV; ++c)
        if (nv_cov[c] != cov0[c])
        {
            ++nv_tot[c];
            if (nv_dumped[c] < NV_RARE) rare = 1;
        }
    dump = n <= NV_MAXN && (force || !same || nv_calls < NV_FIRST || nv_calls % NV_EVERY == 0 || rare);
    if (!force) ++nv_calls;
    if (dump)
    {
        for (c = 0; c < NV_NCOV; ++c) if (nv_cov[c] != cov0[c]) ++nv_dumped[c];
        fprintf(nv_out, "R %d %d %d\n", m, n, upd);
        nv_hex(s1, slen); nv_hex(s2, slen); nv_hex(pb, plen);
        fprintf(nv_out, "A %ld", ret);
        for (c = 0; c < NV_NCOV; ++c) fprintf(nv_out, " %ld", nv_cov[c] - cov0[c]);
        fputc('\n', nv_out);
        nv_hex((unsigned char*)set1, slen);
        nv_hex((unsigned char*)set2, slen);
        nv_hex((unsigned char*)perm, plen);
        fprintf(nv_out, "P %d\nE\n", same);
    }
    free(s1); free(s2); free(pb); free(ref);
    return ret;
}

long nv_trace_ps(set *set1, set *set2, int m, int n, int *perm, int upd)
{
    if (!nv_out)
    {
        const char *f = getenv("NV_TRACE");
        nv_out = fopen(f ? f : "/dev/null", "w");
        atexit(nv_report);
    }
    if (nv_calls < NV_SYNTH && n <= NV_MAXN && n > 0)
    {
        size_t slen = 8*(size_t)m;
        set *t = malloc(slen), *full = calloc(m, 8);
        int *p = malloc(4*(size_t)n), i, j, k;
        memset(t, 0xa5, slen);
        nv_one(set1, t, m, n, perm, upd, 1);
        for (i = 0; i < n; ++i) { p[i] = i; full[i >> 6] |= ((setword)1 << 63) >> (i & 63); }
        srand(12345 + (unsigned)nv_calls);
        for (i = n - 1; i > 0; --i) { j = rand() % (i + 1); k = p[i]; p[i] = p[j]; p[j] = k; }
        nv_one(full, t, m, n, p, upd, 1);
        free(t); free(full); free(p);
    }
    return nv_one(set1, set2, m, n, perm, upd, 0);
}
