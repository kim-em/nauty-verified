/* Link-time wrapper used by both C entrants. The harness still emits its
   normal full output. Only the prepared search and result capture are timed. */
#include "nauty.h"
#include "nv_io.h"
#include <stdint.h>
#include <string.h>
#include <time.h>

void __real_densenauty(graph *, int *, int *, int *, optionblk *, statsblk *, int, int, graph *);

static int *generators;
static size_t used, capacity;

static void capture(int count, int *perm, int *orbits, int numorbits, int stabvertex, int n)
{
    (void)count; (void)orbits; (void)numorbits; (void)stabvertex;
    if (used + n > capacity) {
        capacity = 2 * (used + n);
        int *new_buffer = realloc(generators, capacity * sizeof(int));
        if (!new_buffer) abort();
        generators = new_buffer;
    }
    memcpy(generators + used, perm, n * sizeof(int));
    used += n;
}

static uint64_t nanos(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

void __wrap_densenauty(graph *g, int *lab, int *ptn, int *orb, optionblk *opt,
                       statsblk *stats, int m, int n, graph *canon)
{
    const char *env = getenv("NV_REPS");
    if (!env) {
        __real_densenauty(g, lab, ptn, orb, opt, stats, m, n, canon);
        return;
    }
    int reps = atoi(env);
    if (reps < 1 || reps > 1000000) abort();
    size_t len = n * sizeof(int);
    int *initial = malloc(2 * len);
    if (!initial) abort();
    memcpy(initial, lab, len);
    memcpy(initial + n, ptn, len);
    opt->userautomproc = capture;
    __real_densenauty(g, lab, ptn, orb, opt, stats, m, n, canon);
    uint64_t start = nanos();
    for (int i = 0; i < reps; i++) {
        memcpy(lab, initial, len);
        memcpy(ptn, initial + n, len);
        used = 0;
        __real_densenauty(g, lab, ptn, orb, opt, stats, m, n, canon);
    }
    uint64_t elapsed = nanos() - start;
    fprintf(stderr, "%llu\n", (unsigned long long)elapsed);
    for (size_t i = 0; i < used; i += n) {
        nv_write(1);
        for (int j = 0; j < n; j++) nv_write(generators[i+j]);
    }
    free(initial);
    free(generators);
    generators = NULL;
    used = capacity = 0;
}
