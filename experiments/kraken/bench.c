/* Alternate the original and assembled leaves on identical, cache-hot rows. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "nauty.h"

extern int nauty_c_nextelement(const set *, int, int);
typedef int (*next_fn)(const set *, int, int);

enum { rows = 64, words = 8, queries = 8192, repeats = 256 };

static set data[rows][words];
static int positions[queries], indices[queries];
static uint64_t rng = UINT64_C(0xb77862a09e71f24d);

static uint64_t random_word(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 7;
    rng ^= rng << 17;
    return rng;
}

static double now(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

__attribute__((noinline)) static double trial(next_fn next, int m, uint64_t *sum)
{
    uint64_t total = 0;
    double start = now();
    for (int rep = 0; rep < repeats; ++rep)
        for (int i = 0; i < queries; ++i)
            total += 1 + next(data[indices[i]], m, positions[i]);
    double elapsed = now() - start;
    *sum = total;
    return 1e9 * elapsed / (queries * repeats);
}

static void benchmark(int m)
{
    for (int i = 0; i < queries; ++i) {
        indices[i] = random_word() % rows;
        positions[i] = (int)(random_word() % (64*m + 1)) - 1;
    }
    for (int sparse = 0; sparse <= 1; ++sparse) {
        for (int r = 0; r < rows; ++r)
            for (int w = 0; w < m; ++w)
                data[r][w] = sparse ? ((random_word() % 4 == 0) ?
                    UINT64_C(1) << (random_word() % 64) : 0) : random_word();
        for (int i = 0; i < queries; ++i)
            if (nextelement(data[indices[i]], m, positions[i]) !=
                nauty_c_nextelement(data[indices[i]], m, positions[i])) abort();
        for (int round = 0; round < 8; ++round) {
            double c, assembly;
            uint64_t csum, asum;
            if (round % 2) {
                assembly = trial(nextelement, m, &asum);
                c = trial(nauty_c_nextelement, m, &csum);
            } else {
                c = trial(nauty_c_nextelement, m, &csum);
                assembly = trial(nextelement, m, &asum);
            }
            if (csum != asum) abort();
            printf("%d,%s,%d,%.3f,%.3f,%" PRIu64 "\n", m, sparse ? "sparse" : "dense",
                   round, c, assembly, csum);
        }
    }
}

int main(void)
{
    puts("words,distribution,round,c_ns_per_call,asm_ns_per_call,checksum");
    benchmark(1);
    benchmark(words);
    return 0;
}
