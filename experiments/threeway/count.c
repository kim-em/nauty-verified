/* Untimed diagnostic. --wrap targets the externally resolved leaf calls
   replaced in the optimized ELF. Calls internal to nautil.c stay in C. */
#include "nauty.h"
#include <inttypes.h>

static uint64_t calls;
extern int __real_nextelement(const set *, int, int);

int __wrap_nextelement(const set *row, int words, int pos)
{
    calls++;
    return __real_nextelement(row, words, pos);
}

__attribute__((destructor)) static void report(void)
{
    fprintf(stderr, "%" PRIu64 "\n", calls);
}
