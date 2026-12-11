#include <stddef.h>
#include <stdio.h>
#include "nauty.h"

#define OFFSET(name, field) printf("#define " #name " %zu\n", offsetof(statsblk, field))
int main(void)
{
    OFFSET(NUMORBITS, numorbits);
    OFFSET(NUMGENERATORS, numgenerators);
    OFFSET(ERRSTATUS, errstatus);
    OFFSET(NUMNODES, numnodes);
    OFFSET(NUMBADLEAVES, numbadleaves);
    OFFSET(MAXLEVEL, maxlevel);
    OFFSET(TCTOTAL, tctotal);
    OFFSET(CANUPDATES, canupdates);
    return 0;
}
