"""bcsg_check.py SPLIT_C OUT_C: from bcsg_split.py's output, a checking wrapper: every bestcell_sg call
runs the C core (renamed bestcell_sg_cref, -DBCSG_C) on copies of w1..w4, then bestcell_sg_core (the asm)
on the real arrays, and aborts unless the result and w1..w4[0..n) agree. Link with --obj
bestcell_sg_core.o; run on every corpus input (exit 0 = agreement). Prints call statistics to stderr
at exit when BCSG_STATS is set."""
import sys
s = open(sys.argv[1]).read()
s = s.replace("#ifdef BCSG_C\nstatic int\nbestcell_sg_count(int *e, size_t vi, int di, int n, int *nn, int *hts, int *stack, int *sz);\n\nlong\nbestcell_sg_core(",
              "#ifdef BCSG_C\nstatic int\nbestcell_sg_count(int *e, size_t vi, int di, int n, int *nn, int *hts, int *stack, int *sz);\n\nlong\nbestcell_sg_cref(")
s = s.replace("long bestcell_sg_core(struct nv_bcsg *a);", "long bestcell_sg_core(struct nv_bcsg *a);\nlong bestcell_sg_cref(struct nv_bcsg *a);")
s = s.replace("    return (int)bestcell_sg_core(&nv_bcsg_arg);", r'''    {
        static int c1[1<<17], c2[1<<17], c3[1<<17], c4[1<<17];
        static long calls;
        struct nv_bcsg c; long r1, r2;
        if (n > (1<<17)) abort();
        c = nv_bcsg_arg;
        memcpy(c1, work1, 4 * n); memcpy(c2, work2, 4 * n); memcpy(c3, work3, 4 * n); memcpy(c4, work4, 4 * n);
        c.w1 = c1; c.w2 = c2; c.w3 = c3; c.w4 = c4;
        r2 = bestcell_sg_cref(&c);
        r1 = bestcell_sg_core(&nv_bcsg_arg);
        if (r1 != r2 || memcmp(c1, work1, 4 * n) || memcmp(c2, work2, 4 * n)
            || memcmp(c3, work3, 4 * n) || memcmp(c4, work4, 4 * n)) abort();
        ++calls;
        if (getenv("BCSG_STATS") && calls % 100000 == 1) fprintf(stderr, "bcsg calls %ld\n", calls);
        return (int)r1;
    }''')
assert "bestcell_sg_cref(&c)" in s and "long\nbestcell_sg_cref(" in s
open(sys.argv[2], "w").write("#include <stdlib.h>\n#include <string.h>\n" + s)
