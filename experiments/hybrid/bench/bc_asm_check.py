"""bc_asm_check.py SPLIT_C OUT_C: from bc_asm_split.py's output, a checking wrapper: every bestcell call
runs the C core (renamed bestcell_cref, -DBC_C) on copies of workperm, bucket and workset, then
bestcell_core (the asm) on the real arrays, and aborts unless the result, workperm[0..n),
bucket[0..n) and workset[0..m) agree. Link with --obj bestcell_core.o; run on every corpus input."""
import sys
s = open(sys.argv[1]).read()
s = s.replace("#ifdef BC_C\nlong\nbestcell_core(", "#ifdef BC_C\nlong\nbestcell_cref(")
s = s.replace("    return (int)bestcell_core(&nv_bc_arg);", r'''    {
        /* no struct copy of nv_arg: CompCert's nv_arg is not 16-aligned */
        static int wp2[1<<17], bk2[1<<17]; static set ws2[1<<12];
        struct nv_bc c; long r1, r2;
        c.g = (graph*)g; c.lab = (int*)lab; c.ptn = (int*)ptn; c.level = level; c.m = m; c.n = n;
        if (n > (1<<17) || m > (1<<12)) abort();
        memcpy(wp2, workperm, 4 * n); memcpy(bk2, bucket, 4 * n); memcpy(ws2, workset, 8 * m);
        c.workperm = wp2; c.bucket = bk2; c.workset = ws2;
        r2 = bestcell_cref(&c);
        r1 = bestcell_core(&nv_bc_arg);
        if (r1 != r2 || memcmp(wp2, workperm, 4 * n) || memcmp(bk2, bucket, 4 * n)
            || memcmp(ws2, workset, 8 * m)) abort();
        return (int)r1;
    }''')
open(sys.argv[2], "w").write("#include <stdlib.h>\n#include <string.h>\n" + s)
