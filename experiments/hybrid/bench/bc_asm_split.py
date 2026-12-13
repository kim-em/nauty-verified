"""bc_asm_split.py SRC OUT: c/opt/naugraph.c with bestcell split into a wrapper and bestcell_core (struct nv_bc
in union nv_args). With -DBC_C the C bestcell_core is compiled in; otherwise it is external."""
import sys, re
s = open(sys.argv[1]).read()
s = s.replace("""union nv_args
{
    struct nv_cells cells;
    struct nv_triv triv;
};""", """struct nv_bc
{
    graph *g;
    int *lab,*ptn,*workperm;
    set *workset;
    int *bucket;
    int level,m,n;
};

long bestcell_core(struct nv_bc *a);

union nv_args
{
    struct nv_cells cells;
    struct nv_triv triv;
    struct nv_bc bc;
};""")
s = s.replace("#define nv_triv_arg (nv_arg.triv)", "#define nv_triv_arg (nv_arg.triv)\n#define nv_bc_arg (nv_arg.bc)")
a = s.index("static int\nbestcell(")
b = s.index("/*****", s.index("return (int)workperm[v1];"))
body = s[a:b]
core = '''#ifdef BC_C
long
bestcell_core(struct nv_bc *a)
{
    graph *g = a->g;
    int *lab = a->lab, *ptn = a->ptn, *workperm = a->workperm, *bucket = a->bucket;
    set *workset = a->workset;
    int level = a->level, m = a->m, n = a->n;
    int i;
    set *gp;
    setword setword1,setword2;
    int v1,v2,nnt,wlo,wn;
''' + body[body.index("   /* find non-singleton cells"):].replace("ADDELEMENT(workset,lab[i])", "NV_ADD(workset,lab[i])").replace("return (int)workperm[v1];", "return workperm[v1];") + '''#endif

static int
bestcell(const graph *g, const int *lab, const int *ptn, int level,
         int tc_level, int m, int n)
{
#if !MAXN
    DYNALLOC1(int,workperm,workperm_sz,n,"bestcell");
    DYNALLOC1(set,workset,workset_sz,m,"bestcell");
    DYNALLOC1(int,bucket,bucket_sz,n+2,"bestcell");
#endif
    nv_bc_arg.g = (graph*)g;
    nv_bc_arg.lab = (int*)lab;
    nv_bc_arg.ptn = (int*)ptn;
    nv_bc_arg.workperm = workperm;
    nv_bc_arg.workset = workset;
    nv_bc_arg.bucket = bucket;
    nv_bc_arg.level = level;
    nv_bc_arg.m = m;
    nv_bc_arg.n = n;
    return (int)bestcell_core(&nv_bc_arg);
}

'''
s = s[:a] + core + s[b:]
open(sys.argv[2], "w").write(s)
