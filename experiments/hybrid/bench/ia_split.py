"""ia_split.py SRC OUT [--check]: c/opt/naugraph.c with isautom's body moved to isautom_core
(-DIA_C compiles the C core in; otherwise it is external, asm/isautom_core.S) and isautom a wrapper
returning (boolean)isautom_core(g,perm,digraph,m,n). With --check the C core is named isautom_cref
and the wrapper runs both on the same arguments and aborts unless the results agree (isautom
writes no memory, so the result is all there is to compare). Compile --check output with -DIA_C."""
import sys
src, out, *opt = sys.argv[1:]
s = open(src).read()
head = "boolean\nisautom(graph *g, int *perm, boolean digraph, int m, int n)\n{"
a = s.index(head)
b = s.index("/*****", a)
body = s[a + len(head):b]
core_name = "isautom_cref" if opt == ["--check"] else "isautom_core"
if opt == ["--check"]:
    call = '''    long r1, r2;
    r2 = isautom_cref(g,perm,digraph,m,n);
    r1 = isautom_core(g,perm,digraph,m,n);
    if (r1 != r2 || (r1 != 0 && r1 != 1)) abort();
    return (boolean)r1;'''
else:
    call = "    return (boolean)isautom_core(g,perm,digraph,m,n);"
new = f'''long isautom_core(graph *g, int *perm, int digraph, int m, int n);

#ifdef IA_C
long
{core_name}(graph *g, int *perm, int digraph, int m, int n)
{{{body.replace("return FALSE;", "return 0;").replace("return TRUE;", "return 1;")}#endif

boolean
isautom(graph *g, int *perm, boolean digraph, int m, int n)
{{
{call}
}}

'''
s = s[:a] + new + s[b:]
if opt == ["--check"]:
    s = "#include <stdlib.h>\n" + s
open(out, "w").write(s)
