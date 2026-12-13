"""Rewrite `def X : block := Pos.of_nat N` pins from find_symbol facts in the same file,
using blocks2.txt (lines `D|S key ident (some b)`)."""
import re,sys
tab={}
for l in open(sys.argv[1]):
    m=re.match(r"([DS]) (\S+) (\d+) \(some (\d+)\)",l)
    if m: tab[(m.group(1),m.group(2))]=int(m.group(4))
for p in sys.argv[2:]:
    t=open(p).read()
    flat=re.sub(r"\s+"," ",t)
    want={}
    for m in re.finditer(r"Genv\.find_symbol \(?(\S+?)\)?\.genv_genv (sparse|dense)\.id\.(«[^»]+»|[\w']+) = some \(?([\w.]+)\)?",flat):
        ge,prog,ident,ref=m.groups()
        ident=ident.strip("«»"); name=ref.split(".")[-1]
        if ge in ("candidateEnv","newEnv","oldEnv"): continue
        k=("S" if ge in ("sge","sparseGe") else "D", ident)
        if k not in tab: print("MISSING",p,k); continue
        if name in want and want[name]!=tab[k]: print("CLASH",p,name,want[name],tab[k])
        want[name]=tab[k]
    def sub(m):
        n=m.group(2)
        if n in want: return m.group(1)+str(want[n])
        print("NOFIND",p,n); return m.group(0)
    t2=re.sub(r"(^def (\w+) : (?:Common\.Values\.)?block := PArith\.BinPos\.Pos\.of_nat )\d+",sub,t,flags=re.M)
    if t2!=t: open(p,"w").write(t2); print("fixed",p)
