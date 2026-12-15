# Block templates for an unrolled family in a literal program (the .inc from mkprog.py).
# Usage: genblk.py INC PROGNAME FAMILY BASE STRIDE COUNT >> OUT
# Emits: label tables, `FAMILY_blk c`, the fetch lemma (decide +kernel), and per label table
# the resolution lemma (decide +kernel) with its index function.
import sys,re
inc,prog,fam,B,L,U=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6])
txt=open(inc).read().split('\n')
dirs={};idx=None
for ln in txt:
    m=re.match(r'  -- (\d+)$',ln)
    if m: idx=int(m.group(1)); continue
    if idx is not None and ln.startswith('  ') and idx not in dirs:
        d=ln.strip()
        if d.endswith(']'): d=d[:-1]
        elif d.endswith(','): d=d[:-1]
        dirs[idx]=d
labidx={}
for k,d in dirs.items():
    m=re.fullmatch(r'Kraken\.Directive\.label "(\w+)"',d)
    if m: labidx[m.group(1)]=k
TOK=re.compile(r'"(L[0-9a-f]+)"|ConstExpr\.int64 (\(-?\d+\)|\d+)')
tables=[];out=[]
def linear(vals):
    if len(set(vals))==1: return None
    a=vals[1]-vals[0]; b=vals[0]
    return (a,b) if all(v==a*c+b for c,v in enumerate(vals)) else 'X'
for i in range(L):
    texts=[dirs[B+L*c+i] for c in range(U)]
    if all(t==texts[0] for t in texts): out.append(texts[0]); continue
    toks=[list(TOK.finditer(t)) for t in texts]
    skel=[TOK.sub('#',t) for t in texts]
    assert all(s==skel[0] for s in skel), (i,skel[:2])
    parts=skel[0].split('#'); res=parts[0]
    for j in range(len(toks[0])):
        ms=[tk[j] for tk in toks]
        if ms[0].group(1):
            names=[m.group(1) for m in ms]
            if len(set(names))==1: rep='"%s"'%names[0]
            else:
                ix=[labidx[n] for n in names]
                lin=linear(ix); assert lin!='X',(i,ix)
                tn='%s_L%d_%d'%(fam,i,j); tables.append((tn,names,lin)); rep='(%s c)'%tn
        else:
            vals=[int(m.group(2).strip('()')) for m in ms]
            lin=linear(vals)
            if lin is None: rep='ConstExpr.int64 %s'%ms[0].group(2)
            else:
                assert lin!='X' and lin[0]>=0 and lin[1]>=0,(i,vals)
                rep='ConstExpr.int64 (Int64.ofNat (%d * c + %d))'%lin
        res+=rep+parts[j+1]
    out.append(res)
P=print
for tn,names,(a,b) in tables:
    P('/-- Label table (directive index `%d * c + %d`). -/'%(a,b))
    P('def %s (c : Nat) : String := [%s][c]!'%(tn,', '.join('"%s"'%n for n in names)))
    P('abbrev %s_idx (c : Nat) : Nat := %d * c + %d'%(tn,a,b))
P('/-- Copy `c` of family `%s` (directives `%d + %d c`, ...). -/'%(fam,B,L))
P('def %s_blk (c : Nat) : List Directive := [\n  %s]'%(fam,',\n  '.join(out)))
P('abbrev %s_I (c : Nat) : Nat := %d + %d * c'%(fam,B,L))
P('theorem %s_fetch_all : ∀ c : Fin %d, ∀ i : Fin %d, %s[%s_I c + i]? = (%s_blk c)[i]? := by\n  decide +kernel'%(fam,U,L,prog,fam,fam))
for tn,names,(a,b) in tables:
    P('theorem %s_lbl_all : ∀ c : Fin %d, %s.findIdx? (·.isLabel (%s c)) = some (%s_idx c) := by\n  decide +kernel'%(tn,U,prog,tn,tn))
