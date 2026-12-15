# Extract chunks' directives as a literal Program. Usage: mkprog.py CODEFILE... --chunks 82,83,84 --name ntP --out OUT
import sys,re
args=sys.argv[1:]
i=args.index('--chunks'); chunks=[int(x) for x in args[i+1].split(',')]; del args[i:i+2]
i=args.index('--name'); name=args[i+1]; del args[i:i+2]
i=args.index('--out'); out=args[i+1]; del args[i:i+2]
text=''.join(open(f).read() for f in args)
dirs=[]
for c in chunks:
    m=re.search(r'noncomputable def chunk%03d_expected : List \(Directive × Nat\) := \[\n(.*?)\]\n\n'%c,text,re.S)
    for ln in m.group(1).split('\n'):
        ln=ln.strip()
        if ln.endswith(','): ln=ln[:-1]
        mm=re.fullmatch(r'\((.*), (\d+)\)',ln)
        dirs.append((mm.group(1),int(mm.group(2))))
with open(out,'w') as f:
    f.write('-- %d directives from chunks %s\ndef %s : Program := [\n'%(len(dirs),chunks,name))
    for k,(d,sz) in enumerate(dirs):
        f.write('  -- %d\n  %s%s\n'%(k,d,',' if k+1<len(dirs) else ']'))
    f.write('\ndef %s_sizes : List Nat := %s\n'%(name,[s for _,s in dirs]))
print(len(dirs))
