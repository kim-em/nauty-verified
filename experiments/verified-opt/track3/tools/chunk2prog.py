"""Usage: python3 -I chunk2prog.py CodeNN.lean chunkNNN NAME NAMESPACE > Prog.lean
Turns gen_dense's `chunkNNN_expected` (directive, size) list into a literal `def NAME : Program`
importing only Kraken.X64.Syntax (bridge in the wrapper: `chunkNNN = NAME := by decide`)."""
import re, sys
src, ch, name, ns = sys.argv[1:]
s = open(src).read()
a = s.index(f'noncomputable def {ch}_expected'); a = s.index('[\n', a) + 2
b = s.index(f']\n\ntheorem {ch}_decode', a)
out = []
for l in s[a:b].split('\n'):
    l = l.rstrip()
    if not l: continue
    m = re.match(r'^(\s*)\((.*), (\d+)\)(,?)$', l); assert m, l
    out.append(f"{m[1]}({m[2]}){m[4]}")
print(f"import Kraken.X64.Syntax\n\nset_option maxRecDepth 10000\n\nnamespace {ns}\n\n"
      f"/-- `{ch}` as a literal program. -/\ndef {name} : Program := [\n" + "\n".join(out) +
      f"]\n\nend {ns}")
