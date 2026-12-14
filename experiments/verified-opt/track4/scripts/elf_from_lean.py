"""Reassemble the bytes of `Track4.Dense.denseElf` from the generated Lean sources and print
their sha256, so the bytes the theorem is about can be compared with the built ELF.

Usage: python3 -I elf_from_lean.py [--sparse] PROOF_DIR [OUT_FILE]

`denseElf` (Track4/Dense/File.lean) is a right-nested `++` of named pieces; each piece is a
`noncomputable def NAME : List UInt8 := [0x.., ...]` literal in Track4/Dense/*.lean.
With `--sparse`, the same for `Track4.Sparse.sparseElf` (Track4/Sparse/File.lean, Track4/Sparse/*.lean).
"""
import glob, hashlib, os, re, sys

args = sys.argv[1:]
sparse = "--sparse" in args
args = [a for a in args if a != "--sparse"]
sys.argv = sys.argv[:1] + args
which, elfname = ("Sparse", "sparseElf") if sparse else ("Dense", "denseElf")
proof = sys.argv[1]
d = os.path.join(proof, "Track4", which)
defs = {}
for f in glob.glob(os.path.join(d, "*.lean")):
    src = open(f).read()
    for m in re.finditer(r"noncomputable def (\w+) : List UInt8 :=\s*\[([^\]]*)\]", src):
        defs[m.group(1)] = bytes(int(x, 16) for x in m.group(2).replace("\n", " ").split(",") if x.strip())
file_src = open(os.path.join(d, "File.lean")).read()
body = re.search(r"noncomputable def " + elfname + r" : List UInt8 :=(.*?)\n\n", file_src, re.S).group(1)
names = re.findall(r"(\w+) \+\+|(\w+)\)", body)
order = [a or b for a, b in names]
data = b"".join(defs[n] for n in order)
if len(sys.argv) > 2:
    open(sys.argv[2], "wb").write(data)
print(hashlib.sha256(data).hexdigest(), len(data), "bytes,", len(order), "pieces")
