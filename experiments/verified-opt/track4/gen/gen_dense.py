"""Generate the Lean files of track 4's "L0" layer for one ELF: the ELF's bytes as pieces, the
per-chunk decoding theorems and layout facts, and the theorem that `Track4.load` loads the ELF to
a concrete image.

Usage: python3 -I gen_dense.py ELF OUTDIR [--regions FILE] [--decodercheck PATH] [--groups N]
                                [--name NAME]

The decode regions are those of `--regions` (lines `lo hi` in hex, tiling .text; default:
computed from `nm` and `objdump` as `decoder-check/gen_chunks.py` does: one per symbol, except
that the symbols a jcc crosses are merged). The expected directives of each region are the
decoder's own output, printed by `decodercheck --print`. The chunks (proof pieces) are the regions
cut at every symbol start: one chunk per symbol, numbered in address order, a label at a cut in
the later chunk. A region of one chunk is that chunk; a merged region `regionNNN` (NNN its first
chunk) has its own bytes and decoding theorem, its expected list being its chunks' lists appended.
A chunk that uses a label of another chunk is open: it gets no `_closed` and no `_eventually`.
Everything here is untrusted: a wrong piece, chunk or expected term makes a theorem fail, never
makes one false.

Output (all in namespace `Track4.Dense`, module prefix `Track4.Dense`):
  PiecesNN.lean  the file bytes outside the code segment, a few pieces per file
  CodeNN.lean    the regions of group NN: bytes, expected directives, decoding theorem, and the
                 per-chunk checks (lengths, `SizeOk`, closed, labels in range)
  File.lean      the other pieces of the file, `denseElf` and its length
  Program.lean   `denseSplits`, `denseDecoded`, `denseProg`, `denseSizes`, `denseImage`, and the
                 decoding of the whole code
  Load.lean      `dense_load`
  Whole.lean     `denseLayout` and `denseImage_exe`
  Chunks.lean    for each chunk: its layout, start, address translation and `Eventually` transfer
  All.lean       imports everything

`--name Sparse` (default `Dense`) puts the output in namespace and module prefix `Track4.Sparse`,
opens `Track4.Dense` for the generic lemmas of `Track4.Dense.Basic` and `Track4.Dense.Layout`
(which it imports, not copies), and renames every identifier `dense…` to `sparse…` (`sparseElf`,
`sparse_load`, …). The hand-written `Transfer.lean` must exist in the same namespace, with the
same lemma names under the new prefix. When some chunk is open, `Whole.lean` has no
`…Progs_closed` and `Chunks.lean` passes each closed chunk's `_closed` to `…_eventually`
(`Sparse/Transfer.lean` takes it, defaulting to `sparseProgs_closed`).
"""
import hashlib, os, re, struct, subprocess, sys, bisect

args = sys.argv[1:]
def opt(name, default):
    if name in args:
        i = args.index(name); v = args[i + 1]; del args[i:i + 2]; return v
    return default
here = os.path.dirname(os.path.abspath(__file__))
checker = opt("--decodercheck",
              os.path.join(here, "..", "decoder-check", ".lake", "build", "bin", "decodercheck"))
regions_in = opt("--regions", None)
ngroups = int(opt("--groups", "16"))
ns_name = opt("--name", "Dense")
assert re.fullmatch(r"[A-Z][A-Za-z0-9]*", ns_name)
elf_path, outdir = args
data = open(elf_path, "rb").read()
sha = hashlib.sha256(data).hexdigest()

# --- ELF header and program headers (read directly; `load` re-checks all of it) ---
assert data[:4] == b"\x7fELF" and data[4] == 2 and data[5] == 1
e_entry, e_phoff = struct.unpack_from("<QQ", data, 24)
e_phentsize, e_phnum = struct.unpack_from("<HH", data, 54)
assert e_phentsize == 56
phdrs = []
for i in range(e_phnum):
    p_type, p_flags, p_offset, p_vaddr, _paddr, p_filesz, p_memsz = struct.unpack_from(
        "<IIQQQQQ", data, e_phoff + i * 56)
    if p_type == 1:
        phdrs.append(dict(type=1, flags=p_flags, offset=p_offset, vaddr=p_vaddr,
                          filesz=p_filesz, memsz=p_memsz))
code = [h for h in phdrs if h["flags"] % 2 == 1]
assert len(code) == 1
code = code[0]
datasegs = [h for h in phdrs if h["flags"] % 2 == 0]
text_addr, text_size, text_off = code["vaddr"], code["filesz"], code["offset"]
text_end = text_addr + text_size

# --- chunks ---
names = {}
for line in subprocess.check_output(["nm", "-n", elf_path], text=True).splitlines():
    p = line.split()
    if len(p) == 3 and p[1] in "TtWw":
        a = int(p[0], 16)
        if text_addr <= a < text_end:
            names.setdefault(a, p[2])
if regions_in:
    chunks = [tuple(int(x, 16) for x in l.split()) for l in open(regions_in) if l.strip()]
else:
    starts = sorted(set(names) | {text_addr})
    jccs = []
    dis = subprocess.check_output(["objdump", "-d", "-j", ".text", "-w", elf_path], text=True)
    for line in dis.splitlines():
        mm = re.match(r"^\s*([0-9a-f]+):\s+(?:[0-9a-f]{2} )+\s*(j\w+)\s+([0-9a-f]+)\b", line)
        if mm and mm[2] != "jmp":
            jccs.append((int(mm[1], 16), int(mm[3], 16)))
    cut = {s: True for s in starts[1:]}
    for a, t in jccs:
        lo, hi = min(a, t), max(a, t)
        for s in starts[bisect.bisect_right(starts, lo):bisect.bisect_right(starts, hi)]:
            cut[s] = False
    bounds = [text_addr] + [s for s in starts[1:] if cut[s]] + [text_end]
    chunks = list(zip(bounds, bounds[1:]))
regions = chunks
assert regions[0][0] == text_addr and regions[-1][1] == text_end
assert all(a[1] == b[0] for a, b in zip(regions, regions[1:]))
nreg = len(regions)

tmp_regions = os.path.join(outdir, ".regions.tmp")
with open(tmp_regions, "w") as f:
    for lo, hi in regions:
        f.write(f"{lo:x} {hi:x}\n")
printed = subprocess.check_output([checker, "--print", elf_path, tmp_regions], text=True).splitlines()
os.remove(tmp_regions)
region_expected, cur = {}, None
for line in printed:
    if line.startswith("#region "):
        lo, hi = (int(x, 16) for x in line.split()[1:])
        cur = region_expected.setdefault((lo, hi), [])
    else:
        cur.append(line)
assert list(region_expected) == regions

# --- proof pieces: each region split at the symbols that start inside it ---
# A decode region must contain the targets of its jcc's, so `gen_chunks` merges the symbols a jcc
# crosses into one region; the proofs still work one symbol at a time. The proof pieces
# (`chunkNNN`) are the regions cut at every symbol start; a label at a cut belongs to the later
# piece. A piece that uses a label of another piece is *open*: it gets no `_closed` and no
# `_eventually`. When every region is one piece, the output is the same as without the split.
chunks, expected, region_pieces = [], {}, []
for lo, hi in regions:
    cuts_r = [lo] + [a for a in sorted(names) if lo < a < hi] + [hi]
    ks = []
    for a, b in zip(cuts_r, cuts_r[1:]):
        ks.append(len(chunks)); chunks.append((a, b)); expected[(a, b)] = []
    region_pieces.append(ks)
    addr, j = lo, ks[0]
    for line in region_expected[(lo, hi)]:
        mm = re.search(r", (\d+)\)$", line)
        assert mm, line
        size = int(mm[1])
        while addr >= chunks[j][1]:
            j += 1
        assert j <= ks[-1] and addr + size <= chunks[j][1], (hex(addr), line)
        expected[chunks[j]].append(line)
        addr += size
    assert addr == hi
    assert all(expected[chunks[k]] for k in ks)
nch = len(chunks)
assert all(
    sum((expected[chunks[k]] for k in ks), []) == region_expected[r]
    for ks, r in zip(region_pieces, regions))
def is_closed(lines):
    defined, used = set(), set()
    for line in lines:
        if line.startswith("(Kraken.Directive.label "):
            defined |= set(re.findall(r'"(L[0-9a-f]+)"', line))
        else:
            used |= set(re.findall(r'"([^"]*)"', line))
    return used <= defined
closed = [is_closed(expected[c]) for c in chunks]
all_closed = all(closed)
def region_name(r):
    ks = region_pieces[r]
    return f"chunk{ks[0]:03d}" if len(ks) == 1 else f"region{ks[0]:03d}"

def label_of(a):
    return f"L{a:x}"
# labels compare as strings like the numbers only if all have the same number of digits
assert len({len(label_of(lo)) for lo, _ in chunks} | {len(label_of(text_end))}) == 1

# --- file pieces: page boundaries and segment boundaries outside the code; chunks inside ---
cuts = {0, len(data)}
for h in phdrs:
    cuts |= {h["offset"], h["offset"] + h["filesz"]}
cuts |= set(range(0, len(data), 0x1000))
cuts = {c for c in cuts if not (text_off < c < text_off + text_size)}
cuts |= {lo - text_addr + text_off for lo, _ in regions}
cuts = sorted(cuts)
pieces = []   # (offset, length, name)
region_at = {lo - text_addr + text_off: r for r, (lo, _) in enumerate(regions)}
for a, b in zip(cuts, cuts[1:]):
    if a in region_at:
        pieces.append((a, b - a, f"{region_name(region_at[a])}_bytes"))
    else:
        pieces.append((a, b - a, f"densePiece_{a:04x}"))
piece_index = {p[0]: i for i, p in enumerate(pieces)}
def piece_range(off, n):
    """index of the first piece and the number of pieces of the file bytes [off, off + n)"""
    k = piece_index[off]
    j = k
    while j < len(pieces) and pieces[j][0] < off + n:
        j += 1
    assert j == len(pieces) and off + n == len(data) or pieces[j][0] == off + n
    return k, j - k
text_k, text_n = piece_range(text_off, text_size)
assert text_n == nreg

def nest(xs):
    if len(xs) == 1:
        return xs[0]
    rest = nest(xs[1:])
    return f"{xs[0]} ++ {rest}" if len(xs) == 2 else f"{xs[0]} ++ ({rest})"
def nest_lines(xs, indent="  "):
    # a ++ (b ++ (c ++ d)), one piece per line
    out = ""
    for i, x in enumerate(xs[:-1]):
        out += indent + x + " ++ (\n" if i < len(xs) - 2 else indent + x + " ++\n"
    out += indent + xs[-1] + ")" * max(0, len(xs) - 2)
    return out
def lit_list(xs, per_line=8, indent="  "):
    rows = [", ".join(xs[i:i + per_line]) for i in range(0, len(xs), per_line)]
    return "[\n" + indent + (",\n" + indent).join(rows) + "]"
def bytes_lit(bs):
    return "[" + ", ".join(f"0x{b:02x}" for b in bs) + "]"

def rename(text):
    """the output for `--name`: identity for the default `Dense`"""
    if ns_name == "Dense":
        return text
    keep = ("import Track4.Dense.Basic\n", "import Track4.Dense.Layout\n")
    text = text.replace(keep[0], "\0B").replace(keep[1], "\0L")
    text = re.sub(r"\bdense", ns_name[0].lower() + ns_name[1:], text)
    text = text.replace("Track4.Dense", "Track4." + ns_name)
    text = text.replace("\0B", keep[0]).replace("\0L", keep[1])
    text = text.replace(f"namespace Track4.{ns_name}\n",
                        f"namespace Track4.{ns_name}\n\nopen Track4.Dense\n")
    return text

def w(name, text):
    text = rename(text)
    with open(os.path.join(outdir, name), "w") as f:
        f.write(text)

# No hash here: a byte change in one region must not change every CodeNN/PiecesNN file (each would rebuild).
# The ELF's sha256 is elf_sha256 in receipt.json; check_trust.sh rebuilds the ELF from the byte literals (elf_from_lean.py) and compares hashes.
HDR = f"/-! Generated by `gen/gen_dense.py` from `{os.path.basename(elf_path)}`. Do not edit. -/\n"

# --- CodeNN.lean ---
total = sum(hi - lo for lo, hi in regions)
groups, acc, g = [], 0, []
for r, (lo, hi) in enumerate(regions):
    g.append(r); acc += hi - lo
    if acc >= total / ngroups and len(groups) < ngroups - 1:
        groups.append(g); g, acc = [], 0
if g:
    groups.append(g)
def bytes_block(n, lo, hi):
    bs = data[lo - text_addr + text_off:hi - text_addr + text_off]
    return f"""
/-- The bytes of `{n}`, at file offset 0x{lo - text_addr + text_off:x}. -/
noncomputable def {n}_bytes : List UInt8 := {bytes_lit(bs)}
"""
def decode_block(n, lo, hi):
    return f"""
theorem {n}_decode : decodeText {n}_bytes 0x{lo:x} = .ok {n}_expected :=
  Except.eq_ok_of_toOption (by decide +kernel)
"""
for gi, g in enumerate(groups):
    out = f"""import Track4.Dense.Layout
{HDR}
namespace Track4.Dense

set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
    for r in g:
        ks = region_pieces[r]
        single = len(ks) == 1
        for k in ks:
            lo, hi = chunks[k]
            n = f"chunk{k:03d}"
            fns = [names[a] for a in sorted(names) if lo <= a < hi]
            ex = ",\n  ".join(expected[(lo, hi)])
            nd = len(expected[(lo, hi)])
            out += f"""
/-! ## {n}: [0x{lo:x}, 0x{hi:x}) {' '.join(fns)} -/
"""
            if single:
                out += bytes_block(n, lo, hi)
            part = "" if single else f" (a proof piece of the decode region `{region_name(r)}`)"
            out += f"""
/-- The decoded directives of `{n}` and their sizes{part}. -/
noncomputable def {n}_expected : List (Directive × Nat) := [
  {ex}]
"""
            if single:
                out += decode_block(n, lo, hi)
            out += f"""
/-- The program of `{n}`. -/
noncomputable def {n} : Program := {n}_expected.map Prod.fst

/-- The sizes of `{n}`'s directives. -/
noncomputable def {n}_sizes : List Nat := {n}_expected.map Prod.snd
"""
            if single:
                out += f"""
theorem {n}_bytes_length : {n}_bytes.length = {hi - lo} := by decide +kernel"""
            out += f"""
theorem {n}_length : {n}.length = {nd} := by decide +kernel
theorem {n}_sizes_sum : {n}_sizes.sum = {hi - lo} := by decide +kernel
theorem {n}_sizeOk : {n}_expected.all SizeOk = true := by decide +kernel
"""
            if closed[k]:
                out += f"""theorem {n}_closed : Closed {n} := Closed.of_check (by decide +kernel)
"""
            out += f"""theorem {n}_between : Between "{label_of(lo)}" "{label_of(hi)}" {n} :=
  Between.of_check (by decide +kernel)
"""
        if not single:
            lo, hi = regions[r]
            n = region_name(r)
            out += f"""
/-! ## {n}: [0x{lo:x}, 0x{hi:x}), the decode region of `chunk{ks[0]:03d}` .. `chunk{ks[-1]:03d}` -/
"""
            out += bytes_block(n, lo, hi)
            out += f"""
/-- The decoded directives of `{n}`: those of its proof pieces. -/
noncomputable def {n}_expected : List (Directive × Nat) :=
  {nest([f"chunk{k:03d}_expected" for k in ks])}
"""
            out += decode_block(n, lo, hi)
            out += f"""
theorem {n}_bytes_length : {n}_bytes.length = {hi - lo} := by decide +kernel
"""
    out += "\nend Track4.Dense\n"
    w(f"Code{gi:02d}.lean", out)
code_imports = "".join(f"import Track4.Dense.Code{gi:02d}\n" for gi in range(len(groups)))

# --- File.lean ---
piece_names = [p[2] for p in pieces]
out = f"""{code_imports}
/-!
# The bytes of the ELF `{os.path.basename(elf_path)}`

Generated by `gen/gen_dense.py`. Do not edit.

{len(data)} bytes, sha256 `{sha}`
(the hash of the bytes the generator embedded). The file is split into {len(pieces)} pieces:
the {f"{nch} chunks" if nreg == nch else f"{nreg} decode regions"} of the code segment, and outside it pieces that end at page and segment
boundaries.
-/

namespace Track4.Dense

set_option maxRecDepth 100000
"""
other = [p for p in pieces if p[0] not in region_at]
piece_files = []
for fi in range(0, len(other), 3):
    po = f"""import Track4.Dense.Basic
{HDR}
namespace Track4.Dense
"""
    for off, n, name in other[fi:fi + 3]:
        po += f"""
/-- The file bytes [0x{off:x}, 0x{off + n:x}). -/
noncomputable def {name} : List UInt8 :=
  {bytes_lit(data[off:off + n])}

theorem {name}_length : {name}.length = {n} := by decide +kernel
"""
    po += "\nend Track4.Dense\n"
    fname = f"Pieces{fi // 3:02d}"
    w(f"{fname}.lean", po)
    piece_files.append(fname)
out = "".join(f"import Track4.Dense.{f}\n" for f in piece_files) + out
def piece_len_lemma(name):
    return f"{name}_length"
out += f"""
/-- The ELF file: {len(data)} bytes, sha256 `{sha}`. -/
noncomputable def denseElf : List UInt8 :=
{nest_lines(piece_names)}

/-- The pieces of `denseElf`, in order. -/
noncomputable def denseFilePieces : List (List UInt8) :=
  {lit_list(piece_names, 4, "    ")}

theorem denseElf_eq : denseElf = catAll denseFilePieces := by
  simp only [denseElf, denseFilePieces, catAll_cons_cons, catAll_singleton]

theorem denseFilePieces_lengths : denseFilePieces.map List.length =
    {lit_list([str(p[1]) for p in pieces], 16, "      ")} := by
  simp only [denseFilePieces, List.map_cons, List.map_nil,
    {", ".join(piece_len_lemma(p[2]) for p in pieces)}]

theorem denseElf_length : denseElf.length = {len(data)} := by
  rw [denseElf_eq, length_catAll, denseFilePieces_lengths]
  rfl

end Track4.Dense
"""
w("File.lean", out)

# --- Program.lean ---
cn = [f"chunk{k:03d}" for k in range(nch)]
seg_terms = []
def seg_term(h):
    k, n = piece_range(h["offset"], h["filesz"])
    t = nest([pieces[j][2] for j in range(k, k + n)])
    if h["memsz"] > h["filesz"]:
        t = f"{t} ++ List.replicate 0x{h['memsz'] - h['filesz']:x} 0" if n == 1 else \
            f"({t}) ++ List.replicate 0x{h['memsz'] - h['filesz']:x} 0"
    return f"(0x{h['vaddr']:x}, {t})"
rw_segs = [h for h in datasegs if h["flags"] // 2 % 2 == 1]
ro_segs = [h for h in datasegs if h["flags"] // 2 % 2 == 0]
splits = [lo for lo, _ in regions[1:]]
rn = [region_name(r) for r in range(nreg)]
decode_chain = ""
for r in range(nreg - 1):
    decode_chain += (f"  decodePieces_catAll_cons {rn[r]}_decode (by rw [{rn[r]}_bytes_length])"
                     f" (by decide) (List.cons_ne_nil _ _) <|\n")
decode_chain += f"  decodePieces_catAll_one {rn[nreg - 1]}_decode"
if nreg == nch:
    decode_regroup = ""
else:
    # the regions' directives, regrouped as the pieces'
    merged = [rn[r] for r in range(nreg) if len(region_pieces[r]) > 1]
    decode_regroup = (
        f"  rw [show catAll denseDss = catAll\n"
        f"      {lit_list([f'{n}_expected' for n in rn], 4, '        ')} by\n"
        f"    simp only [denseDss, catAll_cons_cons, catAll_singleton, "
        f"{', '.join(f'{n}_expected' for n in merged)}, List.append_assoc]]\n")
out = f"""import Track4.Dense.File

/-!
# The decoded code and the image of `{os.path.basename(elf_path)}`

Generated by `gen/gen_dense.py`. Do not edit.
-/

namespace Track4.Dense

set_option maxRecDepth 100000

/-- The split addresses: the start of every {"chunk" if nreg == nch else "decode region"} after the first. -/
def denseSplits : List Nat :=
  {lit_list([f"0x{s:x}" for s in splits], 8, "    ")}

/-- The code bytes, as pieces. -/
noncomputable def denseTextPieces : List (List UInt8) :=
  {lit_list([f"{c}_bytes" for c in rn], 4, "    ")}

/-- The decoded chunks. -/
noncomputable def denseDss : List (List (Directive × Nat)) :=
  {lit_list([f"{c}_expected" for c in cn], 4, "    ")}

/-- The chunks' programs. -/
noncomputable def denseProgs : List Program :=
  {lit_list(cn, 8, "    ")}

/-- The chunks' size lists. -/
noncomputable def denseSizeLists : List (List Nat) :=
  {lit_list([f"{c}_sizes" for c in cn], 4, "    ")}

/-- The decoded code: directives with their sizes. -/
noncomputable def denseDecoded : List (Directive × Nat) :=
{nest_lines([f"{c}_expected" for c in cn])}

/-- The program. -/
noncomputable def denseProg : Program :=
{nest_lines(cn)}

/-- The sizes of the program's directives. -/
noncomputable def denseSizes : List Nat :=
{nest_lines([f"{c}_sizes" for c in cn])}

theorem denseDecoded_eq : denseDecoded = catAll denseDss := by
  simp only [denseDecoded, denseDss, catAll_cons_cons, catAll_singleton]

theorem denseProg_eq : denseProg = catAll denseProgs := by
  simp only [denseProg, denseProgs, catAll_cons_cons, catAll_singleton]

theorem denseSizes_eq : denseSizes = catAll denseSizeLists := by
  simp only [denseSizes, denseSizeLists, catAll_cons_cons, catAll_singleton]

theorem denseProgs_eq : denseProgs = denseDss.map (List.map Prod.fst) := rfl

theorem denseSizeLists_eq : denseSizeLists = denseDss.map (List.map Prod.snd) := rfl

/-- The code decodes, piece by piece, to `denseDecoded`. -/
theorem denseText_decode :
    decodePieces (catAll denseTextPieces) 0x{text_addr:x} denseSplits = .ok denseDecoded := by
  rw [denseDecoded_eq]
{decode_regroup}  exact
{decode_chain}

/-- The image `load` produces. -/
noncomputable def denseImage : Image where
  exe := {{ startAddr := Int64.ofNat 0x{text_addr:x},
           program := denseDecoded.map fun (d, n) => ⟨d, n⟩ }}
  codeEnd := 0x{text_end:x}
  segments := [{", ".join(seg_term(h) for h in rw_segs)}]
  romSegments := [{", ".join(seg_term(h) for h in ro_segs)}]
  entry := Int64.ofNat 0x{e_entry:x}

end Track4.Dense
"""
w("Program.lean", out)

# --- Load.lean ---
def phdr_lit(h):
    return (f"⟨{h['type']}, {h['flags']}, 0x{h['offset']:x}, 0x{h['vaddr']:x}, "
            f"0x{h['filesz']:x}, 0x{h['memsz']:x}⟩")
def contents_proof(h):
    k, n = piece_range(h["offset"], h["filesz"])
    if h["memsz"] == h["filesz"]:
        return (f"(contents_catAll_of_eq (L := denseFilePieces) (h := {phdr_lit(h)}) {k} {n}\n"
                f"      ((sum_map_take_eq denseFilePieces_lengths {k}).trans rfl)\n"
                f"      ((sum_map_drop_take_eq denseFilePieces_lengths {k} {n}).trans rfl) rfl)")
    return (f"(contents_catAll (L := denseFilePieces) (h := {phdr_lit(h)}) {k} {n}\n"
            f"      ((sum_map_take_eq denseFilePieces_lengths {k}).trans rfl)\n"
            f"      ((sum_map_drop_take_eq denseFilePieces_lengths {k} {n}).trans rfl))")
out = f"""import Track4.Dense.Program

/-!
# `load` loads the ELF `{os.path.basename(elf_path)}` to `denseImage`

Generated by `gen/gen_dense.py`. Do not edit.
-/

namespace Track4.Dense

set_option maxRecDepth 100000

/-- The executable `PT_LOAD` segment. -/
def denseCodePhdr : Phdr := {phdr_lit(code)}

/-- The other `PT_LOAD` segments, in file order. -/
def denseDataPhdrs : List Phdr := [{", ".join(phdr_lit(h) for h in datasegs)}]

theorem denseCode_bytes : denseCodePhdr.bytes denseElf = catAll denseTextPieces := by
  show (denseElf.drop 0x{text_off:x}).take 0x{text_size:x} = _
  rw [denseElf_eq]
  exact drop_take_catAll denseFilePieces {text_k} {text_n} _ _
    ((sum_map_take_eq denseFilePieces_lengths {text_k}).trans rfl)
    ((sum_map_drop_take_eq denseFilePieces_lengths {text_k} {text_n}).trans rfl)

theorem denseSegments :
    (denseDataPhdrs.filter (fun h => h.flags / 2 % 2 = 1)).map (contents denseElf) =
      denseImage.segments := by
  rw [show denseDataPhdrs.filter (fun h => h.flags / 2 % 2 = 1) =
    [{", ".join(phdr_lit(h) for h in rw_segs)}] by decide, denseElf_eq]
  simp only [List.map_cons, List.map_nil{"".join(", " + contents_proof(h) for h in rw_segs)}]
  rfl

theorem denseRomSegments :
    (denseDataPhdrs.filter (fun h => h.flags / 2 % 2 = 0)).map (contents denseElf) =
      denseImage.romSegments := by
  rw [show denseDataPhdrs.filter (fun h => h.flags / 2 % 2 = 0) =
    [{", ".join(phdr_lit(h) for h in ro_segs)}] by decide, denseElf_eq]
  simp only [List.map_cons, List.map_nil{"".join(", " + contents_proof(h) for h in ro_segs)}]
  rfl

/-- **The loader loads the ELF's bytes to `denseImage`.** -/
theorem dense_load : load denseElf denseSplits = .ok denseImage := by
  rw [load_eq_ok (code := denseCodePhdr) (dataSegs := denseDataPhdrs) (prog := denseDecoded)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [denseElf_length]; decide) (by rw [denseElf_length]; decide)
    (by rw [denseCode_bytes]; exact denseText_decode) (by decide),
    denseSegments, denseRomSegments,
    show leNat denseElf 24 8 = 0x{e_entry:x} by decide +kernel]
  rfl

end Track4.Dense
"""
w("Load.lean", out)

# --- Whole.lean ---
progs_closed = f"""theorem denseProgs_closed : ∀ c ∈ denseProgs, Closed c := by
  simp only [denseProgs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨{", ".join(f"chunk{k:03d}_closed" for k in range(nch))}⟩

""" if all_closed else ""
between_chain = "".join(f"chunk{k:03d}_between.append <|\n    " for k in range(nch - 1)) + \
    f"chunk{nch - 1:03d}_between"
out = f"""import Track4.Dense.Program

/-!
# The layout of the whole program

Generated by `gen/gen_dense.py`. Do not edit.
-/

namespace Track4.Dense

open Kraken (Layout WellFormedLayout)

set_option maxRecDepth 100000

theorem denseDss_sizeOk : denseDss.all (·.all SizeOk) = true := by
  simp only [denseDss, List.all_cons, List.all_nil, Bool.and_true,
    {", ".join(f"chunk{k:03d}_sizeOk" for k in range(nch))}]

theorem denseDecoded_sizeOk : denseDecoded.all SizeOk = true := by
  rw [denseDecoded_eq, all_catAll, denseDss_sizeOk]

theorem denseDecoded_fst : denseDecoded.map Prod.fst = denseProg := by
  rw [denseDecoded_eq, map_catAll, denseProg_eq, denseProgs_eq]

theorem denseDecoded_snd : denseDecoded.map Prod.snd = denseSizes := by
  rw [denseDecoded_eq, map_catAll, denseSizes_eq, denseSizeLists_eq]

theorem denseSizes_sum : denseSizes.sum = 0x{text_size:x} := by
  rw [denseSizes_eq, sum_catAll]
  simp only [denseSizeLists, List.map_cons, List.map_nil,
    {", ".join(f"chunk{k:03d}_sizes_sum" for k in range(nch))}]
  rfl

/-- The labels of the program increase strictly. -/
theorem denseProg_between : Between "{label_of(text_addr)}" "{label_of(text_end)}" denseProg :=
  {between_chain}

/-- The layout of the program at 0x{text_addr:x} with the decoded sizes. -/
noncomputable instance denseLayout : WellFormedLayout denseProg :=
  @WellFormedLayout.mk _ _ denseProg (sizedLayout (Int64.ofNat 0x{text_addr:x}) denseProg denseSizes)
    (by rw [size_sizedLayout denseDecoded_fst denseDecoded_snd denseDecoded_sizeOk, denseSizes_sum]
        decide)
    denseProg_between.nodup

{progs_closed}theorem denseProgs_lengths : denseProgs.map List.length = {lit_list([str(len(expected[c])) for c in chunks], 16, "    ")} := by
  simp only [denseProgs, List.map_cons, List.map_nil,
    {", ".join(f"chunk{k:03d}_length" for k in range(nch))}]

theorem denseSizeLists_sums : denseSizeLists.map List.sum = {lit_list([str(hi - lo) for lo, hi in chunks], 16, "    ")} := by
  simp only [denseSizeLists, List.map_cons, List.map_nil,
    {", ".join(f"chunk{k:03d}_sizes_sum" for k in range(nch))}]

/-- The loaded code is the program under `denseLayout`. -/
theorem denseImage_exe : denseImage.exe = denseProg.toExecutable :=
  placed_eq_sized' denseDecoded_fst denseDecoded_snd denseDecoded_sizeOk

end Track4.Dense
"""
w("Whole.lean", out)

# --- Chunks.lean ---
out = f"""import Track4.Dense.Transfer

/-!
# Each chunk as a program of its own

Generated by `gen/gen_dense.py`. Do not edit.

For each chunk `chunkNNN`: `chunkNNN_WF`, the layout the whole program's layout induces on it;
`chunkNNN_start`, its start address; `chunkNNN_addrOf`, the address translation; and
`chunkNNN_eventually`, the transfer of an `Eventually` proof about the chunk to the whole
program. `chunkNNN_layout` is the chunk on its own (its start and its own size list, so that
evaluating a size does not walk the whole program's size list); `chunkNNN_exe` says it places
the chunk exactly as `chunkNNN_WF` does, and `chunkNNN_addrOf'`, `chunkNNN_eventually'` are the
translation and the transfer from it.
-/

namespace Track4.Dense

open Kraken (Layout WellFormedLayout)

set_option maxRecDepth 100000

"""
off = 0
for k, (lo, hi) in enumerate(chunks):
    n = f"chunk{k:03d}"
    nd = len(expected[(lo, hi)])
    off_proof = f"(sum_map_take_eq denseProgs_lengths {k}).trans rfl"
    pre_proof = f"(sum_map_take_eq denseSizeLists_sums {k}).trans rfl"
    ev = ev_ = ""
    if closed[k]:
        hc = "" if all_closed else f" {n}_closed"
        ev = f"""
theorem {n}_eventually {{post : MachineState → Prop}} {{init : MachineState}}
    (h : letI := {n}_WF; Eventually (step1 {n}.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  dense_eventually {k} (by decide) h{hc}
"""
        ev_ = f"""
theorem {n}_eventually' {{post : MachineState → Prop}} {{init : MachineState}}
    (h : letI := {n}_layout; Eventually (step1 {n}.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  {n}_eventually (by rw [{n}_exe]; exact h)
"""
    out += f"""
/-- The layout of `{n}` induced by `denseLayout`. -/
@[instance_reducible]
noncomputable def {n}_WF : WellFormedLayout {n} :=
  dense_chunkWF {k} (by decide)

theorem {n}_off : ((denseProgs.take {k}).map List.length).sum = {off} :=
  {off_proof}

theorem {n}_presize : ((denseSizeLists.take {k}).map List.sum).sum = {lo - text_addr} :=
  {pre_proof}

theorem {n}_start : {n}_WF.start = 0x{lo:x} :=
  (dense_chunk_start {k} (by decide)).trans (by rw [{n}_presize]; decide)

theorem {n}_addrOf (k : Nat) (hk : k ≤ {nd}) :
    (letI := {n}_WF; {n}.toExecutable.addrOf k) = denseProg.toExecutable.addrOf ({off} + k) :=
  (dense_addrOf_chunk {k} (by decide) k
    ({n}_length ▸ hk)).trans
    (by rw [{n}_off])
{ev}
/-- `{n}` on its own: at 0x{lo:x}, with its own sizes. -/
@[instance_reducible]
noncomputable def {n}_layout : WellFormedLayout {n} :=
  @WellFormedLayout.mk _ _ {n} (sizedLayout 0x{lo:x} {n} {n}_sizes)
    (by rw [size_sizedLayout (p := {n}) (sz := {n}_sizes) rfl rfl {n}_sizeOk, {n}_sizes_sum]
        decide) {n}_between.nodup

theorem {n}_exe :
    (letI := {n}_WF; {n}.toExecutable) = (letI := {n}_layout; {n}.toExecutable) :=
  dense_chunk_exe {k} (by decide) _ {n}_start

theorem {n}_addrOf' (k : Nat) (hk : k ≤ {nd}) :
    (letI := {n}_layout; {n}.toExecutable.addrOf k) = denseProg.toExecutable.addrOf ({off} + k) := by
  rw [← {n}_exe]; exact {n}_addrOf k hk
{ev_}"""
    off += nd
out += "\nend Track4.Dense\n"
w("Chunks.lean", out)

w("All.lean", "import Track4.Dense.Load\nimport Track4.Dense.Chunks\n")
print(f"{nch} chunks in {len(groups)} groups, {len(pieces)} file pieces, sha256 {sha}")
