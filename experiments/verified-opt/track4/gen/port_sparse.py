#!/usr/bin/env python3
"""Port a dense-specific Track4 module to the sparse ELF.

Usage (paths relative to proof/, or absolute):
  port_sparse.py [options] Track4/Fn/Breakout.lean [more modules...]

Options:
  --deps           print the dense-specific transitive imports of the given modules in
                   dependency order (the order to port them in) and exit
  --stdout         print the ported module instead of writing proof/Track4/Sp/<same path>
  --force          overwrite an existing Sp file (default: refuse, so hand fixes survive)
  --diff           with an existing Sp file: write nothing, show a diff of the fresh port
                   against it (to see which hand fixes a file carries)
  --quiet          only print warnings and the program-check result
  --mkfix          record the existing Sp file's hand edits against the fresh port as
                   POST_FIXES in gen/port_sparse_post.py (applied after MODEL_FIXES)
  --fn a=b,...     treat dense function a as sparse function b (same role, e.g. a dispatch
                   slot): its entry address, chunk and entry global index map to b's; if the
                   two have the same instruction shapes, every address/index inside maps too
  --no-dispatch    do not apply the default dispatch port: --fn for every dispatch_graph ->
                   dispatch_sparse slot, and the renames of naugraph_check/naugraph_freedyn and
                   naugraph.c's statics names (NaugraphF, naugraphR, NaugraphAt, ...) to the
                   nausparse ones (on by default so that names agree across modules)
  --no-model       do not apply the sparse model layer's renames (MODEL_FIXES: Ctx ->
                   Hex.SparseGraph, Colored -> Sparse.Colored, Search -> Sp.NautyState.Search,
                   Hex.GraphIso.Nauty.<op> -> Track4.Sp.Hx.<op>)
  --rename a=b,... substring rename inside identifiers, and whole-word in comments
                   (e.g. naugraph_check=nausparse_check,naugraphCheck=nausparseCheck)

The port of `Track4/X.lean` is `Track4/Sp/X.lean`:
  * imports: `Track4.Dense.*` -> `Track4.Sparse.*` (generic `Dense.Basic`, `Dense.Layout` stay);
    a dense-specific module (one that transitively imports `Track4.Dense.*`) -> `Track4.Sp.*`;
    generic modules unchanged;
  * `namespace Track4.X` -> `namespace Track4.Sp.X` (with `open` of the generic `Track4.X`
    namespaces, so generic names in them still resolve); `open Track4.Dense` ->
    `open Track4.Sparse`; `open`s and fully qualified names of dense-specific namespaces/decls
    get `Sp.`;
  * identifiers declared in dense-specific modules or the dense L0 with a `dense`/`Dense`
    component are renamed (`denseFoo` -> `sparseFoo`, `dense_foo` -> `sparse_foo`,
    `foo_dense` -> `foo_sparse`); the words dense/Dense in comments become sparse/Sparse;
  * absolute addresses (decimal or hex literals in [0x400000, 0x440000), and label strings
    "Lxxxxxx") are mapped by symbol: the dense symbol containing the address (or ending at
    it) is matched to the sparse symbol of the same name (duplicated names such as `bit`,
    `workperm` are matched through the instruction-aligned disassembly of the shared
    functions); unmapped ones are reported;
  * displacements that change between the ELFs (rel32 of calls/jumps across functions that
    moved by a different amount, RIP-relative data displacements) are mapped by value, from
    the aligned disassembly; values that map ambiguously are reported;
  * `chunkNNN` (and "chunk N" in prose, `*_getElem? N`) via the chunk map; global directive
    indices (`sparseProg.toExecutable.addrOf N`, `addrOf (N + k)`) via the chunk map.

Then every decoded program `def P : Program := [...]` that the file proves equal to a chunk
(`chunkNNN = P`) is compared, directive by directive, with the sparse L0's
`chunkNNN_expected` (Track4/Sparse/CodeNN.lean). Mismatches are reported.
"""
import bisect
import difflib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
T4 = os.path.dirname(HERE)                      # experiments/verified-opt/track4
PROOF = os.path.join(T4, 'proof')
WT = os.path.dirname(os.path.dirname(os.path.dirname(T4)))
ELF = {k: os.path.join(WT, '.lake/verified-opt/track4', k) for k in ('dense', 'sparse')}
CHUNKMAP = os.path.join(T4, 'lead/chunkmap.txt')

ADDR_LO, ADDR_HI = 0x400000, 0x440000

warnings = []


def warn(msg):
    warnings.append(msg)


# --------------------------------------------------------------------------------------
# ELF facts: symbols, disassembly, chunk map
# --------------------------------------------------------------------------------------

def run(cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout


def read_nm(path):
    syms = []
    for line in run(['nm', '-n', '-S', path]).splitlines():
        p = line.split()
        if len(p) == 4:
            syms.append((int(p[0], 16), int(p[1], 16), p[2], p[3]))
        elif len(p) == 3:
            syms.append((int(p[0], 16), 0, p[1], p[2]))
    return syms


INSN = re.compile(r'^\s*([0-9a-f]+):\t(.*)$')
FHDR = re.compile(r'^([0-9a-f]+) <(.+)>:$')


def read_dis(path):
    """name -> list of (addr, text) instructions."""
    fns, cur = {}, None
    for line in run(['objdump', '-d', '--no-show-raw-insn', path]).splitlines():
        m = FHDR.match(line)
        if m:
            cur = fns.setdefault(m.group(2), [])
            continue
        m = INSN.match(line)
        if m and cur is not None:
            cur.append((int(m.group(1), 16), m.group(2)))
    return fns


def s64(x):
    x &= (1 << 64) - 1
    return x - (1 << 64) if x >> 63 else x


HEX = re.compile(r'(?<![0-9a-fA-Fx])(?:0x)?([0-9a-f]+)\b')


def insn_fields(text):
    """(absolute addresses mentioned, rip displacement or None, branch target or None)."""
    mnem, _, ops = text.partition(' ')
    ops = ops.strip()
    abs_, rip, tgt = [], None, None
    m = re.search(r'(-?0x[0-9a-f]+)\(%rip\)', ops)
    if m:
        rip = int(m.group(1), 16)
    m = re.match(r'^([0-9a-f]+) <', ops)
    if m and (mnem.startswith('j') or mnem.startswith('call')):
        tgt = int(m.group(1), 16)
    body = re.sub(r'<[^>]*>', '', ops)
    for h in re.findall(r'(?:\$|\b)(?:0x)?([0-9a-f]{6})\b', body):
        v = int(h, 16)
        if ADDR_LO <= v < ADDR_HI:
            abs_.append(v)
    return mnem, abs_, rip, tgt


class AddrMap:
    def __init__(self, fnmap=None):
        self.fnmap = dict(fnmap or {})      # dense function -> sparse function (by role)
        self.fn_aligned = set()
        self.dsyms = [s for s in read_nm(ELF['dense']) if s[1] > 0]
        self.ssyms = [s for s in read_nm(ELF['sparse']) if s[1] > 0]
        self.dstarts = [s[0] for s in self.dsyms]
        ddis, sdis = read_dis(ELF['dense']), read_dis(ELF['sparse'])
        # instruction-aligned pairs from functions present in both with equal length
        self.addr_pairs = {}      # dense abs -> set of sparse abs
        self.disp = {}            # dense displacement -> set of sparse displacements
        self.shared = []
        for name, dins in ddis.items():
            sins = sdis.get(self.fnmap.get(name, name))
            if not sins or len(sins) != len(dins) or name in ('main',):
                continue
            ok = all(a[1].split()[0] == b[1].split()[0] for a, b in zip(dins, sins))
            if not ok:
                continue
            if name in self.fnmap:
                self.fn_aligned.add(name)
            self.shared.append(name)
            for i, ((da, dt), (sa, st)) in enumerate(zip(dins, sins)):
                dm, dabs, drip, dtg = insn_fields(dt)
                sm, sabs, srip, stg = insn_fields(st)
                if len(dabs) == len(sabs):
                    for x, y in zip(dabs, sabs):
                        self.addr_pairs.setdefault(x, set()).add(y)
                dnext = dins[i + 1][0] if i + 1 < len(dins) else None
                snext = sins[i + 1][0] if i + 1 < len(sins) else None
                if drip is not None and srip is not None and drip != srip:
                    self.disp.setdefault(drip, set()).add(srip)
                if dtg is not None and stg is not None and dnext and snext:
                    dd, sd = dtg - dnext, stg - snext
                    if dd != sd:
                        self.disp.setdefault(dd, set()).add(sd)
        # dense symbol index -> sparse symbol
        self.symmap = {}
        byname = {}
        for s in self.ssyms:
            byname.setdefault(s[3], []).append(s)
        dcount = {}
        for s in self.dsyms:
            dcount[s[3]] = dcount.get(s[3], 0) + 1
        for i, s in enumerate(self.dsyms):
            if s[3] in self.fnmap:
                c = byname.get(self.fnmap[s[3]], [])
                if len(c) == 1:
                    self.symmap[i] = c[0]
                else:
                    warn(f'--fn {s[3]}={self.fnmap[s[3]]}: no unique sparse symbol')
                continue
            cands = byname.get(s[3], [])
            if len(cands) == 1 and dcount[s[3]] == 1:
                self.symmap[i] = cands[0]
                continue
            # duplicates: decide from the aligned disassembly
            got = set()
            for x, ys in self.addr_pairs.items():
                if s[0] <= x < s[0] + s[1]:
                    for y in ys:
                        for c in cands:
                            if c[0] <= y < c[0] + c[1] and y - c[0] == x - s[0]:
                                got.add(c)
            if len(got) == 1:
                self.symmap[i] = got.pop()

    def sym_index(self, x):
        i = bisect.bisect_right(self.dstarts, x) - 1
        # prefer a symbol containing x; else one ending exactly at x
        for j in (i, i - 1):
            if 0 <= j < len(self.dsyms):
                s = self.dsyms[j]
                if s[0] <= x < s[0] + s[1]:
                    return j, False
        for j in (i, i - 1):
            if 0 <= j < len(self.dsyms):
                s = self.dsyms[j]
                if x == s[0] + s[1]:
                    return j, True
        return None, False

    def map(self, x):
        """sparse address for dense address x, or None."""
        if x == ADDR_LO:
            return x          # the image base (also 4 MiB as a size): the same in both
        if x in self.addr_pairs and len(self.addr_pairs[x]) == 1:
            pair = next(iter(self.addr_pairs[x]))
        else:
            pair = None
        j, _ = self.sym_index(x)
        if j is None or j not in self.symmap:
            # padding between text symbols: use the shift of the next symbol if both agree
            i = bisect.bisect_right(self.dstarts, x)
            if 0 < i < len(self.dsyms) and (i - 1) in self.symmap and i in self.symmap:
                a, b = self.dsyms[i - 1], self.dsyms[i]
                da = self.symmap[i - 1][0] - a[0]
                db = self.symmap[i][0] - b[0]
                if da == db and a[0] + a[1] <= x < b[0]:
                    return x + da
            return pair
        d, s = self.dsyms[j], self.symmap[j]
        if d[3] in self.fnmap and d[3] not in self.fn_aligned and x != d[0]:
            warn(f'address 0x{x:x} inside {d[3]}, whose --fn counterpart {s[3]} has different '
                 f'code: only its entry maps')
            return None
        y = s[0] + (x - d[0])
        if pair is not None and pair != y:
            warn(f'address 0x{x:x}: symbol map gives 0x{y:x}, disassembly gives 0x{pair:x}')
        if d[1] != s[1] and x - d[0] >= min(d[1], s[1]):
            warn(f'address 0x{x:x}: symbol {d[3]} has a different size in sparse')
        return y

    def symname(self, x):
        j, end = self.sym_index(x)
        if j is None:
            return '?'
        s = self.dsyms[j]
        return f'{s[3]}+0x{x - s[0]:x}' + (' (end)' if end else '')


def read_segments(which):
    """[(kind, vaddr, expr, [(piece, vaddr, length)], replicate or None)] of an L0 image."""
    base = 'Dense' if which == 'dense' else 'Sparse'
    d = os.path.join(PROOF, 'Track4', base)
    lens = {}
    for f in os.listdir(d):
        if f.startswith('Pieces'):
            for m in re.finditer(r'(\w+Piece_[0-9a-f]+)_length : \w+\.length = (\d+)',
                                 open(os.path.join(d, f)).read()):
                lens[m.group(1)] = int(m.group(2))
    src = open(os.path.join(d, 'Program.lean')).read()
    out = []
    for kind in ('segments', 'romSegments'):
        m = re.search(r'^\s*%s := \[(.*)\]\s*$' % kind, src, re.M)
        for t in re.finditer(r'\((0x[0-9a-f]+), ((?:[^()]|\([^()]*\))*)\)', m.group(1)):
            va, expr = int(t.group(1), 16), t.group(2)
            pieces, a = [], va
            for pm in re.finditer(r'\w+Piece_[0-9a-f]+', expr):
                pieces.append((pm.group(0), a, lens[pm.group(0)]))
                a += lens[pm.group(0)]
            rep = re.search(r'List\.replicate (0x[0-9a-f]+|\d+) 0', expr)
            out.append((kind, va, expr, pieces, rep.group(1) if rep else None))
    return out


def read_chunks(which):
    """chunk index -> (lo, hi, [functions], global start, ndirs), from the L0 files."""
    base = 'Dense' if which == 'dense' else 'Sparse'
    d = os.path.join(PROOF, 'Track4', base)
    out = {}
    for f in sorted(os.listdir(d)):
        if f.startswith('Code'):
            src = open(os.path.join(d, f)).read()
            for m in re.finditer(r'^/-! ## chunk(\d{3}): \[(0x[0-9a-f]+), (0x[0-9a-f]+)\) (.*?) -/', src,
                                 re.M):
                c = int(m.group(1))
                ln = re.search(r'theorem chunk%03d_length : chunk%03d\.length = (\d+)' % (c, c), src)
                out[c] = [int(m.group(2), 16), int(m.group(3), 16), m.group(4).split(), None,
                          int(ln.group(1)) if ln else None]
    src = open(os.path.join(d, 'Chunks.lean')).read()
    for m in re.finditer(r'theorem chunk(\d{3})_off : .* = (\d+) :=', src):
        if int(m.group(1)) in out:
            out[int(m.group(1))][3] = int(m.group(2))
    return out


def read_chunkmap():
    """dense chunk -> sparse chunk; list of (dense gstart, ndirs, sparse gstart, chunk)."""
    cm, gl = {}, []
    for line in open(CHUNKMAP):
        if line.startswith('#') or '|' not in line:
            continue
        left, right = line.split('|')
        l, r = left.split(), right.split()
        if not r or r[0] == '-':
            continue
        sc, nd, sg = int(l[0]), int(l[4]), int(l[5])
        dc, dg = int(r[0]), int(r[1])
        match = r[2].startswith('yes')
        cm[dc] = sc
        dn = int(re.search(r'\((\d+)\)', r[2]).group(1))
        gl.append((dg, dn, sg, nd, dc, match))
    return cm, gl


# --------------------------------------------------------------------------------------
# Lean module inventory
# --------------------------------------------------------------------------------------

def mod_of(path):
    rel = os.path.relpath(os.path.abspath(path), PROOF)
    return rel[:-5].replace('/', '.')


def path_of(mod):
    return os.path.join(PROOF, mod.replace('.', '/') + '.lean')


def imports(mod):
    p = path_of(mod)
    if not os.path.exists(p):
        return []
    return [l.split()[1] for l in open(p) if l.startswith('import ')]


_dep = {}


def dense_specific(mod):
    if mod in _dep:
        return _dep[mod]
    _dep[mod] = False
    r = mod.startswith('Track4.Dense.') or any(
        dense_specific(i) for i in imports(mod)
        if i.startswith('Track4.') and not i.startswith('Track4.Sparse')
        and not i.startswith('Track4.Sp.'))
    if not r and os.path.exists(path_of(mod)) and not mod.startswith('Track4.Dense.') \
            and has_addresses(open(path_of(mod)).read()):
        r = True            # holds dense addresses itself (labels or address literals in code)
    if mod in ('Track4.Dense.Basic', 'Track4.Dense.Layout'):
        r = False           # generic helpers (the sparse L0 imports them itself)
    _dep[mod] = r
    return r


def has_addresses(src):
    if re.search(r'"L4[0-9a-f]{5}"', src):
        return True
    for kind, seg in segments(src):
        if kind == 'code':
            for t in re.findall(r'(?<![\w.])(0x[0-9a-fA-F]+|\d+)(?![\w.])', seg):
                if ADDR_LO < int(t, 0) < ADDR_HI:
                    return True
    return False


DECL = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*'
    r'(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom|'
    r'irreducible_def)\s+([^\s:({\[]+)')


def scope_event(s, stack):
    """Track `namespace`/`section`/`end` on a stripped line; stack of (kind, name)."""
    m = re.match(r'^namespace\s+(\S+)\s*$', s)
    if m:
        stack.append(('ns', m.group(1)))
        return 'namespace'
    m = re.match(r'^(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$', s)
    if m:
        stack.append(('sec', m.group(1) or ''))
        return 'section'
    m = re.match(r'^end(?:\s+(\S+))?\s*$', s)
    if m and stack:
        stack.pop()
        return 'end'
    return None


def scan_decls(mod):
    """(full decl names, namespaces) declared by a module."""
    names, nss, stack = set(), set(), []
    for line in open(path_of(mod)):
        s = line.strip()
        ev = scope_event(s, stack)
        if ev == 'namespace':
            ns = '.'.join(x for k, x in stack if k == 'ns')
            parts = ns.split('.')
            for k in range(1, len(parts) + 1):
                nss.add('.'.join(parts[:k]))
            continue
        if ev:
            continue
        m = DECL.match(s)
        if m:
            nm = m.group(1)
            if nm.startswith('_root_.'):
                full = nm[7:]
            else:
                full = '.'.join([x for k, x in stack if k == 'ns'] + [nm])
            names.add(full)
            parts = full.split('.')
            for k in range(1, len(parts)):
                nss.add('.'.join(parts[:k]))
    return names, nss


class Inventory:
    def __init__(self):
        self.dnames, self.dns, self.gnames, self.gns = set(), set(), set(), set()
        self.mod_ns = {}
        self.sections = set()
        for root, _, fs in os.walk(os.path.join(PROOF, 'Track4')):
            for f in fs:
                if not f.endswith('.lean'):
                    continue
                mod = mod_of(os.path.join(root, f))
                if mod.startswith(('Track4.Sp.', 'Track4.Sparse.')):
                    continue
                names, nss = scan_decls(mod)
                self.mod_ns[mod] = nss
                self.sections |= set(re.findall(r'^section\s+(\S+)', open(path_of(mod)).read(),
                                                re.M))
                if dense_specific(mod):
                    self.dnames |= names
                    self.dns |= nss
                else:
                    self.gnames |= names
                    self.gns |= nss
        self.dshort = {n.split('.')[-1] for n in self.dnames}
        self.gshort = {n.split('.')[-1] for n in self.gnames}

    def generic_ns_in_scope(self, mod):
        """namespaces declared by the generic Track4 modules that `mod` imports transitively."""
        seen, out, todo = set(), set(), list(imports(mod))
        while todo:
            m = todo.pop()
            if m in seen or not m.startswith('Track4.'):
                continue
            seen.add(m)
            if not dense_specific(m):
                out |= self.mod_ns.get(m, set())
            todo += imports(m)
        return out

    def classify(self, q):
        """'d' if q (or its longest known prefix) is dense-specific, 'g' generic, None."""
        parts = q.split('.')
        for k in range(len(parts), 0, -1):
            p = '.'.join(parts[:k])
            if p in self.dnames:
                return 'd'
            if p in self.gnames:
                return 'g'
            ind, ing = p in self.dns, p in self.gns
            if ind and not ing:
                return 'd'
            if ing and not ind:
                return 'g'
            if ind and ing:
                return 'both'
        return None


# --------------------------------------------------------------------------------------
# Lexing: code / comment / string segments
# --------------------------------------------------------------------------------------

def segments(src):
    out, i, n = [], 0, len(src)
    buf, kind = [], 'code'

    def flush(k):
        nonlocal buf
        if buf:
            out.append((k, ''.join(buf)))
            buf = []
    while i < n:
        if src.startswith('--', i):
            flush('code')
            j = src.find('\n', i)
            j = n if j < 0 else j
            out.append(('comment', src[i:j]))
            i = j
        elif src.startswith('/-', i):
            flush('code')
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith('/-', j):
                    depth += 1
                    j += 2
                elif src.startswith('-/', j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            out.append(('comment', src[i:j]))
            i = j
        elif src[i] == '"' and not (i > 0 and src[i - 1] == "'"):
            flush('code')
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append(('string', src[i:j + 1]))
            i = j + 1
        else:
            buf.append(src[i])
            i += 1
    flush('code')
    return out


# --------------------------------------------------------------------------------------
# The port
# --------------------------------------------------------------------------------------

class Porter:
    def __init__(self, fnmap=None, renames=None):
        self.am = AddrMap(fnmap)
        self.cm, self.gl = read_chunkmap()
        self.renames = list(renames or [])
        dch, sch = read_chunks('dense'), read_chunks('sparse')
        for a, b in (fnmap or {}).items():
            dc = [c for c, v in dch.items() if v[2] == [a]]
            sc = [c for c, v in sch.items() if v[2] == [b]]
            if len(dc) != 1 or len(sc) != 1:
                warn(f'--fn {a}={b}: not one chunk each')
                continue
            dv, sv = dch[dc[0]], sch[sc[0]]
            self.cm[dc[0]] = sc[0]
            same = a in self.am.fn_aligned and dv[4] == sv[4]
            self.gl.append((dv[3], dv[4] if same else 1, sv[3], sv[4], dc[0], True))
        self.inv = Inventory()
        self.counts = {}
        self.unknown_dense = set()
        self.dseg, self.sseg = read_segments('dense'), read_segments('sparse')
        self.l0_helpers = set()
        for m in ('Track4.Dense.Basic', 'Track4.Dense.Layout'):
            # top-level names only (`Track4.Dense.Between.nodup` is reached through `Between`)
            self.l0_helpers |= {n[len('Track4.Dense.'):].split('.')[0] for n in scan_decls(m)[0]
                                if n.startswith('Track4.Dense.')}
        self.cur_src = ''
        self.piece = {}             # dense piece -> sparse piece
        self.piece_addr = {}        # piece -> (vaddr, length), both ELFs
        self.seg_text = []          # (dense text, sparse text) to substitute verbatim
        if [x[0] for x in self.dseg] != [x[0] for x in self.sseg] or \
                [len(x[3]) for x in self.dseg] != [len(x[3]) for x in self.sseg]:
            warn('segment structure differs between the L0 images; pieces not mapped')
        else:
            for a, b in zip(self.dseg, self.sseg):
                for (dp, da, dl), (sp, sa, sl) in zip(a[3], b[3]):
                    self.piece[dp] = sp
                    self.piece_addr[dp] = (da, dl)
                    self.piece_addr[sp] = (sa, sl)
                if a[4] and b[4]:
                    self.seg_text.append((f'List.replicate {a[4]} ', f'List.replicate {b[4]} '))
                    if a[3] and b[3]:
                        dl = sum(x[2] for x in a[3]) + int(a[4], 0)
                        sl = sum(x[2] for x in b[3]) + int(b[4], 0)
                        self.seg_text.append((f'0x{dl:x}', f'0x{sl:x}'))

    def bump(self, k, n=1):
        self.counts[k] = self.counts.get(k, 0) + n

    # --- numbers -------------------------------------------------------------------
    def map_addr_str(self, tok, val, ctx):
        y = self.am.map(val)
        if y is None:
            warn(f'unmapped address {tok} ({self.am.symname(val)}) in: {ctx.strip()[:100]}')
            return self.unmapped_mark + tok
        if y != val:
            self.bump('address')
        if tok.startswith('0x'):
            h = f'{y:x}'
            if tok[2:].isupper():
                h = h.upper()
            return '0x' + h.rjust(len(tok) - 2, '0')
        return str(y)

    def map_disp(self, v, ctx):
        ys = self.am.disp.get(v)
        if not ys:
            return None
        if len(ys) > 1:
            warn(f'displacement {v} maps ambiguously to {sorted(ys)} in: {ctx.strip()[:100]}')
            return None
        self.bump('displacement')
        return next(iter(ys))

    def map_global(self, k, ctx):
        for dg, dn, sg, sn, dc, match in self.gl:
            if dg <= k < dg + dn or (k == dg + dn and not match):
                if not match:
                    warn(f'global index {k} is in dense chunk {dc}, whose directives differ')
                if k - dg >= sn:
                    warn(f'global index {k} past sparse chunk end')
                if sg + (k - dg) != k:
                    self.bump('global index')
                return sg + (k - dg)
        warn(f'global index {k} not in the chunk map: {ctx.strip()[:100]}')
        return k

    def map_chunk(self, c, ctx):
        if c not in self.cm:
            warn(f'chunk {c} has no sparse counterpart: {ctx.strip()[:100]}')
            return c
        if self.cm[c] != c:
            self.bump('chunk')
        return self.cm[c]

    unmapped_mark = ''

    def numbers(self, text, line_of, prose=False, code=False):
        self.unmapped_mark = '/- port: unmapped dense address -/ ' if code else ''
        # global directive indices first (they are small numbers and context-dependent)
        def g1(m):
            return m.group(1) + '\x00' + str(self.map_global(int(m.group(2)),
                                                            line_of(m.start()))) + '\x00'
        text = re.sub(r'(sparseProg\.toExecutable\.addrOf\s+\(?\s*)(\d+)', g1, text)
        text = re.sub(r'(sparseImage\.exe\.addrOf\s+\(?\s*)(\d+)', g1, text)
        text = re.sub(r'(sparseProg\[\s*)(\d+)', g1, text)
        # chunk numbers
        text = re.sub(r'(?<![A-Za-z0-9])chunk(\d{3})',
                      lambda m: 'chunk%03d' % self.map_chunk(int(m.group(1)), line_of(m.start())),
                      text)
        text = re.sub(r'(_getElem\?\s+)(\d+)',
                      lambda m: m.group(1) + '\x00' + str(self.map_chunk(
                          int(m.group(2)), line_of(m.start()))) + '\x00', text)
        if prose:
            text = re.sub(r'(\bchunks? )(\d{1,3})\b',
                          lambda m: m.group(1) + '\x00' + str(self.map_chunk(
                              int(m.group(2)), line_of(m.start()))) + '\x00', text)
        # hex addresses
        def hx(m):
            v = int(m.group(0), 16)
            if ADDR_LO <= v < ADDR_HI:
                return self.map_addr_str(m.group(0), v, line_of(m.start()))
            return m.group(0)
        text = re.sub(r'(?<!\w)0x[0-9a-fA-F]+(?!\w)', hx, text)
        # decimal: addresses, then displacements (optionally negative)

        def dec_wrap(m):
            sign, digits = m.group(1), m.group(2)
            v = int(digits)
            if not sign and ADDR_LO <= v < ADDR_HI:
                return self.map_addr_str(digits, v, line_of(m.start()))
            sv = -v if sign else v
            if abs(sv) >= 64:
                y = self.map_disp(sv, line_of(m.start()))
                if y is not None:
                    if sign and y >= 0:
                        warn(f'displacement {sv} -> {y} changes sign; check: '
                             f'{line_of(m.start()).strip()[:80]}')
                        return '-' + str(-y) if y < 0 else str(y)
                    return ('-' + str(-y)) if sign else str(y)
            return m.group(0)
        text = re.sub(r'(?<![\w.#\x00])(-?)(\d+)(?![\w.\x00])', dec_wrap, text)
        return text.replace('\x00', '')

    def pieces(self, text):
        """rom/data pieces: names, offsets into them (`P.drop off`), replicate lengths."""
        offmap = {}

        def drop(m):
            p, off = m.group(1), m.group(3)
            if p not in self.piece:
                warn(f'piece {p} not mapped')
                return m.group(0)
            da, dl = self.piece_addr[p]
            v = int(off, 0)
            y = self.am.map(da + v)
            if y is None:
                warn(f'offset {off} into {p} (0x{da + v:x}, {self.am.symname(da + v)}) unmapped')
                return m.group(0)
            for sp, (sa, sl) in self.piece_addr.items():
                if sp.startswith('sparse') and sa <= y < sa + sl:
                    break
            else:
                warn(f'0x{y:x} is in no sparse piece')
                return m.group(0)
            no = y - sa
            nos = f'0x{no:x}' if off.startswith('0x') else str(no)
            if sp != self.piece[p]:
                warn(f'{p}.drop {off}: lands in {sp}, not {self.piece[p]}; check the proof')
            if off in offmap and offmap[off] != nos:
                warn(f'piece offset {off} maps to both {offmap[off]} and {nos}')
            offmap[off] = nos
            self.bump('piece offset')
            return f'{sp}.drop {m.group(2)}{nos}'
        text = re.sub(r'(densePiece_[0-9a-f]+)\.drop (\(?)(0x[0-9a-f]+|\d+)', drop, text)
        # the same offset literal elsewhere in the file (e.g. `off + 8 * i < P.length`)
        for off, nos in offmap.items():
            if off.startswith('0x') and off != nos:
                n0 = len(re.findall(r'(?<![\w])%s(?![\w])' % off, text))
                text = re.sub(r'(?<![\w])%s(?![\w])' % off, nos, text)
                if n0:
                    warn(f'piece offset {off} -> {nos} replaced at {n0} places; check them')
        for a, b in self.seg_text:
            if a in text:
                self.bump('segment text', text.count(a))
                text = text.replace(a, b)

        def pname(m):
            p = m.group(1)
            if p in self.piece:
                self.bump('piece')
                return self.piece[p] + (m.group(2) or '')
            warn(f'piece {p} not in the image segments; kept')
            return m.group(0)
        return re.sub(r'(densePiece_[0-9a-f]+)(_length)?(?![0-9a-f])', pname, text)

    # --- names ---------------------------------------------------------------------
    def apply_renames(self, tok):
        for a, b in self.renames:
            if a in tok:
                self.bump('--rename')
                tok = tok.replace(a, b)
        return tok

    def rename_dense_ident(self, tok):
        """rename dense components of an identifier token (possibly qualified)."""
        orig = tok
        tok = self.apply_renames(tok)
        if 'dense' not in tok and 'Dense' not in tok:
            return tok
        oparts = orig.split('.')
        if tok.startswith('Track4.Dense.') or tok == 'Track4.Dense':
            return 'Track4.Sparse' + tok[len('Track4.Dense'):]
        parts = tok.split('.')
        if len(oparts) != len(parts):
            oparts = parts
        out = []
        for p, op in zip(parts, oparts):
            base = p.rstrip("'?!")
            obase = op.rstrip("'?!")
            if re.search(r'(?<![A-Za-z0-9])dense(?![a-z0-9])|Dense(?![a-z0-9])', base) and \
                    (obase in self.inv.dshort or op in self.inv.dshort):
                p = re.sub(r'(?<![A-Za-z0-9])dense(?![a-z0-9])', 'sparse', p)
                p = re.sub(r'Dense(?![a-z0-9])', 'Sparse', p)
                self.bump('dense name')
            elif re.search(r'(?<![A-Za-z0-9])dense(?![a-z0-9])|Dense(?![a-z0-9])', base) \
                    and base not in self.inv.sections:
                self.unknown_dense.add(p)
            out.append(p)
        return '.'.join(out)

    def qualify(self, tok):
        if tok.startswith('Track4.') and not tok.startswith(('Track4.Sparse', 'Track4.Sp.')):
            if os.path.exists(path_of(tok)):          # a module name
                if tok.startswith('Track4.Dense.'):
                    return 'Track4.Sparse.' + tok[len('Track4.Dense.'):]
                return 'Track4.Sp.' + tok[len('Track4.'):] if dense_specific(tok) else tok
            c = self.inv.classify(tok)
            if c == 'd':
                self.bump('qualified name')
                return 'Track4.Sp.' + tok[len('Track4.'):]
            if c in (None, 'both'):
                warn(f'qualified name {tok}: cannot tell whether it is dense-specific; kept')
        return tok

    def code(self, text):
        ident = re.compile(r"(?<![\w.'])([A-Za-z_][\w']*(?:\.[A-Za-z_][\w'?!]*)*[?!]?)")

        def f(m):
            t = m.group(1)
            if t.startswith('Track4.') and not t.startswith(('Track4.Dense', 'Track4.Sp.')):
                q = self.qualify(t)
                return q[:len('Track4.Sp.')] + self.rename_dense_ident(q[len('Track4.Sp.'):]) \
                    if q != t else 'Track4.' + self.rename_dense_ident(t[len('Track4.'):])
            return self.rename_dense_ident(t)
        return ident.sub(f, text)

    def comment(self, text):
        text = re.sub(r'`([^`\n]+)`', lambda m: '`' + self.code(m.group(1)) + '`', text)
        for a, b in self.renames:
            text = re.sub(r'(?<![\w])%s(?![\w])' % re.escape(a), b, text)
        return re.sub(r'\bdense\b', 'sparse', re.sub(r'\bDense\b', 'Sparse', text))

    # --- line-level directives -----------------------------------------------------
    def open_targets(self, ns):
        """namespaces to open in the Sp module for dense `open ns`."""
        if ns == 'Track4.Dense':
            # Track4.Dense also holds the generic L0 helpers (Dense.Basic, Dense.Layout), which
            # the sparse L0 imports. Open only those the module uses, by name: opening all of
            # Track4.Dense makes chunkNNN ambiguous wherever the dense L0 is also imported
            # (e.g. through Track4.Lib.SparseDispatch).
            used = sorted(n for n in self.l0_helpers if re.search(
                r'(?<![\w.])%s(?![\w])' % re.escape(n), self.cur_src))
            return ['Track4.Sparse'] + ([f'Track4.Dense ({" ".join(used)})'] if used else [])
        if not ns.startswith('Track4.') or ns.startswith(('Track4.Sp.', 'Track4.Sparse')):
            return [ns]
        ind, ing = ns in self.inv.dns, ns in self.inv.gns
        if ind and ing:
            return [ns, 'Track4.Sp.' + ns[7:]]
        if ind:
            return ['Track4.Sp.' + ns[7:]]
        if not ing:
            warn(f'open {ns}: unknown namespace; kept')
        return [ns]

    def port_open(self, line):
        m = re.match(r'^(\s*open\s+)(.*?)(\s+in)?\s*$', line)
        if not m:
            return line
        head, body, tail = m.group(1), m.group(2), m.group(3) or ''
        if '(' in body or 'hiding' in body or 'renaming' in body:
            m2 = re.match(r'^(\S+)\s*\((.*)\)\s*$', body)
            if m2 and m2.group(1).startswith('Track4'):
                ns, names = m2.group(1), m2.group(2).split()
                if ns == 'Track4.Dense':
                    return f'{head}Track4.Sparse ({" ".join(names)}){tail}\n'
                d = [x for x in names if self.inv.classify(ns + '.' + x) == 'd']
                g = [x for x in names if x not in d]
                parts = []
                if g:
                    parts.append(f'{head}{ns} ({" ".join(g)}){tail}')
                if d:
                    d = [self.rename_dense_ident(x) for x in d]
                    parts.append(f'{head}Track4.Sp.{ns[7:] if ns != "Track4" else ""}'
                                 .rstrip('.') + f' ({" ".join(d)}){tail}')
                self.bump('open')
                return '\n'.join(parts) + '\n'
            return line
        outs = []
        for ns in body.split():
            outs += self.open_targets(ns)
        plain = [o for o in outs if '(' not in o]
        expl = [o for o in outs if '(' in o]
        new = ''.join(f'{head}{o}{tail}\n' for o in ([" ".join(plain)] if plain else []) + expl)
        if new != line:
            self.bump('open')
        return new

    def port(self, src_path):
        mod = mod_of(src_path)
        src = open(src_path).read()
        self.cur_src = src
        lines = src.split('\n')
        out, stack = [], []
        gns_scope = self.inv.generic_ns_in_scope(mod)
        # pass 1: line directives (imports, namespace, end, open)
        for line in lines:
            s = line.strip()
            m = re.match(r'^import\s+(\S+)\s*$', s)
            if m:
                i = m.group(1)
                if i.startswith('Track4.Dense.') and dense_specific(i):
                    i = 'Track4.Sparse.' + i[len('Track4.Dense.'):]
                    if not os.path.exists(path_of(i)):
                        warn(f'import {i} does not exist')
                elif i.startswith('Track4.') and dense_specific(i):
                    i = 'Track4.Sp.' + i[len('Track4.'):]
                out.append(f'import {i}')
                continue
            m = re.match(r'^(\s*)namespace\s+(\S+)\s*$', line)
            ev = scope_event(s, stack)
            if ev == 'namespace':
                ns = m.group(2)
                nsl = [x for k, x in stack if k == 'ns']
                full = '.'.join(nsl)
                if len(nsl) == 1 and ns.startswith('Track4') and \
                        (ns == 'Track4' or ns.startswith('Track4.')):
                    out.append(f'{m.group(1)}namespace Track4.Sp{ns[len("Track4"):]}')
                else:
                    out.append(f'{m.group(1)}namespace {self.apply_renames(ns)}')
                if full.startswith('Track4'):
                    parts = full.split('.')
                    k0 = max(2, len(parts) - ns.count('.'))
                    opens = ['.'.join(parts[:k]) for k in range(k0, len(parts) + 1)]
                    opens = [o for o in opens if o in gns_scope]
                    if opens:
                        out.append(f'{m.group(1)}open {" ".join(opens)}')
                continue
            if ev == 'end':
                m = re.match(r'^(\s*)end\s+(Track4\S*)\s*$', line)
                if m and not any(k == 'ns' for k, _ in stack):
                    out.append(f'{m.group(1)}end Track4.Sp{m.group(2)[len("Track4"):]}')
                else:
                    m2 = re.match(r'^(\s*)end\s+(\S+)\s*$', line)
                    out.append(f'{m2.group(1)}end {self.apply_renames(m2.group(2))}' if m2
                               else line)
                continue
            if ev:
                out.append(line)
                continue
            if re.match(r'^\s*open\s', line):
                out.append(self.port_open(line + '\n').rstrip('\n'))
                continue
            out.append(line)
        text = '\n'.join(out)
        text = self.pieces(text)
        # pass 2: segments
        segs = segments(text)
        res = []
        pos = 0
        for kind, seg in segs:
            def line_of(off, seg=seg):
                a = seg.rfind('\n', 0, off) + 1
                b = seg.find('\n', off)
                return seg[a:b if b >= 0 else len(seg)]
            if kind == 'code':
                # skip import/open/namespace lines for identifier rewriting
                parts = re.split(r'(^\s*(?:import|open|namespace|end)\b[^\n]*$)', seg,
                                 flags=re.M)
                buf = []
                for k, p in enumerate(parts):
                    if k % 2 == 1:
                        buf.append(p)
                    else:
                        buf.append(self.code(p))
                seg = ''.join(buf)
                seg = self.numbers(seg, lambda o, s=seg: line_of(o, s), code=True)
            elif kind == 'comment':
                seg = self.comment(seg)
                seg = self.numbers(seg, lambda o, s=seg: line_of(o, s), prose=True)
            else:
                def lab(m):
                    v = int(m.group(1), 16)
                    y = self.am.map(v)
                    if y is None:
                        warn(f'unmapped label {m.group(0)}')
                        return m.group(0)
                    if y != v:
                        self.bump('label')
                    return f'"L{y:x}"'
                seg = re.sub(r'^"L([0-9a-f]{6})"$', lab, seg)
            res.append(seg)
            pos += len(seg)
        return ''.join(res)


# --------------------------------------------------------------------------------------
# Program check against the sparse L0
# --------------------------------------------------------------------------------------

def sparse_expected(chunk):
    d = os.path.join(PROOF, 'Track4/Sparse')
    for f in sorted(os.listdir(d)):
        if not f.startswith('Code'):
            continue
        src = open(os.path.join(d, f)).read()
        m = re.search(r'def chunk%03d_expected : List \(Directive × Nat\) := \[\n(.*?)\]\n' % chunk,
                      src, re.S)
        if m:
            out = []
            for l in m.group(1).split('\n'):
                l = l.strip().rstrip(',')
                if not l:
                    continue
                m2 = re.match(r'^\((.*), (\d+)\)$', l)
                out.append(m2.group(1) if m2 else l)
            return out
    return None


def norm_directive(l):
    l = l.strip()
    if l.startswith('(') and l.endswith(')'):
        depth = 0
        for i, ch in enumerate(l):
            depth += ch == '('
            depth -= ch == ')'
            if depth == 0 and i < len(l) - 1:
                break
        else:
            l = l[1:-1]
    # implicit-width spelling of movsx/movzx: both elaborate to the same term
    return re.sub(r'@Operation\.(mov[sz]x) \(Width\.W\d+\) \(Width\.W\d+\)', r'Operation.\1', l)


def check_programs(text):
    results = []
    for m in re.finditer(r'\bchunk(\d{3})\s*=\s*([A-Za-z_][\w.]*)', text):
        c, name = int(m.group(1)), m.group(2).split('.')[-1]
        pat = r'def %s : Program := \[\n?(.*?)\]\n' % re.escape(name)
        dm = re.search(pat, text, re.S)
        if not dm:
            roots = [r for r, _, _ in os.walk(os.path.join(PROOF, 'Track4/Sp'))] + [
                r for r, _, _ in os.walk(os.path.join(PROOF, 'Track4'))
                if '/Dense' not in r and '/Sp' not in r]
            for root in roots:
                fs = [f for f in os.listdir(root) if f.endswith('.lean')] \
                    if os.path.isdir(root) else []
                for f in fs:
                    if True:
                        dm = re.search(pat, open(os.path.join(root, f)).read(), re.S)
                        if dm:
                            break
                if dm:
                    break
        if not dm:
            continue
        mine = []
        for l in dm.group(1).split('\n'):
            l = l.strip()
            if l.endswith(','):
                l = l[:-1]
            if l.endswith(']'):
                l = l[:-1]
            if l:
                mine.append(norm_directive(l))
        exp = sparse_expected(c)
        exp = exp and [norm_directive(x) for x in exp]
        if exp is None:
            results.append((c, name, 'no sparse chunk_expected found'))
            continue
        if mine == exp:
            results.append((c, name, f'OK ({len(mine)} directives)'))
        else:
            diff = list(difflib.unified_diff(exp, mine, 'sparse L0', 'ported', lineterm='', n=0))
            results.append((c, name, 'MISMATCH\n' + '\n'.join(diff[:20])))
    seen, uniq = set(), []
    for r in results:
        if r[:2] not in seen:
            seen.add(r[:2])
            uniq.append(r)
    return uniq


# --------------------------------------------------------------------------------------

# The dispatch-table slots: dense `dispatch_graph` -> sparse `dispatch_sparse` (from the .data
# contents; refine and refine1 both hold refine_sg; init is NULL in dense, init_sg in sparse).
DISPATCH = {'isautom': 'isautom_sg', 'testcanlab': 'testcanlab_sg', 'updatecan': 'updatecan_sg',
            'refine': 'refine_sg', 'refine1': 'refine_sg', 'cheapautom': 'cheapautom_sg',
            'targetcell': 'targetcell_sg', 'naugraph_freedyn': 'nausparse_freedyn',
            'naugraph_check': 'nausparse_check'}


DISPATCH_RENAMES = [('naugraph_check', 'nausparse_check'), ('naugraphCheck', 'nausparseCheck'),
                    ('NaugraphCheck', 'NausparseCheck'),
                    ('naugraph_freedyn', 'nausparse_freedyn'),
                    ('naugraphFreedyn', 'nausparseFreedyn'),
                    # the dispatch module's statics region (Lib/NautyState; see HAND_FIXES)
                    ('NaugraphF', 'NausparseF'), ('naugraphR', 'nausparseR'),
                    ('naugraphBase', 'nausparseBase'), ('naugraph_zero', 'nausparse_zero'),
                    ('NaugraphAt', 'NausparseAt')]


# Hand fixes, applied after the mechanical port: module -> [(old, new, reason)]. Each must
# match at least once (else a warning), so stale entries show up.
HAND_FIXES = {
    'Track4.Lib.NautyState': [
        # nausparse.c's statics are Track4.Lib.SparseDispatch's (NausparseF, nausparseR,
        # nausparseBase, NausparseAt with the vmark stamps and HITS): import them, drop
        # naugraph.c's, and initialise from the zero .bss plus the two .data stamps (32000).
        ('import Track4.Sp.Lib.NautyStateRegion',
         'import Track4.Sp.Lib.NautyStateRegion\nimport Track4.Lib.SparseDispatch',
         'canonical nausparse.c statics'),
        ('namespace Track4.Sp.NautyState\n',
         'namespace Track4.Sp.NautyState\nopen Track4.SparseDispatch (NausparseF nausparseR '
         'nausparseBase NausparseAt MarksAt HitsAt vmark1ValA vmark2ValA)\n',
         'use SparseDispatch\'s statics'),
        (r're:^/-- `naugraph\.c`\'s `DYNALLSTAT` pairs.*?^end NausparseF\n', '',
         'drop naugraph.c\'s fields (SparseDispatch.NausparseF)'),
        (r're:^/-- `naugraph\.c`\'s statics from `0x430390`\. -/\nabbrev nausparseBase[^\n]*\n',
         '', 'drop the base (SparseDispatch.nausparseBase)'),
        (r're:^/-- `naugraph\.c`\'s statics\. -/\ndef nausparseR .*?complete := NausparseF\.mem_all\n',
         '', 'drop the region (SparseDispatch.nausparseR)'),
        ('nausparseR.size = 0x40', 'nausparseR.size = 0x70', 'region size'),
        ('Zeros 0x40 nausparseBase', 'Zeros 0x70 nausparseBase', 'region size'),
        ('0x250', '0x280', '.bss statics nauty.c+nautil.c+nausparse.c = 0x1fc+0x14+0x70'),
        ('0x1fc + (0x14 + 0x40)', '0x1fc + (0x14 + 0x70)', 'region sizes'),
        ("`naugraph.c`'s statics", "`nausparse.c`'s statics", 'docstrings'),
        (r're:^/-- naugraph\.c\'s statics with `dnwork`.*?\) m\n', '',
         'drop NaugraphAt (SparseDispatch.NausparseAt replaces it)'),
        (r're:^theorem NausparseAt\.init .*?^theorem statics_init .*?\(fun _ h => sep_mono \(fun _ => NausparseAt\.init\) \(fun _ h => h\) h\) h\) h\n',
         """/-- A `vmark` array before its first allocation: the stamp's initial value `32000`. -/
theorem marks_init (valA : BitVec 64) {m : Mem 64} (h : cell 2 valA 32000 m) :
    MarksAt valA 0 0 m :=
  ⟨32000, fun _ => 0, by decide, Int.le_refl _, fun i hi => absurd hi (Nat.not_lt_zero _),
    Int.le_refl _, Or.inl rfl, by simpa only [CellsAt, Int.toNat_zero, sep_emp] using h⟩

theorem hits_emp : HitsAt 0 0 = emp := by
  funext m; apply propext
  exact ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨fun _ => 0,
    fun i hi => absurd hi (Nat.not_lt_zero _), Int.le_refl _, Or.inl rfl, h⟩⟩

/-- nausparse.c's statics at entry: the zeroed `.bss` region and the two `.data` stamps. -/
theorem NausparseAt.init {m : Mem 64}
    (h : (nausparseR.At (fun _ => 0) ⋆ cell 2 vmark1ValA 32000 ⋆ cell 2 vmark2ValA 32000) m) :
    NausparseAt 0 0 m := by
  refine ⟨fun _ => 0, rfl, rfl, ?_⟩
  simp only [Track4.NautyState.DynBlock.zero, hits_emp, sep_emp]
  exact sep_mono (fun _ h => sep_mono (fun _ h => h) (fun _ => marks_init _) h)
    (fun _ => marks_init _) h

/-- The `.bss` statics from `0x4341a0` at entry, with nausparse.c's two `.data` stamps
`vmark1_val`, `vmark2_val` (`32000`): nauty.c's all zero, nautil.c's, nausparse.c's with no
work arrays yet (`snwork` empty). -/
theorem statics_init {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Zeros 0x280 nautyBase ⋆ cell 2 vmark1ValA 32000 ⋆ cell 2 vmark2ValA 32000 ⋆ R) :
    m =⋆ nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NausparseAt 0 0 ⋆ R)) := by
  rw [statics_zero] at h
  have e : nautyR.At (fun _ => 0) ⋆ nautilR.At (fun _ => 0) ⋆ nausparseR.At (fun _ => 0) ⋆
      cell 2 vmark1ValA 32000 ⋆ cell 2 vmark2ValA 32000 ⋆ R =
      nautyR.At (fun _ => 0) ⋆ (nautilR.At (fun _ => 0) ⋆ ((nausparseR.At (fun _ => 0) ⋆
        cell 2 vmark1ValA 32000 ⋆ cell 2 vmark2ValA 32000) ⋆ R)) := by ac_rfl
  rw [e] at h
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ => NautilAt.init)
    (fun _ h => sep_mono (fun _ => NausparseAt.init) (fun _ h => h) h) h) h
""", 'init from SparseDispatch.NausparseAt (needs the .data stamps)'),
        ("naugraph.c's `dnwork`", "nausparse.c's `snwork`", 'docstring'),
        ("naugraph.c's and nautil.c's work arrays", "nausparse.c's and nautil.c's work arrays",
         'docstring'),
        ("work arrays of naugraph.c and nautil.c", "work arrays of nausparse.c and nautil.c",
         'docstring'),
        ("(`densenauty`'s `dnwork`", "(`sparsenauty`'s `snwork`", 'docstring'),
    ],
    'Track4.Fn.Search.Firstpath.RetPure': [
        # spSearchA: `node_short_autos` is the sparse node's (Sp/Fn/Search/Sweep.lean, Clight
        # `sparse_short_autos`); the state type `Search` is the sparse model's.
        (r're:^theorem autos_pos_of_back .*?^  · exact autos_pos_of_back h\.1\n  · exact autos_pos_of_back h\.1\n\n',
         '', 'node_short_autos is in Sp/Fn/Search/Sweep.lean'),
        ('open Track4.Sp.NautyState (SInv nautyInf)', 'open Track4.Sp.NautyState (Search SInv nautyInf)',
         'the sparse state type'),
    ],
    'Track4.Fn.Search.Firstpath.RefView': [
        # spSearchA: refine_sg's memory (RefineMemS): the sparse graph, nausparse.c's statics
        # (DISPATCH_RENAMES), the canonical store's arrays.
        ('GraphAt S.g S.M S.gw ctx.g ⋆', 'SgAt S.g S.gl ctx ⋆', 'the sparse graph (SgAt)'),
        ('open NautyVerified.Spec (SetRep)\n',
         'open NautyVerified.Spec (SetRep)\nopen Track4.SparseDispatch (NausparseAt)\n',
         "nausparse.c's statics"),
        ('(CanongAt S.canong S.M st.canong st.samerows ⋆',
         '(CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆', 'the canonical store'),
    ],
    'Track4.Fn.Search.Firstpath.ChooseView': [
        # spSearchA: maketargetcell's (targetcell_sg's) memory: the sparse graph, nausparse.c's
        # statics, the canonical store's arrays.
        ('GraphAt S.g S.M S.gw ctx.g ⋆', 'SgAt S.g S.gl ctx ⋆', 'the sparse graph (SgAt)'),
        ('CanongAt S.canong S.M st.canong st.samerows ⋆',
         'CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆', 'the canonical store'),
        ('open Track4.Sp.NautyState Track4.Sparse\n',
         'open Track4.Sp.NautyState Track4.Sparse\nopen Track4.SparseDispatch (NausparseAt)\n',
         "nausparse.c's statics"),
    ],
    'Track4.Fn.IOInit': [
        ('List.replicate 0x320 0', 'List.replicate 0x340 0',
         'the .bss tail after the I/O buffers (dummyfile.0 .. _end) is 0x340 bytes in sparse'),
    ],
}


# HAND__DOREF_FIXES entries for the sparse doref port (spDoref); inserted into gen/port_sparse.py.
_DR_INIT = (r're:\(initSt C\.lab C\.ptn C\.active C\.numcells\) C\.dnSz',
           'C.lab C.ptn C.active C.numcells C.dnSz', "RefineMemS takes lab ptn active numcells")
_DR_RES = ('C.pact C.res C.dnSz', 'C.pact C.res.lab C.res.ptn C.res.active C.res.numcells C.dnSz',
          "RefineMemS of refine_sg's result")
_DR_HEAD = ('RefineMem C.ctx C.g C.gw', 'RefineMemS C.ctx C.g C.gl', "refine_sg's memory")
_DR_BIT = (r're:\bbitTbl\b', 'sparseBit', "refine_sg reads nausparse.c's bit[]")
_DR_OPEN = ('open Track4.Sparse Track4.Sp.NautyState Track4.Sp.RefineC\n',
            'open Track4.Sparse Track4.Sp.NautyState Track4.Sp.RefineC\nopen Track4.SparseDispatch (sparseBit NausparseAt)\n',
            "nausparse.c's bit[]")
_DOREF_FIXES = {
 'Track4.Fn.Doref.Glue': [
  ('(StackArgs (P.r - 176) P.pact P.pcode P.M P.n ⋆ (A ⋆ B ⋆ Heap ⋆ Junk ⋆ RR P vs ws V)))) :',
   '(StackArgs (P.r - 176) P.pact P.pcode P.M P.n ⋆ (A ⋆ B ⋆ Heap ⋆ RR P vs ws V)))) :',
   "RefineSgC's post has no Junk"),
  ('have hJ : ∀ m\', (A ⋆ B ⋆ Heap ⋆ Junk ⋆ RR P vs ws V) m\' → (Heap ⋆ (A ⋆ B) ⋆ RR P vs ws V) m\' :=\n'
   '    fun _ h => sep_mono (fun _ h => Heap.absorb (R := A ⋆ B) (P := Junk)\n'
   '      (dsep_conv (by ac_rfl) h)) (fun _ h => h) h',
   'have hJ : ∀ m\', (A ⋆ B ⋆ Heap ⋆ RR P vs ws V) m\' → (Heap ⋆ (A ⋆ B) ⋆ RR P vs ws V) m\' :=\n'
   '    fun _ h => dsep_conv (by ac_rfl) h',
   "RefineSgC's post has no Junk"),
 ],
 'Track4.Fn.Doref.Proc': [
  ('import Track4.Sp.Fn.Isautom\n', 'import Track4.Sp.Fn.Search.Spec\n',
   'sparse_sparseBit_inRom (Fn/Isautom is not ported)'),
  ('  gw : Nat → BitVec 64\n', '  gl : SgLoc\n', "the sparsegraph's arrays"),
  ('  d : Nat\n  R : Mem 64 → Prop\n', '  R : Mem 64 → Prop\n', "refproc's depth is refineSgD"),
  ('namespace Cfg\nvariable (C : Cfg)\n',
   "namespace Cfg\nvariable (C : Cfg)\n\n/-- `refproc`'s stack depth: `refine_sg`'s. -/\n"
   "abbrev d (_C : Cfg) : Nat := refineSgD\n", "refproc's depth is refineSgD"),
  ('noncomputable def res : Hex.GraphIso.Nauty.RefineSt C.n',
   'noncomputable def res : Hex.GraphIso.Nauty.Sparse.RefineSt C.n', "refine_sg's state"),
  _DR_INIT, _DR_RES, _DR_HEAD,
  ('/-- `refproc` satisfies `refine`\'s contract, for every frame and return address. -/\n'
   'def Ref : Prop :=\n  ∀ (R\' : Mem 64 → Prop) (ra\' : Int64),\n'
   '    RefineContract (Int64.ofBitVec (BitVec.ofInt 64 C.rp)) C.d C.ctx C.g C.gw C.M C.pl C.pp\n'
   '      C.level C.pnc C.pcnt C.pact C.pcode C.lab C.ptn C.active C.numcells C.dnSz C.dn R\' ra\'\n',
   '/-- `refproc` satisfies `refine_sg`\'s contract (`RefineSgC`), for every frame and return\n'
   'address, and its extra precondition `SRefinePre` holds. -/\n'
   'def Ref : Prop :=\n  SRefinePre C.n C.level C.lab C.ptn C.active C.numcells ∧\n'
   '  ∀ (R\' : Mem 64 → Prop) (ra\' : Int64),\n'
   '    RefineSgC (Int64.ofBitVec (BitVec.ofInt 64 C.rp)) C.ctx C.g C.gl C.M C.pl C.pp\n'
   '      C.level C.pnc C.pcnt C.pact C.pcode C.lab C.ptn C.active C.numcells C.dnSz C.dn R\' ra\'\n',
   'refproc through RefineSgC'),
  ('theorem bit_rom : InRom sparseImage.romMem bitTbl 512 := RomCells.inRom sparse_bitTbl',
   'theorem bit_rom : InRom sparseImage.romMem sparseBit 512 := Track4.Sp.Search.sparse_sparseBit_inRom',
   "nausparse.c's bit[]"),
  _DR_BIT, _DR_OPEN,
  ('refine call_romInv bit_rom (hC _ refRet)', 'refine call_romInv bit_rom (hC.2 _ refRet)',
   'Ref is SRefinePre ∧ RefineSgC'),
  ('hr9, hinvr, hinva, hpre⟩ ⟨hinvr, hinva⟩ ?_', 'hr9, ⟨hinvr, hinva⟩, hpre, hC.1⟩ ⟨hinvr, hinva⟩ ?_',
   "RefineSgC's pre: RomInv, RefinePre, SRefinePre"),
  ("rintro os' s' ⟨rfl, hrsp', hdf', hsv, hm'⟩ hinv'", "rintro os' s' ⟨rfl, ⟨hrsp', hdf', hsv, hm'⟩, -⟩ hinv'",
   "RefineSgC's post also keeps RomInv"),
 ],
 'Track4.Fn.Doref.Proc2': [
  _DR_BIT, _DR_OPEN,
  ('SetAt C.pact C.M (initSt C.lab C.ptn C.active C.numcells).active', 'SetAt C.pact C.M C.active',
   'RefineMemS fields'),
  ('(GraphAt C.g C.M C.gw C.ctx.g ⋆ CellsAt 4 C.pl (arrInt (initSt C.lab C.ptn C.active C.numcells).lab) C.n ⋆\n'
   '        CellsAt 4 C.pp (arrInt (initSt C.lab C.ptn C.active C.numcells).ptn) C.n ⋆\n'
   '        cell 4 C.pnc (initSt C.lab C.ptn C.active C.numcells).numcells ⋆',
   '(SgAt C.g C.gl C.ctx ⋆ CellsAt 4 C.pl (arrInt C.lab) C.n ⋆\n'
   '        CellsAt 4 C.pp (arrInt C.ptn) C.n ⋆\n        cell 4 C.pnc C.numcells ⋆',
   'RefineMemS fields'),
  ('simp only [XB, XW, Cfg.W0, RefineMem]', 'simp only [XB, XW, Cfg.W0, RefineMemS]', 'RefineMemS'),
 ],
}
_DR_SPEC = '''set_option maxHeartbeats 1000000 in
/-- **`doref`'s contract** (`invarproc = NULL`), with `refproc` any procedure meeting
`refine_sg`'s contract `RefineSgC` (for every frame and return address), at its depth
`refineSgD`: memory goes from `lab ptn active numcells` to `Hx.refine ctx level lab ptn active
numcells` (`Sparse.refine` at the graph view), `*code` its code, `*qinvar = 0`. -/
theorem sparse_doref_spec {n : Nat} (ctx : Hex.SparseGraph n) (g : BitVec 64)
    (gl : SgLoc) (M : Nat) (pl pp : BitVec 64) (level : Nat)
    (pnc pq pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : Hex.GraphIso.Nauty.VSet n)
    (numcells : Nat) (snSz sn rp mi ma : Int)
    (hrp : ∀ (R' : Mem 64 → Prop) (ra' : Int64),
      RefineSgC (Int64.ofBitVec (BitVec.ofInt 64 rp)) ctx g gl M pl pp level pnc pcnt pact
        pcode lab ptn active numcells snSz sn R' ra')
    (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseDoref ra
      (fun _ t =>
        SysV.Call (176 + refineSgD) (Doref.DArgs t.regs.rsp.toBitVec pcnt pact pcode rp mi ma M n ⋆
          (RefineMemS ctx g gl M pl pp pnc pcnt pact lab ptn active numcells snSz sn ⋆
            (Owned 4 pcode ⋆ (Owned 4 pq ⋆ (NautilAt ⋆ (Heap ⋆ R)))))) ra t ∧
        t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = pl ∧ t.regs.rdx.toBitVec = pp ∧
        t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
        t.regs.r8.toBitVec = pnc ∧ t.regs.r9.toBitVec = pq ∧
        RomInv sparseImage.romMem sparseBit 512 t ∧
        RefinePre n M level lab ptn numcells ∧ SRefinePre n level lab ptn active numcells)
      (fun os t os' s =>
        let r := Track4.Sp.Hx.refine ctx level lab ptn active numcells
        os' = os ∧
        SysV.Ret (176 + refineSgD) (Doref.DArgs t.regs.rsp.toBitVec pcnt pact pcode rp mi ma M n ⋆
          (RefineMemS ctx g gl M pl pp pnc pcnt pact r.lab r.ptn r.active r.numcells snSz sn ⋆
            (cell 4 pcode r.longcode ⋆ (cell 4 pq 0 ⋆ (NautilAt ⋆ (Heap ⋆ R)))))) ra t s) := by
  rintro os t ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hinv, hpre, hspre⟩
  have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  exact eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩)
    (Doref.doref_run ⟨n, ctx, g, gl, M, pl, pp, level, pnc, pq, pcnt, pact, pcode, lab, ptn, active,
      numcells, snSz, sn, rp, mi, ma, R, ra⟩ ⟨hspre, hrp⟩ os t hal' hdf
      (show refineSgD < 2 ^ 32 by decide) hm
      ⟨hrdi, hrsi, hrdx, hrcx, hr8, hr9⟩ hinv hpre)

end Track4.Sp.Fn
'''
_DOREF_FIXES['Track4.Fn.Doref'] = [
  _DR_INIT, _DR_HEAD, _DR_OPEN,
  ('(hA : C.Args t) (hrom : t.rom = sparseImage.romMem) (habs : Absent /- port: unmapped dense address -/ 0x40dba0#64 512 t.dmem)',
   '(hA : C.Args t) (hinv : RomInv sparseImage.romMem sparseBit 512 t)',
   "refine_sg's RomInv (nausparse.c's bit[])"),
  ('(Doref.seg_push (C.P t.regs.rsp.toBitVec) t _ vs ws rfl hb3) ⟨hrom, habs⟩ ?_',
   '(Doref.seg_push (C.P t.regs.rsp.toBitVec) t _ vs ws rfl hb3) hinv ?_', 'RomInv'),
  (r"re:^set_option maxHeartbeats 1000000 in\n/-- \*\*`doref`'s contract\*\*.*?^end Track4\.Sp\.Fn\n",
   _DR_SPEC, 'the contract over RefineSgC at depth refineSgD'),
]

HAND_FIXES.update(_DOREF_FIXES)


# (spDoref) maketargetcell over targetcell_sg (TargetcellSgC, Sp/Lib/Target.lean's shim):
# sparse graph, reservation 112 + targetcellSgD (= 264), result via sparse_targetcell_lt.
_MT_SPEC = '''
/-- **`maketargetcell` in the sparse image** with the dispatch bundle's `targetcell_sg`
(`hD.targetcell`, `TargetcellSgC` at `targetcellSgA`), reservation `112 + targetcellSgD`. -/
theorem sparse_maketargetcell_spec {UA : Prop}
    (hD : Track4.SparseDispatch.SparseDispatchBundle UA) {n : Nat} (G : Hex.SparseGraph n)
    (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (dg hint : Int) (tcell : BitVec 64) (tw : Nat → BitVec 64)
    (psz ppos : BitVec 64) (sz pos : Int) (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop)
    (ra : Int64) :
    maketargetcellContract G sg L lab ptn labv ptnv level tcLevel dg hint tcell tw psz ppos sz
      pos M snSz sn R ra :=
  maketargetcell_of_targetcell (fun G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra =>
    hD.targetcell G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra)
    G sg L lab ptn labv ptnv level tcLevel dg hint tcell tw psz ppos sz pos M snSz sn R ra

end Track4.Sp.Fn
'''
_MTC_FIXES = {'Track4.Fn.Maketargetcell': [
  (r're:rows : Array \(VSet n\)', 'rows : Hex.SparseGraph n', 'the sparse graph'),
  (r're:\bgw : Nat → BitVec 64', 'gw : SgLoc', "the sparsegraph's arrays"),
  ('GraphAt g M gw rows', 'SgAt g gw rows', 'the sparse graph (SgAt)'),
  ('GraphAt c.g c.M c.gw c.rows', 'SgAt c.g c.gw c.rows', 'the sparse graph (SgAt)'),
  ('Absent naugraphBit 512', 'Absent nautilBit 512',
   "targetcell_sg's contract reads no bit[]: the slot keeps nautil.c's"),
  (r're:\b312\b', '264', 'reservation 112 + targetcellSgD'),
  (r're:\b200\b', '152', "targetcell_sg's depth targetcellSgD"),
  ('open Track4.Fn.Fmptn (', 'open Track4.Sp.Fn.Fmptn (', 'the ported Fmptn helpers'),
  ('open Track4.Sparse Track4.Sp.NautyState\n',
   'open Track4.Sparse Track4.Sp.NautyState\nopen Track4.SparseDispatch (NausparseAt)\n',
   "nausparse.c's statics"),
  ('TArgs (', 'TArgsS (', "targetcell_sg's memory"),
  ('  unfold TArgs Reserve\n', '  rw [TArgsS_heap]; unfold Reserve\n', "TArgsS's HeapS is Heap"),
  ('  unfold TArgs Reserve TRest MOwn at h\n', '  rw [TArgsS_heap] at h; unfold Reserve TRest MOwn at h\n',
   "TArgsS's HeapS is Heap"),
  (r're:^set_option maxRecDepth 100000 in\ntheorem c52a0 .*?^  decide\n',
   '/-- `targetcellA` is `targetcell_sg`\'s entry. -/\n'
   'theorem targetcellA_entry : Int64.ofBitVec (BitVec.ofInt 64 targetcellA) =\n'
   '    Int64.ofInt targetcellSgA := by decide\n', "targetcell_sg's entry (TargetcellSgC)"),
  (r're:^theorem maketargetcell_of_targetcell\n    \(htc : .*?, hab1, hab2, hb, htcM, x, hx, hlx⟩\n',
   'theorem maketargetcell_of_targetcell\n'
   '    (htc : ∀ {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)\n'
   '      (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)\n'
   '      (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64),\n'
   '      TargetcellSgC (Int64.ofInt targetcellSgA) G sg L lab ptn labv ptnv level tcLevel hint M\n'
   '        snSz sn R ra)\n'
   '    {n : Nat} (rows : Hex.SparseGraph n) (g : BitVec 64) (gw : SgLoc) (lab ptn : BitVec 64)\n'
   '    (labv ptnv : Array Nat) (level tcLevel : Nat) (dg hint : Int) (tcell : BitVec 64)\n'
   '    (tw : Nat → BitVec 64) (psz ppos : BitVec 64) (sz pos : Int) (M : Nat) (dnSz dn : Int)\n'
   '    (R : Mem 64 → Prop) (ra : Int64) :\n'
   '    maketargetcellContract rows g gw lab ptn labv ptnv level tcLevel dg hint tcell tw psz ppos sz\n'
   '      pos M dnSz dn R ra := by\n'
   '  intro os t ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hrom, hab2, hb, htcM, hperm, hcnt⟩\n'
   '  have hab1 := hab2\n',
   'targetcell_sg through TargetcellSgC; nontrivial cell as bcount < n'),
  ('have hti := NautyVerified.Spec.Bestcell.targetcell_mem ⟨rows⟩ labv ptnv level tcLevel hint\n'
   '    hok.ptnSize hok.ptnLast hb.hintlt hx hlx',
   'have hti := Track4.Sp.NautyState.sparse_targetcell_lt rows labv ptnv level tcLevel hint hperm\n'
   '    hok.ptnSize hok.ptnLast hcnt', "Sparse.targetcell's result opens a cell"),
  ('generalize hi : Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint = i at hti',
   'generalize hi : Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph rows) labv ptnv level tcLevel\n'
   '    hint = i at hti', "TargetcellSgC's result"),
  ('hs.rcx, hs.r8, hs.rom.trans hrom, hs.abs1, hb⟩,', 'hs.rcx, hs.r8, hb⟩,', "TargetcellSgC's pre"),
  ('simp only [Hex.GraphIso.Nauty.maketargetcell, hi]',
   'simp only [Track4.Sp.Hx.maketargetcell, Track4.Sp.Hx.targetcell, hi]', 'Hx.maketargetcell'),
  (r're:\nend Track4\.Sp\.Fn\n\Z', _MT_SPEC, 'the bundle instance'),
]}
HAND_FIXES.update(_MTC_FIXES)


# (spOtherA) Othernode/**: in these modules the porter keeps `open Track4.Search.Firstpath (Env
# Outer ...)` (some listed name is classified generic), but the opened names are the ported
# Firstpath segment helpers in Track4.Sp.Search.Firstpath.
for _m in ('Alloc AutoFirst3 ChildG ChildK ChooseT ChooseU Compare CompareProc Fmseg Head '
           'InternalP LeafAutoG Refcall Target').split():
    HAND_FIXES.setdefault('Track4.Fn.Search.Othernode.' + _m, []).append(
        (r're:^open Track4\.Search\.Firstpath \(', 'open Track4.Sp.Search.Firstpath (',
         'Firstpath helpers are in the Sp namespace'))


# The sparse model layer (spModel; see proof/Track4/Sp/Fn/Search/PORT-NOTES.md): the dense
# model's names are kept, with these types/operations. Applied to every ported module after the
# hand fixes (--no-model disables):
#   * the graph `ctx : Hex.GraphIso.Nauty.Ctx n` is the input `Hex.SparseGraph n`, the coloured
#     graph `Hex.GraphIso.Colored n k` is `Hex.GraphIso.Sparse.Colored n k`;
#   * the state type `Search n` is `Track4.Sp.NautyState.Search n` (= `Sparse.State n`), so
#     `Search` is dropped from `open Hex.GraphIso.Nauty (...)` lists and hidden from wholesale
#     `open Hex.GraphIso.Nauty` lines;
#   * HexGraphIso's dense-only node operations and graph procedures `Hex.GraphIso.Nauty.<op>`
#     (visit, chooseTarget, classify, refine, maketargetcell, targetcell, isautom, testcanlab,
#     updatecan) are `Track4.Sp.Hx.<op>` (Sp/Lib/Link.lean: the dense texts over the sparse
#     procedures). Lemma names (`<op>_foo`) are not renamed: they must be re-proved by hand.
MODEL_OPS = ('visit', 'chooseTarget', 'classify', 'refine', 'maketargetcell', 'targetcell',
             'isautom', 'testcanlab', 'updatecan')


def _model_open_list(m):
    names = [w for w in m.group(2).split() if w != 'Search']
    return (m.group(1) + '(' + ' '.join(names) + ')' + m.group(3)) if names else ''


def _model_open_whole(m):
    words = m.group(1).split()
    rest = [w for w in words if w != 'Hex.GraphIso.Nauty']
    out = ('open ' + ' '.join(rest) + '\n') if rest else ''
    return out + 'open Hex.GraphIso.Nauty hiding Search'


MODEL_FIXES = [
    (r'\bHex\.GraphIso\.Nauty\.Ctx\b', 'Hex.SparseGraph'),
    (r'\bHex\.GraphIso\.Colored\b', 'Hex.GraphIso.Sparse.Colored'),
    (r'\bHex\.GraphIso\.Nauty\.(' + '|'.join(MODEL_OPS) + r')\b(?!\.)', r'Track4.Sp.Hx.\1'),
    (r'^(\s*open Hex\.GraphIso\.Nauty )\(([^)]*)\)([^\n]*)$', _model_open_list),
    (r'^open ((?:[\w.]+ )*Hex\.GraphIso\.Nauty(?: [\w.]+)*)$', _model_open_whole),
    # (spSearchA) naugraph.c's `bit[]` table is nausparse.c's `sparseBit` (Tabs' third conjunct)
    (r'\bsparse_naugraphBit_inRom\b', 'sparse_sparseBit_inRom'),
    (r'\bnaugraphBit\b', 'sparseBit'),
    # (spSearchA) the partition facts: the κ-generic copy in Sp/Fn/Search/SInv.lean
    (r'\bNautyVerified\.Spec\.SearchInf\.PartFacts\b', 'Track4.Sp.NautyState.PartFacts'),
    # (spSearchA) the shared pure namespaces of Fn/Search/{Sweep,Emit} and the Firstpath *Pure
    # files: the sparse versions live in their own namespaces (both are imported by Track4.lean)
    (r'\bTrack4Sweep\b', 'Track4SpSweep'),
    (r'\bTrack4Emit\b', 'Track4SpEmit'),
    # (the porter's `end` rewrite turns `end Track4Sweep` into `end Track4.SpSweep`)
    (r'\bTrack4\.Sp(Sweep|Emit)\b', r'Track4Sp\1'),
    # (spSearchB) the statics' graph and canonical store (PORT-NOTES kind 1), in the search's
    # standard spelling (`S : SLoc`, the graph `ctx`)
    (r'\bGraphAt S\.g S\.M S\.gw ctx\.g\b', 'SgAt S.g S.gl ctx'),
    (r"\bCanongAt S\.canong S\.M (\w+'?)\.canong (\w+'?)\.samerows\b",
     r'CanonAt S.canong S.cl ctx \1.canong.toRows \2.samerows'),
    # (spSearchB) image-free helpers of the dense refine/refine1 proofs (pk_*, Place.*) that the
    # search uses: import and name the dense modules (not ported; refine is refine_sg here)
    (r'^import Track4\.Sp\.Fn\.(Refine\.Pick|Refine1\.PlaceQuad)$', r'import Track4.Fn.\1'),
    (r'\bTrack4\.Sp\.Fn\.(RefineP|Refine1\.Place)\.', r'Track4.Fn.\1.'),
]

# Modules of the model layer, written by hand from a port: never (re)written by the script, even
# with --force (use --stdout/--diff to compare).
HAND_MAINTAINED = {'Track4.Lib.NautyState', 'Track4.Lib.NautyStateSpec', 'Track4.Lib.Dispatch',
                   'Track4.Lib.Refine',
                   # spDoref: maketargetcell's contract over targetcell_sg (shim, not a port)
                   'Track4.Lib.Target',
                   'Track4.Fn.Search.Spec',
                   # spSearchA: the search's sparse pure layer (PORT-NOTES section 5)
                   'Track4.Fn.Search.SInv', 'Track4.Fn.Search.Sweep', 'Track4.Fn.Search.Emit',
                   'Track4.Fn.Search.Firstpath.LoopPure', 'Track4.Fn.Search.Firstpath.ChildPure'}
# (spOtherA) othernode0's pure layer (PORT-NOTES section 6): new files without a dense original
# (SweepOff, EmitOff, Othernode/ClassifyPure) are listed for the record; Othernode/ChildP is a
# hand rewrite of the dense file (wrappers of SweepOff), also kept as POST_FIXES.
HAND_MAINTAINED |= {'Track4.Fn.Search.SweepOff', 'Track4.Fn.Search.EmitOff',
                    'Track4.Fn.Search.Othernode.ClassifyPure'}
# (spOtherC) Othernode/LeafSpec: the sparse classification unrolled (dense Spec/Processnode's
# canonTestS/classifyCanon/classify_eq for Hx.classify) and Sparse.Store -> Fits; no dense original.
HAND_MAINTAINED |= {'Track4.Fn.Search.Othernode.LeafSpec'}
# (spHarnA) sparsenauty (chunk 69, sparse-only): its contract and proof; no dense original.
HAND_MAINTAINED |= {'Track4.Fn.Harness.SparsenautyDefs', 'Track4.Fn.Harness.SparsenautyPure',
                    'Track4.Fn.Harness.SparsenautyAddr',
                    'Track4.Fn.Harness.Sparsenauty'}
# (spMainA) the sparse main (chunk 0): hand-written, not ports of the dense Main* (different code).
HAND_MAINTAINED |= {'Track4.Fn.Harness.' + m for m in
                    ['MainA', 'MainB', 'MainC', 'MainD', 'MainE', 'MainF', 'MainG', 'MainH', 'MainI',
                     'MainJ', 'MainK', 'MainL', 'MainM', 'MainN', 'MainO', 'MainP', 'MainQ', 'MainR',
                     'MainS', 'MainT', 'MainU', 'MainV', 'MainW1', 'MainW2', 'MainW3', 'MainAddr',
                     'MainDefs']}


# (spSearchB) HAND_FIXES for hand-rewritten ported modules, kept in gen/port_sparse_post.py and
# applied AFTER MODEL_FIXES: literal (old, new) pairs, each matching exactly once in the fresh
# port. They are generated, never written by hand: edit the Sp file, then
# `port_sparse.py --mkfix Track4/Fn/X.lean` diffs the fresh port (without X's post fixes)
# against the Sp file and rewrites X's entry (hunks with enough context to be unique).
POST_FIXES_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'port_sparse_post.py')
POST_FIXES = {}
if os.path.exists(POST_FIXES_FILE):
    _g = {}
    exec(open(POST_FIXES_FILE).read(), _g)
    POST_FIXES = _g.get('POST_FIXES', {})


def sp_path(p):
    rel = os.path.relpath(p, os.path.join(PROOF, 'Track4'))
    return os.path.join(PROOF, 'Track4/Sp', rel)


def post_fixes_compute(fresh, hand):
    a, b = fresh.splitlines(keepends=True), hand.splitlines(keepends=True)
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    for n in range(1, 200):
        fixes = []
        for grp in sm.get_grouped_opcodes(n):
            i1, i2, j1, j2 = grp[0][1], grp[-1][2], grp[0][3], grp[-1][4]
            fixes.append((''.join(a[i1:i2]), ''.join(b[j1:j2])))
        if all(fresh.count(x) == 1 for x, _ in fixes):
            out = fresh
            for x, y in fixes:
                out = out.replace(x, y, 1)
            assert out == hand, 'post fixes do not reproduce the Sp file'
            return fixes
    raise SystemExit('cannot make unique post fixes')


def post_fixes_write(mod, fresh, hand):
    POST_FIXES[mod] = post_fixes_compute(fresh, hand)
    with open(POST_FIXES_FILE, 'w') as f:
        f.write('# Generated by `port_sparse.py --mkfix` (spSearchB): the hand edits of ported modules,\n'
                '# applied after MODEL_FIXES. Do not edit by hand; edit the Sp file and re-run --mkfix.\n'
                'POST_FIXES = {\n')
        for m in sorted(POST_FIXES):
            f.write(f' {m!r}: [\n')
            for x, y in POST_FIXES[m]:
                f.write(f'  ({x!r},\n   {y!r}),\n')
            f.write(' ],\n')
        f.write('}\n')
    print(f'{mod}: {len(POST_FIXES[mod])} post fixes recorded in {POST_FIXES_FILE}')


def deps_order(mods):
    order, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for i in imports(m):
            if i.startswith('Track4.') and not i.startswith('Track4.Dense.') and dense_specific(i):
                visit(i)
        order.append(m)
    for m in mods:
        visit(m)
    return order


def main(argv):
    fnmap, renames, rest, nodispatch, nomodel = {}, [], [], False, False
    it = iter(argv)
    for a in it:
        if a in ('--fn', '--rename'):
            for pair in next(it).split(','):
                x, y = pair.split('=')
                (fnmap.__setitem__(x, y) if a == '--fn' else renames.append((x, y)))
        elif a == '--no-dispatch':
            nodispatch = True
        elif a == '--no-model':
            nomodel = True
        else:
            rest.append(a)
    if not nodispatch:
        fnmap = {**DISPATCH, **fnmap}
        renames = DISPATCH_RENAMES + renames
    argv = rest
    opts = {a for a in argv if a.startswith('--')}
    files = [a for a in argv if not a.startswith('--')]
    if not files:
        print(__doc__)
        return 2
    paths = [f if os.path.isabs(f) else os.path.join(PROOF, f) for f in files]
    if '--deps' in opts:
        for m in deps_order([mod_of(p) for p in paths]):
            print(m.replace('.', '/') + '.lean')
        return 0
    porter = Porter(fnmap, renames)
    rc = 0
    for p in paths:
        warnings.clear()
        porter.counts, porter.unknown_dense = {}, set()
        mod = mod_of(p)
        if not dense_specific(mod):
            print(f'{mod}: generic (does not depend on Track4.Dense); import it unchanged')
            continue
        text = porter.port(p)
        for a, b, why in HAND_FIXES.get(mod, []):
            if a.startswith('re:'):
                text, k = re.subn(a[3:], lambda _m, b=b: b, text, flags=re.S | re.M)
            else:
                k = text.count(a)
                text = text.replace(a, b)
            if not k:
                warn(f'hand fix not applicable ({why}): {a[:60]!r}')
            porter.bump('hand fix', k)
        if not nomodel:
            for a, b in MODEL_FIXES:
                text, k = re.subn(a, b, text, flags=re.M)
                if k:
                    porter.bump('model', k)
        if '--mkfix' in opts:
            # (spSearchB) record the Sp file's hand edits against this fresh port as POST_FIXES
            post_fixes_write(mod, text, open(sp_path(p)).read())
            continue
        for a, b in POST_FIXES.get(mod, []):
            k = text.count(a)
            if k != 1:
                warn(f'post fix matches {k} times (want 1): {a[:60]!r}')
            text = text.replace(a, b, 1)
            porter.bump('post fix', 1 if k else 0)
        rel = os.path.relpath(p, os.path.join(PROOF, 'Track4'))
        outp = os.path.join(PROOF, 'Track4/Sp', rel)
        if '--stdout' in opts:
            sys.stdout.write(text)
        elif '--diff' in opts:
            if os.path.exists(outp):
                old = open(outp).read().split('\n')
                for l in difflib.unified_diff(text.split('\n'), old, 'fresh port', outp,
                                              lineterm='', n=1):
                    print(l)
        else:
            if mod in HAND_MAINTAINED:
                print(f'{outp}: hand-maintained model-layer module, not written '
                      '(use --stdout or --diff)')
            elif os.path.exists(outp) and '--force' not in opts:
                print(f'{outp} exists (use --force to overwrite)')
            else:
                os.makedirs(os.path.dirname(outp), exist_ok=True)
                open(outp, 'w').write(text)
                if '--quiet' not in opts:
                    print(f'wrote {outp}')
        if '--quiet' not in opts:
            print(f'{mod}: rewrites {dict(sorted(porter.counts.items()))}')
        for c, name, r in check_programs(text):
            print(f'{mod}: program {name} vs sparse chunk{c:03d}: {r}')
            if not r.startswith('OK'):
                rc = 1
        if porter.unknown_dense:
            warn('identifiers with a dense component not declared in Track4 (kept): '
                 + ' '.join(sorted(porter.unknown_dense)))
        for w in dict.fromkeys(warnings):
            print(f'{mod}: WARNING {w}')
        if warnings:
            rc = max(rc, 1)
    return rc


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
