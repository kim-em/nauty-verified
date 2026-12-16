#!/usr/bin/env python3
"""Opt-in .olean cache for check.sh's main module loop (HYBRID_OLEAN_CACHE=DIR).

Run in the modules directory with LEAN_PATH set as for the loop's lean:

  olean_cache.py keys OUT MOD...   write "MOD KEY" lines for every MOD to OUT
  olean_cache.py fill KEYS         copy each MOD.olean named in KEYS to DIR/KEY.olean (if absent)

key(MOD) = sha256 over: a format tag; `lean --version` of $LEAN_BIN; for each LEAN_PATH entry other
than the modules directory (the project and its packages, the toolchain library, the Kraken core
build), its position and the relative path (module name) and contents of every .olean under it, never
an absolute path, so that clean runs in fresh worktrees get the same keys; the bytes of MOD.lean; and,
for each module MOD.lean imports, either its own key (a .lean in the modules directory, so the key
covers the whole import closure) or nothing more (an .olean on an external LEAN_PATH entry, already
covered). An import that is neither is an error, so nothing a module depends on is left out of
its key.

check.sh fills the cache only at the end of a run that passed every check, from a checkout with an
empty porcelain (HYBRID_OLEAN_CACHE_FILL=1, set by the clean-checkout runner). A hit copies the
cached .olean instead of running lean on MOD.lean, and check.sh logs it.
"""
import hashlib, os, re, shutil, subprocess, sys

TAG = b'nv-olean-cache-v1\0'
MODS = os.path.realpath(os.getcwd())
IMP = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+?)\s*$')


def ext_dirs():
    return [d for d in os.environ['LEAN_PATH'].split(':') if d and os.path.realpath(d) != MODS]


def ext_hash():
    h = hashlib.sha256(TAG)
    lean = os.environ.get('LEAN_BIN', 'lean')
    h.update(subprocess.run([lean, '--version'], capture_output=True, text=True, check=True).stdout.encode())
    # Each LEAN_PATH entry by its position, never its absolute path (clean runs live in fresh
    # worktrees); each .olean by its path relative to that entry (its module name) and contents.
    for i, d in enumerate(ext_dirs()):
        h.update(b'\0dir\0' + str(i).encode() + b'\0')
        for root, dirs, files in sorted(os.walk(d, followlinks=True)):
            dirs.sort()
            for f in sorted(files):
                if f.endswith('.olean'):
                    p = os.path.join(root, f)
                    with open(p, 'rb') as fh:
                        v = hashlib.file_digest(fh, 'sha256').digest()
                    h.update(os.path.relpath(p, d).encode() + b'\0' + v)
    return h.hexdigest()


def imports(src):
    out = []
    for line in src.decode().splitlines():
        m = IMP.match(line)
        if m:
            out += m.group(1).split()
    return out


class Keys:
    def __init__(self):
        self.ext = ext_hash()
        self.memo = {}
        self.dirs = ext_dirs()

    def external(self, imp):
        rel = imp.replace('.', '/') + '.olean'
        return any(os.path.isfile(os.path.join(d, rel)) for d in self.dirs)

    def key(self, mod, stack=()):
        if mod in self.memo:
            return self.memo[mod]
        if mod in stack:
            sys.exit(f'olean_cache: import cycle at {mod}')
        with open(os.path.join(MODS, mod + '.lean'), 'rb') as fh:
            src = fh.read()
        h = hashlib.sha256(TAG + self.ext.encode() + b'\0' + src)
        for imp in sorted(set(imports(src))):
            local = imp.replace('.', '/')
            if os.path.isfile(os.path.join(MODS, local + '.lean')):
                h.update(b'\0' + imp.encode() + b'=' + self.key(local, stack + (mod,)).encode())
            elif not self.external(imp):
                sys.exit(f'olean_cache: {mod} imports {imp}, found neither in the modules dir nor on LEAN_PATH')
        self.memo[mod] = h.hexdigest()
        return self.memo[mod]


def main():
    cmd = sys.argv[1]
    if cmd == 'keys':
        out, mods = sys.argv[2], sys.argv[3:]
        k = Keys()
        lines = [f'{m} {k.key(m)}\n' for m in mods]
        with open(out, 'w') as fh:
            fh.writelines(lines)
    elif cmd == 'fill':
        cache = os.environ['HYBRID_OLEAN_CACHE']
        os.makedirs(cache, exist_ok=True)
        for line in open(sys.argv[2]):
            m, k = line.split()
            dst = os.path.join(cache, k + '.olean')
            if not os.path.exists(dst):
                shutil.copyfile(m + '.olean', dst + '.tmp')
                os.replace(dst + '.tmp', dst)
            print(f'olean cache fill: {m} {k}')
    else:
        sys.exit(f'olean_cache: unknown command {cmd}')


main()
