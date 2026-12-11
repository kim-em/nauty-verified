#!/usr/bin/env python3
"""Regenerate scripts/ci-heavy-modules.txt, the modules CI builds one at a time.

Compiles every module of the built development against the existing oleans,
records its peak resident memory, and lists the modules at or above the
threshold. Run after `lake build`, from the repository root:

    python3 scripts/ci_heavy_modules.py [--threshold-gb 6] [--jobs 16]

Peak memory measured on a many-core machine is an upper bound for the CI
runner, where scripts/ci_build.sh also limits each Lean process's threads.
"""
import argparse, os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)
p = argparse.ArgumentParser()
p.add_argument('--threshold-gb', type=float, default=6)
p.add_argument('--jobs', type=int, default=16)
args = p.parse_args()

env = dict(os.environ, LEAN_PATH=subprocess.run(
    ['lake', 'env', 'printenv', 'LEAN_PATH'], capture_output=True, text=True, check=True).stdout.strip())
lean = subprocess.run(['lake', 'env', 'which', 'lean'], capture_output=True, text=True, check=True).stdout.strip()
files = sorted(os.path.join(d, f) for d, _, fs in os.walk('NautyVerified') for f in fs if f.endswith('.lean'))

def peak_mb(path):
    work = tempfile.mkdtemp(prefix='nv-heavy-')
    try:
        shutil.copy(path, os.path.join(work, 'M.lean'))
        # From the repository root: some modules read c/csyntax/ relative to it.
        proc = subprocess.Popen([lean, os.path.join(work, 'M.lean')], cwd=root, env=env,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        _, status, usage = os.wait4(proc.pid, 0)
        if os.waitstatus_to_exitcode(status) != 0:
            sys.exit(f'{path} failed to compile; run `lake build` first')
        return usage.ru_maxrss // 1024
    finally:
        shutil.rmtree(work)

with ThreadPoolExecutor(args.jobs) as pool:
    peaks = dict(zip(files, pool.map(peak_mb, files)))

heavy = sorted((mb, f) for f, mb in peaks.items() if mb >= args.threshold_gb * 1024)
with open('scripts/ci-heavy-modules.txt', 'w') as out:
    out.write(f'# Modules whose check peaks at {args.threshold_gb:g} GB or more, with the measured peak.\n')
    out.write('# scripts/ci_build.sh builds each of them alone. Regenerate with\n')
    out.write('# scripts/ci_heavy_modules.py.\n')
    for mb, f in sorted(heavy, key=lambda x: x[1]):
        out.write(f'{f[:-5].replace("/", ".")}  # {mb / 1024:.1f} GB\n')
print(f'{len(heavy)} of {len(files)} modules at or above {args.threshold_gb:g} GB')
