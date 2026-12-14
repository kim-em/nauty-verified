"""Per-entrant user-mode cycles and instructions (ucount) over the 149-graph corpus,
min over ROUNDS per instance; outputs checked against the manifest. Usage:
  python3 -I cycles.py ENTRANTS.json VARIANT OUT.json CPU ROUNDS"""
import json, hashlib, subprocess, sys, os, math
from pathlib import Path
ROOT = Path('/local/home/kmorrsn/nauty-verified.worktrees/opt-bench')
U = Path(__file__).resolve().parent / 'ucount'
ent, var, out, cpu, rounds = sys.argv[1], sys.argv[2], Path(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
os.sched_setaffinity(0, {cpu})
E = json.load(open(ent))[var]; M = json.load(open(ROOT / 'experiments/verified-opt/corpus/manifest.json'))['graphs']
res = {e['label']: {} for e in E}
for g in M:
    inp = ROOT / f".lake/verified-opt/inputs/{g['name']}.{var}.in"
    for r in range(rounds):
        for e in (E if r % 2 == 0 else E[::-1]):
            with open(inp, 'rb') as f:
                p = subprocess.run([U, ROOT / e['path']], stdin=f, capture_output=True, check=True)
            assert hashlib.sha256(p.stdout).hexdigest() == g[var + '_output_sha256'], (e['label'], g['name'])
            _, ins, cyc, us = p.stderr.decode().split()[-4:]
            d = res[e['label']].setdefault(g['name'], [10**30, 10**30, 10**30])
            res[e['label']][g['name']] = [min(d[0], int(ins)), min(d[1], int(cyc)), min(d[2], int(us))]
json.dump({'variant': var, 'cpu': cpu, 'rounds': rounds, 'loadavg': open('/proc/loadavg').read().split()[:3], 'per_instance': res}, open(out, 'w'))
print('done', out)
