"""Wait until the host has a quiet CPU, then exit.

    python3 experiments/verified-opt/quiet_cpu.py

Samples /proc/stat every 10 s. Exits as soon as the quietest CPU is under 5% busy and
the third quietest is under 10%. Gives up after 20 minutes. Run it before bench.py
--cpu auto, which then picks the quietest CPU over its own 5 s window.
"""
import time


def sample():
    rows = [l.split() for l in open("/proc/stat") if l.startswith("cpu") and l[3] != " "]
    return {r[0]: (sum(map(int, r[1:])), int(r[4]) + int(r[5])) for r in rows}


for i in range(120):
    a = sample()
    time.sleep(10)
    b = sample()
    busy = sorted(1 - (b[k][1] - a[k][1]) / max(1, b[k][0] - a[k][0]) for k in a)
    if busy[0] < 0.05 and busy[2] < 0.10:
        print("quiet after", i * 10, "s; quietest", [round(x, 3) for x in busy[:3]])
        break
else:
    print("timed out")
