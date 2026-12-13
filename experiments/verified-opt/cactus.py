"""Cactus plots of whole-process benchmark runs (bench.py output).

x = number of instances solved, y = per-instance median wall time (log).
Each curve sorts one entrant's medians independently, so the paired numbers
are reported beside it: the geometric mean over instances both solved of
(track-4 time / entrant time), and the ratio of their summed times
(track-4 total / entrant total) on the same instances. An entrant that times
out on an instance simply has a shorter curve.

Library: load_run(dir), stats(run, ref, entrant), draw(ax, frame, variant).
CLI:     cactus.py FRAMES.json FRAME_ID VARIANT OUT.png
"""
import csv
import json
import math
import textwrap
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

HERE = Path(__file__).resolve().parent
TRACK4_GREY = "#8c8c8c"
INK, INK2 = "#191919", "#666666"


def load_run(folder):
    folder = Path(folder)
    meta = json.loads((folder / "run.json").read_text())
    med, total_graphs = {}, set()
    with (folder / "cases.csv").open() as f:
        for row in csv.DictReader(f):
            total_graphs.add(row["graph"])
            if row["solved"] == "1":
                med[(row["entrant"], row["graph"])] = int(row["median_ns"])
    return dict(meta=meta, median=med, graphs=sorted(total_graphs))


def times(run, entrant):
    return {g: t for (e, g), t in run["median"].items() if e == entrant}


def stats(run, ref, entrant):
    a, b = times(run, ref), times(run, entrant)
    pairs = sorted(a.keys() & b.keys())
    if not pairs:
        return dict(solved=len(b), paired=0, geomean=None, total_ratio=None, total_s=sum(b.values()) / 1e9)
    gm = math.exp(sum(math.log(a[g] / b[g]) for g in pairs) / len(pairs))
    return dict(solved=len(b), paired=len(pairs), geomean=gm,
                total_ratio=sum(a[g] for g in pairs) / sum(b[g] for g in pairs),
                total_s=sum(b.values()) / 1e9, ref_total_s=sum(a.values()) / 1e9)


def style(curve):
    if curve.get("reference"):
        return dict(color=curve.get("color", "#f47230"), ls="--", lw=1.6)
    if not curve.get("proved"):
        return dict(color=TRACK4_GREY, ls="-", lw=2.0)
    return dict(color=curve.get("color", "#257de0"), ls="-", lw=2.0)


def curve_label(curve):
    lab = curve["label"]
    if not curve.get("proved") and not curve.get("reference"):
        lab += " (proof pending)"
    return lab


def draw(ax, frame, variant, root=HERE):
    """A curve normally uses the frame's run for the variant; a curve may name
    its own run ("runs": {variant: dir}) to reuse earlier samples of an
    unchanged entrant. Its ratios against track 4 are then paired with the
    track-4 samples of that same run, never across runs. A curve with
    "versus" also reports its ratios against that entrant (same run)."""
    run = load_run(root / frame["runs"][variant])
    ref = frame["track4_entrant"]
    n = len(run["graphs"])
    cache = {}

    def run_of(c):
        d = c.get("runs", {}).get(variant, frame["runs"][variant])
        if d not in cache:
            cache[d] = load_run(root / d)
            if cache[d]["graphs"] != run["graphs"]:
                raise ValueError(f"{d}: different instance set from the frame's run")
        return cache[d]

    curves = [c for c in frame["curves"] if variant in c.get("variants", [variant])]
    ymin, ymax = math.inf, 0
    for c in curves:
        ys = sorted(t / 1e6 for t in times(run_of(c), c["entrant"]).values())
        if not ys:
            continue
        ymin, ymax = min(ymin, ys[0]), max(ymax, ys[-1])
        ax.plot(range(1, len(ys) + 1), ys, label=curve_label(c), **style(c), solid_capstyle="round")
        ax.plot([len(ys)], [ys[-1]], marker="o", ms=4, color=style(c)["color"])
    ax.set_yscale("log")
    ax.set_xlim(0, n + 1)
    ax.set_ylim(ymin * 0.7, ymax * 1.6)
    ax.set_xlabel("Instances solved", color=INK2)
    ax.set_ylabel("Wall time per instance (ms, fresh process)", color=INK2)
    ax.grid(axis="y", which="major", color="#e5e5e5", lw=0.8)
    ax.spines[["top", "right"]].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color("#bbbbbb")
    ax.tick_params(colors=INK2)
    ax.legend(loc="upper left", frameon=False, fontsize=9, labelcolor=INK)
    lines = []
    for c in curves:
        r = run_of(c)
        if c["entrant"] == ref:
            st = stats(r, ref, ref)
            lines.append(f"{c['label']}: {st['solved']}/{n} solved, total {st['total_s']:.2f} s")
            continue
        st = stats(r, ref, c["entrant"])
        if st["paired"]:
            line = (f"{c['label']}: {st['solved']}/{n} solved; vs track 4 geomean speedup "
                    f"{st['geomean']:.3f}x, total-time ratio {st['total_ratio']:.3f}x")
            for key in ("versus", "versus2"):
                if c.get(key):
                    sv = stats(r, c[key]["entrant"], c["entrant"])
                    line += f"; vs {c[key]['label']} {sv['geomean']:.3f}x, {sv['total_ratio']:.3f}x"
            if c.get("runs", {}).get(variant, frame["runs"][variant]) != frame["runs"][variant]:
                line += " (samples reused from an earlier frame's run)"
            lines.append(line)
        else:
            lines.append(f"{c['label']}: {st['solved']}/{n} solved")
    return run, lines


def render(frames_path, frame_id, variant, out, root=None):
    spec = json.loads(Path(frames_path).read_text())
    root = Path(root) if root else Path(frames_path).resolve().parent
    frame = next(f for f in spec["frames"] if f["id"] == frame_id)
    fig = plt.figure(figsize=(9, 6.6), dpi=120)
    ax = fig.add_axes([0.1, 0.12, 0.86, 0.46])
    run, lines = draw(ax, frame, variant, root)
    meta = run["meta"]
    fig.text(0.1, 0.95, f"{frame['title']}: {variant} nauty, {len(run['graphs'])} instances",
             fontsize=14, weight="bold", color=INK)
    caption = [f"Artifact: {frame['artifact'][variant]}", f"Theorem: {frame['theorem'][variant]}"]
    if frame.get("plot_note"):
        caption.insert(0, f"Note: {frame['plot_note']}")
    if frame.get("audit", {}).get(variant):
        caption.append(f"Guard and audit: {frame['audit'][variant]}")
    caption += lines
    caption = [w for line in caption for w in textwrap.wrap(line, 132, subsequent_indent="    ")]
    fig.text(0.1, 0.915, "\n".join(caption), fontsize=7.6, color=INK2, va="top", linespacing=1.4)
    fig.text(0.1, 0.012, f"{meta['cpu_model']}, CPU {meta['cpu']}, {meta['rounds']} rounds, median per instance, "
             f"timeout {meta['timeout_s']:g} s. Speedups are track-4 time / entrant time (<1: slower than track 4).\n"
             f"Track 4 is gcc as nauty's configure --enable-generic selects, not nauty's default host-tuned "
             f"-march=native build.", fontsize=7, color=INK2, linespacing=1.4)
    fig.savefig(out)
    plt.close(fig)
    return lines


if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    for line in render(*sys.argv[1:]):
        print(line)
