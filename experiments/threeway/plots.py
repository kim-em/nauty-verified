"""Generate the cactus plots, paired comparisons and summary from raw batches."""
import argparse
import csv
import json
from collections import defaultdict
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter
import numpy as np

HERE = Path(__file__).resolve().parent
COLORS = {"nauty": "#126782", "optimized": "#cb5317", "hex": "#643ba0"}
NAMES = {"nauty": "nauty", "optimized": "nauty + assembly", "hex": "HexGraphIso"}
STYLES = {"nauty": "-", "optimized": "--", "hex": "-."}


def load(folder):
    meta = json.loads((folder / "run.json").read_text())
    if "unix_end" not in meta:
        raise ValueError(f"incomplete benchmark in {folder}")
    with (folder / "cases.csv").open() as f:
        cases = {r["case"]: r for r in csv.DictReader(f)}
    batches = defaultdict(dict)
    timeouts = set()
    implementations = meta["artifact_sha256"]
    with (folder / "samples.csv").open() as f:
        for r in csv.DictReader(f):
            key = (r["case"], r["implementation"])
            if key[0] not in cases or key[1] not in implementations:
                raise ValueError(f"unknown case or implementation {key}")
            if r["status"] == "timeout":
                timeouts.add(key)
                continue
            if r["status"] != "ok":
                raise ValueError(f"invalid sample status for {key}")
            i = int(r["round"])
            if i in batches[key]:
                raise ValueError(f"duplicate round for {key}")
            batches[key][i] = int(r["batch_ns"]) / int(r["reps"])
    data = {k: np.array([v[i] for i in range(meta["rounds"])])
            for k,v in batches.items() if len(v) == meta["rounds"]}
    for name, row in cases.items():
        missed = set(implementations) - {k for k in implementations if (name, k) in data}
        recorded = {k for k in implementations if (name, k) in timeouts}
        status = "timeout:" + ",".join(sorted(missed)) if missed else "ok"
        if missed != recorded or row["status"] != status:
            raise ValueError(f"incomplete or inconsistent samples for {name}")
    return cases, data, meta


def ratio(data, cases, a, b):
    matched = [k for k in cases if (k,a) in data and (k,b) in data]
    x = np.array([data[k,a] for k in matched])
    y = np.array([data[k,b] for k in matched])
    xm = np.median(x, axis=1)
    ym = np.median(y, axis=1)
    ratios = xm / ym
    # Resample paired rounds within each fixed instance. The interval reflects
    # repetition noise, not other machines, graph populations or code layout.
    rng = np.random.default_rng(715)
    draws = []
    for _ in range(1000):
        idx = rng.integers(x.shape[1], size=x.shape)
        xx = np.median(np.take_along_axis(x, idx, axis=1), axis=1)
        yy = np.median(np.take_along_axis(y, idx, axis=1), axis=1)
        draws.append(np.exp(np.mean(np.log(xx / yy))))
    return dict(n=len(matched), geomean=float(np.exp(np.mean(np.log(ratios)))),
                interval=np.quantile(draws,[.025,.975]).tolist(), median=float(np.median(ratios)),
                total=float(sum(xm)/sum(ym)), faster=int(sum(ratios > 1)))


def time_label(x, _):
    if x < 1e3:
        return f"{x:g} ns"
    if x < 1e6:
        return f"{x/1e3:g} µs"
    if x < 1e9:
        return f"{x/1e6:g} ms"
    return f"{x/1e9:g} s"


def save(fig, path):
    for suffix in [".png",".svg"]:
        metadata = {"Date": None} if suffix == ".svg" else {}
        output = path.with_suffix(suffix)
        fig.savefig(output, dpi=180, bbox_inches="tight", facecolor="white", metadata=metadata)
        if suffix == ".svg":
            lines = output.read_text().splitlines()
            output.write_text("\n".join(line.rstrip() for line in lines) + "\n")
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local", type=Path, default=HERE/"results")
    parser.add_argument("--published", type=Path, default=HERE/"published")
    parser.add_argument("--replication", type=Path, default=HERE/"replication")
    parser.add_argument("--control", type=Path, default=HERE/"control")
    parser.add_argument("--proof", type=Path, default=HERE/"proof.json")
    parser.add_argument("--out", type=Path, default=HERE/"figures")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({"font.family":"DejaVu Sans","axes.spines.top":False,"axes.spines.right":False,
                         "axes.labelcolor":"#253344","text.color":"#172b3c","svg.fonttype":"none",
                         "svg.hashsalt":"nauty-threeway"})
    suites = {"Local": load(args.local), "Published": load(args.published), "Replication": load(args.replication)}
    first, _, meta = suites["Local"]
    repeated, _, meta2 = suites["Replication"]
    if first != repeated or meta["artifact_sha256"] != meta2["artifact_sha256"]:
        raise ValueError("replication inputs, outputs or executable hashes differ")
    if meta["artifact_sha256"] != suites["Published"][2]["artifact_sha256"]:
        raise ValueError("published suite used different binaries")
    proof = json.loads(args.proof.read_text())
    if proof["elf_sha256"]["O2"] != meta["artifact_sha256"]["optimized"]:
        raise ValueError("proof receipt is for a different optimized ELF")
    control_cases, control_data, control_meta = load(args.control)
    if first != control_cases or set(control_meta["artifact_sha256"].values()) != {meta["artifact_sha256"]["nauty"]}:
        raise ValueError("A/A inputs, outputs or baseline hashes differ")
    stats = {"A/A": ratio(control_data,control_cases,"nauty","nauty-repeat")}
    fig, axs = plt.subplots(1,2,figsize=(11.8,5.1),sharey=True,layout="constrained")
    fig.suptitle("Dense canonical search   /   runtime by solved instance", fontsize=17, fontweight="bold")
    for ax, label in zip(axs, ["Local", "Published"]):
        cases, data, _ = suites[label]
        for impl in COLORS:
            ys = sorted(np.median(v) for (name,k),v in data.items() if k == impl)
            ax.step(range(1,len(ys)+1),ys,where="mid",color=COLORS[impl],ls=STYLES[impl],
                    lw=2, label=f"{NAMES[impl]}  ·  {len(ys)}/{len(cases)}")
        ax.set_title({"Local": "Repository fixtures + Hex cactus", "Published": "Published bliss benchmarks"}[label],loc="left",fontsize=13,fontweight="bold")
        ax.set_yscale("log")
        ax.yaxis.set_major_formatter(FuncFormatter(time_label))
        ax.grid(axis="y", alpha=.22)
        ax.set_xlabel("Solved instances, fastest to slowest")
        if label == "Local":
            ax.set_ylabel("Median time per search")
        ax.legend(frameon=False,fontsize=9)
    save(fig, args.out/"cactus")

    groups = []
    for label,(cases,data,_) in suites.items():
        stats[label] = {"native": ratio(data,cases,"nauty","optimized"),
                        "hex_over_nauty": ratio(data,cases,"hex","nauty"),
                        "completed": {k:sum((i,k) in data for i in cases) for k in COLORS}}
        if label == "Replication":
            continue
        for family in sorted({i.split("__")[0] for i in cases}):
            vals = [np.median(data[i,"nauty"])/np.median(data[i,"optimized"])
                    for i in cases if i.startswith(family+"__") and (i,"nauty") in data and (i,"optimized") in data]
            if vals:
                groups.append((family,len(vals),vals))
    fig,ax = plt.subplots(figsize=(9.4,6.4),layout="constrained")
    rng = np.random.default_rng(81)
    for y,(f,n,vals) in enumerate(groups):
        ax.scatter(vals, y+rng.uniform(-.15,.15,n), s=15,alpha=.55,color="#31829b",edgecolors="none")
        ax.plot(np.exp(np.mean(np.log(vals))), y, "D", ms=6, color="#b34511")
    ax.axvline(1, ls="--", color="#59646e",lw=1)
    ax.set_xscale("log",base=2)
    from matplotlib.ticker import FixedLocator
    lo,hi=ax.get_xlim()
    ticks=[v for v in [.5,.67,.75,.8,.9,1,1.1,1.2,1.33,1.5,2,3,4] if lo<v<hi]
    # Use sparse labels even when isolated outliers stretch the range.
    ax.xaxis.set_major_locator(FixedLocator(ticks))
    ax.xaxis.set_major_formatter(FuncFormatter(lambda x,_: f"{x:g}×"))
    ax.set_yticks(range(len(groups)),[f"{f}  ({n})" for f,n,_ in groups])
    ax.invert_yaxis()
    ax.grid(axis="x",alpha=.18)
    ax.set_xlabel("nauty time / assembly candidate time     ·     faster candidate →")
    ax.set_title("Paired native search times by graph family",loc="left",fontsize=16,fontweight="bold",pad=28)
    ax.text(0,1.016,"Each dot compares the same graph. Diamonds mark family geometric means.",
            transform=ax.transAxes,fontsize=10)
    save(fig,args.out/"paired")
    stats["families"]={k:float(np.exp(np.mean(np.log(v)))) for k,_,v in groups}
    lines = [
        "# Three-way search results", "",
        "![Search-time cactus curves for the two corpora](cactus.svg)", "",
        "Each point is one graph’s median prepared-search time. Curves show each entrant’s own sorted times. The legend counts graphs with all 12 measurements.", "",
        "[Machine-readable results](summary.json) · [Local observations](../results/samples.csv) · [Published observations](../published/samples.csv)", "",
        "| Corpus | Complete native pairs | nauty / candidate, geometric mean | 95% repetition interval | Median ratio | Ratio of summed times | HexGraphIso / nauty, geometric mean (pairs) |",
        "| --- | ---: | ---: | --- | ---: | ---: | ---: |",
    ]
    for group in suites:
        native = stats[group]["native"]
        hexratio = stats[group]["hex_over_nauty"]
        lo,hi = native["interval"]
        lines.append(f"| {group} | {native['n']} | {native['geomean']:.4f}× | {lo:.4f}–{hi:.4f}× | "
                     f"{native['median']:.4f}× | {native['total']:.4f}× | {hexratio['geomean']:.2f}× ({hexratio['n']}) |")
    aa = stats["A/A"]
    lines += ["", f"Timing the identical native executable under two labels on the same {aa['n']} local graphs gave "
              f"{aa['geomean']:.4f}× (95% repetition interval {aa['interval'][0]:.4f}–{aa['interval'][1]:.4f}×).",
              "", "![Paired nauty and candidate times by family](paired.svg)", "",
              "A ratio above one favors the assembly candidate. Each graph receives equal weight in its family geometric mean. "
              "Summed times give greater weight to longer searches. The intervals reflect sampling noise on this host.",
              "", "## Proof coverage", "",
              "The exact optimized executable matches the ELF digest in the Kraken proof receipt. The checked scope covers "
              "the linked assembly leaf and its complete undirected automorphism-test caller. Whole-program refinement "
              "of the optimized search remains open. [Proof receipt](../proof.json) · [Protocol and proof boundary](../README.md)", ""]
    (args.out/"README.md").write_text("\n".join(lines))
    (args.out/"summary.json").write_text(json.dumps(stats,indent=2)+"\n")


if __name__ == "__main__":
    main()
