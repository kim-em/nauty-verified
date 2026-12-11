"""Render cumulative progress on fixed corpora, keeping every measured regression."""
import argparse
from io import BytesIO
import json
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "threeway"))
from plots import load, ratio

SUITES = ["local", "published"]


def render(manifest, out):
    spec = json.loads(manifest.read_text())
    runs = {name: {suite: load(manifest.parent / paths[suite]) for suite in SUITES}
            for name, paths in spec["runs"].items()}
    frames = spec["frames"]
    first = runs[frames[0]["run"]]
    for suite in SUITES:
        expected, _, anchor = first[suite]
        for run in runs.values():
            cases, _, meta = run[suite]
            if {k: (v["input_sha256"], v["output_sha256"]) for k, v in cases.items()} != {
                k: (v["input_sha256"], v["output_sha256"]) for k, v in expected.items()}:
                raise ValueError(f"{suite} graph inputs or outputs changed")
            for key in ["cpu", "cpu_model", "batch_target_ns"]:
                if meta[key] != anchor[key]:
                    raise ValueError(f"{suite} comparison changed {key}")
            for name in ["nauty", "hex"]:
                if name in meta["artifact_sha256"] and meta["artifact_sha256"][name] != anchor["artifact_sha256"][name]:
                    raise ValueError(f"{suite} changed reference executable {name}")
    for record in spec.get("receipts", []):
        receipt = json.loads((manifest.parent / record["path"]).read_text())
        digest = receipt["elf_sha256"]
        if "build" in record:
            digest = digest[record["build"]]
        for suite in SUITES:
            _, _, meta = runs[record["run"]][suite]
            if digest != meta["artifact_sha256"][record["entrant"]]:
                raise ValueError(f"{suite}: measured ELF differs from {record['path']}")
    controls = {}
    control_stats = {}
    for kind, paths in spec.get("controls", {}).items():
        controls[kind] = {}
        control_stats[kind] = {}
        for suite in SUITES:
            cases, data, meta = load(manifest.parent / paths[suite])
            expected, _, anchor = first[suite]
            if cases != expected or meta["artifact_sha256"]["nauty"] != anchor["artifact_sha256"]["nauty"]:
                raise ValueError(f"{kind}/{suite} differs from the reference corpus or executable")
            controls[kind][suite] = (cases, data, meta)
            control_stats[kind][suite] = {}
            for entrant, digest in meta["artifact_sha256"].items():
                if entrant == "nauty":
                    continue
                if entrant in anchor["artifact_sha256"] and digest != anchor["artifact_sha256"][entrant]:
                    raise ValueError(f"{kind}/{suite}: {entrant} executable changed")
                control_stats[kind][suite][entrant] = ratio(data, cases, "nauty", entrant)
    def times(run, suite, key):
        cases, data, _ = run[suite]
        return {g: float(np.median(data[g, key])) / 1000 for g in cases if (g, key) in data}
    stats = []
    for frame in frames:
        run = runs[frame["run"]]
        scores = {}
        for suite in SUITES:
            base, candidate = times(run, suite, "nauty"), times(run, suite, frame["entrant"])
            pairs = sorted(base.keys() & candidate.keys())
            b = np.array([base[g] for g in pairs])
            c = np.array([candidate[g] for g in pairs])
            scores[suite] = dict(complete=len(candidate), paired=len(pairs), corpus=len(run[suite][0]),
                                 geometric_mean=float(np.exp(np.mean(np.log(b/c)))) if pairs else None,
                                 summed_speedup=float(b.sum()/c.sum()) if pairs else None)
        stats.append(dict(**frame, suites=scores))
    out.mkdir(parents=True, exist_ok=True)
    pictures = []
    colours = ["#263849", "#217766", "#b7472e", "#5554a1", "#046aab", "#9c5b00"]
    for idx, frame in enumerate(frames):
        fig, axes = plt.subplots(1, 2, figsize=(10, 5.1), dpi=115)
        fig.subplots_adjust(left=.083, right=.974, bottom=.19, top=.72, wspace=.27)
        fig.text(.079, .925, frame["title"], fontsize=18, weight="bold")
        fig.text(.08, .865, frame["status"], fontsize=10, color="#374957")
        for ax, suite in zip(axes, SUITES):
            def curve(values, **kw):
                ys = sorted(values.values())
                ax.plot(range(1,len(ys)+1), ys, **kw)
            hex_times = times(first, suite, "hex")
            curve(hex_times, color="#795e76", ls="--", label="HexGraphIso", lw=1.4)
            values = list(hex_times.values())
            if "tuned" in controls:
                tuned = times(controls["tuned"], suite, "tuned")
                values.extend(tuned.values())
                curve(tuned, color="#137e91", ls=":", lw=1.6, label="Host-tuned C")
            for i, f in enumerate(frames):
                v = times(runs[f["run"]], suite, f["entrant"])
                values.extend(v.values())
                if i <= idx:
                    curve(v, color=colours[i % len(colours)], lw=2 if i == idx else 1.2,
                          alpha=1 if i in [0,idx] else .43, label=f["title"])
            ax.set_yscale("log")
            ax.set_ylim(min(values)*.7, max(values)*1.45)
            ax.set_xlim(.5, len(first[suite][0])+.5)
            score = stats[idx]["suites"][suite]
            ax.set_title(f"{suite.capitalize()}   {score['complete']}/{score['corpus']} completed",
                         fontsize=11, loc="left")
            ax.set_xlabel("Graphs in order of median search time")
            ax.grid(axis="y", alpha=.22)
            ax.spines[["right","top"]].set_visible(False)
            mean_speedup = score["geometric_mean"]
            label = f"paired speedup   {mean_speedup:.3f}×" if mean_speedup else "no complete pairs"
            if ratio_value := score["summed_speedup"]:
                label += f"\nsummed speedup   {ratio_value:.3f}×"
            ax.text(.04,.95,label,transform=ax.transAxes,va="top",fontsize=10)
        axes[0].set_ylabel("Prepared search time (µs)")
        fig.text(.08,.05,"Dashed  HexGraphIso       Dotted  host-tuned C       Grey  portable C       Bold  current candidate",
                 fontsize=10)
        buf = BytesIO()
        fig.savefig(buf, format="png")
        buf.seek(0)
        pictures.append(Image.open(buf).convert("RGB"))
        if idx == len(frames)-1:
            fig.savefig(out/"latest.png")
        plt.close(fig)
    pictures[0].save(out/"progress.gif", save_all=True, append_images=pictures[1:],
                     duration=[1900]*(len(frames)-1)+[3600], loop=0, optimize=False, disposal=2)
    (out/"controls.json").write_text(json.dumps(control_stats, indent=2)+"\n")
    (out/"summary.json").write_text(json.dumps(stats, indent=2)+"\n")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("manifest", type=Path)
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    render(args.manifest, args.out)
