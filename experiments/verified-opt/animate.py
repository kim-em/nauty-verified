"""Animated cactus plots, one per variant, from the frames file.

Every frame is re-rendered from its recorded runs (frames.json -> runs/ ->
PNG), so the animation is regenerated from data, never edited. Each frame
shows the current best proved artifact of each track, the track-4 line (grey
while its proof is pending) and HexGraphIso (dashed), with a caption naming
the frame's artifact and theorem and every curve's paired geomean speedup and
total-time ratio against track 4. Regressions are kept as frames (plan §4).

Usage: animate.py FRAMES.json OUT_DIR [--variants dense sparse]
Writes OUT_DIR/<variant>/frame-<id>.png, OUT_DIR/<variant>.gif and, when an
ffmpeg is available (imageio-ffmpeg in the plotting venv), OUT_DIR/<variant>.mp4.
"""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from PIL import Image

import cactus


def ffmpeg():
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except ImportError:
        return shutil.which("ffmpeg")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("frames", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--variants", nargs="+", default=["dense", "sparse"])
    ap.add_argument("--seconds", type=float, default=2.5, help="per frame; the last is held twice as long")
    args = ap.parse_args()
    spec = json.loads(args.frames.read_text())
    summary = {}
    for variant in args.variants:
        folder = args.out / variant
        folder.mkdir(parents=True, exist_ok=True)
        paths = []
        for frame in spec["frames"]:
            p = folder / f"frame-{frame['id']}.png"
            summary.setdefault(variant, {})[frame["id"]] = cactus.render(args.frames, frame["id"], variant, p)
            paths.append(p)
        images = [Image.open(p).convert("RGB") for p in paths]
        ms = int(args.seconds * 1000)
        images[0].save(args.out / f"{variant}.gif", save_all=True, append_images=images[1:],
                       duration=[ms] * (len(images) - 1) + [2 * ms], loop=0)
        exe = ffmpeg()
        if exe:
            listing = Path(tempfile.mkdtemp()) / "frames.txt"
            listing.write_text("".join(f"file '{p.resolve()}'\nduration {args.seconds * (2 if i == len(paths) - 1 else 1)}\n"
                                       for i, p in enumerate(paths)) + f"file '{paths[-1].resolve()}'\n")
            subprocess.run([exe, "-y", "-loglevel", "error", "-f", "concat", "-safe", "0", "-i", str(listing),
                            "-vf", "pad=ceil(iw/2)*2:ceil(ih/2)*2,format=yuv420p", "-c:v", "libx264", "-r", "25",
                            str(args.out / f"{variant}.mp4")], check=True)
    (args.out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
