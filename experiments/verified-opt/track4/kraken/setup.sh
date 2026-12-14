#!/usr/bin/env bash
# Check out Kraken at the pinned upstream commit and apply track 4's patch
# series (the instruction extensions the track-4 ELFs need).
#
# Usage: experiments/verified-opt/track4/kraken/setup.sh [DIR]
#   (default DIR: .lake/kraken, which the proof project requires by path)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
dir=${1:-$root/.lake/kraken}
pin=7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21
if [ ! -d "$dir/.git" ]; then
  git init -q "$dir"
  git -C "$dir" fetch -q --depth=1 https://github.com/AeneasVerif/kraken "$pin"
  git -C "$dir" checkout -q --detach FETCH_HEAD
fi
# A re-run (e.g. after an interrupted check) finds the series already applied on branch track4:
# accept that only if track4 is exactly the pin plus one commit per patch and the tree is clean.
npatch=$(ls "$here"/patches/*.patch | wc -l)
if git -C "$dir" rev-parse -q --verify refs/heads/track4 >/dev/null; then
  [ "$(git -C "$dir" rev-parse HEAD)" = "$(git -C "$dir" rev-parse track4)" ] &&
    [ "$(git -C "$dir" merge-base "$pin" track4)" = "$pin" ] &&
    [ "$(git -C "$dir" rev-list --count "$pin..track4")" = "$npatch" ] &&
    [ -z "$(git -C "$dir" status --porcelain)" ] ||
    { echo "$dir has a track4 branch that is not $pin plus the $npatch patches" >&2; exit 1; }
else
  [ "$(git -C "$dir" rev-parse HEAD)" = "$pin" ] || { echo "$dir is not at $pin" >&2; exit 1; }
  git -C "$dir" checkout -q -b track4
  git -C "$dir" -c user.name=track4 -c user.email=track4@localhost am -q "$here"/patches/*.patch
fi
(cd "$dir" && lake build Kraken)
