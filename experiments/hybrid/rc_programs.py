"""Emit `rcProgram`: refine_core, the bytes up to refine_cells, refine_cells, the padding and
refine_trivial, contiguous as linked, with its layout and the address check against the ELF.

Usage: rc_programs.py ELF [--verify MODULE]. The output is appended to a module that already defines
`coreProgram` (extract.py ... coreProgram refine_core R refine_cells refine_trivial) and imports
CellsPrograms and TrivPrograms (refine_trivial decoded with the label prefix T).

The script fails unless the three routines are linked in the order refine_core < refine_cells <
refine_trivial with nothing but the gaps between them, and unless the gap bytes it copies from
`.text` agree with llvm-objdump's dump of the same addresses. Lean then checks every directive's
address, including the three symbol starts, against the ELF (`decide +kernel`).

With `--verify MODULE` it prints nothing and fails unless MODULE (a generated RcPrograms.lean)
contains exactly this output for ELF: check.sh re-checks the module it checked in Lean against
the shipped ELF, so a later change of a gap byte or a symbol start of that ELF is detected.
"""
from pathlib import Path
import re
import subprocess
import sys

from build import section, symbol
from extract import extract

ROUTINES = [("refine_core", "R", ("refine_cells", "refine_trivial")),
            ("refine_cells", "L", ()), ("refine_trivial", "T", ())]


def dump(binary, lo, hi):
    """The bytes in [lo, hi) as llvm-objdump's dump of `.text` prints them (a second reading of
    the ELF)."""
    out = subprocess.check_output(["llvm-objdump", "-s", "-j", ".text", binary], text=True)
    data = {}
    for line in out.splitlines():
        row = re.fullmatch(r" ([0-9a-f]+) ((?:[0-9a-f]{2,8} ?){1,4})  .*", line)
        if row:
            addr = int(row[1], 16)
            for k, x in enumerate(bytes.fromhex(row[2].replace(" ", ""))):
                data[addr + k] = x
    return bytes(data[a] for a in range(lo, hi))


def emit(binary):
    base, code = section(binary, ".text")
    parts = []
    for name, prefix, externals in ROUTINES:
        start, size = symbol(binary, name)
        _, _, sizes, addresses = extract(binary, name, prefix, externals)
        parts.append((name, start, size, sizes, addresses))
    starts = [p[1] for p in parts]
    if not starts[0] < starts[1] < starts[2]:
        raise ValueError("refine_core, refine_cells and refine_trivial are not linked in this order")
    gaps = []
    for (_, s, n, _, _), (_, t, _, _, _) in zip(parts, parts[1:]):
        if s + n > t:
            raise ValueError("overlapping routines")
        gap = code[s + n - base:t - base]
        if len(gap) != t - s - n or gap != dump(binary, s + n, t):
            raise ValueError("gap bytes disagree with the ELF")
        if not gap:
            raise ValueError("empty gap: Kraken treats an empty byte array as a no-op")
        gaps.append((s + n, gap))
    sizes, addresses = [], []
    for k, (_, _, _, sz, ad) in enumerate(parts):
        sizes += sz
        addresses += ad
        if k < 2:
            sizes.append(len(gaps[k][1]))
            addresses.append(gaps[k][0])
    lines = ["-- About 1,500 directives: the layout checks need more than the default heartbeats.",
             "set_option maxHeartbeats 4000000",
             "/-- The bytes from the end of `refine_core` to `refine_cells`, copied from the ELF. Data:",
             "    executing them is `unimplemented`. -/",
             f"def gapCells : Program := [.byteArray ⟨#[{', '.join(map(str, gaps[0][1]))}]⟩]",
             "/-- The bytes from the end of `refine_cells` to `refine_trivial`, copied from the ELF. -/",
             f"def gapTriv : Program := [.byteArray ⟨#[{', '.join(map(str, gaps[1][1]))}]⟩]",
             "/-- `refine_core` and its callees, contiguous as linked. -/",
             "def rcProgram : Program := coreProgram ++ (gapCells ++ (cellsProgram ++ (gapTriv ++ trivProgram)))",
             f"""
private def rcProgramSizes : Array Nat := #{sizes}

@[instance_reducible] def linkedRcLayout : Kraken.WellFormedLayout rcProgram where
  start := {starts[0]}
  instrSize i := max 1 (rcProgramSizes[i]?.getD 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

example : (List.range rcProgram.length).map (linkedRcLayout.apply rcProgram).addrOf =
    {addresses} := by decide +kernel

/-- The three symbol starts. -/
example : (rcProgram.findIdx? (·.isLabel "refine_cells")).map (linkedRcLayout.apply rcProgram).addrOf =
    some {starts[1]} := by decide +kernel
example : (rcProgram.findIdx? (·.isLabel "refine_trivial")).map (linkedRcLayout.apply rcProgram).addrOf =
    some {starts[2]} := by decide +kernel
example : (linkedRcLayout.apply rcProgram).addrOf 0 = {starts[0]} := by decide +kernel
"""]
    return "\n".join(lines)


def main(args):
    text = emit(Path(args[0]))
    if args[1:2] == ["--verify"]:
        if text not in Path(args[2]).read_text():
            raise ValueError(f"{args[2]} does not match the gaps, sizes and addresses of {args[0]}")
    else:
        print(text)


if __name__ == "__main__":
    main(sys.argv[1:])
