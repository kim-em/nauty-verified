"""Extract the linked target policy with complete symbol byte coverage."""
import argparse
import re
from pathlib import Path

from extract_split import emit_layout, emit_program, extract


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--split-support", action="store_true",
                        help="extract the split symbol for the shared memory lemmas")
    args = parser.parse_args()

    if args.split_support:
        symbol, module = "nv_split_cell", "split"
    else:
        symbol, module = "nv_policy_before_target", "policy"
    start, _, lines, pcs, sizes = extract(args.elf, symbol, prefix="L" if args.split_support else "P")
    print("import Kraken.X64.Parser\nimport Kraken.X64.OmniSemantics")
    print("open Kraken.X64.Parser\nnamespace NautyVerified.Standalone")
    emit_program(f"{module}Program", lines)
    emit_layout(f"{module}Layout", f"{module}Program", start, pcs, sizes)
    print("end NautyVerified.Standalone")


if __name__ == "__main__":
    main()
