"""Extract the complete linked automorphism routine and instruction layout."""
import argparse
from pathlib import Path

from extract_split import emit_layout, emit_program, extract


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    args = parser.parse_args()
    start, _, lines, pcs, sizes = extract(args.elf, "isautom", prefix="A")
    lines[0] = "isautom:"
    print("import Kraken.X64.Parser\nimport Kraken.X64.OmniSemantics")
    print("open Kraken.X64.Parser\nnamespace NautyVerified.Standalone")
    emit_program("automProgram", lines)
    emit_layout("automLayout", "automProgram", start, pcs, sizes)
    print("end NautyVerified.Standalone")


if __name__ == "__main__":
    main()
