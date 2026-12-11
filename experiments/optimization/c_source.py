"""Materialize the experimental naugraph translation unit; keep upstream sources pinned."""
from pathlib import Path


def candidate_source(original):
    text = original.read_text()
    marker = '#include "nauty.h"'
    if text.count(marker) != 1:
        raise ValueError("expected one nauty header")
    # Keep CompCert's generated names for the anonymous stats and dispatch
    # structs identical in every unit by introducing the helper after the header.
    header = Path(__file__).resolve().with_name("popcount.h")
    return text.replace(marker, f'{marker}\n#undef POPCOUNT\n#include "{header}"')


if __name__ == "__main__":
    import sys
    Path(sys.argv[2]).write_text(candidate_source(Path(sys.argv[1])))
