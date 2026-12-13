"""Extract the complete linked suffix of nauty_zalloc following malloc."""
import argparse
from pathlib import Path
import re

from extract import extract


def suffix(binary):
    _, rows, lengths, addresses = extract(binary, "nauty_zalloc")
    calls = [i for i, row in enumerate(rows) if row.strip().startswith("call")]
    if len(calls) != 1 or not re.fullmatch(r"  callq 0x[0-9a-f]+ <malloc@plt>", rows[calls[0]]):
        raise ValueError("expected exactly one direct call to malloc@plt")
    first = calls[0] + 1
    rows, lengths, addresses = rows[first:], lengths[first:], addresses[first:]
    # Give the four local branch targets the names used in the generic proof:
    # the 8-byte word loop, the byte-loop setup, the byte loop and the epilogue.
    names = {5: "words", 12: "tail", 14: "bytes", 21: "return"}
    if len(rows) != 25 or any(not rows[i].endswith(":") for i in names) or \
            sum(row.endswith(":") for row in rows) != len(names):
        raise ValueError("unexpected suffix structure")
    labels = {rows[i][:-1]: name for i, name in names.items()}
    rows = [re.sub(r"\bL\d+\b", lambda match: labels[match[0]], row) for row in rows]
    return rows, lengths, addresses


def generate(binary, ast):
    rows, lengths, addresses = suffix(binary)
    if ast is None:
        print("import Kraken.X64.Parser\nimport Kraken.X64.OmniSemantics\nopen Kraken.X64.Parser")
        print("def zeroProgram : Program := ⸨prog|")
        print("\n".join(rows))
        print("⸩")
        return
    print(f"""import ZeroAlloc

namespace NautyVerified.Hybrid.ZeroFill

def decoded : Program :=
{ast.read_text()}

/-- Equality with the instruction AST parsed from the entire linked suffix. -/
theorem linked_instructions : decoded = code := by decide +kernel

private def lengths : Array Nat := #{lengths}

@[instance_reducible] def linkedLayout : Kraken.WellFormedLayout decoded where
  start := {addresses[0]}
  instrSize i := max 1 (lengths[i]?.getD 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

theorem linked_addresses : (List.range decoded.length).map (linkedLayout.apply decoded).addrOf =
    {addresses} := by decide +kernel

/-- At the concrete linked return PC of malloc, native execution implements
    the zero-filled memory returned by the original CompCert Clight allocator. -/
theorem linked_zalloc : AllocatorCorrect (linkedLayout.apply decoded) {addresses[0]} := by
  exact @matches_clight linkedLayout

end NautyVerified.Hybrid.ZeroFill""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--ast", type=Path)
    args = parser.parse_args()
    generate(args.binary, args.ast)
