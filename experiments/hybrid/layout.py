"""Render the concrete layout from linked addresses for the portable AST."""
import sys
from pathlib import Path

from extract import extract

start, _, sizes, addresses = extract(Path(sys.argv[1]))
print(f"""
private def sizes : Array Nat := #{sizes}

@[instance_reducible] def linkedLeafLayout : Kraken.WellFormedLayout leafProgram where
  start := {start}
  instrSize i := max 1 (sizes[i]?.getD 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

example : (List.range leafProgram.length).map (linkedLeafLayout.apply leafProgram).addrOf =
    {addresses} := by decide +kernel
""")
