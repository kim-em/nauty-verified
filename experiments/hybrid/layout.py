"""Render the concrete layout from linked addresses for the portable AST."""
import sys
from pathlib import Path

from extract import extract

start, _, sizes, addresses = extract(Path(sys.argv[1]))
# The optional name gives the layout of the same leaf program in another ELF.
layout = sys.argv[2] if len(sys.argv) > 2 else "linkedLeafLayout"
print(f"""
private def sizes : Array Nat := #{sizes}

@[instance_reducible] def {layout} : Kraken.WellFormedLayout leafProgram where
  start := {start}
  instrSize i := max 1 (sizes[i]?.getD 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

example : (List.range leafProgram.length).map ({layout}.apply leafProgram).addrOf =
    {addresses} := by decide +kernel
""")
