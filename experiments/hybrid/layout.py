"""Render the concrete layout from linked addresses for the portable AST."""
import sys
from pathlib import Path

from extract import extract

# The optional name gives the layout of the same leaf program in another ELF.
layout = sys.argv[2] if len(sys.argv) > 2 else "linkedLeafLayout"
# Optionally another program and the symbol it is decoded from.
program = sys.argv[3] if len(sys.argv) > 3 else "leafProgram"
symbol_name = sys.argv[4] if len(sys.argv) > 4 else "nextelement"
start, _, sizes, addresses = extract(Path(sys.argv[1]), symbol_name)
# Another program's sizes get their own name, so both layouts can share a module.
table = "sizes" if program == "leafProgram" else f"{program}Sizes"
print(f"""
private def {table} : Array Nat := #{sizes}

@[instance_reducible] def {layout} : Kraken.WellFormedLayout {program} where
  start := {start}
  instrSize i := max 1 ({table}[i]?.getD 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

example : (List.range {program}.length).map ({layout}.apply {program}).addrOf =
    {addresses} := by decide +kernel
""")
