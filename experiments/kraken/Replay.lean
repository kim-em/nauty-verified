import Programs
import ReplayCore

def main : IO Unit := do
  for c in automCases do
    for (exe, table) in [(layoutO2.apply progO2, tableO2), (layoutOs.apply progOs, tableOs)] do
      IO.println (← checkedReplay exe table c)
