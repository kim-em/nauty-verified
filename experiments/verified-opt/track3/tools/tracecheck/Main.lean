import CM.Checker

def main (args : List String) : IO UInt32 := do
  let direct := (args.find? (·.startsWith "--direct=")).map (fun a => (a.drop 9).toString.toNat!)
    |>.getD 0
  let files := args.filter (fun a => !a.startsWith "--")
  let only := (args.find? (·.startsWith "--only=")).map (fun a => (a.drop 7).toString) |>.getD "all"
  IO.println s!"cmcheck only {only} direct {direct}"
  let maxRec := (args.find? (·.startsWith "--max=")).map (fun a => (a.drop 6).toString.toNat!) |>.getD 1000000
  for f in files do CM.checkFile f direct only maxRec
  return 0
