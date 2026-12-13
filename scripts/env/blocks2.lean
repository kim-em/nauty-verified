import NautyVerified.Source.Shared
open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs NautyVerified.Source
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Foundation.Numbers
#eval show IO Unit from do
  let dg := globalenv dense.locals
  let sg := globalenv sparse.locals
  for (j, s) in dense.names do
    let p := PArith.BinPos.Pos.of_nat j
    IO.println s!"D {s} {j} {(Genv.find_symbol dg.genv_genv p).map PArith.BinPos.Pos.to_nat}"
  for (j, s) in sparse.names do
    let p := PArith.BinPos.Pos.of_nat j
    IO.println s!"S {s} {j} {(Genv.find_symbol sg.genv_genv p).map PArith.BinPos.Pos.to_nat}"
