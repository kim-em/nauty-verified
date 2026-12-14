import Track4.Sp.Fn.T3Targetcell.Contract
import Track4.Sp.Fn.T3Targetcell.SegScan
import Track4.Sp.Fn.T3Targetcell.SegZ

/-!
# Track 3's sparse iteration 1: `t3s_targetcell`'s obligation, proved

`sparse_t3s_targetcell_spec : T3sTargetcellSpec`: `sparse_t3s_targetcell_of_segs` with ST2's
`segS_ok`, `segScanned'_ok` (`SegScanned'` is `SegScannedSC`) and `segZ_ok`.
-/

namespace Track3.SpTargetcell

/-- **`t3s_targetcell` meets `TargetcellSgC` at `0x40d730`**, given gcc's `targetcell_sg`'s
contract at `0x409610` (`T3sTargetcellSpec`). -/
theorem sparse_t3s_targetcell_spec : T3sTargetcellSpec :=
  sparse_t3s_targetcell_of_segs (fun {_} => segS_ok) (fun {_} => segScanned'_ok)
    (fun {_} => segZ_ok)

end Track3.SpTargetcell
