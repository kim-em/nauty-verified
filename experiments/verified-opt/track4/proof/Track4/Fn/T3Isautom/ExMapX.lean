import Track4.Fn.T3Isautom.ExP2

/-! # `t3_iaex`: the state of phase 2's bit loops (`.Lex_bA` 143, `.Lex_bB` 164) -/

namespace Track3.Isautom.Ex

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (cellAddr)

/-- Map X: Map I, `r10 = &g[pi][0]` (row `perm[i]`), `rax = x` (the pending bits). -/
structure MapX (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (w lim : Nat) (Mw : BitVec 64) (i pi : Nat) (x : BitVec 64)
    (s : MachineData) : Prop where
  mi : MapI t ra Rest n M g pp w lim Mw i s
  r10 : s.regs.r10.toBitVec = cellAddr 8 g (M * pi)
  rax : s.regs.rax.toBitVec = x

end Track3.Isautom.Ex
