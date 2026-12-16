import Track4.Fn.T3Targetcell.SegRLib
import Track4.Fn.T3Targetcell.TcRProg

/-!
# `t3_tcR` (iteration 11, TC2b): program points and register maps

`t3_tcR` (`t3tcRProg`, chunk070 at `0x40a980`) is the body of `t3_targetcell`'s row `v2` from
the P/W choice on, out of line. `t3_targetcell` jumps to it from directive 107 (`jmp` rel32
`+1763`, `tR`), with `MapWc`. It leaves by a rel32 `jmp` to `.Ltc_R_store` (`kRstore`) from P,
Wv and W1w, to `t3_tp1` (`rXT`, the P1 loop out of line since iteration 16) from `.Ltr_P1s`, or to
`.Ltc_W2init` (`kW1x`) from `.Ltr_W2j` (several words, `2k > nw`).
The exits are the `rX*` addresses below; for the dense image's layouts they are the `tA`
addresses (`TcRWhole.lean`). Directive indices `r*` of `t3tcRProg`.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64

abbrev rH : Nat := 0          -- entry: `cmpl %r11d, 4(%r13,%rax,4)` (ptn[s+1] > level?)
abbrev rPs : Nat := 16        -- `cmpq %rdi, %r9` (same word?) after P's setup
abbrev rP : Nat := 18         -- `.Ltr_P` (head, bottom-tested: rcx v1, rdx c2)
abbrev rPx : Nat := 33        -- P's `jmp .Ltc_R_store`
abbrev rP1s : Nat := 34       -- `.Ltr_P1s`: `jmp t3_tp1` (directive 35; 37 .. 50 are dead since it16)
abbrev rW : Nat := 51         -- `.Ltr_W`
abbrev rW1 : Nat := 56        -- `.Ltr_W1` (head, do-while: rsi j)
abbrev rW1x : Nat := 66       -- after W1's `jg`: `cmpq %rdi, %r8`
abbrev rWk : Nat := 68        -- several words: `2 k` vs `nw`
abbrev rWv : Nat := 76        -- Wv's setup
abbrev rWvb : Nat := 79       -- `.Ltr_Wvb` (head, do-while: r9 j, r14 write pointer)
abbrev rWv4 : Nat := 95       -- `.Ltr_Wv4` (head, bottom-tested: rcx v1, rdx c2)
abbrev rWvout : Nat := 104    -- `.Ltr_Wvout` (head: rsi pair pointer)
abbrev rWvin : Nat := 113     -- `.Ltr_Wvin` (head: rsi pair pointer)
abbrev rWvd : Nat := 122      -- `.Ltr_Wvd`
abbrev rWvn : Nat := 125      -- `.Ltr_Wvnext`
abbrev rWvx : Nat := 129      -- Wv's `jmp .Ltc_R_store`
abbrev rW2j : Nat := 130      -- `.Ltr_W2j`
abbrev rW1w : Nat := 132      -- `.Ltr_W1w`
abbrev rW3 : Nat := 135       -- `.Ltr_W3` (head, do-while: rsi j, r10 ws)
abbrev rW4 : Nat := 149       -- `.Ltr_W4` (head, bottom-tested: rcx v1, rdx c2)
abbrev rW4x : Nat := 162      -- W1w's `jmp .Ltc_R_store`

section
variable [WellFormedLayout t3tcRProg]

/-- The address of directive `k` of `t3tcRProg`. -/
noncomputable abbrev rA (k : Nat) : Int64 := t3tcRProg.toExecutable.addrOf k

/-- The exits: `jmp .Ltc_R_store` from P, Wv, W1w; `jmp t3_tp1` from `.Ltr_P1s` (`rXT`, iteration
16); `jmp .Ltc_W2init` from `.Ltr_W2j`. -/
noncomputable abbrev rXP : Int64 := rA (rPx + 1) + -1562
noncomputable abbrev rXT : Int64 := rA (rP1s + 2) + 5684
noncomputable abbrev rXWv : Int64 := rA (rWvx + 1) + -1866
noncomputable abbrev rXW2 : Int64 := rA (rW2j + 2) + -2040
noncomputable abbrev rXW4 : Int64 := rA (rW4x + 1) + -1976

end

variable [WellFormedLayout t3tcProg]

/-- `t3_targetcell`'s `jmp t3_tcR` (directive 107), its target. -/
noncomputable abbrev tR : Int64 := tA 106 + 1763

end Track3.Targetcell
