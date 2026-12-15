import Track4.Sp.Fn.IsautomSgMark
import Track4.Sp.Fn.T3Isautom.Blk

/-!
# `t3s_isautom`: the states of the body (any layout of `iaProg`)

The body's memory is gcc's `isautom_sg`'s `BodyMem` (`IsautomSgBase.lean`): 15 frame cells below
the entry `rsp` `r`, of which `t3s_isautom` uses the top five for its pushes (`rbx` in slot 14,
`rbp` 13, `r12` 12, `r14` 11, `r15` 10; `SavedS`), the rest being whatever the caller left. The
graph, `perm`, the marks and the stamp are `IsoX` as in gcc's proof, so its loads, stores and
row facts (`MarkInv`, `RowF`, `RowsOk`, `rowok_of_chk`, `not_rowok`, `res_false`) apply as they
are. The stamp cell keeps the entry value `v0` until the exit stores `%dx` there.

The visit order is gcc's: `.Lia_i` takes `i = 0, 1, …, n-1`, and each x4 loop takes
`j = 0, 1, …, d-1` (entry into slot `(4 - d mod 4) mod 4` with `%rcx` moved back by as many cells,
so that slot `s` reads `e[v + j]` at `4 s(%rcx)`). `MarkS s j` / `ChkS s j` carry
`(s + (d - j)) % 4 = 0`; every read is an entry of the row (`j < d`), as in gcc.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track3.SpIsautom

open Track4 (CellsAt cell cellAddr arrInt)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg

/-- The saved registers in the frame's slots 10..14. -/
def SavedS (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 14 = t.regs.rbx.toBitVec.toInt ∧ vs 13 = t.regs.rbp.toBitVec.toInt ∧
  vs 12 = t.regs.r12.toBitVec.toInt ∧ vs 11 = t.regs.r14.toBitVec.toInt ∧
  vs 10 = t.regs.r15.toBitVec.toInt

section
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)

/-- The facts fixed for the whole body: the frame, the statics, the bounds, the entry stamp. -/
structure Gk (v0 : Nat) (vs : Nat → Int) : Prop where
  sv : SavedS t vs
  ncap : n ≤ (b .vmark1Sz).toNat
  mp0 : 0 ≤ b .vmark1
  mpb : (b .vmark1).toNat + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47
  n0 : 0 < n
  nlt : n < 2 ^ 30
  perm : ∀ x < n, perm[x]! < n
  bnd : SgBounds sg L n G.neighbors.size
  v1 : 1 ≤ v0
  vn : v0 + n ≤ 32000

/-- The registers fixed for the whole body (`nn` = `n`). -/
structure Fx (nn : Nat) (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40
  r13 : s.regs.r13 = t.regs.r13
  rsi : s.regs.rsi.toBitVec = pp
  r9 : s.regs.r9.toBitVec = L.v
  r10 : s.regs.r10.toBitVec = L.d
  r11 : s.regs.r11.toBitVec = L.e
  rdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1)
  r14 : s.regs.r14.toBitVec = BitVec.ofNat 64 nn
  r15 : s.regs.r15.toBitVec.setWidth 32 = 0#32

/-- `Fx` again, after steps that leave its registers alone. -/
macro "fxOf" h:term : term => `(⟨($h).df, ($h).rsp, ($h).r13, ($h).rsi, ($h).r9, ($h).r10,
  ($h).r11, ($h).rdi, ($h).r14, ($h).r15⟩)

/-- The body's memory with marks `mk` and the entry stamp `v0` in its cell. -/
abbrev BM (vs : Nat → Int) (v0 : Nat) (mk : Nat → Int) : Mem 64 → Prop :=
  BodyMem t.regs.rsp.toBitVec vs ra
    (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
      (cell 2 vmark1ValA v0) Z)

variable [WellFormedLayout iaProg]

/-- `.Lia_i` (22): row `c` next, stamp `stp`. -/
def Head (v0 c : Nat) (st : MachineState) : Prop :=
  st.pc = iaProg.toExecutable.addrOf 22 ∧ ∃ (vs : Nat → Int) (stp : Nat) (mk : Nat → Int),
    Gk t G sg L perm b v0 vs ∧ Fx t L pp b n st.data ∧
    st.data.regs.r12.toBitVec = BitVec.ofNat 64 c ∧
    st.data.regs.rdx.toBitVec = BitVec.ofNat 64 stp ∧
    MOk (b .vmark1Sz).toNat stp mk ∧ stp ≤ v0 + c ∧ c < n ∧ RowsOk G perm c ∧
    st.data.dmem =⋆ BM t ra G sg L pp perm Z b vs v0 mk

/-- `.Lia_next` (107): row `c` done, the rows up to `c` pass. -/
def Next (v0 c : Nat) (st : MachineState) : Prop :=
  st.pc = iaProg.toExecutable.addrOf 107 ∧ ∃ (vs : Nat → Int) (stp : Nat) (mk : Nat → Int),
    Gk t G sg L perm b v0 vs ∧ Fx t L pp b n st.data ∧
    st.data.regs.r12.toBitVec = BitVec.ofNat 64 c ∧
    st.data.regs.rdx.toBitVec = BitVec.ofNat 64 stp ∧
    MOk (b .vmark1Sz).toNat stp mk ∧ stp ≤ v0 + (c + 1) ∧ c < n ∧ RowsOk G perm (c + 1) ∧
    st.data.dmem =⋆ BM t ra G sg L pp perm Z b vs v0 mk

/-- `.Lia_ret` (115): `eax` the answer `res`, stamp `stp` still in `%dx`. -/
def Ret (v0 : Nat) (res : Bool) (st : MachineState) : Prop :=
  st.pc = iaProg.toExecutable.addrOf 115 ∧ ∃ (vs : Nat → Int) (stp : Nat) (mk : Nat → Int),
    Gk t G sg L perm b v0 vs ∧ Fx t L pp b n st.data ∧
    st.data.regs.rax.toBitVec.setWidth 32 = (if res then 1#32 else 0#32) ∧
    st.data.regs.rdx.toBitVec = BitVec.ofNat 64 stp ∧
    MOk (b .vmark1Sz).toNat stp mk ∧
    res = Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph G) perm ∧
    st.data.dmem =⋆ BM t ra G sg L pp perm Z b vs v0 mk

/-- An exit (`k` = 111: true, 113: false) with the answer `res`. -/
def ExitAt (v0 k : Nat) (res : Bool) (st : MachineState) : Prop :=
  st.pc = iaProg.toExecutable.addrOf k ∧ ∃ (vs : Nat → Int) (stp : Nat) (mk : Nat → Int),
    Gk t G sg L perm b v0 vs ∧ Fx t L pp b n st.data ∧
    st.data.regs.rdx.toBitVec = BitVec.ofNat 64 stp ∧
    MOk (b .vmark1Sz).toNat stp mk ∧
    res = Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph G) perm ∧
    st.data.dmem =⋆ BM t ra G sg L pp perm Z b vs v0 mk

/-- The registers of row `c`'s two loops (`d = degree c`, stamp `stn`). -/
structure RR (c stn : Nat) (s : MachineData) : Prop where
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 c
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 stn
  rbx : s.regs.rbx.toBitVec =
    BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)

/-- `RR` again, after steps that leave its registers alone. -/
macro "rrOf" h:term : term => `(⟨($h).r12, ($h).rdx, ($h).rbx⟩)

/-- Marking slot `s` (`mI s`; `s = 4`: the back edge) with `j` entries of row `c` marked. -/
def MarkS (v0 c s j : Nat) (st : MachineState) : Prop :=
  st.pc = iaProg.toExecutable.addrOf (mI s) ∧ ∃ (vs : Nat → Int) (stn : Nat) (mk : Nat → Int),
    Gk t G sg L perm b v0 vs ∧ Fx t L pp b n st.data ∧ RR G c stn st.data ∧ RowF G perm c ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 G.offsets[perm[c]!]! ∧
    st.data.regs.rcx.toBitVec + BitVec.ofNat 64 (4 * s) = cellAddr 4 L.e (G.offsets[c]! + j) ∧
    st.data.regs.rbp.toBitVec = cellAddr 4 L.e (G.offsets[c]! +
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) ∧
    s ≤ 4 ∧ j ≤ (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c ∧
    (s < 4 → j < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) ∧
    (s + ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c - j)) % 4 = 0 ∧
    1 ≤ stn ∧ stn ≤ v0 + (c + 1) ∧ MarkInv G perm b c j stn mk ∧
    0 < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c ∧
    st.data.dmem =⋆ BM t ra G sg L pp perm Z b vs v0 mk

/-- Checking slot `s` (`cI s`; `s = 4`: the back edge) with `j` entries of row `perm[c]`
checked. -/
def ChkS (v0 c s j : Nat) (st : MachineState) : Prop :=
  st.pc = iaProg.toExecutable.addrOf (cI s) ∧ ∃ (vs : Nat → Int) (stn : Nat) (mk : Nat → Int),
    Gk t G sg L perm b v0 vs ∧ Fx t L pp b n st.data ∧ RR G c stn st.data ∧ RowF G perm c ∧
    st.data.regs.rcx.toBitVec + BitVec.ofNat 64 (4 * s) =
      cellAddr 4 L.e (G.offsets[perm[c]!]! + j) ∧
    st.data.regs.rbp.toBitVec = cellAddr 4 L.e (G.offsets[perm[c]!]! +
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) ∧
    s ≤ 4 ∧ j ≤ (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c ∧
    (s < 4 → j < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) ∧
    (s + ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c - j)) % 4 = 0 ∧
    1 ≤ stn ∧ stn ≤ v0 + (c + 1) ∧
    MarkInv G perm b c ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) stn mk ∧
    (∀ j' < j, mk ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[perm[c]!]! + j')) = stn) ∧
    st.data.dmem =⋆ BM t ra G sg L pp perm Z b vs v0 mk

/-- The checking loop's entry (72): row `c` marked. -/
def ChkE (v0 c : Nat) (st : MachineState) : Prop :=
  st.pc = iaProg.toExecutable.addrOf 72 ∧ ∃ (vs : Nat → Int) (stn : Nat) (mk : Nat → Int),
    Gk t G sg L perm b v0 vs ∧ Fx t L pp b n st.data ∧ RR G c stn st.data ∧ RowF G perm c ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 G.offsets[perm[c]!]! ∧
    1 ≤ stn ∧ stn ≤ v0 + (c + 1) ∧
    MarkInv G perm b c ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) stn mk ∧
    0 < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c ∧
    st.data.dmem =⋆ BM t ra G sg L pp perm Z b vs v0 mk

/-- `.Lia_do` after the stamp moved (35): row `c` to mark, every mark below the stamp `stn`. -/
def DoS (v0 c : Nat) (st : MachineState) : Prop :=
  st.pc = iaProg.toExecutable.addrOf 35 ∧ ∃ (vs : Nat → Int) (stn : Nat) (mk : Nat → Int),
    Gk t G sg L perm b v0 vs ∧ Fx t L pp b n st.data ∧ RR G c stn st.data ∧ RowF G perm c ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 perm[c]! ∧
    0 < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c ∧
    1 ≤ stn ∧ stn ≤ v0 + (c + 1) ∧ (∀ x < (b .vmark1Sz).toNat, 0 ≤ mk x ∧ mk x < stn) ∧
    st.data.dmem =⋆ BM t ra G sg L pp perm Z b vs v0 mk

end

end Track3.SpIsautom
