import Track4.Sp.Fn.T3NvReadE.Parse
import Track4.Sp.Fn.T3NvReadE.Loop2
import Track4.Sp.Fn.T3NvReadE.Done

/-!
# `t3s_nv_read_e`: the whole body (any layout)

`ne_body`: from the entry, `FastE` (returned through `.Lre_done` after `m + 1` readings, the first
`m` stored in `e[k..k+m)`) or `Old` at the fallback target `tgt = addrOf 162 + -54990`, with
nothing written. `ne_loop` is `.Lre_loop`, by induction on `nde - (k + j)`, with the invariant
`LInv` (`j` values stored, the `(j+1)`-th in `eax`).
-/

namespace Track3.SpNvReadE

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (cell CellsAt cellAddr upd)
open Track4.Sp.IO Track4.Sp.Fn
open Track3.SpNvRead (Hid In Fix Old Acc fast_reads)

/-- The frame below the slots: `Reserve 0`, the slot `104(%rsp)` (the caller's `96`) = `pe`, the
cells of `e` and the rest `R`. -/
def LG (t : MachineData) (R : Mem 64 → Prop) (pe nde : Nat) (ev : Nat → Int) : Mem 64 → Prop :=
  Reserve 0 t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 104) (pe : Int) ⋆
    (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ R))

/-- The memory around the input state during the loop. -/
def LM (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (pe nde c : Nat) (ev : Nat → Int) :
    Mem 64 → Prop :=
  RetCell ra t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆ LG t R pe nde ev)

/-- `LM` without the cells of `e`. -/
def LX (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (pe c : Nat) (q len eof : Nat)
    (buf : List UInt8) : Mem 64 → Prop :=
  cell 8 inposA q ⋆ (cell 8 inlenA len ⋆ (cell 4 ineofA eof ⋆ (Eq (buf.At inbufA) ⋆
    (RetCell ra t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 104) (pe : Int) ⋆ R)))))))

section Mem
variable {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {pe nde c q len eof : Nat}
  {buf : List UInt8} {ev : Nat → Int} {m : Mem 64}

theorem a8_16 (x : BitVec 64) : x + 8 + 16 = x + 24 := by rw [BitVec.add_assoc]; rfl
theorem a8_96 (x : BitVec 64) : x + 8 + 96 = x + 104 := by rw [BitVec.add_assoc]; rfl

theorem lm_entry (h : m =⋆ IMem (RdG ra (EFr (t.regs.rsp.toBitVec + 8) pe nde c ev ⋆ R) t) q len
    eof buf) : m =⋆ IMem (LM t ra R pe nde c ev) q len eof buf := by
  unfold RdG EFr at h; rw [a8_16, a8_96] at h; unfold LM LG; unfold IMem at h ⊢; ecancel

theorem lm_cells (h : m =⋆ IMem (LM t ra R pe nde c ev) q len eof buf) :
    m =⋆ CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ LX t ra R pe c q len eof buf := by
  unfold LM LG IMem at h; unfold LX; ecancel

theorem lm_uncells (h : m =⋆ CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ LX t ra R pe c q len eof buf) :
    m =⋆ IMem (LM t ra R pe nde c ev) q len eof buf := by
  unfold LX at h; unfold LM LG IMem; ecancel

theorem lm_k (h : m =⋆ IMem (LM t ra R pe nde c ev) q len eof buf) :
    m =⋆ cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆
      IMem (RetCell ra t.regs.rsp.toBitVec ⋆ LG t R pe nde ev) q len eof buf := by
  unfold LM at h; unfold IMem at h ⊢; ecancel

theorem lm_pe (h : m =⋆ IMem (LM t ra R pe nde c ev) q len eof buf) :
    m =⋆ cell 8 (t.regs.rsp.toBitVec + 104) (pe : Int) ⋆
      IMem (RetCell ra t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆
        (Reserve 0 t.regs.rsp.toBitVec ⋆ (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ R)))) q len
        eof buf := by
  unfold LM LG at h; unfold IMem at h ⊢; ecancel

end Mem

end Track3.SpNvReadE
