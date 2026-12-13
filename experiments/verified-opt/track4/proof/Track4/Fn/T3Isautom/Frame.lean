import Track4.Fn.T3Isautom.Prog
import Track4.Fn.T3Isautom.PureMain
import Track4.Fn.KStep
import Kraken.Tactics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `t3_isautom`: frame, register maps and exits (Tier A, any layout)

`iaProg` is `chunk058` (`t3_isautom`, 61 directives) as a literal program. Indices:
0..6 prologue (`push rbx, rbp, r12`; `r9d = ecx`; `r8d = r8d`; `r10d = 0`; `r11 = rdi`),
7 `.Lia_row` (head), 19 `.Lia_bits` (head), 39 `.Lia_word`, 45 `.Lia_next`,
49 `.Lia_true` (`mov $1, eax` at 50), 55 `.Lia_false` (`xor eax, eax` at 56).

The memory never changes after the three pushes: `Fr3` is the frame with the saved
registers, the 72 unused bytes of the 96-byte reservation, the return address and the caller's
memory `Rest` (graph cells, `perm` cells, `R`).
-/

namespace Track3.Isautom

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- The frame after the three pushes (rsp = `r - 24`). -/
def Fr3 (r : BitVec 64) (b0 b1 b2 : Int) (ra : Int64) (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  cell 8 (r - 8#64) b0 ⋆ (cell 8 (r - 16#64) b1 ⋆ (cell 8 (r - 24#64) b2 ⋆
    (Owned 72 (r - 96#64) ⋆ (RetCell ra r ⋆ Rest))))

/-- The final state: returned to `ra` (SysV, 96 bytes), `eax` the boolean `b`. -/
def Done (t : MachineData) (Rest : Mem 64 → Prop) (ra : Int64) (b : Bool)
    (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 96 Rest ra t st.data ∧
  st.data.regs.rax.toBitVec.setWidth 32 = (if b then 1#32 else 0#32)

/-- What stays fixed in the body: stack pointer, direction flag, memory, `r13..r15`. -/
structure Fix (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64
  df : s.df = false
  mem : s.dmem =⋆ Fr3 t.regs.rsp.toBitVec t.regs.rbx.toBitVec.toInt t.regs.rbp.toBitVec.toInt
    t.regs.r12.toBitVec.toInt ra Rest
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15

theorem owned_of_cell {k : Nat} {a : BitVec 64} {v : Int} {m : Mem 64} (h : cell k a v m) :
    Owned k a m := ⟨_, Int.toBytes_length k v, h⟩

theorem ofInt_toInt_bytes (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

/-- Back to the caller's view. -/
theorem fr3_ret {m : Mem 64} {r : BitVec 64} {b0 b1 b2 : Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr3 r b0 b1 b2 ra Rest) : m =⋆ Owned 8 r ⋆ (Reserve 96 r ⋆ Rest) := by
  unfold Fr3 at h
  have h' : m =⋆ Owned 8 (r - 8#64) ⋆ (Owned 8 (r - 16#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 72 (r - 96#64) ⋆ (Owned 8 r ⋆ Rest)))) :=
    sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h) h) h
  have e : Reserve 96 r = Owned 72 (r - 96#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 8 (r - 16#64) ⋆ Owned 8 (r - 8#64))) := by
    rw [Reserve, show (96 : Nat) = 72 + (8 + (8 + 8)) from rfl, Owned.split 72 _ _ (by omega),
      Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
      show r - BitVec.ofNat 64 (72 + (8 + (8 + 8))) = r - 96#64 from rfl,
      show r - 96#64 + BitVec.ofNat 64 72 = r - 24#64 by bv_omega,
      show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by bv_omega,
      show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega]
  rw [e]
  have e2 : (Owned 8 r ⋆ ((Owned 72 (r - 96#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 8 (r - 16#64) ⋆ Owned 8 (r - 8#64)))) ⋆ Rest)) =
      (Owned 8 (r - 8#64) ⋆ (Owned 8 (r - 16#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 72 (r - 96#64) ⋆ (Owned 8 r ⋆ Rest))))) := by ac_rfl
  rw [e2]; exact h'

/-- The caller's view at the entry, split for the three pushes. -/
theorem fr3_entry {m : Mem 64} {r : BitVec 64} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 96 r ⋆ Rest)) :
    m =⋆ Owned 8 (r - 8#64) ⋆ (Owned 8 (r - 16#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 72 (r - 96#64) ⋆ (RetCell ra r ⋆ Rest)))) := by
  have e : Reserve 96 r = Owned 72 (r - 96#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 8 (r - 16#64) ⋆ Owned 8 (r - 8#64))) := by
    rw [Reserve, show (96 : Nat) = 72 + (8 + (8 + 8)) from rfl, Owned.split 72 _ _ (by omega),
      Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
      show r - BitVec.ofNat 64 (72 + (8 + (8 + 8))) = r - 96#64 from rfl,
      show r - 96#64 + BitVec.ofNat 64 72 = r - 24#64 by bv_omega,
      show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by bv_omega,
      show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega]
  rw [e] at h
  have e2 : (RetCell ra r ⋆ ((Owned 72 (r - 96#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 8 (r - 16#64) ⋆ Owned 8 (r - 8#64)))) ⋆ Rest)) =
      (Owned 8 (r - 8#64) ⋆ (Owned 8 (r - 16#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 72 (r - 96#64) ⋆ (RetCell ra r ⋆ Rest))))) := by ac_rfl
  rw [e2] at h; exact h

/-! ## Loads from the frame -/

theorem ld_b0 {m : Mem 64} {r : BitVec 64} {b0 b1 b2 : Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr3 r b0 b1 b2 ra Rest) : ∃ F, m =⋆ Eq ((Int.toBytes 8 b0).At (r - 8#64)) ⋆ F :=
  ⟨_, h⟩

theorem ld_b1 {m : Mem 64} {r : BitVec 64} {b0 b1 b2 : Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr3 r b0 b1 b2 ra Rest) : ∃ F, m =⋆ Eq ((Int.toBytes 8 b1).At (r - 16#64)) ⋆ F := by
  unfold Fr3 at h; rw [sep_comm_l] at h; exact ⟨_, h⟩

theorem ld_b2 {m : Mem 64} {r : BitVec 64} {b0 b1 b2 : Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr3 r b0 b1 b2 ra Rest) : ∃ F, m =⋆ Eq ((Int.toBytes 8 b2).At (r - 24#64)) ⋆ F := by
  unfold Fr3 at h
  refine ⟨cell 8 (r - 8#64) b0 ⋆ (cell 8 (r - 16#64) b1 ⋆ (Owned 72 (r - 96#64) ⋆
    (RetCell ra r ⋆ Rest))), ?_⟩
  have e : (Eq ((Int.toBytes 8 b2).At (r - 24#64)) ⋆ (cell 8 (r - 8#64) b0 ⋆
      (cell 8 (r - 16#64) b1 ⋆ (Owned 72 (r - 96#64) ⋆ (RetCell ra r ⋆ Rest))))) =
      (cell 8 (r - 8#64) b0 ⋆ (cell 8 (r - 16#64) b1 ⋆ (cell 8 (r - 24#64) b2 ⋆
      (Owned 72 (r - 96#64) ⋆ (RetCell ra r ⋆ Rest))))) := by unfold cell; ac_rfl
  rw [e]; exact h

theorem ld_ret {m : Mem 64} {r : BitVec 64} {b0 b1 b2 : Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr3 r b0 b1 b2 ra Rest) : ∃ F, m =⋆ RetCell ra r ⋆ F := by
  unfold Fr3 at h
  refine ⟨cell 8 (r - 8#64) b0 ⋆ (cell 8 (r - 16#64) b1 ⋆ (cell 8 (r - 24#64) b2 ⋆
    (Owned 72 (r - 96#64) ⋆ Rest))), ?_⟩
  have e : (RetCell ra r ⋆ (cell 8 (r - 8#64) b0 ⋆ (cell 8 (r - 16#64) b1 ⋆
      (cell 8 (r - 24#64) b2 ⋆ (Owned 72 (r - 96#64) ⋆ Rest))))) =
      (cell 8 (r - 8#64) b0 ⋆ (cell 8 (r - 16#64) b1 ⋆ (cell 8 (r - 24#64) b2 ⋆
      (Owned 72 (r - 96#64) ⋆ (RetCell ra r ⋆ Rest))))) := by ac_rfl
  rw [e]; exact h

/-- The caller's memory: `M * n` graph words, `n` perm cells, the rest. -/
abbrev IRest (R : Mem 64 → Prop) (n M : Nat) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pp : BitVec 64) (perm : Array Nat) : Mem 64 → Prop :=
  CellsAt 8 g (fun k => (gw k).toInt) (M * n) ⋆ (CellsAt 4 pp (fun k => (perm[k]! : Int)) n ⋆ R)

theorem pull_g {m : Mem 64} {A B C D E X F G R : Mem 64 → Prop}
    (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ ((X ⋆ F) ⋆ (G ⋆ R))))))) :
    m =⋆ X ⋆ (F ⋆ (G ⋆ R) ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E))))) := by
  have e : (X ⋆ (F ⋆ (G ⋆ R) ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))))) =
      A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ ((X ⋆ F) ⋆ (G ⋆ R)))))) := by ac_rfl
  rw [e]; exact h

theorem pull_p {m : Mem 64} {A B C D E X F G R : Mem 64 → Prop}
    (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (G ⋆ ((X ⋆ F) ⋆ R))))))) :
    m =⋆ X ⋆ (F ⋆ (G ⋆ R) ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E))))) := by
  have e : (X ⋆ (F ⋆ (G ⋆ R) ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))))) =
      A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (G ⋆ ((X ⋆ F) ⋆ R)))))) := by ac_rfl
  rw [e]; exact h

theorem ld_g {m : Mem 64} {r : BitVec 64} {b0 b1 b2 : Int} {ra : Int64} {R : Mem 64 → Prop}
    {n M : Nat} {g : BitVec 64} {gw : Nat → BitVec 64} {pp : BitVec 64} {perm : Array Nat}
    (h : m =⋆ Fr3 r b0 b1 b2 ra (IRest R n M g gw pp perm)) {k : Nat} (hk : k < M * n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (gw k).toInt).At (cellAddr 8 g k)) ⋆ F := by
  obtain ⟨F, hF⟩ := Track4.CellsAt.extract (k := 8) (a := g) (vs := fun k => (gw k).toInt) hk
  unfold Fr3 IRest at h
  rw [hF] at h
  exact ⟨_, pull_g h⟩

theorem ld_p {m : Mem 64} {r : BitVec 64} {b0 b1 b2 : Int} {ra : Int64} {R : Mem 64 → Prop}
    {n M : Nat} {g : BitVec 64} {gw : Nat → BitVec 64} {pp : BitVec 64} {perm : Array Nat}
    (h : m =⋆ Fr3 r b0 b1 b2 ra (IRest R n M g gw pp perm)) {k : Nat} (hk : k < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (perm[k]! : Int)).At (cellAddr 4 pp k)) ⋆ F := by
  obtain ⟨F, hF⟩ := Track4.CellsAt.extract (k := 4) (a := pp)
    (vs := fun k => (perm[k]! : Int)) hk
  unfold Fr3 IRest at h
  rw [hF] at h
  exact ⟨_, pull_p h⟩

end Track3.Isautom
