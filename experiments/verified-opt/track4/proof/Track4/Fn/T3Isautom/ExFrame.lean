import Track4.Fn.T3Isautom.Maps
import Track4.Fn.T3Isautom.ExLayout

/-!
# `t3_iaex`: the frame of the fast path (Tier A, any layout)

After the six pushes and `sub $8, %rsp` (`rsp = r - 56`): `FrS` holds the six saved registers,
the slot at `r - 56` (`S`: unused in phase 1, `64 w` in phase 2's row loops), the 40 unused bytes
of the 96-byte reservation, the return address and the caller's memory.
-/

namespace Track3.Isautom.Ex

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr)
open Track3.Isautom (IRest Done owned_of_cell)

set_option maxRecDepth 100000

def FrS (r : BitVec 64) (b0 b1 b2 b3 b4 b5 : Int) (S : Mem 64 → Prop) (ra : Int64)
    (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  cell 8 (r - 8#64) b0 ⋆ (cell 8 (r - 16#64) b1 ⋆ (cell 8 (r - 24#64) b2 ⋆
    (cell 8 (r - 32#64) b3 ⋆ (cell 8 (r - 40#64) b4 ⋆ (cell 8 (r - 48#64) b5 ⋆
    (S ⋆ (Owned 40 (r - 96#64) ⋆ (RetCell ra r ⋆ Rest))))))))

abbrev FrT (t : MachineData) (S : Mem 64 → Prop) (ra : Int64) (Rest : Mem 64 → Prop) :
    Mem 64 → Prop :=
  FrS t.regs.rsp.toBitVec t.regs.rbx.toBitVec.toInt t.regs.rbp.toBitVec.toInt
    t.regs.r12.toBitVec.toInt t.regs.r13.toBitVec.toInt t.regs.r14.toBitVec.toInt
    t.regs.r15.toBitVec.toInt S ra Rest

/-- Phase 1's frame (the old `Fix` at `rsp = r - 56`; `r13..r15` untouched). -/
structure Fix (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64
  df : s.df = false
  mem : s.dmem =⋆ FrT t (Owned 8 (t.regs.rsp.toBitVec - 56#64)) ra Rest
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15

/-- Phase 2's frame, slot `S`. -/
structure Fix2 (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (S : Mem 64 → Prop)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64
  df : s.df = false
  mem : s.dmem =⋆ FrT t S ra Rest

theorem sep_of_eq {m : Mem 64} {P Q : Mem 64 → Prop} (e : P = Q) (h : m =⋆ P) : m =⋆ Q :=
  e ▸ h

theorem rot2 {m : Mem 64} {A1 A2 W : Mem 64 → Prop} (h : m =⋆ (A1 ⋆ (A2 ⋆ W))) :
    m =⋆ (A2 ⋆ (A1 ⋆ W)) := by ecancel

theorem rot3 {m : Mem 64} {A1 A2 A3 W : Mem 64 → Prop} (h : m =⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ W)))) :
    m =⋆ (A3 ⋆ (A1 ⋆ (A2 ⋆ W))) := by ecancel

theorem rot4 {m : Mem 64} {A1 A2 A3 A4 W : Mem 64 → Prop} (h : m =⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ W))))) :
    m =⋆ (A4 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ W)))) := by ecancel

theorem rot5 {m : Mem 64} {A1 A2 A3 A4 A5 W : Mem 64 → Prop} (h : m =⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ W)))))) :
    m =⋆ (A5 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ W))))) := by ecancel

theorem rot6 {m : Mem 64} {A1 A2 A3 A4 A5 A6 W : Mem 64 → Prop} (h : m =⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ W))))))) :
    m =⋆ (A6 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ W)))))) := by ecancel

theorem rot7 {m : Mem 64} {A1 A2 A3 A4 A5 A6 A7 W : Mem 64 → Prop} (h : m =⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ W)))))))) :
    m =⋆ (A7 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ W))))))) := by ecancel

theorem rot8 {m : Mem 64} {A1 A2 A3 A4 A5 A6 A7 A8 W : Mem 64 → Prop} (h : m =⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ W))))))))) :
    m =⋆ (A8 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ W)))))))) := by ecancel

theorem rot9 {m : Mem 64} {A1 A2 A3 A4 A5 A6 A7 A8 A9 W : Mem 64 → Prop} (h : m =⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ W)))))))))) :
    m =⋆ (A9 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ W))))))))) := by ecancel

theorem rot10 {m : Mem 64} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 W : Mem 64 → Prop} (h : m =⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ W))))))))))) :
    m =⋆ (A10 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ W)))))))))) := by ecancel

section
variable {m : Mem 64} {r : BitVec 64} {b0 b1 b2 b3 b4 b5 : Int} {S : Mem 64 → Prop} {ra : Int64}
  {Rest : Mem 64 → Prop}

theorem ld_b0 (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 b0).At (r - 8#64)) ⋆ F := ⟨_, h⟩

theorem ld_b1 (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 b1).At (r - 16#64)) ⋆ F := by
  unfold FrS cell at h; exact ⟨_, rot2 h⟩

theorem ld_b2 (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 b2).At (r - 24#64)) ⋆ F := by
  unfold FrS cell at h; exact ⟨_, rot3 h⟩

theorem ld_b3 (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 b3).At (r - 32#64)) ⋆ F := by
  unfold FrS cell at h; exact ⟨_, rot4 h⟩

theorem ld_b4 (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 b4).At (r - 40#64)) ⋆ F := by
  unfold FrS cell at h; exact ⟨_, rot5 h⟩

theorem ld_b5 (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 b5).At (r - 48#64)) ⋆ F := by
  unfold FrS cell at h; exact ⟨_, rot6 h⟩

theorem ld_ret (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra Rest) : ∃ F, m =⋆ RetCell ra r ⋆ F := by
  unfold FrS at h; exact ⟨_, rot9 h⟩

theorem ld_slot {a : BitVec 64} {v : Int} (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 (cell 8 a v) ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 v).At a) ⋆ F := by
  unfold FrS at h; unfold cell at h; exact ⟨_, rot7 h⟩

/-- The slot store (`mov %rax, (%rsp)`). -/
theorem st_slot {a : BitVec 64} (hS : ∀ m', S m' → Owned 8 a m')
    (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra Rest) (v : Int) :
    m.storeInt a 8 v =⋆ FrS r b0 b1 b2 b3 b4 b5 (cell 8 a v) ra Rest := by
  have h1 : m =⋆ Owned 8 a ⋆ (cell 8 (r - 8#64) b0 ⋆ (cell 8 (r - 16#64) b1 ⋆
      (cell 8 (r - 24#64) b2 ⋆ (cell 8 (r - 32#64) b3 ⋆ (cell 8 (r - 40#64) b4 ⋆
      (cell 8 (r - 48#64) b5 ⋆ (Owned 40 (r - 96#64) ⋆ (RetCell ra r ⋆ Rest)))))))) := by
    unfold FrS at h
    have h' : m =⋆ cell 8 (r - 8#64) b0 ⋆ (cell 8 (r - 16#64) b1 ⋆ (cell 8 (r - 24#64) b2 ⋆
        (cell 8 (r - 32#64) b3 ⋆ (cell 8 (r - 40#64) b4 ⋆ (cell 8 (r - 48#64) b5 ⋆
        (Owned 8 a ⋆ (Owned 40 (r - 96#64) ⋆ (RetCell ra r ⋆ Rest)))))))) := sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (hS) (fun _ h => h) h) h) h) h) h) h) h
    refine sep_of_eq ?_ h'; ac_rfl
  obtain ⟨bs, hl, h2⟩ := Owned.elim h1
  have h3 := Mem.storeInt_sep _ 8 _ _ _ ⟨h2, hl⟩ v
  unfold FrS; refine sep_of_eq ?_ h3; unfold cell; ac_rfl

/-- Back to the caller's view. -/
theorem fr_ret (hS : ∀ m', S m' → Owned 8 (r - 56#64) m')
    (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra Rest) : m =⋆ Owned 8 r ⋆ (Reserve 96 r ⋆ Rest) := by
  unfold FrS at h
  have h' : m =⋆ Owned 8 (r - 8#64) ⋆ (Owned 8 (r - 16#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 8 (r - 32#64) ⋆ (Owned 8 (r - 40#64) ⋆ (Owned 8 (r - 48#64) ⋆
      (Owned 8 (r - 56#64) ⋆ (Owned 40 (r - 96#64) ⋆ (Owned 8 r ⋆ Rest)))))))) :=
    sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => sep_mono hS
      (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h)
      h) h) h) h) h) h
  have e : Reserve 96 r = Owned 40 (r - 96#64) ⋆ (Owned 8 (r - 56#64) ⋆ (Owned 8 (r - 48#64) ⋆
      (Owned 8 (r - 40#64) ⋆ (Owned 8 (r - 32#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 8 (r - 16#64) ⋆ Owned 8 (r - 8#64))))))) := by
    rw [Reserve, show (96 : Nat) = 40 + (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) from rfl,
      Owned.split 40 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
      Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
      Owned.split 8 _ _ (by omega),
      show r - BitVec.ofNat 64 (40 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))) = r - 96#64 from rfl,
      show r - 96#64 + BitVec.ofNat 64 40 = r - 56#64 by bv_omega,
      show r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 by bv_omega,
      show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 by bv_omega,
      show r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 by bv_omega,
      show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by bv_omega,
      show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by bv_omega,
      show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega]
  rw [e]; refine sep_of_eq ?_ h'; ac_rfl

/-- The caller's view at the entry, split for the six pushes and the slot. -/
theorem fr_entry (h : m =⋆ RetCell ra r ⋆ (Reserve 96 r ⋆ Rest)) :
    m =⋆ Owned 8 (r - 8#64) ⋆ (Owned 8 (r - 16#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 8 (r - 32#64) ⋆ (Owned 8 (r - 40#64) ⋆ (Owned 8 (r - 48#64) ⋆
      (Owned 8 (r - 56#64) ⋆ (Owned 40 (r - 96#64) ⋆ (RetCell ra r ⋆ Rest)))))))) := by
  have e : Reserve 96 r = Owned 40 (r - 96#64) ⋆ (Owned 8 (r - 56#64) ⋆ (Owned 8 (r - 48#64) ⋆
      (Owned 8 (r - 40#64) ⋆ (Owned 8 (r - 32#64) ⋆ (Owned 8 (r - 24#64) ⋆
      (Owned 8 (r - 16#64) ⋆ Owned 8 (r - 8#64))))))) := by
    rw [Reserve, show (96 : Nat) = 40 + (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) from rfl,
      Owned.split 40 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
      Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
      Owned.split 8 _ _ (by omega),
      show r - BitVec.ofNat 64 (40 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))) = r - 96#64 from rfl,
      show r - 96#64 + BitVec.ofNat 64 40 = r - 56#64 by bv_omega,
      show r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 by bv_omega,
      show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 by bv_omega,
      show r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 by bv_omega,
      show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by bv_omega,
      show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by bv_omega,
      show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega]
  rw [e] at h; refine sep_of_eq ?_ h; ac_rfl

end

theorem ld_g {m : Mem 64} {r : BitVec 64} {b0 b1 b2 b3 b4 b5 : Int} {S : Mem 64 → Prop}
    {ra : Int64} {R : Mem 64 → Prop} {n M : Nat} {g : BitVec 64} {gw : Nat → BitVec 64}
    {pp : BitVec 64} {perm : Array Nat}
    (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra (IRest R n M g gw pp perm)) {k : Nat} (hk : k < M * n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (gw k).toInt).At (cellAddr 8 g k)) ⋆ F := by
  obtain ⟨F, hF⟩ := Track4.CellsAt.extract (k := 8) (a := g) (vs := fun k => (gw k).toInt) hk
  unfold FrS IRest at h
  rw [hF] at h
  unfold cell at h
  have h2 := rot10 h
  rw [sep_assoc] at h2
  exact ⟨_, h2⟩

theorem ld_p {m : Mem 64} {r : BitVec 64} {b0 b1 b2 b3 b4 b5 : Int} {S : Mem 64 → Prop}
    {ra : Int64} {R : Mem 64 → Prop} {n M : Nat} {g : BitVec 64} {gw : Nat → BitVec 64}
    {pp : BitVec 64} {perm : Array Nat}
    (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra (IRest R n M g gw pp perm)) {k : Nat} (hk : k < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (perm[k]! : Int)).At (cellAddr 4 pp k)) ⋆ F := by
  obtain ⟨F, hF⟩ := Track4.CellsAt.extract (k := 4) (a := pp)
    (vs := fun k => (perm[k]! : Int)) hk
  unfold FrS IRest at h
  rw [hF] at h
  unfold cell at h
  rw [sep_comm_l (CellsAt 8 _ _ _)] at h
  have h2 := rot10 h
  rw [sep_assoc] at h2
  exact ⟨_, h2⟩

/-- `perm[k]` at the entry (the count loop): the caller's view. -/
theorem ld_p0 {m : Mem 64} {r : BitVec 64} {ra : Int64} {R : Mem 64 → Prop} {n M : Nat}
    {g : BitVec 64} {gw : Nat → BitVec 64} {pp : BitVec 64} {perm : Array Nat}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 96 r ⋆ IRest R n M g gw pp perm)) {k : Nat} (hk : k < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (perm[k]! : Int)).At (cellAddr 4 pp k)) ⋆ F := by
  obtain ⟨F, hF⟩ := Track4.CellsAt.extract (k := 4) (a := pp)
    (vs := fun k => (perm[k]! : Int)) hk
  unfold IRest at h
  rw [hF] at h
  unfold cell at h
  have h2 := rot4 h
  rw [sep_assoc] at h2
  exact ⟨_, h2⟩

end Track3.Isautom.Ex
