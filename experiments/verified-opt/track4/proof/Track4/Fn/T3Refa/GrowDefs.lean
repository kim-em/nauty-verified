import Track4.Fn.T3Refa.Prog
import Track4.Fn.T3Refine.MainLib
import Track4.Fn.KStep
import Track4.Lib.NautyState
import Kraken.X64.SysV

/-!
# `t3_refa`'s grow path: states and memory (Tier A)

With `r` the entry `rsp`, the body runs at `rsp = r - 56` (six pushes and `sub $8`). The body's
memory `GM` holds naugraph.c's statics, the callees' `32` bytes below the body
(`[r - 88, r - 56)`: `nauty_zalloc`'s reservation `24` and the return-address slot `r - 64`), the
stack arguments `m` (`r + 24`) and `n` (`r + 32`), the heap, and the rest `G`. `GB` is a state in
the body, `GK` one at a callee's entry (the return address pushed at `r - 64`).
-/

namespace Track3.Refa

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState (setF NaugraphF naugraphR DynBlock)
open Track4 (Heap)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- The grow path's parameters: the entry `rsp`, the stack words of `m` and `n` and their
values. -/
structure GP where
  r : BitVec 64
  vM : BitVec 64
  vn : BitVec 64
  M : Nat
  n : Nat

/-- The facts on the parameters (a definition, so that `kstep` leaves them alone). -/
def GP.Ok (P : GP) : Prop :=
  P.vn.setWidth 32 = BitVec.ofInt 32 (P.n : Int) ∧ P.vM.setWidth 32 = BitVec.ofInt 32 (P.M : Int) ∧
    P.n < 2 ^ 30 ∧ P.M < 2 ^ 25 ∧ P.r.toNat % 16 = 8

/-- The body's memory. -/
abbrev GM (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop) : Mem 64 → Prop :=
  naugraphR.At nb ⋆ (Owned 32 (P.r - 88#64) ⋆ (Track4.cell 8 (P.r + 24#64) P.vM.toInt ⋆
    (Track4.cell 8 (P.r + 32#64) P.vn.toInt ⋆ (Heap ⋆ G))))

/-- At a callee's entry: the return address at `r - 64`, the callee's `24` bytes below. -/
abbrev GC (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop) (ret : Int64) : Mem 64 → Prop :=
  RetCell ret (P.r - 64#64) ⋆ (Owned 24 (P.r - 88#64) ⋆ (naugraphR.At nb ⋆
    (Track4.cell 8 (P.r + 24#64) P.vM.toInt ⋆ (Track4.cell 8 (P.r + 32#64) P.vn.toInt ⋆
      (Heap ⋆ G)))))

/-- A state in the body. -/
structure GB (t : MachineData) (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 56#64
  df : s.df = false
  mem : s.dmem =⋆ GM P nb G
  sv : SavedRegs t s

/-- At a callee's entry, called from the body to return to `ret`. -/
structure GK (t : MachineData) (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop) (ret : Int64)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 64#64
  df : s.df = false
  mem : s.dmem =⋆ GC P nb G ret
  sv : SavedRegs t s

theorem g_width (f : NaugraphF) : naugraphR.width f = 8 := by cases f <;> rfl

section MemL
variable {P : GP} {nb : NaugraphF → Int} {G : Mem 64 → Prop} {m : Mem 64}

theorem g_nb_load (h : m =⋆ GM P nb G) (f : NaugraphF) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (nb f)).At (naugraphR.addr f)) ⋆ F := by
  have := naugraphR.load h f
  rw [g_width] at this
  exact ⟨_, this⟩

theorem g_nb_store (h : m =⋆ GM P nb G) (f : NaugraphF) {x : BitVec 64} {v : Int}
    {m' : Mem 64} (hm' : m.storeInt x 8 v = m') (hx : x = naugraphR.addr f) :
    m' =⋆ GM P (setF nb f v) G := by
  subst hm' hx
  have := naugraphR.store h f v
  rw [g_width] at this
  exact this

theorem g_n_load (h : m =⋆ GM P nb G) :
    ∃ F, m =⋆ Eq (((Int.toBytes 8 P.vn.toInt).take 4).At (P.r + 32#64)) ⋆ F := by
  have e : GM P nb G = Track4.cell 8 (P.r + 32#64) P.vn.toInt ⋆ (naugraphR.At nb ⋆
      (Owned 32 (P.r - 88#64) ⋆ (Track4.cell 8 (P.r + 24#64) P.vM.toInt ⋆ (Heap ⋆ G)))) := by
    unfold GM; ac_rfl
  rw [e] at h
  exact ⟨_, Track3.Refine.low4 h⟩

theorem g_M_load (h : m =⋆ GM P nb G) :
    ∃ F, m =⋆ Eq (((Int.toBytes 8 P.vM.toInt).take 4).At (P.r + 24#64)) ⋆ F := by
  have e : GM P nb G = Track4.cell 8 (P.r + 24#64) P.vM.toInt ⋆ (naugraphR.At nb ⋆
      (Owned 32 (P.r - 88#64) ⋆ (Track4.cell 8 (P.r + 32#64) P.vn.toInt ⋆ (Heap ⋆ G)))) := by
    unfold GM; ac_rfl
  rw [e] at h
  exact ⟨_, Track3.Refine.low4 h⟩

/-- The callees' stack cut at the return-address slot `r - 64`. -/
theorem g_cut (h : m =⋆ GM P nb G) :
    m =⋆ Owned 8 (P.r - 64#64) ⋆ (Owned 24 (P.r - 88#64) ⋆ (naugraphR.At nb ⋆
      (Track4.cell 8 (P.r + 24#64) P.vM.toInt ⋆ (Track4.cell 8 (P.r + 32#64) P.vn.toInt ⋆
        (Heap ⋆ G))))) := by
  unfold GM at h
  rw [show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show P.r - 88#64 + BitVec.ofNat 64 24 = P.r - 64#64 by bv_omega] at h
  have e : naugraphR.At nb ⋆ ((Owned 24 (P.r - 88#64) ⋆ Owned 8 (P.r - 64#64)) ⋆
      (Track4.cell 8 (P.r + 24#64) P.vM.toInt ⋆ (Track4.cell 8 (P.r + 32#64) P.vn.toInt ⋆
        (Heap ⋆ G)))) =
      Owned 8 (P.r - 64#64) ⋆ (Owned 24 (P.r - 88#64) ⋆ (naugraphR.At nb ⋆
      (Track4.cell 8 (P.r + 24#64) P.vM.toInt ⋆ (Track4.cell 8 (P.r + 32#64) P.vn.toInt ⋆
        (Heap ⋆ G))))) := by ac_rfl
  rw [e] at h; exact h

/-- The memory of a body state with another `Heap ⋆ G`. -/
theorem GM.mono {G' : Mem 64 → Prop} (h : m =⋆ GM P nb G)
    (k : ∀ m', (Heap ⋆ G) m' → (Heap ⋆ G') m') : m =⋆ GM P nb G' := by
  unfold GM at h ⊢
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) k h) h) h) h

theorem GC.mono {G' : Mem 64 → Prop} {ret : Int64} (h : m =⋆ GC P nb G ret)
    (k : ∀ m', (Heap ⋆ G) m' → (Heap ⋆ G') m') : m =⋆ GC P nb G' ret := by
  unfold GC at h ⊢
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) k h) h) h) h) h

end MemL

theorem GB.mono {t : MachineData} {P : GP} {nb : NaugraphF → Int} {G G' : Mem 64 → Prop}
    {s : MachineData} (h : GB t P nb G s) (k : ∀ m', (Heap ⋆ G) m' → (Heap ⋆ G') m') :
    GB t P nb G' s := ⟨h.rsp, h.df, GM.mono h.mem k, h.sv⟩

theorem GK.mono {t : MachineData} {P : GP} {nb : NaugraphF → Int} {G G' : Mem 64 → Prop}
    {ret : Int64} {s : MachineData} (h : GK t P nb G ret s)
    (k : ∀ m', (Heap ⋆ G) m' → (Heap ⋆ G') m') : GK t P nb G' ret s :=
  ⟨h.rsp, h.df, GC.mono h.mem k, h.sv⟩

/-! ## Values -/

theorem g_toInt64 {k : Nat} (h : k < 2 ^ 63) : (BitVec.ofNat 64 k).toInt = k := by
  unfold BitVec.toInt; simp only [BitVec.toNat_ofNat]; split <;> omega

/-- `movslq` of `n`'s low half. -/
theorem g_sx {v : BitVec 64} {k : Nat} (hv : v.setWidth 32 = BitVec.ofInt 32 (k : Int))
    (hk : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes ((Int.toBytes 8 v.toInt).take 4))) =
      BitVec.ofNat 64 k := by
  have e : BitVec.ofInt 32 (Int.ofBytes ((Int.toBytes 8 v.toInt).take 4)) = v.setWidth 32 := by
    rw [Track3.Refine.low4_val]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
    have := v.isLt
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [e, hv, BitVec.ofInt_natCast, Track4.signExtend_ofNat32' hk]

end Track3.Refa
