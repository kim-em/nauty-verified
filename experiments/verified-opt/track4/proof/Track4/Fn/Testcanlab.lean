import Track4.Lib.Canon
import Track4.Fn.Permset
import Track4.Fn.Free
import Track4.Fn.KStep
import NautyVerified.Spec.Testcanlab
import NautyVerified.Spec.WordCmp
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Track4.Fn.T3Permset.Contract
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `testcanlab`
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep wordScan wordScan_eq tclGo testcanlab_eq)
open Hex.GraphIso.Nauty (VSet invPerm)
open Track4.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Fn

open Track4.Dense Track4.NautyState

namespace Testcanlab

/-! ## The frame -/

/-- The frame below the entry `rsp` `r`: two 8-byte slots at `r - 88` (`8 m`, `g`), the 4-byte
slots `i` at `r - 72` and `n` at `r - 68`, eight 8-byte slots from `r - 64` (`samerows`, one
unused, the saved `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15`), the return address, `Rest`. -/
def Fr (r : BitVec 64) (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆
    (CellsAt 8 (r - 64) b 8 ⋆ (RetCell ra r ⋆ Rest))))

/-- The body's memory: the callee's 48-byte reservation, its return-address cell, the frame. -/
def BodyMem (r : BitVec 64) (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ Fr r a iv nv b ra Rest)

/-- At a call: the return address `x` in the callee's cell. -/
def CallMem (r : BitVec 64) (x : Int64) (a : Nat → Int) (iv nv : Int) (b : Nat → Int)
    (ra : Int64) (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 48 (r - 144) ⋆ (RetCell x (r - 96) ⋆ Fr r a iv nv b ra Rest)

theorem reserve144 (r : BitVec 64) :
    Reserve 144 r = Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (Owned 16 (r - 88) ⋆
      (Owned 4 (r - 72) ⋆ (Owned 4 (r - 68) ⋆ Owned 64 (r - 64))))) := by
  rw [Reserve, show (144 : Nat) = 48 + (8 + (16 + (4 + (4 + 64)))) from rfl,
    Owned.split 48 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 16 _ _ (by omega),
    Owned.split 4 _ _ (by omega), Owned.split 4 _ _ (by omega)]
  rw [show r - BitVec.ofNat 64 (48 + (8 + (16 + (4 + (4 + 64))))) = r - 144 from rfl,
    show r - 144 + 48#64 = r - 96 by bv_omega, show r - 96 + 8#64 = r - 88 by bv_omega,
    show r - 88 + 16#64 = r - 72 by bv_omega, show r - 72 + 4#64 = r - 68 by bv_omega,
    show r - 68 + 4#64 = r - 64 by bv_omega]


/-! ## `RomInv` along Kraken executions -/

/-- Kraken effects whose outcomes all satisfy `Q` and whose process outcomes all satisfy `P`:
their outcomes satisfy `P` too (there is no system call among them). -/
theorem all_of_sys {img : Image} {Q R : MachineState → Prop} {P : Proc → Prop} {os : OS}
    (hR : ∀ st, Q st → P ⟨st, os, none⟩ → R st)
    (e : Effects) : Kraken.Effects.All Q e → Sys img P os e → Kraken.Effects.All R e := by
  induction e with
  | done m => exact fun hq hp => hR m hq hp
  | undefined k ih => exact fun hq hp v => ih v (hq v) (hp v)
  | require_read_access _ ok ih => exact ih ()
  | require_write_access _ ok ih => exact ih ()
  | require_exec_access _ ok ih => exact ih ()
  | _ => exact fun hq _ => hq

/-- **A Kraken step keeps `RomInv`.** -/
theorem step1_romInv {exe : Executable} {r : DataMem} {b : BitVec 64} {n : Nat}
    (hb : InRom r b n) {st : MachineState} {Q : MachineState → Prop} (h : step1 exe st Q)
    (hs : RomInv r b n st.data) : step1 exe st (fun st' => Q st' ∧ RomInv r b n st'.data) := by
  let img : Image := ⟨exe, 0, [], [], 0⟩
  have h1 : Sys img (fun σ => Q σ.m) ⟨[], []⟩ (exe.step st .done) :=
    sys_of_all (fun m hm => hm) _ h
  have h2 := (@SysSafe.directives exe.labels img r b n hb _ st.data st.pc _ hs
    (fun a s' hs' => SysSafe.done (st := ⟨s', a⟩) hs')).sys _ ⟨[], []⟩ h1
  exact all_of_sys (fun _ h1 h2 => ⟨h1, h2.2⟩) _ h h2

/-- **Kraken executions keep `RomInv`.** -/
theorem eventually_step1_romInv {exe : Executable} {r : DataMem} {b : BitVec 64} {n : Nat}
    (hb : InRom r b n) {P : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 exe) P init) (hs : RomInv r b n init.data) :
    Eventually (step1 exe) (fun st => P st ∧ RomInv r b n st.data) init := by
  induction h with
  | done st hp => exact .done _ ⟨hp, hs⟩
  | step st mid ht _ ih =>
    exact .step _ _ (step1_romInv hb ht hs) fun m ⟨hm, hr⟩ => ih m hm hr


/-! ## Memory helpers -/

theorem sep_at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-- The caller's view at the entry, as the frame with unknown contents. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 144 r ⋆ Rest)) :
    ∃ a iv nv b, m =⋆ BodyMem r a iv nv b ra Rest := by
  rw [reserve144] at h
  have h' : m =⋆ Owned 16 (r - 88) ⋆ (Owned 4 (r - 72) ⋆ (Owned 4 (r - 68) ⋆ (Owned 64 (r - 64) ⋆
      (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ Rest)))))) := by ecancel
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h'
  obtain ⟨a, ha⟩ := CellsAt.of_owned 8 (r - 88) 2 m1 (by omega) h1
  obtain ⟨m3, m4, hu3, hd3, h3, h4⟩ := h2
  obtain ⟨iv, hiv⟩ := cell_of_owned h3
  obtain ⟨m5, m6, hu5, hd5, h5, h6⟩ := h4
  obtain ⟨nv, hnv⟩ := cell_of_owned h5
  obtain ⟨m7, m8, hu7, hd7, h7, h8⟩ := h6
  obtain ⟨b, hb⟩ := CellsAt.of_owned 8 (r - 64) 8 m7 (by omega) h7
  refine ⟨a, iv, nv, b, ?_⟩
  unfold BodyMem
  have hx : m =⋆ CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆
      (CellsAt 8 (r - 64) b 8 ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ Rest)))))) :=
    ⟨m1, m2, hu, hd, ha, m3, m4, hu3, hd3, hiv, m5, m6, hu5, hd5, hnv, m7, m8, hu7, hd7, hb, h8⟩
  unfold Fr
  have e : (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆
      (cell 4 (r - 68) nv ⋆ (CellsAt 8 (r - 64) b 8 ⋆ (RetCell ra r ⋆ Rest))))))) =
      (CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆
      (CellsAt 8 (r - 64) b 8 ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ Rest))))))) := by
    ac_rfl
  rw [e]; exact hx


/-! ### Loads and stores in the body's memory -/

section Frame
variable {m : Mem 64} {r : BitVec 64} {a : Nat → Int} {iv nv : Int} {b : Nat → Int} {ra : Int64}
  {Rest : Mem 64 → Prop}

theorem body_eq (r : BitVec 64) (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) : BodyMem r a iv nv b ra Rest =
    CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆ (CellsAt 8 (r - 64) b 8 ⋆
      (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ Rest)))))) := by
  unfold BodyMem Fr; ac_rfl

theorem a_load (h : m =⋆ BodyMem r a iv nv b ra Rest) {i : Nat} (hi : i < 2) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (a i)).At (cellAddr 8 (r - 88) i)) ⋆ F := by
  rw [body_eq] at h; exact CellsAt.load h hi

theorem a_store (h : m =⋆ BodyMem r a iv nv b ra Rest) {i : Nat} (hi : i < 2) (v : Int) :
    m.storeInt (cellAddr 8 (r - 88) i) 8 v =⋆ BodyMem r (upd a i v) iv nv b ra Rest := by
  rw [body_eq] at h ⊢; exact CellsAt.store h hi v

theorem body_eq_b (r : BitVec 64) (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) : BodyMem r a iv nv b ra Rest =
    CellsAt 8 (r - 64) b 8 ⋆ (CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ Rest)))))) := by
  unfold BodyMem Fr; ac_rfl

theorem b_load (h : m =⋆ BodyMem r a iv nv b ra Rest) {i : Nat} (hi : i < 8) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (b i)).At (cellAddr 8 (r - 64) i)) ⋆ F := by
  rw [body_eq_b] at h; exact CellsAt.load h hi

theorem b_store (h : m =⋆ BodyMem r a iv nv b ra Rest) {i : Nat} (hi : i < 8) (v : Int) :
    m.storeInt (cellAddr 8 (r - 64) i) 8 v =⋆ BodyMem r a iv nv (upd b i v) ra Rest := by
  rw [body_eq_b] at h ⊢; exact CellsAt.store h hi v

theorem body_eq_iv (r : BitVec 64) (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) : BodyMem r a iv nv b ra Rest =
    cell 4 (r - 72) iv ⋆ (CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 68) nv ⋆ (CellsAt 8 (r - 64) b 8 ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ Rest)))))) := by
  unfold BodyMem Fr; ac_rfl

theorem body_eq_nv (r : BitVec 64) (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) : BodyMem r a iv nv b ra Rest =
    cell 4 (r - 68) nv ⋆ (CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (CellsAt 8 (r - 64) b 8 ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ Rest)))))) := by
  unfold BodyMem Fr; ac_rfl

theorem iv_load (h : m =⋆ BodyMem r a iv nv b ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 iv).At (r - 72)) ⋆ F := by
  rw [body_eq_iv] at h; exact ⟨_, h⟩

theorem iv_store (h : m =⋆ BodyMem r a iv nv b ra Rest) (v : Int) :
    m.storeInt (r - 72) 4 v =⋆ BodyMem r a v nv b ra Rest := by
  rw [body_eq_iv] at h
  have hs := Mem.storeInt_sep _ 4 _ _ m ⟨h, Int.toBytes_length _ _⟩ v
  rw [body_eq_iv]; exact hs

theorem nv_load (h : m =⋆ BodyMem r a iv nv b ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 nv).At (r - 68)) ⋆ F := by
  rw [body_eq_nv] at h; exact ⟨_, h⟩

theorem nv_store (h : m =⋆ BodyMem r a iv nv b ra Rest) (v : Int) :
    m.storeInt (r - 68) 4 v =⋆ BodyMem r a iv v b ra Rest := by
  rw [body_eq_nv] at h
  have hs := Mem.storeInt_sep _ 4 _ _ m ⟨h, Int.toBytes_length _ _⟩ v
  rw [body_eq_nv]; exact hs

theorem ret_load (h : m =⋆ BodyMem r a iv nv b ra Rest) : ∃ F, m =⋆ RetCell ra r ⋆ F := by
  have e : BodyMem r a iv nv b ra Rest = RetCell ra r ⋆ (CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆ (CellsAt 8 (r - 64) b 8 ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ Rest)))))) := by
    unfold BodyMem Fr; ac_rfl
  rw [e] at h; exact ⟨_, h⟩

/-- The callee's return-address cell. -/
theorem cret_load (h : m =⋆ BodyMem r a iv nv b ra Rest) :
    m =⋆ Owned 8 (r - 96) ⋆ (Owned 48 (r - 144) ⋆ Fr r a iv nv b ra Rest) := by
  unfold BodyMem at h; rw [sep_comm_l] at h; exact h

/-- A load from `Rest`. -/
theorem rest_load {P Q : Mem 64 → Prop} (h : m =⋆ BodyMem r a iv nv b ra (P ⋆ Q)) :
    m =⋆ P ⋆ (CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆
      (CellsAt 8 (r - 64) b 8 ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ Q))))))) := by
  rw [body_eq] at h
  have e : (CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆
      (CellsAt 8 (r - 64) b 8 ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ (P ⋆ Q)))))))) =
      (P ⋆ (CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆
      (CellsAt 8 (r - 64) b 8 ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ Q)))))))) := by
    ac_rfl
  rw [e] at h; exact h

theorem rest_store {P P' Q : Mem 64 → Prop} {m' : Mem 64}
    (h : m =⋆ BodyMem r a iv nv b ra (P ⋆ Q))
    (hs : ∀ G, (m =⋆ P ⋆ G) → (m' =⋆ P' ⋆ G)) : m' =⋆ BodyMem r a iv nv b ra (P' ⋆ Q) := by
  have h' := hs _ (rest_load h)
  rw [body_eq]
  have e : (CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆
      (CellsAt 8 (r - 64) b 8 ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ (P' ⋆ Q)))))))) =
      (P' ⋆ (CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆
      (CellsAt 8 (r - 64) b 8 ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (RetCell ra r ⋆ Q)))))))) := by
    ac_rfl
  rw [e]; exact h'

/-- A part of `Rest`. -/
theorem rest_pick {Q G : Mem 64 → Prop} (h : m =⋆ BodyMem r a iv nv b ra Rest)
    (e : Rest = Q ⋆ G) : ∃ F, m =⋆ Q ⋆ F := ⟨_, rest_load (e ▸ h)⟩

theorem ng_width (f : NaugraphF) : naugraphR.width f = 8 := by cases f <;> rfl

/-- A field of naugraph.c's statics, first in `Rest`. -/
theorem ng_load {ng : NaugraphF → Int} {Q : Mem 64 → Prop}
    (h : m =⋆ BodyMem r a iv nv b ra (naugraphR.At ng ⋆ Q)) (f : NaugraphF) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ng f)).At (naugraphR.addr f)) ⋆ F := by
  have := naugraphR.load (rest_load h) f
  rw [ng_width] at this
  exact ⟨_, this⟩

theorem ng_store {ng : NaugraphF → Int} {Q : Mem 64 → Prop}
    (h : m =⋆ BodyMem r a iv nv b ra (naugraphR.At ng ⋆ Q)) (f : NaugraphF) (v : Int) :
    m.storeInt (naugraphR.addr f) 8 v =⋆ BodyMem r a iv nv b ra (naugraphR.At (setF ng f v) ⋆ Q) :=
  rest_store h fun _ hg => by have := naugraphR.store hg f v; rw [ng_width] at this; exact this

/-- Back to the caller's view: the frame is the reservation again. -/
theorem ret_mem (h : m =⋆ BodyMem r a iv nv b ra Rest) :
    m =⋆ Owned 8 r ⋆ (Reserve 144 r ⋆ Rest) := by
  rw [body_eq] at h
  have h' : m =⋆ Owned 16 (r - 88) ⋆ (Owned 4 (r - 72) ⋆ (Owned 4 (r - 68) ⋆ (Owned 64 (r - 64) ⋆
      (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (Owned 8 r ⋆ Rest)))))) :=
    sep_mono (fun m' h => CellsAt.owned 8 _ a 2 m' (by omega) h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h)
      (fun _ h => sep_mono (fun m' h => CellsAt.owned 8 _ b 8 m' (by omega) h)
      (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h) h) h)
      h) h
  rw [reserve144]
  have e : (Owned 8 r ⋆ ((Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (Owned 16 (r - 88) ⋆
      (Owned 4 (r - 72) ⋆ (Owned 4 (r - 68) ⋆ Owned 64 (r - 64)))))) ⋆ Rest)) =
      (Owned 16 (r - 88) ⋆ (Owned 4 (r - 72) ⋆ (Owned 4 (r - 68) ⋆ (Owned 64 (r - 64) ⋆
      (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (Owned 8 r ⋆ Rest))))))) := by ac_rfl
  rw [e]; exact h'

end Frame

end Testcanlab

/-! ## The chunk -/

section Chunk
attribute [local instance] chunk046_layout
open Testcanlab

namespace Testcanlab

theorem dsp8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide
theorem dsp16 : BitVec.ofInt 64 (Int64.toInt 16) = 16#64 := by decide
theorem dsp20 : BitVec.ofInt 64 (Int64.toInt 20) = 20#64 := by decide
theorem dsp24 : BitVec.ofInt 64 (Int64.toInt 24) = 24#64 := by decide

/-- Normalise a stack address. -/
macro "saddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [address_size,
  ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64,
  ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, dsp8, dsp16, dsp20, dsp24, cellAddr]))

set_option maxRecDepth 100000 in
theorem c46a12 : chunk046.toExecutable.addrOf 12 = 0x407a51 := by decide
set_option maxRecDepth 100000 in
theorem c46a22 : chunk046.toExecutable.addrOf 22 = 0x407a7c := by decide
set_option maxRecDepth 100000 in
theorem c46a107 : chunk046.toExecutable.addrOf 107 = 0x407ba7 := by decide

theorem dyn_facts {m : Mem 64} {k : Nat} {cap p : Int} {X : Mem 64 → Prop}
    (h : m =⋆ DynBlock k cap p ⋆ X) :
    0 ≤ cap ∧ (cap.toNat = 0 ∨ (0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47)) := by
  obtain ⟨_, _, _, _, ⟨h1, h2, _⟩, _⟩ := h
  exact ⟨h1, h2⟩

theorem storeInt_congr {m : Mem 64} {a a' : BitVec 64} (k : Nat) (v : Int) (h : a = a') :
    m.storeInt a k v = m.storeInt a' k v := h ▸ rfl

theorem ofInt_toNat64 {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) :
    (BitVec.ofInt 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_ofInt]; omega

theorem ofNat32_rbp {x : UInt64} {n : Nat} (h : x.toBitVec = BitVec.ofNat 64 n) (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 x.toNat).toInt = n := by
  rw [← UInt64.toNat_toBitVec, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact toInt_ofNat32 hn

/-- The call's push of the return address `x` into the callee's cell. -/
theorem call_mem {m : Mem 64} {r : BitVec 64} {a : Nat → Int} {iv nv : Int} {b : Nat → Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ BodyMem r a iv nv b ra Rest) (x : Int64) :
    m.storeInt (r - 96) 8 x.toBitVec.toInt =⋆ CallMem r x a iv nv b ra Rest := by
  have h' := cret_load h
  obtain ⟨bs, hbs, hm⟩ := Owned.elim h'
  have hs := Mem.storeInt_sep _ 8 _ _ m ⟨hm, hbs⟩ x.toBitVec.toInt
  unfold CallMem; rw [sep_comm_l]; exact hs

/-- The saved registers in the frame's slots. -/
def SavedOk (t : MachineData) (b : Nat → Int) : Prop :=
  b 2 = t.regs.rbx.toBitVec.toInt ∧ b 3 = t.regs.rbp.toBitVec.toInt ∧
  b 4 = t.regs.r12.toBitVec.toInt ∧ b 5 = t.regs.r13.toBitVec.toInt ∧
  b 6 = t.regs.r14.toBitVec.toInt ∧ b 7 = t.regs.r15.toBitVec.toInt

/-- The slots after the prologue: `g`, `n`, `samerows`'s pointer and the saved registers. -/
def SlotsOk (t : MachineData) (g psr : BitVec 64) (n : Nat) (a : Nat → Int) (nv : Int)
    (b : Nat → Int) : Prop :=
  a 1 = g.toInt ∧ nv = n ∧ b 0 = psr.toInt ∧ SavedOk t b

/-- The registers the body keeps. -/
structure Regs (n M : Nat) (c pl : BitVec 64) (s : MachineData) : Prop where
  df : s.df = false
  rbx : s.regs.rbx.toBitVec = c
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 M
  r15 : s.regs.r15.toBitVec = pl

/-- `ng` is `ng0` but for `workperm`'s pair. -/
def Agree4 (ng0 ng : NaugraphF → Int) : Prop :=
  ∀ f, f ≠ .workpermSz → f ≠ .workperm → ng f = ng0 f

/-- Where the `workperm` `DYNALLOC1` stops: done (`workperm` holds at least `n` cells), at the call
to `nauty_zalloc`, or at the call to `free`. -/
def WPA (t : MachineData) (ra : Int64) (n M : Nat) (c pl g psr : BitVec 64)
    (ng0 : NaugraphF → Int) (F : Mem 64 → Prop) (st : MachineState) : Prop :=
  st.pc = chunk046.toExecutable.addrOf 26 ∧ ∃ a iv nv b ng, SlotsOk t g psr n a nv b ∧
    Regs n M c pl st.data ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88 ∧ Agree4 ng0 ng ∧
    n ≤ (ng .workpermSz).toNat ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At ng ⋆ (DynBlock 4 (ng .workpermSz) (ng .workperm) ⋆ (Heap ⋆ F)))

def WPB (t : MachineData) (ra : Int64) (n M : Nat) (c pl g psr : BitVec 64)
    (ng0 : NaugraphF → Int) (F : Mem 64 → Prop) (st : MachineState) : Prop :=
  st.pc = chunk046.toExecutable.addrOf 23 + -23137 ∧ ∃ a iv nv b, SlotsOk t g psr n a nv b ∧
    Regs n M c pl st.data ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 96 ∧
    st.data.regs.rdi.toNat = 4 * n ∧ (ng0 .workpermSz).toNat < n ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk046.toExecutable.addrOf 23) a iv nv b ra
      (naugraphR.At (setF ng0 .workpermSz n) ⋆
        (DynBlock 4 (ng0 .workpermSz) (ng0 .workperm) ⋆ (Heap ⋆ F)))

def WPC (t : MachineData) (ra : Int64) (n M : Nat) (c pl g psr : BitVec 64)
    (ng0 : NaugraphF → Int) (F : Mem 64 → Prop) (st : MachineState) : Prop :=
  st.pc = chunk046.toExecutable.addrOf 108 + -23948 ∧ ∃ a iv nv b, SlotsOk t g psr n a nv b ∧
    Regs n M c pl st.data ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 96 ∧
    (ng0 .workpermSz).toNat < n ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk046.toExecutable.addrOf 108) a iv nv b ra
      (naugraphR.At ng0 ⋆ (DynBlock 4 (ng0 .workpermSz) (ng0 .workperm) ⋆ (Heap ⋆ F)))

def WPStop (t : MachineData) (ra : Int64) (n M : Nat) (c pl g psr : BitVec 64)
    (ng0 : NaugraphF → Int) (F : Mem 64 → Prop) (st : MachineState) : Prop :=
  WPA t ra n M c pl g psr ng0 F st ∨ WPB t ra n M c pl g psr ng0 F st ∨
    WPC t ra n M c pl g psr ng0 F st

variable (t : MachineData) (ra : Int64) (n M : Nat) (c pl g psr : BitVec 64)
  (ng0 : NaugraphF → Int) (F : Mem 64 → Prop)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407a6d: lea (,%rbp,4), %rdi; mov %rbp, workperm_sz; call nauty_zalloc`. -/
theorem za1_spec (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a nv b)
    (s : MachineData) (hR : Regs n M c pl s)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hn : n < 2 ^ 30)
    (hlt : (ng0 .workpermSz).toNat < n)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At ng0 ⋆ (DynBlock 4 (ng0 .workpermSz) (ng0 .workperm) ⋆ (Heap ⋆ F)))) :
    Eventually (step1 chunk046.toExecutable) (WPB t ra n M c pl g psr ng0 F)
      ⟨s, chunk046.toExecutable.addrOf 19⟩ := by
  obtain ⟨F0, h0⟩ := ng_load hmem .workpermSz
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    simp only [address_size, rip_addr, c46a22]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm1 := ng_store hmem .workpermSz s.regs.rbp.toBitVec.toInt
  rw [storeInt_congr (a' := naugraphR.addr .workpermSz) _ _ ?ha]
  case ha => simp only [address_size, rip_addr, c46a22]; decide
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear h0 F0 hmem
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 96 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r9; subst hr9
  have hm2 := call_mem hm1 (chunk046.toExecutable.addrOf 23)
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  rw [hR.rbp, toInt_ofNat64 (by omega)] at hm2
  refine .done _ ⟨rfl, a, iv, nv, b, hsl, ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩, rfl,
    ?_, hlt, hm2⟩
  simp only [address_size, ofNat_toNat_u64, hR.rbp, BitVec.setWidth_eq, ofInt_disp_zero,
    BitVec.add_zero, ofInt_zero64, BitVec.zero_add]
  rw [toInt_ofNat64 (by omega), show (n : Int) * ((4 : Nat) : Int) = ((4 * n : Nat) : Int) by
    push_cast; exact Int.mul_comm _ _, BitVec.ofInt_natCast]
  simp only [UInt64.toNat, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- From `mov workperm_sz, %rax`: the slots `g`, `samerows`, `n`; then `DYNALLOC1(workperm, n)`. -/
theorem wp_spec (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (hsav : SavedOk t b)
    (s : MachineData) (hR : Regs n M c pl s)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hn : n < 2 ^ 30)
    (hrdi : s.regs.rdi.toBitVec = g) (hrcx : s.regs.rcx.toBitVec = psr)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At ng0 ⋆ (DynBlock 4 (ng0 .workpermSz) (ng0 .workperm) ⋆ (Heap ⋆ F)))) :
    Eventually (step1 chunk046.toExecutable) (WPStop t ra n M c pl g psr ng0 F)
      ⟨s, chunk046.toExecutable.addrOf 11⟩ := by
  have hdyn : 0 ≤ ng0 .workpermSz ∧ ((ng0 .workpermSz).toNat = 0 ∨
      (0 ≤ ng0 .workperm ∧ ng0 .workperm + 4 * (ng0 .workpermSz).toNat ≤ 2 ^ 47)) := by
    obtain ⟨_, h⟩ := rest_pick (Q := DynBlock 4 (ng0 .workpermSz) (ng0 .workperm))
      (G := naugraphR.At ng0 ⋆ (Heap ⋆ F)) hmem (by ac_rfl)
    exact dyn_facts h
  have hcap : ng0 .workpermSz < 2 ^ 64 := by
    rcases hdyn.2 with h | h
    · omega
    · omega
  obtain ⟨F0, h0⟩ := ng_load hmem .workpermSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    simp only [address_size, rip_addr, c46a12]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h0 F0
  simp only [ofInt_ofBytes_toBytes 64 8 rfl]
  obtain ⟨F1, h1⟩ := a_load hmem (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm1 := a_store hmem (i := 1) (by omega) s.regs.rdi.toBitVec.toInt
  rw [storeInt_congr (a' := cellAddr 8 (t.regs.rsp.toBitVec - 88) 1) _ _ ?ha]
  case ha => saddr; rw [hrsp]; try bv_omega
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear h1 F1 hmem
  obtain ⟨F2, h2⟩ := b_load hm1 (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm2 := b_store hm1 (i := 0) (by omega) s.regs.rcx.toBitVec.toInt
  rw [storeInt_congr (a' := cellAddr 8 (t.regs.rsp.toBitVec - 64) 0) _ _ ?ha]
  case ha => saddr; rw [hrsp]; try bv_omega
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  clear h2 F2 hm1
  obtain ⟨F3, h3⟩ := nv_load hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm3 := nv_store hm2 (BitVec.ofNat 32 s.regs.rbp.toNat).toInt
  rw [storeInt_congr (a' := t.regs.rsp.toBitVec - 68) _ _ ?ha]
  case ha => saddr; rw [hrsp]; try bv_omega
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  clear h3 F3 hm2
  rw [ofNat32_rbp hR.rbp (by omega), hrdi, hrcx] at hm3
  have hsl : SlotsOk t g psr n (upd a 1 g.toInt) (n : Int) (upd b 0 psr.toInt) := by
    refine ⟨by simp [upd], rfl, by simp [upd], ?_⟩
    have := hsav
    simp only [SavedOk, upd] at this ⊢
    simpa using this
  generalize upd a 1 g.toInt = a' at hsl hm3
  generalize upd b 0 psr.toInt = b' at hsl hm3
  sym => kstep 1; tactic =>
  rename_i vd st0
  have hX : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (ng0 .workpermSz)).toNat).toNat =
      BitVec.ofInt 64 (ng0 .workpermSz) := by simp only [ofNat_toNat_bv]
  have hvd : vd = s.regs.rbp.toBitVec - BitVec.ofInt 64 (ng0 .workpermSz) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0']
  clear_value vd; subst hvd
  sym => kstep 1; tactic =>
  rw [hX, jbe_cond_reg, hR.rbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    ofInt_toNat64 hdyn.1 hcap]
  by_cases hle : n ≤ (ng0 .workpermSz).toNat
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (.inl ⟨rfl, a', iv, n, b', ng0, hsl, ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩,
      hrsp, fun _ _ _ => rfl, hle, hm3⟩)
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 2; tactic =>
    rename_i w _
    have hw : w = BitVec.ofInt 64 (ng0 .workpermSz) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self]
    clear_value w; subst hw
    by_cases h0 : (ng0 .workpermSz).toNat = 0
    · have he : ng0 .workpermSz = 0 := by omega
      have hz : (BitVec.ofInt 64 (ng0 .workpermSz) == BitVec.zero 64) = true := by
        rw [he]; rfl
      simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact eventually_weaken _ _ _ _ (fun _ h => .inr (.inl h))
        (za1_spec t ra n M c pl g psr ng0 F a' iv n b' hsl _
          ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩ hrsp hn (by omega) hm3)
    · have hz : (BitVec.ofInt 64 (ng0 .workpermSz) == BitVec.zero 64) = false :=
        Track4.IO.bv_ne_zero (by rw [ofInt_toNat64 hdyn.1 hcap]; exact h0)
      simp only [hz, Bool.not_false, ↓reduceIte]
      sym => kstep 0; tactic =>
      obtain ⟨F0, h0'⟩ := ng_load hm3 .workperm
      sym =>
      kstep 2
      case h_mem => tactic =>
        refine sep_at_eq h0' ?_
        simp only [address_size, rip_addr, c46a107]; decide
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      clear h0' F0
      obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm3)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
      case h_len => exact hbs
      kstep 0
      tactic =>
      rename_i r9
      have hr9 : r9 = t.regs.rsp.toBitVec - 96 := by
        simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
      clear_value r9; subst hr9
      have hm4 := call_mem hm3 (chunk046.toExecutable.addrOf 108)
      generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
      exact .done _ (.inr (.inr ⟨rfl, a', iv, n, b', hsl, ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩,
        rfl, by omega, hm4⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The prologue: six pushes, the argument registers, `sub $40, %rsp`; then `wp_spec`. -/
theorem pro_spec (hcall : SysV.Call 144
      (naugraphR.At ng0 ⋆ (DynBlock 4 (ng0 .workpermSz) (ng0 .workperm) ⋆ (Heap ⋆ F))) ra t)
    (hrdi : t.regs.rdi.toBitVec = g) (hrsi : t.regs.rsi.toBitVec = c)
    (hrdx : t.regs.rdx.toBitVec = pl) (hrcx : t.regs.rcx.toBitVec = psr)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr9 : t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hn : n < 2 ^ 30) :
    Eventually (step1 chunk046.toExecutable) (WPStop t ra n M c pl g psr ng0 F)
      ⟨t, chunk046.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  obtain ⟨a, iv, nv, b0, hm0⟩ := entry_mem hmem
  clear hmem
  obtain ⟨F7, hF7⟩ := b_load hm0 (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF7 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a7
  have ha7 : a7 = cellAddr 8 (t.regs.rsp.toBitVec - 64) 7 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a7; subst ha7
  have hm1 := b_store hm0 (i := 7) (by omega) t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear hm0 hF7 F7
  sym => kstep 1; tactic =>
  obtain ⟨F6, hF6⟩ := b_load hm1 (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF6 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a6
  have ha6 : a6 = cellAddr 8 (t.regs.rsp.toBitVec - 64) 6 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a6; subst ha6
  have hm2 := b_store hm1 (i := 6) (by omega) t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  clear hm1 hF6 F6
  sym => kstep 1; tactic =>
  obtain ⟨F5, hF5⟩ := b_load hm2 (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (t.regs.rsp.toBitVec - 64) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a5; subst ha5
  have hm3 := b_store hm2 (i := 5) (by omega) t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  clear hm2 hF5 F5
  obtain ⟨F4, hF4⟩ := b_load hm3 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (t.regs.rsp.toBitVec - 64) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a4; subst ha4
  have hm4 := b_store hm3 (i := 4) (by omega) t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  clear hm3 hF4 F4
  obtain ⟨F3, hF3⟩ := b_load hm4 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF3 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (t.regs.rsp.toBitVec - 64) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a3; subst ha3
  have hm5 := b_store hm4 (i := 3) (by omega) t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  clear hm4 hF3 F3
  sym => kstep 1; tactic =>
  obtain ⟨F2, hF2⟩ := b_load hm5 (i := 2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF2 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = cellAddr 8 (t.regs.rsp.toBitVec - 64) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a2; subst ha2
  have hm6 := b_store hm5 (i := 2) (by omega) t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  clear hm5 hF2 F2
  sym => kstep 2; tactic =>
  rename_i vsp _
  have hvsp : vsp = t.regs.rsp.toBitVec - 88 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value vsp; subst hvsp
  have hsav : SavedOk t (upd (upd (upd (upd (upd (upd b0 7 t.regs.r15.toBitVec.toInt) 6
      t.regs.r14.toBitVec.toInt) 5 t.regs.r13.toBitVec.toInt) 4 t.regs.r12.toBitVec.toInt) 3
      t.regs.rbp.toBitVec.toInt) 2 t.regs.rbx.toBitVec.toInt) := by
    simp [SavedOk, upd]
  generalize upd (upd (upd (upd (upd (upd b0 7 t.regs.r15.toBitVec.toInt) 6
      t.regs.r14.toBitVec.toInt) 5 t.regs.r13.toBitVec.toInt) 4 t.regs.r12.toBitVec.toInt) 3
      t.regs.rbp.toBitVec.toInt) 2 t.regs.rbx.toBitVec.toInt = b1 at hsav hm6
  refine wp_spec t ra n M c pl g psr ng0 F a iv nv b1 hsav _ ⟨hdf, hrsi, ?_, ?_, hrdx⟩ rfl hn
    hrdi hrcx hm6
  · show BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.r9.toNat) = _
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hr9, signExtend_ofNat32' (by omega)]
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 t.regs.r8.toNat)) = _
    rw [setWidth_setWidth32, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hr8]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `free(workperm)`: `jmp L407a6d`, then `za1_spec`. -/
theorem wpf_back (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a nv b)
    (s : MachineData) (hR : Regs n M c pl s)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hn : n < 2 ^ 30)
    (hlt : (ng0 .workpermSz).toNat < n)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At ng0 ⋆ (DynBlock 4 (ng0 .workpermSz) (ng0 .workperm) ⋆ (Heap ⋆ F)))) :
    Eventually (step1 chunk046.toExecutable) (WPB t ra n M c pl g psr ng0 F)
      ⟨s, chunk046.toExecutable.addrOf 108⟩ := by
  sym => kstep 1; tactic =>
  exact za1_spec t ra n M c pl g psr ng0 F a iv nv b hsl _ hR hrsp hn hlt hmem

set_option maxRecDepth 100000 in
theorem c46a24 : chunk046.toExecutable.addrOf 24 = 0x407a88 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `nauty_zalloc` with the block `p`: `mov %rax, workperm; test %rax, %rax; je
alloc_error`, the jump not taken (`p ≠ 0`). -/
theorem wpz_back (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a nv b)
    (s : MachineData) (hR : Regs n M c pl s)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88)
    (p : Nat) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp : p < 2 ^ 47)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At (setF ng0 .workpermSz n) ⋆ (DynBlock 4 (n : Int) (p : Int) ⋆ (Heap ⋆ F)))) :
    Eventually (step1 chunk046.toExecutable) (WPA t ra n M c pl g psr ng0 F)
      ⟨s, chunk046.toExecutable.addrOf 23⟩ := by
  obtain ⟨F0, h0⟩ := ng_load hmem .workperm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    simp only [address_size, rip_addr, c46a24]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm1 := ng_store hmem .workperm s.regs.rax.toBitVec.toInt
  rw [storeInt_congr (a' := naugraphR.addr .workperm) _ _ ?ha]
  case ha => simp only [address_size, rip_addr, c46a24]; decide
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear h0 F0 hmem
  rw [hrax, toInt_ofNat64 (by omega)] at hm1
  sym => kstep 2; tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self, hrax,
      ofNat_toNat_u64]
  clear_value w; subst hw
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false :=
    Track4.IO.bv_ne_zero (by rw [BitVec.toNat_ofNat]; omega)
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  have e1 : setF (setF ng0 .workpermSz n) .workperm p .workpermSz = n := by simp [setF]
  have e2 : setF (setF ng0 .workpermSz n) .workperm p .workperm = p := by simp [setF]
  refine .done _ ⟨rfl, a, iv, nv, b, setF (setF ng0 .workpermSz n) .workperm p, hsl,
    ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩, hrsp, ?_, by rw [e1]; simp, by rw [e1, e2]; exact hm1⟩
  intro f h1 h2
  simp [setF, h1, h2]

/-! ### `DYNALLOC1(workset, m)` -/

set_option maxRecDepth 100000 in
theorem c46a28 : chunk046.toExecutable.addrOf 28 = 0x407a98 := by decide
set_option maxRecDepth 100000 in
theorem c46a36 : chunk046.toExecutable.addrOf 36 = 0x407ab8 := by decide
set_option maxRecDepth 100000 in
theorem c46a38 : chunk046.toExecutable.addrOf 38 = 0x407ac4 := by decide
set_option maxRecDepth 100000 in
theorem c46a112 : chunk046.toExecutable.addrOf 112 = 0x407bbf := by decide

/-- `ng` is `ng0` but for `workset`'s pair. -/
def Agree8 (ng0 ng : NaugraphF → Int) : Prop :=
  ∀ f, f ≠ .worksetSz → f ≠ .workset → ng f = ng0 f

/-- Where the `workset` `DYNALLOC1` stops (as `WPStop`). -/
def WSA (t : MachineData) (ra : Int64) (n M : Nat) (c pl g psr : BitVec 64)
    (ng0 : NaugraphF → Int) (F : Mem 64 → Prop) (st : MachineState) : Prop :=
  st.pc = chunk046.toExecutable.addrOf 40 ∧ ∃ a iv nv b ng, SlotsOk t g psr n a nv b ∧
    Regs n M c pl st.data ∧ st.data.regs.r12.toBitVec = BitVec.ofNat 64 M ∧
    st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88 ∧ Agree8 ng0 ng ∧
    M ≤ (ng .worksetSz).toNat ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At ng ⋆ (DynBlock 8 (ng .worksetSz) (ng .workset) ⋆ (Heap ⋆ F)))

def WSB (t : MachineData) (ra : Int64) (n M : Nat) (c pl g psr : BitVec 64)
    (ng0 : NaugraphF → Int) (F : Mem 64 → Prop) (st : MachineState) : Prop :=
  st.pc = chunk046.toExecutable.addrOf 37 + -23197 ∧ ∃ a iv nv b, SlotsOk t g psr n a nv b ∧
    Regs n M c pl st.data ∧ st.data.regs.r12.toBitVec = BitVec.ofNat 64 M ∧
    st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 96 ∧
    st.data.regs.rdi.toNat = 8 * M ∧ (ng0 .worksetSz).toNat < M ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk046.toExecutable.addrOf 37) a iv nv b ra
      (naugraphR.At (setF ng0 .worksetSz M) ⋆
        (DynBlock 8 (ng0 .worksetSz) (ng0 .workset) ⋆ (Heap ⋆ F)))

def WSC (t : MachineData) (ra : Int64) (n M : Nat) (c pl g psr : BitVec 64)
    (ng0 : NaugraphF → Int) (F : Mem 64 → Prop) (st : MachineState) : Prop :=
  st.pc = chunk046.toExecutable.addrOf 113 + -23972 ∧ ∃ a iv nv b, SlotsOk t g psr n a nv b ∧
    Regs n M c pl st.data ∧ st.data.regs.r12.toBitVec = BitVec.ofNat 64 M ∧
    st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 96 ∧
    (ng0 .worksetSz).toNat < M ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk046.toExecutable.addrOf 113) a iv nv b ra
      (naugraphR.At ng0 ⋆ (DynBlock 8 (ng0 .worksetSz) (ng0 .workset) ⋆ (Heap ⋆ F)))

def WSStop (t : MachineData) (ra : Int64) (n M : Nat) (c pl g psr : BitVec 64)
    (ng0 : NaugraphF → Int) (F : Mem 64 → Prop) (st : MachineState) : Prop :=
  WSA t ra n M c pl g psr ng0 F st ∨ WSB t ra n M c pl g psr ng0 F st ∨
    WSC t ra n M c pl g psr ng0 F st

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407aa9: lea (,%r12,8), %rdi; mov %r12, workset_sz; call nauty_zalloc`. -/
theorem za2_spec (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a nv b)
    (s : MachineData) (hR : Regs n M c pl s) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 M)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hM : M < 2 ^ 25)
    (hlt : (ng0 .worksetSz).toNat < M)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At ng0 ⋆ (DynBlock 8 (ng0 .worksetSz) (ng0 .workset) ⋆ (Heap ⋆ F)))) :
    Eventually (step1 chunk046.toExecutable) (WSB t ra n M c pl g psr ng0 F)
      ⟨s, chunk046.toExecutable.addrOf 33⟩ := by
  obtain ⟨F0, h0⟩ := ng_load hmem .worksetSz
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    simp only [address_size, rip_addr, c46a36]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm1 := ng_store hmem .worksetSz s.regs.r12.toBitVec.toInt
  rw [storeInt_congr (a' := naugraphR.addr .worksetSz) _ _ ?ha]
  case ha => simp only [address_size, rip_addr, c46a36]; decide
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear h0 F0 hmem
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 96 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r9; subst hr9
  have hm2 := call_mem hm1 (chunk046.toExecutable.addrOf 37)
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  rw [hr12, toInt_ofNat64 (by omega)] at hm2
  refine .done _ ⟨rfl, a, iv, nv, b, hsl, ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩, hr12,
    rfl, ?_, hlt, hm2⟩
  simp only [address_size, ofNat_toNat_u64, hr12, BitVec.setWidth_eq, ofInt_disp_zero,
    BitVec.add_zero, ofInt_zero64, BitVec.zero_add]
  rw [toInt_ofNat64 (by omega), show (M : Int) * ((8 : Nat) : Int) = ((8 * M : Nat) : Int) by
    push_cast; exact Int.mul_comm _ _, BitVec.ofInt_natCast]
  simp only [UInt64.toNat, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407a91: mov workset_sz, %rax; movslq %r14d, %r12`, then `DYNALLOC1(workset, m)`. -/
theorem ws_spec (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a nv b)
    (s : MachineData) (hR : Regs n M c pl s)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hM : M < 2 ^ 25)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At ng0 ⋆ (DynBlock 8 (ng0 .worksetSz) (ng0 .workset) ⋆ (Heap ⋆ F)))) :
    Eventually (step1 chunk046.toExecutable) (WSStop t ra n M c pl g psr ng0 F)
      ⟨s, chunk046.toExecutable.addrOf 26⟩ := by
  have hdyn : 0 ≤ ng0 .worksetSz ∧ ((ng0 .worksetSz).toNat = 0 ∨
      (0 ≤ ng0 .workset ∧ ng0 .workset + 8 * (ng0 .worksetSz).toNat ≤ 2 ^ 47)) := by
    obtain ⟨_, h⟩ := rest_pick (Q := DynBlock 8 (ng0 .worksetSz) (ng0 .workset))
      (G := naugraphR.At ng0 ⋆ (Heap ⋆ F)) hmem (by ac_rfl)
    exact dyn_facts h
  have hcap : ng0 .worksetSz < 2 ^ 64 := by
    rcases hdyn.2 with h | h
    · omega
    · omega
  obtain ⟨F0, h0⟩ := ng_load hmem .worksetSz
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    simp only [address_size, rip_addr, c46a28]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h0 F0
  simp only [ofInt_ofBytes_toBytes 64 8 rfl]
  sym => kstep 1; tactic =>
  have hr12 : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.r14.toNat) = BitVec.ofNat 64 M := by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hR.r14, signExtend_ofNat32' (by omega)]
  simp only [hr12]
  sym => kstep 1; tactic =>
  rename_i vd st0
  have hX : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (ng0 .worksetSz)).toNat).toNat =
      BitVec.ofInt 64 (ng0 .worksetSz) := by simp only [ofNat_toNat_bv]
  have hvd : vd = BitVec.ofNat 64 M - BitVec.ofInt 64 (ng0 .worksetSz) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0']
  clear_value vd; subst hvd
  sym => kstep 1; tactic =>
  simp only [ofNat_toNat_bv]
  rw [jbe_cond_reg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    ofInt_toNat64 hdyn.1 hcap]
  by_cases hle : M ≤ (ng0 .worksetSz).toNat
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (.inl ⟨rfl, a, iv, nv, b, ng0, hsl, ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩, rfl,
      hrsp, fun _ _ _ => rfl, hle, hmem⟩)
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 2; tactic =>
    rename_i w _
    have hw : w = BitVec.ofInt 64 (ng0 .worksetSz) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self]
    clear_value w; subst hw
    by_cases h0 : (ng0 .worksetSz).toNat = 0
    · have he : ng0 .worksetSz = 0 := by omega
      have hz : (BitVec.ofInt 64 (ng0 .worksetSz) == BitVec.zero 64) = true := by
        rw [he]; rfl
      simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact eventually_weaken _ _ _ _ (fun _ h => .inr (.inl h))
        (za2_spec t ra n M c pl g psr ng0 F a iv nv b hsl _
          ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩ rfl hrsp hM (by omega) hmem)
    · have hz : (BitVec.ofInt 64 (ng0 .worksetSz) == BitVec.zero 64) = false :=
        Track4.IO.bv_ne_zero (by rw [ofInt_toNat64 hdyn.1 hcap]; exact h0)
      simp only [hz, Bool.not_false, ↓reduceIte]
      sym => kstep 0; tactic =>
      obtain ⟨F0, h0'⟩ := ng_load hmem .workset
      sym =>
      kstep 2
      case h_mem => tactic =>
        refine sep_at_eq h0' ?_
        simp only [address_size, rip_addr, c46a112]; decide
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      clear h0' F0
      obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hmem)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
      case h_len => exact hbs
      kstep 0
      tactic =>
      rename_i r9
      have hr9 : r9 = t.regs.rsp.toBitVec - 96 := by
        simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
      clear_value r9; subst hr9
      have hm4 := call_mem hmem (chunk046.toExecutable.addrOf 113)
      generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
      exact .done _ (.inr (.inr ⟨rfl, a, iv, nv, b, hsl, ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩,
        rfl, rfl, by omega, hm4⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `free(workset)`: `jmp L407aa9`, then `za2_spec`. -/
theorem wsf_back (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a nv b)
    (s : MachineData) (hR : Regs n M c pl s) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 M)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hM : M < 2 ^ 25)
    (hlt : (ng0 .worksetSz).toNat < M)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At ng0 ⋆ (DynBlock 8 (ng0 .worksetSz) (ng0 .workset) ⋆ (Heap ⋆ F)))) :
    Eventually (step1 chunk046.toExecutable) (WSB t ra n M c pl g psr ng0 F)
      ⟨s, chunk046.toExecutable.addrOf 113⟩ := by
  sym => kstep 1; tactic =>
  exact za2_spec t ra n M c pl g psr ng0 F a iv nv b hsl _ hR hr12 hrsp hM hlt hmem

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `nauty_zalloc` with the block `p`: `mov %rax, workset; test %rax, %rax; je
alloc_error`, the jump not taken (`p ≠ 0`). -/
theorem wsz_back (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a nv b)
    (s : MachineData) (hR : Regs n M c pl s) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 M)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88)
    (p : Nat) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp : p < 2 ^ 47)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At (setF ng0 .worksetSz M) ⋆ (DynBlock 8 (M : Int) (p : Int) ⋆ (Heap ⋆ F)))) :
    Eventually (step1 chunk046.toExecutable) (WSA t ra n M c pl g psr ng0 F)
      ⟨s, chunk046.toExecutable.addrOf 37⟩ := by
  obtain ⟨F0, h0⟩ := ng_load hmem .workset
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    simp only [address_size, rip_addr, c46a38]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm1 := ng_store hmem .workset s.regs.rax.toBitVec.toInt
  rw [storeInt_congr (a' := naugraphR.addr .workset) _ _ ?ha]
  case ha => simp only [address_size, rip_addr, c46a38]; decide
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear h0 F0 hmem
  rw [hrax, toInt_ofNat64 (by omega)] at hm1
  sym => kstep 2; tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self, hrax,
      ofNat_toNat_u64]
  clear_value w; subst hw
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false :=
    Track4.IO.bv_ne_zero (by rw [BitVec.toNat_ofNat]; omega)
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  have e1 : setF (setF ng0 .worksetSz M) .workset p .worksetSz = M := by simp [setF]
  have e2 : setF (setF ng0 .worksetSz M) .workset p .workset = p := by simp [setF]
  refine .done _ ⟨rfl, a, iv, nv, b, setF (setF ng0 .worksetSz M) .workset p, hsl,
    ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩, hr12, hrsp, ?_, by rw [e1]; simp,
    by rw [e1, e2]; exact hm1⟩
  intro f h1 h2
  simp [setF, h1, h2]

/-! ### The exit -/

/-- Returned to `ra` under the SysV convention (144 bytes of stack), with `eax` the value `v`. -/
def LDone (t : MachineData) (ra : Int64) (X : Mem 64 → Prop) (v : Int) (st : MachineState) :
    Prop :=
  st.pc = ra ∧ SysV.Ret 144 X ra t st.data ∧
    st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 v

theorem ofInt_toInt_bytes (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem val32 {k : Nat} (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32 (k : Int))).toNat).toNat).toInt
      = k := by
  rw [BitVec.ofInt_natCast]
  have h1 : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k := by
    simp; omega
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact toInt_ofNat32 hk

/-- The registers restored from the slots. -/
theorem slots_regs {t : MachineData} {b : Nat → Int} (h : SavedOk t b) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (b 2)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (b 3)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (b 4)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (b 5)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (b 6)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (b 7)))) = t.regs.r15 := by
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := h
  rw [h2, h3, h4, h5, h6, h7]
  exact ⟨ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _,
    ofInt_toInt_bytes _, ofInt_toInt_bytes _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407b5a: mov 0x10(%rsp), %ebx; mov 0x18(%rsp), %rsi; mov %ebx, (%rsi)`, the six `pop`s and
`ret`: `*samerows = i`, return `eax`. -/
theorem exit_spec (X : Mem 64 → Prop) (a : Nat → Int) (iv nv : Int) (b : Nat → Int)
    (hsav : SavedOk t b) (hb0 : b 0 = psr.toInt) (sv : Int) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false) (v : Int)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 v) (k : Nat) (hiv : iv = k)
    (hk : k < 2 ^ 31)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra (cell 4 psr sv ⋆ X)) :
    Eventually (step1 chunk046.toExecutable) (LDone t ra (cell 4 psr k ⋆ X) v)
      ⟨s, chunk046.toExecutable.addrOf 80⟩ := by
  obtain ⟨F0, h0⟩ := iv_load hmem
  obtain ⟨F1, h1⟩ := b_load hmem (i := 0) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h0 h1 F0 F1
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, ofInt_ofBytes_toBytes 32 4 rfl, hb0,
    BitVec.ofInt_toInt, hiv]
  have hp := rest_load hmem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hp ?_
    saddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm1 := rest_store (P' := cell 4 psr k) hmem fun G hg =>
    Mem.storeInt_sep _ 4 _ _ s.dmem ⟨hg, Int.toBytes_length _ _⟩ (k : Int)
  rw [val32 hk, storeInt_congr (a' := psr) _ _ ?ha]
  case ha => saddr
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear hp hmem
  obtain ⟨F2, h2⟩ := b_load hm1 (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := b_load hm1 (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := b_load hm1 (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := b_load hm1 (i := 5) (by omega)
  obtain ⟨F6, h6⟩ := b_load hm1 (i := 6) (by omega)
  obtain ⟨F7, h7⟩ := b_load hm1 (i := 7) (by omega)
  obtain ⟨Fr', hr⟩ := ret_load hm1
  obtain ⟨e2, e3, e4, e5, e6, e7⟩ := slots_regs hsav
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq h2 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e2, e3, e4, e5, e6, e7⟩, ret_mem hm1⟩, hrax⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407bc9: mov 0x14(%rsp), %eax; mov %eax, 0x10(%rsp); xor %eax, %eax; jmp L407b5a`: every row
agreed, `*samerows = n`, return `0`. -/
theorem fin_spec (X : Mem 64 → Prop) (a : Nat → Int) (iv nv : Int) (b : Nat → Int)
    (hsl : SlotsOk t g psr n a nv b) (sv : Int) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false)
    (hn : n < 2 ^ 30)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv nv b ra (cell 4 psr sv ⋆ X)) :
    Eventually (step1 chunk046.toExecutable) (LDone t ra (cell 4 psr n ⋆ X) 0)
      ⟨s, chunk046.toExecutable.addrOf 114⟩ := by
  obtain ⟨hga, hnv, hb0, hsav⟩ := hsl
  subst hnv
  obtain ⟨F0, h0⟩ := nv_load hmem
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h0 F0
  simp only [ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨F1, h1⟩ := iv_load hmem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1
  have hm1 := iv_store hmem (n : Int)
  rw [val32 (by omega), storeInt_congr (a' := t.regs.rsp.toBitVec - 72) _ _ ?ha]
  case ha => saddr; rw [hrsp]; try bv_omega
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear hmem
  sym => kstep 2; tactic =>
  rename_i vx _
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx; subst hvx
  refine exit_spec t ra psr X a n n b hsav hb0 sv _ ?_ ?_ 0 ?_ n rfl (by omega) hm1
  · exact hrsp
  · exact hdf
  · rfl

/-! ### The loop's memory -/

/-- The loop's memory after the frame: naugraph.c's statics `ng`, `workperm`'s first `n` cells
`vals`, `workset`'s first `M` words `w`, `g`'s and `canong`'s words, `lab`, and the rest `J`. -/
def LR (n M : Nat) (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat)
    (ng : NaugraphF → Int) (vals : Nat → Int) (w : Nat → BitVec 64) (J : Mem 64 → Prop) :
    Mem 64 → Prop :=
  naugraphR.At ng ⋆ (CellsAt 4 (BitVec.ofInt 64 (ng .workperm)) vals n ⋆
    (CellsAt 8 (BitVec.ofInt 64 (ng .workset)) (words w) M ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
    (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ J)))))

section LoopMem
variable {m : Mem 64} {r : BitVec 64} {a : Nat → Int} {iv nv : Int} {b : Nat → Int} {ra : Int64}
  {n M : Nat} {g c pl psr : BitVec 64} {gw cw : Nat → BitVec 64} {lab : Array Nat}
  {ng : NaugraphF → Int} {vals : Nat → Int} {w : Nat → BitVec 64} {J : Mem 64 → Prop} {sv : Int}

theorem body_mono {P Q : Mem 64 → Prop} (h : m =⋆ BodyMem r a iv nv b ra P)
    (hPQ : ∀ m, P m → Q m) : m =⋆ BodyMem r a iv nv b ra Q := by
  unfold BodyMem Fr at h ⊢
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) hPQ h) h) h) h) h) h) h

theorem lr_ng (n M : Nat) (g c pl psr : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat)
    (ng : NaugraphF → Int) (vals : Nat → Int) (w : Nat → BitVec 64) (J : Mem 64 → Prop)
    (sv : Int) :
    (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J) =
    naugraphR.At ng ⋆ (cell 4 psr sv ⋆ (CellsAt 4 (BitVec.ofInt 64 (ng .workperm)) vals n ⋆
    (CellsAt 8 (BitVec.ofInt 64 (ng .workset)) (words w) M ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
    (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ J)))))) := by
  unfold LR; ac_rfl

theorem lr_wp (n M : Nat) (g c pl psr : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat)
    (ng : NaugraphF → Int) (vals : Nat → Int) (w : Nat → BitVec 64) (J : Mem 64 → Prop)
    (sv : Int) :
    (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J) =
    CellsAt 4 (BitVec.ofInt 64 (ng .workperm)) vals n ⋆ (cell 4 psr sv ⋆ (naugraphR.At ng ⋆
    (CellsAt 8 (BitVec.ofInt 64 (ng .workset)) (words w) M ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
    (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ J)))))) := by
  unfold LR; ac_rfl

theorem lr_ws (n M : Nat) (g c pl psr : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat)
    (ng : NaugraphF → Int) (vals : Nat → Int) (w : Nat → BitVec 64) (J : Mem 64 → Prop)
    (sv : Int) :
    (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J) =
    CellsAt 8 (BitVec.ofInt 64 (ng .workset)) (words w) M ⋆ (cell 4 psr sv ⋆ (naugraphR.At ng ⋆
    (CellsAt 4 (BitVec.ofInt 64 (ng .workperm)) vals n ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
    (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ J)))))) := by
  unfold LR; ac_rfl

theorem lr_c (n M : Nat) (g c pl psr : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat)
    (ng : NaugraphF → Int) (vals : Nat → Int) (w : Nat → BitVec 64) (J : Mem 64 → Prop)
    (sv : Int) :
    (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J) =
    CellsAt 8 c (words cw) (M * n) ⋆ (cell 4 psr sv ⋆ (naugraphR.At ng ⋆
    (CellsAt 4 (BitVec.ofInt 64 (ng .workperm)) vals n ⋆
    (CellsAt 8 (BitVec.ofInt 64 (ng .workset)) (words w) M ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
    (CellsAt 4 pl (arrInt lab) n ⋆ J)))))) := by
  unfold LR; ac_rfl

theorem lr_lab (n M : Nat) (g c pl psr : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat)
    (ng : NaugraphF → Int) (vals : Nat → Int) (w : Nat → BitVec 64) (J : Mem 64 → Prop)
    (sv : Int) :
    (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J) =
    CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ (naugraphR.At ng ⋆
    (CellsAt 4 (BitVec.ofInt 64 (ng .workperm)) vals n ⋆
    (CellsAt 8 (BitVec.ofInt 64 (ng .workset)) (words w) M ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
    (CellsAt 8 c (words cw) (M * n) ⋆ J)))))) := by
  unfold LR; ac_rfl

theorem lr_vals {vals' : Nat → Int} (hv : ∀ p < n, vals p = vals' p) :
    LR n M g c pl gw cw lab ng vals w J = LR n M g c pl gw cw lab ng vals' w J := by
  unfold LR; rw [CellsAt.congr hv]

theorem lr_ng_load
    (h : m =⋆ BodyMem r a iv nv b ra (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J))
    (f : NaugraphF) : ∃ F, m =⋆ Eq ((Int.toBytes 8 (ng f)).At (naugraphR.addr f)) ⋆ F := by
  rw [lr_ng] at h; exact ng_load h f

theorem lr_wp_store
    (h : m =⋆ BodyMem r a iv nv b ra (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J))
    {p : Nat} (hp : p < n) (v : Int) :
    m.storeInt (cellAddr 4 (BitVec.ofInt 64 (ng .workperm)) p) 4 v =⋆
      BodyMem r a iv nv b ra (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng (upd vals p v) w J) := by
  rw [lr_wp] at h ⊢
  exact rest_store h fun _ hg => CellsAt.store hg hp v

theorem lr_wp_load
    (h : m =⋆ BodyMem r a iv nv b ra (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J))
    {p : Nat} (hp : p < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (vals p)).At
      (cellAddr 4 (BitVec.ofInt 64 (ng .workperm)) p)) ⋆ F := by
  rw [lr_wp] at h; exact CellsAt.load (rest_load h) hp

theorem lr_lab_load
    (h : m =⋆ BodyMem r a iv nv b ra (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J))
    {k : Nat} (hk : k < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt lab k)).At (cellAddr 4 pl k)) ⋆ F := by
  rw [lr_lab] at h; exact CellsAt.load (rest_load h) hk

theorem lr_ws_load
    (h : m =⋆ BodyMem r a iv nv b ra (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J))
    {k : Nat} (hk : k < M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words w k)).At
      (cellAddr 8 (BitVec.ofInt 64 (ng .workset)) k)) ⋆ F := by
  rw [lr_ws] at h; exact CellsAt.load (rest_load h) hk

theorem lr_c_load
    (h : m =⋆ BodyMem r a iv nv b ra (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J))
    {k : Nat} (hk : k < M * n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words cw k)).At (cellAddr 8 c k)) ⋆ F := by
  rw [lr_c] at h; exact CellsAt.load (rest_load h) hk

end LoopMem

/-- The registers of the row loop at row `i`. -/
structure LRegs (n M i : Nat) (c pl : BitVec 64) (s : MachineData) : Prop where
  df : s.df = false
  rbx : s.regs.rbx.toBitVec = cellAddr 8 c (M * i)
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 M
  r13 : s.regs.r13.toBitVec = BitVec.ofNat 64 i
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 M
  r15 : s.regs.r15.toBitVec = pl

/-- Rows `i ..` decide `testcanlab`'s value `res`. -/
def TI {n : Nat} (rows : Array (VSet n)) (canong : Array (VSet n)) (lab : Array Nat)
    (res : Int × Nat) (i : Nat) : Prop :=
  res = tclGo ⟨rows⟩ canong lab (List.range' i (n - i))

theorem TI_cons {n : Nat} {rows canong : Array (VSet n)} {lab : Array Nat} {res : Int × Nat}
    {i : Nat} (h : TI rows canong lab res i) (hi : i < n) :
    res = (match (rows[lab[i]!]!.permset (invPerm lab)).rowCmp canong[i]! with
      | .lt => (-1, i)
      | .gt => (1, i)
      | .eq => tclGo ⟨rows⟩ canong lab (List.range' (i + 1) (n - (i + 1)))) := by
  rw [TI, show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ] at h
  exact h

/-- The loop's stop: returned with `res`, or at the call to `permset` for row `i`. -/
def LoopQ (t : MachineData) (ra : Int64) (psr : BitVec 64) (res : Int × Nat) (X : Mem 64 → Prop)
    (P : MachineState → Prop) (st : MachineState) : Prop :=
  LDone t ra (cell 4 psr res.2 ⋆ X) res.1 st ∨ P st

/-- The registers at the call to `permset` for row `i`. -/
structure CRegs (n M i : Nat) (g c pl : BitVec 64) (lab : Array Nat) (ng : NaugraphF → Int)
    (s : MachineData) : Prop extends LRegs n M i c pl s where
  rdi : s.regs.rdi.toBitVec = cellAddr 8 g (M * lab[i]!)
  rsi : s.regs.rsi.toBitVec = BitVec.ofInt 64 (ng .workset)
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M
  rcx : s.regs.rcx.toBitVec = BitVec.ofInt 64 (ng .workperm)

/-- At the call to `permset(g + m * lab[i], workset, m, workperm)` for row `i`. -/
def PCall (t : MachineData) (ra : Int64) (n M : Nat) (g c pl psr : BitVec 64)
    (gw cw : Nat → BitVec 64) (lab : Array Nat) (ng : NaugraphF → Int) (vals : Nat → Int)
    (J : Mem 64 → Prop) (sv : Int) (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk046.toExecutable.addrOf 64 + 11735 ∧ ∃ a b w, a 0 = ((8 * M : Nat) : Int) ∧
    SlotsOk t g psr n a n b ∧ CRegs n M i g c pl lab ng st.data ∧
    st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 96 ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk046.toExecutable.addrOf 64) a i n b ra
      (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J)

theorem sib_addr (k : Nat) (x : BitVec 64) (i : Nat) :
    cellAddr k x i = x + BitVec.ofNat 64 i * BitVec.ofInt 64 ((k : Nat) : Int) := by
  rw [cellAddr, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod, Nat.add_mod,
    Nat.mod_mod, Nat.mul_comm k]

theorem sx_lab {lab : Array Nat} {i n : Nat} (h : lab[i]! < n) (hn : n < 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (arrInt lab i)) = BitVec.ofNat 64 lab[i]! := by
  rw [arrInt, BitVec.ofInt_natCast, signExtend_ofNat32' (by omega)]

theorem ofNat32_u64 (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

theorem row_addr (g : BitVec 64) {M l : Nat} (hM : M < 2 ^ 25) (hl : l < 2 ^ 30) :
    BitVec.ofInt 64 g.toInt + BitVec.ofNat 64 l * BitVec.ofInt 64 ((8 * M : Nat) : Int) =
      cellAddr 8 g (M * l) := by
  rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast, cellAddr]
  apply BitVec.eq_of_toNat_eq
  have h1 : l * (8 * M) < 2 ^ 64 := by
    have : l * (8 * M) < 2 ^ 30 * (8 * 2 ^ 25) := Nat.mul_lt_mul'' hl (by omega)
    omega
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * M < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show 8 * (M * l) < 2 ^ 64 by
      rw [← Nat.mul_assoc, Nat.mul_comm (8 * M)]; exact h1),
    show 8 * (M * l) = l * (8 * M) by rw [← Nat.mul_assoc, Nat.mul_comm]]

set_option maxRecDepth 100000 in
theorem c46a58 : chunk046.toExecutable.addrOf 58 = 0x407b0e := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407b07`: `permset(g + m * lab[i], workset, m, workperm)`, with `i` stored. -/
theorem row_spec {gw cw : Nat → BitVec 64} {lab : Array Nat} {ng : NaugraphF → Int}
    {vals : Nat → Int} {w : Nat → BitVec 64} {J : Mem 64 → Prop} {sv : Int} (i : Nat)
    (a : Nat → Int) (iv : Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a n b)
    (ha0 : a 0 = ((8 * M : Nat) : Int)) (s : MachineData) (hR : LRegs n M i c pl s)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofInt 64 (ng .workperm))
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hi : i < n) (hn : n < 2 ^ 30)
    (hM : M < 2 ^ 25) (hlab : ∀ j < n, lab[j]! < n)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv n b ra
      (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J)) :
    Eventually (step1 chunk046.toExecutable) (PCall t ra n M g c pl psr gw cw lab ng vals J sv i)
      ⟨s, chunk046.toExecutable.addrOf 56⟩ := by
  obtain ⟨F0, h0⟩ := lr_ng_load hmem .workset
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    simp only [address_size, rip_addr, c46a58]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h0 F0
  simp only [ofInt_ofBytes_toBytes 64 8 rfl]
  obtain ⟨F1, h1⟩ := lr_lab_load hmem hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    saddr; rw [hR.r15, hR.r13]; exact sib_addr 4 pl i
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, sx_lab (hlab i hi) hn]
  sym => kstep 1; tactic =>
  obtain ⟨F2, h2⟩ := iv_load hmem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h2 F2
  have hm1 := iv_store hmem (i : Int)
  rw [ofNat32_rbp hR.r13 (by omega), storeInt_congr (a' := t.regs.rsp.toBitVec - 72) _ _ ?ha]
  case ha => saddr; rw [hrsp]; try bv_omega
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear hmem
  obtain ⟨F3, h3⟩ := a_load hm1 (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3 F3
  obtain ⟨F4, h4⟩ := a_load hm1 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h4 F4
  rename_i vm _ _ _ _ _ vd _
  have hvd : vd = cellAddr 8 g (M * lab[i]!) := by
    simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, ha0, hsl.1,
      ofNat_toNat_bv]
    exact row_addr g hM (by have := hlab i hi; omega)
  clear_value vd; subst hvd
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 96 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r9; subst hr9
  have hm2 := call_mem hm1 (chunk046.toExecutable.addrOf 64)
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  refine .done _ ⟨rfl, a, b, w, ha0, hsl, ⟨⟨hR.df, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14, hR.r15⟩,
    rfl, rfl, ?_, hrcx⟩, rfl, hm2⟩
  show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r14.toNat)) = _
  rw [ofNat32_u64, hR.r14]
  bv_omega

/-- The loop's memory after `*samerows`, with `workperm` holding `invPerm lab`. -/
def LX (n M : Nat) (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat)
    (ng : NaugraphF → Int) (J : Mem 64 → Prop) : Mem 64 → Prop := fun m =>
  ∃ w, LR n M g c pl gw cw lab ng (arrInt (invPerm lab)) w J m

/-- At the call to `permset` for a row `i` that decides `res`. -/
def LP (t : MachineData) (ra : Int64) (n M : Nat) (g c pl psr : BitVec 64)
    (gw cw : Nat → BitVec 64) (lab : Array Nat) (ng : NaugraphF → Int) (J : Mem 64 → Prop)
    (sv : Int) (rows canong : Array (VSet n)) (res : Int × Nat) (lo : Nat) (st : MachineState) :
    Prop :=
  ∃ i, lo ≤ i ∧ i < n ∧ TI rows canong lab res i ∧
    PCall t ra n M g c pl psr gw cw lab ng (arrInt (invPerm lab)) J sv i st

theorem lx_mem {m : Mem 64} {r : BitVec 64} {a : Nat → Int} {iv nv : Int} {b : Nat → Int}
    {ra : Int64} {n M : Nat} {g c pl psr : BitVec 64} {gw cw : Nat → BitVec 64}
    {lab : Array Nat} {ng : NaugraphF → Int} {w : Nat → BitVec 64} {J : Mem 64 → Prop} {sv : Int}
    (h : m =⋆ BodyMem r a iv nv b ra
      (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng (arrInt (invPerm lab)) w J)) :
    m =⋆ BodyMem r a iv nv b ra (cell 4 psr sv ⋆ LX n M g c pl gw cw lab ng J) :=
  body_mono h fun _ h => sep_mono (fun _ h => h) (fun _ h => ⟨w, h⟩) h

theorem sub_eq_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x - BitVec.ofNat 64 y == BitVec.zero 64) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · have : BitVec.ofNat 64 x - BitVec.ofNat 64 y ≠ BitVec.zero 64 := by
      intro he
      have := congrArg BitVec.toNat he
      simp [BitVec.toNat_sub] at this
      omega
    simp only [h, decide_false, beq_eq_false_iff_ne]
    exact this

theorem row_succ (c : BitVec 64) (M i : Nat) :
    BitVec.ofNat 64 (8 * M) + cellAddr 8 c (M * i) = cellAddr 8 c (M * (i + 1)) := by
  rw [cellAddr, cellAddr, Nat.mul_succ, Nat.mul_add, BitVec.ofNat_add]
  ac_rfl

set_option maxRecDepth 100000 in
theorem c46a99 : chunk046.toExecutable.addrOf 99 = 0x407b8c := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407b78`: the next row (`i + 1`, `canong`'s next row); past the last, `L407bc9`. -/
theorem nextrow_spec {gw cw : Nat → BitVec 64} {lab : Array Nat} {ng : NaugraphF → Int}
    {w : Nat → BitVec 64} {J : Mem 64 → Prop} {sv : Int} {rows canong : Array (VSet n)}
    {res : Int × Nat} (i : Nat)
    (a : Nat → Int) (iv : Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a n b)
    (ha0 : a 0 = ((8 * M : Nat) : Int)) (s : MachineData) (hR : LRegs n M i c pl s)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hi : i < n) (hn : n < 2 ^ 30)
    (hM : M < 2 ^ 25) (hlab : ∀ j < n, lab[j]! < n) (hTI : TI rows canong lab res (i + 1))
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv n b ra
      (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng (arrInt (invPerm lab)) w J)) :
    Eventually (step1 chunk046.toExecutable)
      (LoopQ t ra psr res (LX n M g c pl gw cw lab ng J)
        (LP t ra n M g c pl psr gw cw lab ng J sv rows canong res (i + 1)))
      ⟨s, chunk046.toExecutable.addrOf 93⟩ := by
  sym => kstep 2; tactic =>
  obtain ⟨F3, h3⟩ := a_load hmem (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3 F3
  rename_i v1 _ vb _
  have hv1 : v1 = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hR.r13]
    bv_omega
  have hvb : vb = cellAddr 8 c (M * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, ha0, hR.rbx,
      BitVec.ofInt_natCast]
    exact row_succ c M i
  clear_value v1 vb; subst hv1 hvb
  sym => kstep 1; tactic =>
  rename_i vd _
  have hvd : vd = BitVec.ofNat 64 n - BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hR.rbp]
  clear_value vd; subst hvd
  sym => kstep 1; tactic =>
  simp only [sub_eq_zero_iff n (i + 1) (by omega) (by omega)]
  by_cases he : i + 1 = n
  · have hd : decide (n = i + 1) = true := decide_eq_true he.symm
    simp only [hd, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hres : res = (0, n) := by
      rw [hTI, he, Nat.sub_self]; rfl
    subst hres
    exact eventually_weaken _ _ _ _ (fun _ h => .inl h)
      (fin_spec t ra n g psr _ a iv n b hsl sv _ hrsp hR.df hn (lx_mem hmem))
  · simp only [show n ≠ i + 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    obtain ⟨F0, h0⟩ := lr_ng_load hmem .workperm
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq h0 ?_
      simp only [address_size, rip_addr, c46a99]; decide
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    clear h0 F0
    simp only [ofInt_ofBytes_toBytes 64 8 rfl]
    sym => kstep 1; tactic =>
    refine eventually_weaken _ _ _ _ (fun _ h => .inr ⟨i + 1, Nat.le_refl _, by omega, hTI, h⟩)
      (row_spec t ra n M c pl g psr (w := w) (i + 1) a iv b hsl ha0 _ ?_ ?_ ?_ (by omega) hn hM hlab ?_)
    · exact ⟨hR.df, rfl, hR.rbp, hR.r12, rfl, hR.r14, hR.r15⟩
    · rfl
    · exact hrsp
    · exact hmem

/-- `cmp b, a; jnc`: `b ≤ a` unsigned. -/
theorem nc_cond' (a b : BitVec 64) :
    (!((a - b).unsigned != a.unsigned - b.unsigned)) = decide (b.toNat ≤ a.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : b.toNat ≤ a.toNat
  · have h1 : (a - b).unsigned = a.unsigned - b.unsigned := by
      simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    simp [h1, h]
  · have h1 : (a - b).unsigned ≠ a.unsigned - b.unsigned := by
      simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    simp [h1, h]

/-- `cmp b, a; ja`: `b < a` unsigned. -/
theorem ja_cond' (a b : BitVec 64) :
    (!(a - b).unsigned != a.unsigned - b.unsigned && !(a - b == BitVec.zero 64)) =
      decide (b.toNat < a.toNat) := by
  have h1 := nc_cond' a b
  rw [h1]
  by_cases h : b.toNat < a.toNat
  · have : a - b ≠ BitVec.zero 64 := by
      intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub] at this; omega
    simp only [h, Nat.le_of_lt h, decide_true, Bool.true_and, Bool.not_eq_true',
      beq_eq_false_iff_ne]
    exact this
  · by_cases h' : b.toNat ≤ a.toNat
    · have he : a = b := BitVec.eq_of_toNat_eq (by omega)
      subst he; simp
    · simp [h, h']

theorem word_val (x : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (words (fun _ => x) 0))) = x := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, words, BitVec.ofInt_toInt]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407b4b`: compare word `j` of `workset` with word `j` of `canong`'s row `i`. -/
theorem cmp_spec {gw cw : Nat → BitVec 64} {lab : Array Nat} {ng : NaugraphF → Int}
    {w : Nat → BitVec 64} {J : Mem 64 → Prop} {sv : Int} {rows canong : Array (VSet n)}
    {res : Int × Nat} (i : Nat)
    (a : Nat → Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a n b)
    (ha0 : a 0 = ((8 * M : Nat) : Int)) (hi : i < n) (hn : n < 2 ^ 30)
    (hM : M < 2 ^ 25) (hlab : ∀ j < n, lab[j]! < n) (hTI : TI rows canong lab res i)
    (hws : SetRep w M (rows[lab[i]!]!.permset (invPerm lab)))
    (hct : SetRep (fun k => cw (M * i + k)) M canong[i]!) :
    ∀ (d j : Nat), j + d = M → 0 < d → (∀ k < j, w k = cw (M * i + k)) → ∀ (s : MachineData),
    LRegs n M i c pl s → s.regs.rcx.toBitVec = BitVec.ofInt 64 (ng .workset) →
    s.regs.rdx.toBitVec = BitVec.ofNat 64 j →
    s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88 →
    (s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a i n b ra
      (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng (arrInt (invPerm lab)) w J)) →
    Eventually (step1 chunk046.toExecutable)
      (LoopQ t ra psr res (LX n M g c pl gw cw lab ng J)
        (LP t ra n M g c pl psr gw cw lab ng J sv rows canong res (i + 1)))
      ⟨s, chunk046.toExecutable.addrOf 75⟩ := by
  intro d
  induction d with
  | zero => intro _ _ h; omega
  | succ d ih =>
  intro j hjd _ hpre s hR hrcx hrdx hrsp hmem
  have hj : j < M := by omega
  obtain ⟨F0, h0⟩ := lr_c_load hmem (k := M * i + j) (by
    have : M * i + M ≤ M * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    saddr; rw [hR.rbx, hrdx, ← sib_addr, cellAddr_add]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h0 F0
  obtain ⟨F1, h1⟩ := lr_ws_load hmem hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    saddr; rw [hrcx, hrdx]; exact sib_addr 8 _ j
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, words, BitVec.ofInt_toInt]
  rename_i vd _
  have hvd : vd = w j - cw (M * i + j) := by
    simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, words,
      BitVec.ofInt_toInt]
  clear_value vd; subst hvd
  sym => kstep 1; tactic =>
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, words, BitVec.ofInt_toInt, nc_cond']
  have hscan := wordScan_eq hws hct (d + 1) j (by omega) hpre
  have hres := TI_cons hTI hi
  rw [← hscan, wordScan] at hres
  by_cases hlt : (w j).toNat < (cw (M * i + j)).toNat
  · simp only [show ¬ (cw (M * i + j)).toNat ≤ (w j).toNat by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 1; tactic =>
    simp only [hlt, ↓reduceIte] at hres
    subst hres
    refine eventually_weaken _ _ _ _ (fun _ h => .inl h)
      (exit_spec t ra psr _ a i n b hsl.2.2.2 hsl.2.2.1 sv _ ?_ ?_ (-1) ?_ i rfl (by omega)
        (lx_mem hmem))
    · exact hrsp
    · exact hR.df
    · show BitVec.setWidth 32 (4294967295#64) = BitVec.ofInt 32 (-1)
      decide
  · simp only [show (cw (M * i + j)).toNat ≤ (w j).toNat by omega, decide_true, ↓reduceIte]
    simp only [hlt, ↓reduceIte] at hres
    sym => kstep 0; tactic =>
    sym => kstep 2; tactic =>
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, words, BitVec.ofInt_toInt, ja_cond']
    by_cases hgt : (cw (M * i + j)).toNat < (w j).toNat
    · simp only [hgt, decide_true, ↓reduceIte]
      simp only [hgt, ↓reduceIte] at hres
      subst hres
      sym => kstep 0; tactic =>
      sym => kstep 3; tactic =>
      refine eventually_weaken _ _ _ _ (fun _ h => .inl h)
        (exit_spec t ra psr _ a i n b hsl.2.2.2 hsl.2.2.1 sv _ ?_ ?_ 1 ?_ i rfl (by omega)
          (lx_mem hmem))
      · exact hrsp
      · exact hR.df
      · show BitVec.setWidth 32 (1#64) = BitVec.ofInt 32 1
        decide
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [hgt, ↓reduceIte] at hres
      have heq : w j = cw (M * i + j) := BitVec.eq_of_toNat_eq (by omega)
      sym => kstep 0; tactic =>
      sym => kstep 1; tactic =>
      rename_i v1 _
      have hv1 : v1 = BitVec.ofNat 64 (j + 1) := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrdx]
        bv_omega
      clear_value v1; subst hv1
      sym => kstep 1; tactic =>
      rename_i vd _
      have hvd : vd = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 M := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hR.r12]
      clear_value vd; subst hvd
      sym => kstep 1; tactic =>
      simp only [sub_eq_zero_iff (j + 1) M (by omega) (by omega)]
      have hpre' : ∀ k < j + 1, w k = cw (M * i + k) := fun k hk => by
        rcases Nat.lt_or_ge k j with h | h
        · exact hpre k h
        · rw [show k = j by omega]; exact heq
      by_cases he : j + 1 = M
      · have hd : decide (j + 1 = M) = true := decide_eq_true he
        simp only [hd, ↓reduceIte]
        sym => kstep 0; tactic =>
        have hd0 : d = 0 := by omega
        subst hd0
        simp only [wordScan] at hres
        refine nextrow_spec t ra n M c pl g psr (w := w) i a i b hsl ha0 _ ?_ ?_ hi hn hM hlab hres ?_
        · exact ⟨hR.df, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14, hR.r15⟩
        · exact hrsp
        · exact hmem
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        sym => kstep 0; tactic =>
        refine ih (j + 1) (by omega) (by omega) hpre' _ ?_ ?_ rfl ?_ ?_
        · exact ⟨hR.df, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14, hR.r15⟩
        · exact hrcx
        · exact hrsp
        · exact hmem

set_option maxRecDepth 100000 in
theorem c46a67 : chunk046.toExecutable.addrOf 67 = 0x407b35 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `permset`: `test %r14d, %r14d; jle` (not taken, `m > 0`), `workset` into `rcx`,
`j = 0`, then the word loop. -/
theorem back_spec {gw cw : Nat → BitVec 64} {lab : Array Nat} {ng : NaugraphF → Int}
    {w : Nat → BitVec 64} {J : Mem 64 → Prop} {sv : Int} {rows canong : Array (VSet n)}
    {res : Int × Nat} (i : Nat)
    (a : Nat → Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a n b)
    (ha0 : a 0 = ((8 * M : Nat) : Int)) (hi : i < n) (hn : n < 2 ^ 30) (hM0 : 0 < M)
    (hM : M < 2 ^ 25) (hlab : ∀ j < n, lab[j]! < n) (hTI : TI rows canong lab res i)
    (hws : SetRep w M (rows[lab[i]!]!.permset (invPerm lab)))
    (hct : SetRep (fun k => cw (M * i + k)) M canong[i]!) (s : MachineData)
    (hR : LRegs n M i c pl s) (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a i n b ra
      (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng (arrInt (invPerm lab)) w J)) :
    Eventually (step1 chunk046.toExecutable)
      (LoopQ t ra psr res (LX n M g c pl gw cw lab ng J)
        (LP t ra n M g c pl psr gw cw lab ng J sv rows canong res (i + 1)))
      ⟨s, chunk046.toExecutable.addrOf 64⟩ := by
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 M := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [← hR.r14]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 32 M == BitVec.zero 32) = false :=
    beq_eq_false_iff_ne.2 fun he => by
      have := congrArg BitVec.toNat he; simp at this; omega
  have hmsb : (BitVec.ofNat 32 M).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [hz, hmsb]
  sym => kstep 1; tactic =>
  simp only [ite_false]
  sym => kstep 0; tactic =>
  obtain ⟨F0, h0⟩ := lr_ng_load hmem .workset
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    simp only [address_size, rip_addr, c46a67]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h0 F0
  simp only [ofInt_ofBytes_toBytes 64 8 rfl]
  sym => kstep 2; tactic =>
  rename_i vx _
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx; subst hvx
  refine cmp_spec t ra n M c pl g psr i a b hsl ha0 hi hn hM hlab hTI hws hct M 0 (by omega) hM0
    (fun k hk => absurd hk (Nat.not_lt_zero k)) _ ?_ rfl ?_ ?_ ?_
  · exact ⟨hR.df, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14, hR.r15⟩
  · rfl
  · exact hrsp
  · exact hmem

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407ae8`: `workperm[lab[k]] = k`, for `k < n`; then `8 m` into the slot, `i = 0`, the rows. -/
theorem wploop_spec {gw cw : Nat → BitVec 64} {lab : Array Nat} {ng : NaugraphF → Int}
    {w : Nat → BitVec 64} {J : Mem 64 → Prop} {sv : Int} {rows canong : Array (VSet n)}
    {res : Int × Nat} (vals : Nat → Int)
    (a : Nat → Int) (iv : Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a n b)
    (hn : n < 2 ^ 30) (hM : M < 2 ^ 25) (hsz : lab.size = n) (hlab : ∀ j < n, lab[j]! < n)
    (hsurj : ∀ p < n, ∃ j < n, lab[j]! = p) (hTI : TI rows canong lab res 0) :
    ∀ (d k : Nat), k + d = n → 0 < d → ∀ (s : MachineData), Regs n M c pl s →
    s.regs.r12.toBitVec = BitVec.ofNat 64 M → s.regs.rax.toBitVec = BitVec.ofNat 64 k →
    s.regs.rcx.toBitVec = BitVec.ofInt 64 (ng .workperm) →
    s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88 →
    (s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv n b ra
      (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng (Canon.written lab n vals k) w J)) →
    Eventually (step1 chunk046.toExecutable)
      (LoopQ t ra psr res (LX n M g c pl gw cw lab ng J)
        (LP t ra n M g c pl psr gw cw lab ng J sv rows canong res 0))
      ⟨s, chunk046.toExecutable.addrOf 47⟩ := by
  intro d
  induction d with
  | zero => intro _ _ h; omega
  | succ d ih =>
  intro k hkd _ s hR hr12 hrax hrcx hrsp hmem
  have hk : k < n := by omega
  obtain ⟨F1, h1⟩ := lr_lab_load hmem hk
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    saddr; rw [hR.r15, hrax]; exact sib_addr 4 pl k
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, sx_lab (hlab k hk) hn]
  have hm1 := lr_wp_store hmem (hlab k hk) (k : Int)
  obtain ⟨F2, h2⟩ := lr_wp_load hmem (hlab k hk)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    saddr; rw [hrcx]; exact sib_addr 4 _ _
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofNat32_rbp hrax (by omega), storeInt_congr
    (a' := cellAddr 4 (BitVec.ofInt 64 (ng .workperm)) lab[k]!) _ _ ?ha]
  case ha => saddr; rw [hrcx]; exact (sib_addr 4 _ _).symm
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear h2 F2 hmem
  rw [Canon.written_succ lab n vals k (hlab k hk)] at hm1
  sym => kstep 1; tactic =>
  rename_i v1 _
  have hv1 : v1 = BitVec.ofNat 64 (k + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrax]
    bv_omega
  clear_value v1; subst hv1
  sym => kstep 1; tactic =>
  rename_i vd _
  have hvd : vd = BitVec.ofNat 64 n - BitVec.ofNat 64 (k + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hR.rbp]
  clear_value vd; subst hvd
  sym => kstep 1; tactic =>
  simp only [sub_eq_zero_iff n (k + 1) (by omega) (by omega)]
  by_cases he : k + 1 = n
  · have hd : decide (n = k + 1) = true := decide_eq_true he.symm
    simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 2; tactic =>
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq,
      ofInt_toInt_mul, ofInt_zero64, BitVec.zero_add, hr12]
    rename_i vx _
    have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
    clear_value vx; subst hvx
    have e8 : BitVec.ofNat 64 M * BitVec.ofInt 64 ((8 : Nat) : Int) + BitVec.ofInt 64 (Int64.toInt 0)
        = BitVec.ofNat 64 (8 * M) := by
      rw [ofInt_disp_zero, BitVec.add_zero, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show M < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by omega)]
      rw [Nat.mul_comm]
    rw [e8]
    obtain ⟨F3, h3⟩ := a_load hm1 (i := 0) (by omega)
    have hm2 := a_store hm1 (i := 0) (by omega) ((8 * M : Nat) : Int)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq h3 ?_
      saddr; rw [hrsp]; try bv_omega
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [ofNat_toNat_bv]
    rw [toInt_ofNat64 (x := 8 * M) (by omega), storeInt_congr (a' := cellAddr 8 (t.regs.rsp.toBitVec - 88) 0)
      _ _ ?ha]
    case ha => saddr; rw [hrsp]; try bv_omega
    generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
    clear h3 F3 hm1
    rw [show k + 1 = n from he, lr_vals (vals' := arrInt (invPerm lab))
      (fun p hp => Canon.written_full lab n vals hsz hsurj hp)] at hm2
    refine eventually_weaken _ _ _ _ (fun _ h => .inr ⟨0, Nat.le_refl _, by omega, hTI, h⟩)
      (row_spec t ra n M c pl g psr (w := w) 0 (upd a 0 ((8 * M : Nat) : Int)) iv b ?_ ?_ _ ?_
      ?_ ?_ (by omega) hn hM hlab ?_)
    · exact ⟨hsl.1, hsl.2.1, hsl.2.2.1, hsl.2.2.2⟩
    · simp [upd]
    · refine ⟨hR.df, ?_, hR.rbp, hr12, rfl, hR.r14, hR.r15⟩
      show s.regs.rbx.toBitVec = cellAddr 8 c (M * 0)
      rw [hR.rbx, Nat.mul_zero, cellAddr, Nat.mul_zero]; simp
    · exact hrcx
    · exact hrsp
    · exact hm2
  · simp only [show n ≠ k + 1 by omega, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ih (k + 1) (by omega) (by omega) _ ?_ ?_ rfl ?_ ?_ ?_
    · exact ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩
    · exact hr12
    · exact hrcx
    · exact hrsp
    · exact hm1

set_option maxRecDepth 100000 in
theorem c46a43 : chunk046.toExecutable.addrOf 43 = 0x407ad8 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407acd`: `n` into `edx`, `workperm` into `rcx`, `k = 0`; `n = 0` goes to `L407bc9`. -/
theorem s40_spec {gw cw : Nat → BitVec 64} {lab : Array Nat} {ng : NaugraphF → Int}
    {w : Nat → BitVec 64} {J : Mem 64 → Prop} {sv : Int} {rows canong : Array (VSet n)}
    {res : Int × Nat} (vals : Nat → Int)
    (a : Nat → Int) (iv : Int) (b : Nat → Int) (hsl : SlotsOk t g psr n a n b)
    (hn : n < 2 ^ 30) (hM : M < 2 ^ 25) (hsz : lab.size = n) (hlab : ∀ j < n, lab[j]! < n)
    (hsurj : ∀ p < n, ∃ j < n, lab[j]! = p) (hTI : TI rows canong lab res 0)
    (s : MachineData) (hR : Regs n M c pl s) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 M)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec a iv n b ra
      (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J)) :
    Eventually (step1 chunk046.toExecutable)
      (LoopQ t ra psr res (LX n M g c pl gw cw lab ng J)
        (LP t ra n M g c pl psr gw cw lab ng J sv rows canong res 0))
      ⟨s, chunk046.toExecutable.addrOf 40⟩ := by
  obtain ⟨F0, h0⟩ := nv_load hmem
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    saddr; rw [hrsp]; try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h0 F0
  simp only [ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨F1, h1⟩ := lr_ng_load hmem .workperm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    simp only [address_size, rip_addr, c46a43]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1
  simp only [ofInt_ofBytes_toBytes 64 8 rfl]
  sym => kstep 1; tactic =>
  rename_i vx _
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx; subst hvx
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.ofInt_natCast]; bv_omega
  clear_value vt; subst hvt
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [hmsb]
  by_cases h0 : n = 0
  · have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = true := by rw [h0]; rfl
    simp only [hz]
    sym => kstep 1; tactic =>
    simp only [ite_true]
    sym => kstep 0; tactic =>
    have hres : res = (0, n) := by
      rw [hTI, Nat.sub_zero, show List.range' 0 n = [] by rw [h0]; rfl]; rfl
    subst hres
    refine eventually_weaken _ _ _ _ (fun _ h => .inl h)
      (fin_spec t ra n g psr _ a iv n b hsl sv _ ?_ ?_ hn (lx_mem (w := w) ?_))
    · exact hrsp
    · exact hR.df
    · rw [lr_vals (vals' := arrInt (invPerm lab)) (fun p hp => absurd hp (by omega))] at hmem
      exact hmem
  · have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false :=
      beq_eq_false_iff_ne.2 fun he => by
        have := congrArg BitVec.toNat he; simp at this; omega
    simp only [hz]
    sym => kstep 1; tactic =>
    simp only [ite_false]
    sym => kstep 0; tactic =>
    sym => kstep 1; tactic =>
    refine wploop_spec t ra n M c pl g psr (w := w) vals a iv b hsl hn hM hsz hlab hsurj hTI n 0
      (by omega) (by omega) _ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨hR.df, hR.rbx, hR.rbp, hR.r14, hR.r15⟩
    · exact hr12
    · rfl
    · rfl
    · exact hrsp
    · rw [Canon.written_zero]; exact hmem


/-! ## Memory conversions -/

theorem sep_conv {X Y : Mem 64 → Prop} {m : Mem 64} (e : X = Y) (h : X m) : Y m := e ▸ h

theorem bytes_ofInt (v : Int) : Int.toBytes 8 (BitVec.ofInt 64 v).toInt = Int.toBytes 8 v := by
  rw [← Int.toBytes_emod 8 v, ← Int.toBytes_emod 8 (BitVec.ofInt 64 v).toInt]
  congr 1
  simp only [Int.take, BitVec.toInt_ofInt]
  exact Int.bmod_emod

/-- Any cells of 8 bytes are the words of their values. -/
theorem cells_words (a : BitVec 64) (vs : Nat → Int) :
    ∀ M, CellsAt 8 a vs M = CellsAt 8 a (words fun i => BitVec.ofInt 64 (vs i)) M
  | 0 => rfl
  | M + 1 => by rw [CellsAt, CellsAt, cells_words a vs M]; simp only [cell, words, bytes_ofInt]

theorem mul_split {k N C : Nat} (h : N ≤ C) : k * C = k * N + k * (C - N) := by
  rw [← Nat.mul_add, Nat.add_sub_cancel' h]

/-- A `DYNALLSTAT` block with room for `N` cells: its first `N` cells and the rest. -/
theorem dyn_open {k N : Nat} {cap p : Int} {Y : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ DynBlock k cap p ⋆ Y) (hN : N ≤ cap.toNat) (hk : k * cap.toNat ≤ 2 ^ 64) :
    ∃ vs, m =⋆ CellsAt k (BitVec.ofInt 64 p) vs N ⋆
      (Owned (k * (cap.toNat - N)) (BitVec.ofInt 64 p + BitVec.ofNat 64 (k * N)) ⋆ Y) := by
  obtain ⟨m1, m2, hu, hd, hD, hY⟩ := h
  have ho := hD.owned
  rw [mul_split (k := k) hN, Owned.split _ _ _ (by rw [← mul_split hN]; exact hk)] at ho
  obtain ⟨m11, m12, hu', hd', h11, h12⟩ := ho
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned k _ N m11
    (Nat.le_trans (Nat.mul_le_mul_left k hN) hk) h11
  refine ⟨vs, ?_⟩
  rw [← sep_assoc]
  exact ⟨m1, m2, hu, hd, ⟨m11, m12, hu', hd', hvs, h12⟩, hY⟩

/-- The block's first `N` cells and the rest are the block again. -/
theorem dyn_close {k N : Nat} {cap p : Int} {vs : Nat → Int} {Y : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ CellsAt k (BitVec.ofInt 64 p) vs N ⋆
      (Owned (k * (cap.toNat - N)) (BitVec.ofInt 64 p + BitVec.ofNat 64 (k * N)) ⋆ Y))
    (hN : N ≤ cap.toNat) (hc : 0 ≤ cap) (hb : cap.toNat = 0 ∨ (0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47))
    (hk : k * cap.toNat ≤ 2 ^ 64) : m =⋆ DynBlock k cap p ⋆ Y := by
  rw [← sep_assoc] at h
  refine sep_mono (fun m' h' => DynBlock.intro hc hb ?_) (fun _ h => h) h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h'
  have hO := CellsAt.owned k _ vs N m1 (Nat.le_trans (Nat.mul_le_mul_left k hN) hk) h1
  rw [mul_split (k := k) hN, Owned.split _ _ _ (by rw [← mul_split hN]; exact hk)]
  exact ⟨m1, m2, hu, hd, hO, h2⟩

/-- A fresh block from `nauty_zalloc` is a `DYNALLSTAT` block. -/
theorem cells_dyn {k c p : Nat} {vs : Nat → Int} {m : Mem 64}
    (h : CellsAt k (BitVec.ofNat 64 p) vs c m) (hp : p + k * c ≤ 2 ^ 47) :
    DynBlock k (c : Int) (p : Int) m := by
  have hkc : k * c ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hp (Nat.pow_le_pow_right (by omega) (by omega)))
  refine DynBlock.intro (by omega) (Or.inr ⟨by omega, ?_⟩) ?_
  · rw [Int.toNat_natCast]; exact_mod_cast hp
  · rw [Int.toNat_natCast, BitVec.ofInt_natCast]; exact CellsAt.owned k _ vs c m hkc h

section BodyConv
variable {m : Mem 64} {r : BitVec 64} {a : Nat → Int} {iv nv : Int} {b : Nat → Int} {ra : Int64}

theorem body_front (r : BitVec 64) (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) : BodyMem r a iv nv b ra Rest =
    Rest ⋆ (Owned 48 (r - 144) ⋆ (Owned 8 (r - 96) ⋆ (CellsAt 8 (r - 88) a 2 ⋆
      (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆ (CellsAt 8 (r - 64) b 8 ⋆ RetCell ra r)))))) := by
  unfold BodyMem Fr; ac_rfl

theorem body_ex {α : Sort _} {P : α → Mem 64 → Prop}
    (h : m =⋆ BodyMem r a iv nv b ra (fun m => ∃ x, P x m)) :
    ∃ x, m =⋆ BodyMem r a iv nv b ra (P x) := by
  rw [body_front] at h; simp only [body_front]; exact sep_ex.1 h

theorem callmem_body {x : Int64} {Q : Mem 64 → Prop} (h : m =⋆ CallMem r x a iv nv b ra Q) :
    m =⋆ BodyMem r a iv nv b ra Q := by
  unfold CallMem at h; unfold BodyMem
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩)
    (fun _ h => h) h) h

theorem res24 (r : BitVec 64) : Reserve 24 (r - 96) = Owned 24 (r - 120) := by
  show Owned 24 (r - 96 - BitVec.ofNat 64 24) = _
  rw [show r - 96 - BitVec.ofNat 64 24 = r - 120 by bv_omega]

theorem res48 (r : BitVec 64) : Reserve 48 (r - 96) = Owned 48 (r - 144) := by
  show Owned 48 (r - 96 - BitVec.ofNat 64 48) = _
  rw [show r - 96 - BitVec.ofNat 64 48 = r - 144 by bv_omega]

theorem own48 (r : BitVec 64) : Owned 48 (r - 144) = Owned 24 (r - 144) ⋆ Owned 24 (r - 120) := by
  rw [show (48 : Nat) = 24 + 24 from rfl, Owned.split 24 24 _ (by omega),
    show r - 144 + BitVec.ofNat 64 24 = r - 120 by bv_omega]

theorem res0' (x : BitVec 64) (P : Mem 64 → Prop) : (Reserve 0 x ⋆ P) = P := by
  rw [Reserve, Owned.zero, emp_sep]

/-- At a call to `nauty_zalloc`: the old block goes back to the heap; the callee's 24 bytes. -/
theorem zpre {x : Int64} {N D F : Mem 64 → Prop}
    (h : m =⋆ CallMem r x a iv nv b ra (N ⋆ (D ⋆ (Heap ⋆ F)))) :
    m =⋆ RetCell x (r - 96) ⋆ (Reserve 24 (r - 96) ⋆ (Heap ⋆
      (Owned 24 (r - 144) ⋆ Fr r a iv nv b ra (N ⋆ F)))) := by
  have h1 : m =⋆ Heap ⋆ D ⋆ (RetCell x (r - 96) ⋆ (Owned 48 (r - 144) ⋆ Fr r a iv nv b ra (N ⋆ F))) :=
    sep_conv (by unfold CallMem Fr; ac_rfl) h
  have h2 := Heap.absorb h1
  rw [res24]
  exact sep_conv (by rw [own48]; ac_rfl) h2

/-- Back from `nauty_zalloc` with the block `C`. -/
theorem zpost {N C F : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (r - 96) ⋆ (Reserve 24 (r - 96) ⋆ (Heap ⋆ (C ⋆
      (Owned 24 (r - 144) ⋆ Fr r a iv nv b ra (N ⋆ F)))))) :
    m =⋆ BodyMem r a iv nv b ra (N ⋆ (C ⋆ (Heap ⋆ F))) := by
  rw [res24] at h
  exact sep_conv (by unfold BodyMem; rw [own48]; unfold Fr; ac_rfl) h

/-- At a call to `free`. -/
theorem fpre {x : Int64} {Q : Mem 64 → Prop} (h : m =⋆ CallMem r x a iv nv b ra Q) :
    m =⋆ RetCell x (r - 96) ⋆ (Reserve 0 (r - 96) ⋆ (Owned 48 (r - 144) ⋆ Fr r a iv nv b ra Q)) := by
  rw [res0']; exact sep_conv (by unfold CallMem; ac_rfl) h

end BodyConv

theorem Regs.of_saved {n M : Nat} {c pl : BitVec 64} {s s' : MachineData} (hR : Regs n M c pl s)
    (hsv : SysV.SavedRegs s s') (hdf : s'.df = false) : Regs n M c pl s' :=
  ⟨hdf, by rw [hsv.1]; exact hR.rbx, by rw [hsv.2.1]; exact hR.rbp,
    by rw [hsv.2.2.2.2.1]; exact hR.r14, by rw [hsv.2.2.2.2.2]; exact hR.r15⟩

/-! ## The calls, in the dense program -/

set_option maxRecDepth 100000 in
theorem zalloc1_target : chunk046.toExecutable.addrOf 23 + -23137 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

set_option maxRecDepth 100000 in
theorem zalloc2_target : chunk046.toExecutable.addrOf 37 + -23197 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

set_option maxRecDepth 100000 in
theorem free1_target : chunk046.toExecutable.addrOf 108 + -23948 = denseFree := by
  rw [denseFree, ← chunk008_addrOf' 0 (by decide)]; decide

set_option maxRecDepth 100000 in
theorem free2_target : chunk046.toExecutable.addrOf 113 + -23972 = denseFree := by
  rw [denseFree, ← chunk008_addrOf' 0 (by decide)]; decide

set_option maxRecDepth 100000 in
/-- The `permset` call lands on `t3_permset` (track 3, dense iteration 10). -/
theorem permset_target : chunk046.toExecutable.addrOf 64 + 11735 = Track3.Permset.denseT3Permset := by
  rw [Track3.Permset.denseT3Permset, ← chunk068_addrOf' 0 (by decide)]; decide

/-- A segment of the chunk, in the process, keeping `RomInv`. -/
theorem run046 {P : Proc → Prop} {os : OS} {s : MachineData} {k : Nat} {Q : MachineState → Prop}
    (h : Eventually (step1 chunk046.toExecutable) Q ⟨s, chunk046.toExecutable.addrOf k⟩)
    (hs : RomInv denseImage.romMem nautilBit 512 s)
    (hQ : ∀ m, Q m → RomInv denseImage.romMem nautilBit 512 m.data →
      Eventually (Proc.step denseImage) P ⟨m, os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk046.toExecutable.addrOf k⟩, os, none⟩ :=
  lift (Q := fun st => Q st ∧ RomInv denseImage.romMem nautilBit 512 st.data) (by
    rw [denseImage_exe]
    exact chunk046_eventually' (eventually_step1_romInv dense_nautilBit_inRom h hs))
    fun m h => hQ m h.1 h.2

/-! ### The `DYNALLOC1`s, in the process -/

section Dyn
variable {P : Proc → Prop} {os : OS}

set_option maxHeartbeats 4000000 in
/-- At the call to `nauty_zalloc(4 n)`: back with a fresh block, then `wpz_back`. -/
theorem wpb_proc (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30)
    (K : ∀ st, WPA t ra n M c pl g psr ng0 F st → RomInv denseImage.romMem nautilBit 512 st.data →
      Eventually (Proc.step denseImage) P ⟨st, os, none⟩)
    (st : MachineState) (hB : WPB t ra n M c pl g psr ng0 F st)
    (hinv : RomInv denseImage.romMem nautilBit 512 st.data) :
    Eventually (Proc.step denseImage) P ⟨st, os, none⟩ := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, a, iv, nv, b, hsl, hR, hrsp, hrdi, hlt, hmem⟩ := hB
  simp only at hpc hR hrsp hrdi hmem hinv
  subst hpc
  rw [zalloc1_target]
  have hz := zpre hmem
  rw [← hrsp] at hz
  refine ProcSpec.call (dense_nauty_zalloc_cells_romInv nautilBit 512 dense_nautilBit_inRom 4 n
    (Owned 24 (t.regs.rsp.toBitVec - 144) ⋆ Fr t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At (setF ng0 .workpermSz n) ⋆ F)) (chunk046.toExecutable.addrOf 23))
    ⟨⟨⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp]; bv_omega, hR.df, hz⟩, hrdi,
      by omega⟩, hinv⟩ ?_
  rintro os' s' ⟨⟨rfl, p, hrax, -, hp0, hp, hrsp', hdf', hsv, hm'⟩, hinv'⟩
  rw [hrsp] at hm' hrsp'
  have hb := zpost hm'
  have hb2 := body_mono hb (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => cells_dyn h hp) (fun _ h => h) h) h)
  refine run046 (wpz_back t ra n M c pl g psr ng0 F a iv nv b hsl s' (hR.of_saved hsv hdf')
    (by rw [hrsp']; bv_omega) p hrax hp0 (by omega) hb2) hinv' ?_
  exact K

set_option maxHeartbeats 4000000 in
/-- At the call to `free(workperm)`: back, then `wpf_back` and `wpb_proc`. -/
theorem wpc_proc (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30)
    (K : ∀ st, WPA t ra n M c pl g psr ng0 F st → RomInv denseImage.romMem nautilBit 512 st.data →
      Eventually (Proc.step denseImage) P ⟨st, os, none⟩)
    (st : MachineState) (hC : WPC t ra n M c pl g psr ng0 F st)
    (hinv : RomInv denseImage.romMem nautilBit 512 st.data) :
    Eventually (Proc.step denseImage) P ⟨st, os, none⟩ := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, a, iv, nv, b, hsl, hR, hrsp, hlt, hmem⟩ := hC
  simp only at hpc hR hrsp hmem hinv
  subst hpc
  rw [free1_target]
  have hf := fpre hmem
  rw [← hrsp] at hf
  refine ProcSpec.call (ProcSpec.romInv (dense_free_spec (Owned 48 (t.regs.rsp.toBitVec - 144) ⋆
      Fr t.regs.rsp.toBitVec a iv nv b ra
        (naugraphR.At ng0 ⋆ (DynBlock 4 (ng0 .workpermSz) (ng0 .workperm) ⋆ (Heap ⋆ F))))
      (chunk046.toExecutable.addrOf 108)) dense_nautilBit_inRom)
    ⟨⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp]; bv_omega, hR.df, hf⟩, hinv⟩ ?_
  rintro os' s' ⟨⟨rfl, ⟨hrsp', hdf', hsv, -⟩, hdm, -⟩, hinv'⟩
  rw [hrsp] at hrsp'
  have hb := callmem_body hmem
  rw [← hdm] at hb
  refine run046 (wpf_back t ra n M c pl g psr ng0 F a iv nv b hsl s' (hR.of_saved hsv hdf')
    (by rw [hrsp']; bv_omega) hn hlt hb) hinv' ?_
  exact wpb_proc t ra n M c pl g psr ng0 F hal hn K

/-- After the prologue's `DYNALLOC1(workperm, n)` check. -/
theorem wp_proc (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30)
    (K : ∀ st, WPA t ra n M c pl g psr ng0 F st → RomInv denseImage.romMem nautilBit 512 st.data →
      Eventually (Proc.step denseImage) P ⟨st, os, none⟩)
    (st : MachineState) (h : WPStop t ra n M c pl g psr ng0 F st)
    (hinv : RomInv denseImage.romMem nautilBit 512 st.data) :
    Eventually (Proc.step denseImage) P ⟨st, os, none⟩ := by
  rcases h with h | h | h
  · exact K st h hinv
  · exact wpb_proc t ra n M c pl g psr ng0 F hal hn K st h hinv
  · exact wpc_proc t ra n M c pl g psr ng0 F hal hn K st h hinv

set_option maxHeartbeats 4000000 in
/-- At the call to `nauty_zalloc(8 m)`: back with a fresh block, then `wsz_back`. -/
theorem wsb_proc (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hM : M < 2 ^ 25)
    (K : ∀ st, WSA t ra n M c pl g psr ng0 F st → RomInv denseImage.romMem nautilBit 512 st.data →
      Eventually (Proc.step denseImage) P ⟨st, os, none⟩)
    (st : MachineState) (hB : WSB t ra n M c pl g psr ng0 F st)
    (hinv : RomInv denseImage.romMem nautilBit 512 st.data) :
    Eventually (Proc.step denseImage) P ⟨st, os, none⟩ := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, a, iv, nv, b, hsl, hR, hr12, hrsp, hrdi, hlt, hmem⟩ := hB
  simp only at hpc hR hr12 hrsp hrdi hmem hinv
  subst hpc
  rw [zalloc2_target]
  have hz := zpre hmem
  rw [← hrsp] at hz
  refine ProcSpec.call (dense_nauty_zalloc_cells_romInv nautilBit 512 dense_nautilBit_inRom 8 M
    (Owned 24 (t.regs.rsp.toBitVec - 144) ⋆ Fr t.regs.rsp.toBitVec a iv nv b ra
      (naugraphR.At (setF ng0 .worksetSz M) ⋆ F)) (chunk046.toExecutable.addrOf 37))
    ⟨⟨⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp]; bv_omega, hR.df, hz⟩, hrdi,
      by omega⟩, hinv⟩ ?_
  rintro os' s' ⟨⟨rfl, p, hrax, -, hp0, hp, hrsp', hdf', hsv, hm'⟩, hinv'⟩
  rw [hrsp] at hm' hrsp'
  have hb := zpost hm'
  have hb2 := body_mono hb (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => cells_dyn h hp) (fun _ h => h) h) h)
  refine run046 (wsz_back t ra n M c pl g psr ng0 F a iv nv b hsl s' (hR.of_saved hsv hdf')
    (by rw [hsv.2.2.1]; exact hr12) (by rw [hrsp']; bv_omega) p hrax hp0 (by omega) hb2) hinv' ?_
  exact K

set_option maxHeartbeats 4000000 in
/-- At the call to `free(workset)`: back, then `wsf_back` and `wsb_proc`. -/
theorem wsc_proc (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hM : M < 2 ^ 25)
    (K : ∀ st, WSA t ra n M c pl g psr ng0 F st → RomInv denseImage.romMem nautilBit 512 st.data →
      Eventually (Proc.step denseImage) P ⟨st, os, none⟩)
    (st : MachineState) (hC : WSC t ra n M c pl g psr ng0 F st)
    (hinv : RomInv denseImage.romMem nautilBit 512 st.data) :
    Eventually (Proc.step denseImage) P ⟨st, os, none⟩ := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, a, iv, nv, b, hsl, hR, hr12, hrsp, hlt, hmem⟩ := hC
  simp only at hpc hR hr12 hrsp hmem hinv
  subst hpc
  rw [free2_target]
  have hf := fpre hmem
  rw [← hrsp] at hf
  refine ProcSpec.call (ProcSpec.romInv (dense_free_spec (Owned 48 (t.regs.rsp.toBitVec - 144) ⋆
      Fr t.regs.rsp.toBitVec a iv nv b ra
        (naugraphR.At ng0 ⋆ (DynBlock 8 (ng0 .worksetSz) (ng0 .workset) ⋆ (Heap ⋆ F))))
      (chunk046.toExecutable.addrOf 113)) dense_nautilBit_inRom)
    ⟨⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp]; bv_omega, hR.df, hf⟩, hinv⟩ ?_
  rintro os' s' ⟨⟨rfl, ⟨hrsp', hdf', hsv, -⟩, hdm, -⟩, hinv'⟩
  rw [hrsp] at hrsp'
  have hb := callmem_body hmem
  rw [← hdm] at hb
  refine run046 (wsf_back t ra n M c pl g psr ng0 F a iv nv b hsl s' (hR.of_saved hsv hdf')
    (by rw [hsv.2.2.1]; exact hr12) (by rw [hrsp']; bv_omega) hM hlt hb) hinv' ?_
  exact wsb_proc t ra n M c pl g psr ng0 F hal hM K

/-- After the `DYNALLOC1(workset, m)` check. -/
theorem ws_proc (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hM : M < 2 ^ 25)
    (K : ∀ st, WSA t ra n M c pl g psr ng0 F st → RomInv denseImage.romMem nautilBit 512 st.data →
      Eventually (Proc.step denseImage) P ⟨st, os, none⟩)
    (st : MachineState) (h : WSStop t ra n M c pl g psr ng0 F st)
    (hinv : RomInv denseImage.romMem nautilBit 512 st.data) :
    Eventually (Proc.step denseImage) P ⟨st, os, none⟩ := by
  rcases h with h | h | h
  · exact K st h hinv
  · exact wsb_proc t ra n M c pl g psr ng0 F hal hM K st h hinv
  · exact wsc_proc t ra n M c pl g psr ng0 F hal hM K st h hinv

end Dyn

/-! ### The row loop, in the process -/

/-- Around `permset`'s arguments: the rest of the body's memory, `Fg` being `g` but for the row. -/
def PRest (r : BitVec 64) (a : Nat → Int) (iv nv : Int) (b : Nat → Int) (ra : Int64)
    (psr : BitVec 64) (sv : Int) (ng : NaugraphF → Int) (Fg : Mem 64 → Prop) (n M : Nat)
    (c pl : BitVec 64) (cw : Nat → BitVec 64) (lab : Array Nat) (J : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 8 (r - 88) a 2 ⋆ (cell 4 (r - 72) iv ⋆ (cell 4 (r - 68) nv ⋆ (CellsAt 8 (r - 64) b 8 ⋆
    (RetCell ra r ⋆ (cell 4 psr sv ⋆ (naugraphR.At ng ⋆ (Fg ⋆ (CellsAt 8 c (words cw) (M * n) ⋆
    (CellsAt 4 pl (arrInt lab) n ⋆ J)))))))))

section PMem
variable {m : Mem 64} {r : BitVec 64} {a : Nat → Int} {iv nv : Int} {b : Nat → Int} {ra : Int64}
  {n M : Nat} {g c pl psr : BitVec 64} {gw cw : Nat → BitVec 64} {lab : Array Nat}
  {ng : NaugraphF → Int} {vals : Nat → Int} {w : Nat → BitVec 64} {J : Mem 64 → Prop} {sv : Int}
  {Fg : Mem 64 → Prop} {pr : BitVec 64} {rv : Nat → Int}

theorem pcall_mem {x : Int64}
    (h : m =⋆ CallMem r x a iv nv b ra (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J))
    (hFg : CellsAt 8 g (words gw) (M * n) = CellsAt 8 pr rv M ⋆ Fg) :
    m =⋆ RetCell x (r - 96) ⋆ (Reserve 48 (r - 96) ⋆ (CellsAt 8 pr rv M ⋆
      (CellsAt 8 (BitVec.ofInt 64 (ng .workset)) (words w) M ⋆
      (CellsAt 4 (BitVec.ofInt 64 (ng .workperm)) vals n ⋆
        PRest r a iv nv b ra psr sv ng Fg n M c pl cw lab J)))) := by
  unfold CallMem Fr LR at h; rw [hFg] at h; rw [res48]
  exact sep_conv (by unfold PRest; ac_rfl) h

theorem pret_mem
    (h : m =⋆ Owned 8 (r - 96) ⋆ (Reserve 48 (r - 96) ⋆ (CellsAt 8 pr rv M ⋆
      (CellsAt 8 (BitVec.ofInt 64 (ng .workset)) (words w) M ⋆
      (CellsAt 4 (BitVec.ofInt 64 (ng .workperm)) vals n ⋆
        PRest r a iv nv b ra psr sv ng Fg n M c pl cw lab J)))))
    (hFg : CellsAt 8 g (words gw) (M * n) = CellsAt 8 pr rv M ⋆ Fg) :
    m =⋆ BodyMem r a iv nv b ra (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w J) := by
  rw [res48] at h; unfold BodyMem Fr LR; rw [hFg]
  exact sep_conv (by unfold PRest; ac_rfl) h

end PMem

set_option maxHeartbeats 4000000 in
/-- **The row loop.** From the call to `permset` for row `i`: `permset`, then the comparison of
row `i`, and on to the next row's call or the return. -/
theorem loop_proc {gw cw : Nat → BitVec 64} {lab : Array Nat} {ng : NaugraphF → Int}
    {J : Mem 64 → Prop} {sv : Int} {rows canong : Array (VSet n)} {res : Int × Nat} (os : OS)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30) (hM0 : 0 < M)
    (hM : M < 2 ^ 25) (hsz : lab.size = n) (hlab : ∀ j < n, lab[j]! < n)
    (hrows : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hcan : ∀ v < n, SetRep (fun w => cw (M * v + w)) M canong[v]!)
    (hwsb : (BitVec.ofInt 64 (ng .workset)).toNat + 8 * M < 2 ^ 64) :
    ∀ d (st : MachineState), (∃ i, n - i = d ∧ i < n ∧ TI rows canong lab res i ∧
      PCall t ra n M g c pl psr gw cw lab ng (arrInt (invPerm lab)) J sv i st) →
    RomInv denseImage.romMem nautilBit 512 st.data →
    Eventually (Proc.step denseImage) (fun σ => σ.exit = none ∧ σ.os = os ∧
      LDone t ra (cell 4 psr res.2 ⋆ LX n M g c pl gw cw lab ng J) res.1 σ.m ∧
      RomInv denseImage.romMem nautilBit 512 σ.m.data) ⟨st, os, none⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  rintro ⟨data, pc⟩ ⟨i, hd, hi, hTI, hpc, a, b, w, ha0, hsl, hC, hrsp, hmem⟩ hinv
  simp only at hpc hrsp hmem hC hinv
  subst hpc
  rw [permset_target]
  obtain ⟨Fg, hFg⟩ := CellsAt.row (M := M) g (words gw) (hlab i hi)
  have hcm := pcall_mem hmem hFg
  rw [← hrsp] at hcm
  refine ProcSpec.call (ProcSpec.romInv (Track3.Permset.dense_t3_permset_spec (n := n) rows[lab[i]!]!
    (cellAddr 8 g (M * lab[i]!)) (BitVec.ofInt 64 (ng .workset)) (BitVec.ofInt 64 (ng .workperm))
    (fun x => gw (M * lab[i]! + x)) w (invPerm lab) M
    (PRest t.regs.rsp.toBitVec a i n b ra psr sv ng Fg n M c pl cw lab J)
    (chunk046.toExecutable.addrOf 64)) dense_nautilBit_inRom)
    ⟨⟨⟨?_, hC.df, hcm⟩, hC.rdi, hC.rsi, hC.rdx, hC.rcx, hrows _ (hlab i hi),
      Canon.invPerm_small lab n hsz, hM0, by omega, hwsb, hinv.1, hinv.2⟩, hinv⟩ ?_
  · show data.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; bv_omega
  rintro os' s' ⟨⟨rfl, w', hw', ⟨hrsp', hdf', hsv, hm'⟩, -⟩, hinv'⟩
  rw [hrsp] at hm' hrsp'
  have hb := pret_mem hm' hFg
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  refine run046 (back_spec t ra n M c pl g psr i a b hsl ha0 hi hn hM0 hM hlab hTI hw' (hcan i hi)
    s' ⟨hdf', by rw [hbx]; exact hC.rbx, by rw [hbp]; exact hC.rbp, by rw [h12]; exact hC.r12,
      by rw [h13]; exact hC.r13, by rw [h14]; exact hC.r14, by rw [h15]; exact hC.r15⟩
    (by rw [hrsp']; bv_omega) hb) hinv' ?_
  rintro ⟨d', pc'⟩ hQ hinv''
  rcases hQ with hdone | ⟨i', hlo, hi', hTI', hpc'⟩
  · exact .done _ ⟨rfl, rfl, hdone, hinv''⟩
  · exact ih (n - i') (by omega) _ ⟨i', rfl, hi', hTI', hpc'⟩ hinv''

/-! ### Opening and closing the caller's memory -/

/-- The rest of the loop's memory: the unused parts of `workperm` and `workset`, `bucket`, the
heap and the caller's rest. -/
def JR (n M : Nat) (ng : NaugraphF → Int) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned (4 * ((ng .workpermSz).toNat - n))
      (BitVec.ofInt 64 (ng .workperm) + BitVec.ofNat 64 (4 * n)) ⋆
    (Owned (8 * ((ng .worksetSz).toNat - M))
      (BitVec.ofInt 64 (ng .workset) + BitVec.ofNat 64 (8 * M)) ⋆
    (DynBlock 4 (ng .bucketSz) (ng .bucket) ⋆ (Heap ⋆ R)))

/-- At `L407acd`: `workperm`'s first `n` cells and `workset`'s first `m` words. -/
theorem loop_conv {n M : Nat} {g c pl psr : BitVec 64} {gw cw : Nat → BitVec 64}
    {lab : Array Nat} {ng : NaugraphF → Int} {sv : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (naugraphR.At ng ⋆ (DynBlock 8 (ng .worksetSz) (ng .workset) ⋆ (Heap ⋆
      (DynBlock 4 (ng .workpermSz) (ng .workperm) ⋆ (DynBlock 4 (ng .bucketSz) (ng .bucket) ⋆
      (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 8 c (words cw) (M * n) ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ R))))))))) m)
    (hn : n ≤ (ng .workpermSz).toNat) (hM : M ≤ (ng .worksetSz).toNat) :
    (0 ≤ ng .workpermSz ∧ ((ng .workpermSz).toNat = 0 ∨
      (0 ≤ ng .workperm ∧ ng .workperm + 4 * (ng .workpermSz).toNat ≤ 2 ^ 47))) ∧
    (0 ≤ ng .worksetSz ∧ ((ng .worksetSz).toNat = 0 ∨
      (0 ≤ ng .workset ∧ ng .workset + 8 * (ng .worksetSz).toNat ≤ 2 ^ 47))) ∧
    ∃ vals w, (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w (JR n M ng R)) m := by
  have h1 : m =⋆ DynBlock 4 (ng .workpermSz) (ng .workperm) ⋆
      (DynBlock 8 (ng .worksetSz) (ng .workset) ⋆ (naugraphR.At ng ⋆ (Heap ⋆
      (DynBlock 4 (ng .bucketSz) (ng .bucket) ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
      (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ R)))))))) :=
    sep_conv (by ac_rfl) h
  have hf4 := dyn_facts h1
  have h1' : m =⋆ DynBlock 8 (ng .worksetSz) (ng .workset) ⋆
      (DynBlock 4 (ng .workpermSz) (ng .workperm) ⋆ (naugraphR.At ng ⋆ (Heap ⋆
      (DynBlock 4 (ng .bucketSz) (ng .bucket) ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
      (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ R)))))))) :=
    sep_conv (by ac_rfl) h1
  have hf8 := dyn_facts h1'
  refine ⟨hf4, hf8, ?_⟩
  obtain ⟨vals, h2⟩ := dyn_open h1 hn (by rcases hf4.2 with h | h <;> omega)
  have h3 : m =⋆ DynBlock 8 (ng .worksetSz) (ng .workset) ⋆
      (CellsAt 4 (BitVec.ofInt 64 (ng .workperm)) vals n ⋆
      (Owned (4 * ((ng .workpermSz).toNat - n))
        (BitVec.ofInt 64 (ng .workperm) + BitVec.ofNat 64 (4 * n)) ⋆
      (naugraphR.At ng ⋆ (Heap ⋆
      (DynBlock 4 (ng .bucketSz) (ng .bucket) ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
      (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ R))))))))) :=
    sep_conv (by ac_rfl) h2
  obtain ⟨vs8, h4⟩ := dyn_open h3 hM (by rcases hf8.2 with h | h <;> omega)
  rw [cells_words (BitVec.ofInt 64 (ng .workset)) vs8 M] at h4
  exact ⟨vals, fun i => BitVec.ofInt 64 (vs8 i), sep_conv (by unfold LR JR; ac_rfl) h4⟩

theorem body_loop_conv {m : Mem 64} {r : BitVec 64} {a : Nat → Int} {iv nv : Int}
    {b : Nat → Int} {ra : Int64} {n M : Nat} {g c pl psr : BitVec 64} {gw cw : Nat → BitVec 64}
    {lab : Array Nat} {ng : NaugraphF → Int} {sv : Int} {R : Mem 64 → Prop}
    (h : m =⋆ BodyMem r a iv nv b ra
      (naugraphR.At ng ⋆ (DynBlock 8 (ng .worksetSz) (ng .workset) ⋆ (Heap ⋆
      (DynBlock 4 (ng .workpermSz) (ng .workperm) ⋆ (DynBlock 4 (ng .bucketSz) (ng .bucket) ⋆
      (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 8 c (words cw) (M * n) ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ R))))))))))
    (hn : n ≤ (ng .workpermSz).toNat) (hM : M ≤ (ng .worksetSz).toNat) :
    (0 ≤ ng .workpermSz ∧ ((ng .workpermSz).toNat = 0 ∨
      (0 ≤ ng .workperm ∧ ng .workperm + 4 * (ng .workpermSz).toNat ≤ 2 ^ 47))) ∧
    (0 ≤ ng .worksetSz ∧ ((ng .worksetSz).toNat = 0 ∨
      (0 ≤ ng .workset ∧ ng .workset + 8 * (ng .worksetSz).toNat ≤ 2 ^ 47))) ∧
    ∃ vals w, m =⋆ BodyMem r a iv nv b ra
      (cell 4 psr sv ⋆ LR n M g c pl gw cw lab ng vals w (JR n M ng R)) := by
  rw [body_front] at h
  obtain ⟨m1, m2, hu, hd, hX, hF⟩ := h
  obtain ⟨hf4, hf8, vals, w, hL⟩ := loop_conv hX hn hM
  refine ⟨hf4, hf8, vals, w, ?_⟩
  rw [body_front]
  exact ⟨m1, m2, hu, hd, hL, hF⟩

theorem graph_eq {n M : Nat} {g : BitVec 64} {gw : Nat → BitVec 64} {rows : Array (VSet n)}
    (h : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!) :
    GraphAt g M gw rows = CellsAt 8 g (words gw) (M * n) := by
  funext m; exact propext ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩

/-- The caller's memory at the return. -/
theorem fin_mem {n M : Nat} {g c pl psr : BitVec 64} {gw cw : Nat → BitVec 64}
    {lab : Array Nat} {ng : NaugraphF → Int} {R : Mem 64 → Prop} {rows canong : Array (VSet n)}
    {dnSz dn : Int}
    (hg : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hc : ∀ v < n, SetRep (fun w => cw (M * v + w)) M canong[v]!)
    (hdS : ng .dnworkSz = dnSz) (hdn : ng .dnwork = dn)
    (hn : n ≤ (ng .workpermSz).toNat) (hM : M ≤ (ng .worksetSz).toNat)
    (hb4 : 0 ≤ ng .workpermSz ∧ ((ng .workpermSz).toNat = 0 ∨
      (0 ≤ ng .workperm ∧ ng .workperm + 4 * (ng .workpermSz).toNat ≤ 2 ^ 47)))
    (hb8 : 0 ≤ ng .worksetSz ∧ ((ng .worksetSz).toNat = 0 ∨
      (0 ≤ ng .workset ∧ ng .workset + 8 * (ng .worksetSz).toNat ≤ 2 ^ 47)))
    (k : Int) (m : Mem 64) (h : (cell 4 psr k ⋆ LX n M g c pl gw cw lab ng (JR n M ng R)) m) :
    (GraphAt g M gw rows ⋆ (GraphAt c M cw canong ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (cell 4 psr k ⋆ (NaugraphAt dnSz dn ⋆ (Heap ⋆ R)))))) m := by
  obtain ⟨m1, m2, hu, hd, h1, w, h2⟩ := h
  have h' : m =⋆ cell 4 psr k ⋆ LR n M g c pl gw cw lab ng (arrInt (invPerm lab)) w (JR n M ng R) :=
    ⟨m1, m2, hu, hd, h1, h2⟩
  have h3 : m =⋆ CellsAt 4 (BitVec.ofInt 64 (ng .workperm)) (arrInt (invPerm lab)) n ⋆
      (Owned (4 * ((ng .workpermSz).toNat - n))
        (BitVec.ofInt 64 (ng .workperm) + BitVec.ofNat 64 (4 * n)) ⋆
      (CellsAt 8 (BitVec.ofInt 64 (ng .workset)) (words w) M ⋆
      (Owned (8 * ((ng .worksetSz).toNat - M))
        (BitVec.ofInt 64 (ng .workset) + BitVec.ofNat 64 (8 * M)) ⋆
      (naugraphR.At ng ⋆ (DynBlock 4 (ng .bucketSz) (ng .bucket) ⋆
      (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 8 c (words cw) (M * n) ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr k ⋆ (Heap ⋆ R)))))))))) :=
    sep_conv (by unfold LR JR; ac_rfl) h'
  have h4 := dyn_close h3 hn hb4.1 hb4.2 (by rcases hb4.2 with h | h <;> omega)
  have h5 : m =⋆ CellsAt 8 (BitVec.ofInt 64 (ng .workset)) (words w) M ⋆
      (Owned (8 * ((ng .worksetSz).toNat - M))
        (BitVec.ofInt 64 (ng .workset) + BitVec.ofNat 64 (8 * M)) ⋆
      (DynBlock 4 (ng .workpermSz) (ng .workperm) ⋆
      (naugraphR.At ng ⋆ (DynBlock 4 (ng .bucketSz) (ng .bucket) ⋆
      (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 8 c (words cw) (M * n) ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr k ⋆ (Heap ⋆ R))))))))) :=
    sep_conv (by ac_rfl) h4
  have h6 := dyn_close h5 hM hb8.1 hb8.2 (by rcases hb8.2 with h | h <;> omega)
  have h7 : m =⋆ (fun m => ∃ b : NaugraphF → Int, b .dnworkSz = dnSz ∧ b .dnwork = dn ∧
      (naugraphR.At b ⋆ DynBlock 4 (b .bucketSz) (b .bucket) ⋆
        DynBlock 4 (b .workpermSz) (b .workperm) ⋆ DynBlock 8 (b .worksetSz) (b .workset)) m) ⋆
      (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 8 c (words cw) (M * n) ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr k ⋆ (Heap ⋆ R))))) :=
    sep_ex.2 ⟨ng, sep_pure.2 ⟨hdS, sep_pure.2 ⟨hdn, sep_conv (by ac_rfl) h6⟩⟩⟩
  rw [graph_eq hg, graph_eq hc]
  unfold NaugraphAt
  exact sep_conv (by ac_rfl) h7

end Testcanlab

/-- gcc's `testcanlab`, in the dense image. -/
noncomputable def denseTestcanlab : Int64 := denseProg.toExecutable.addrOf 7395

set_option maxHeartbeats 4000000 in
/-- **`testcanlab` in the dense image.** `g` and `canong` are graphs on `n` vertices of `M`
setwords a row, `lab` a permutation of `0 .. n-1` (an `int` array). naugraph.c's `workperm`
(`n` ints) and `workset` (`M` words) are reused if they have room, otherwise freed (if any) and
reallocated with `nauty_zalloc`, whose result is nonzero by its contract, so neither
`alloc_error` branch is taken. The value and `*samerows` are HexGraphIso's `testcanlab`. -/
theorem dense_testcanlab_spec {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (canong : Array (VSet n)) (c : BitVec 64) (cw : Nat → BitVec 64)
    (lab : Array Nat) (pl psr : BitVec 64) (sv : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage denseTestcanlab ra
      (fun _ t => SysV.Call 144 (GraphAt g M gw rows ⋆ (GraphAt c M cw canong ⋆
          (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ (NaugraphAt dnSz dn ⋆ (Heap ⋆ R)))))) ra t ∧
        t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = c ∧ t.regs.rdx.toBitVec = pl ∧
        t.regs.rcx.toBitVec = psr ∧ t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
        t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
        lab.size = n ∧ (∀ j < n, lab[j]! < n) ∧ (∀ p < n, ∃ j < n, lab[j]! = p) ∧
        n < 1073741824 ∧ 0 < M ∧ M < 33554432 ∧ n ≤ 64 * M ∧
        RomInv denseImage.romMem nautilBit 512 t)
      (fun os t os' s => os' = os ∧
        SysV.Ret 144 (GraphAt g M gw rows ⋆ (GraphAt c M cw canong ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
          (cell 4 psr ((Hex.GraphIso.Nauty.testcanlab ⟨rows⟩ canong lab).2 : Int) ⋆
            (NaugraphAt dnSz dn ⋆ (Heap ⋆ R)))))) ra t s ∧
        s.regs.rax.toBitVec.setWidth 32 =
          BitVec.ofInt 32 (Hex.GraphIso.Nauty.testcanlab ⟨rows⟩ canong lab).1 ∧
        RomInv denseImage.romMem nautilBit 512 s) := by
  rintro os t ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hsz, hlab, hsurj, hn, hM0, hM,
    -, hinv⟩
  have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  generalize hres : Hex.GraphIso.Nauty.testcanlab ⟨rows⟩ canong lab = res
  have hTI : TI rows canong lab res 0 := by
    rw [TI, ← hres, testcanlab_eq, List.range_eq_range', Nat.sub_zero]
  have hg : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]! := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨h, _⟩, _⟩ := hm; exact h
  have hc : ∀ v < n, SetRep (fun w => cw (M * v + w)) M canong[v]! := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨h, _⟩, _⟩ := hm; exact h
  rw [graph_eq hg, graph_eq hc] at hm
  have h1 : t.dmem =⋆ NaugraphAt dnSz dn ⋆ (Heap ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 144 t.regs.rsp.toBitVec ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
      (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ R))))))) :=
    sep_conv (by ac_rfl) hm
  obtain ⟨m1, m2, hu, hd, ⟨b0, hdS, hdn, hX⟩, hY⟩ := h1
  have h2 : t.dmem =⋆ (naugraphR.At b0 ⋆ DynBlock 4 (b0 .bucketSz) (b0 .bucket) ⋆
      DynBlock 4 (b0 .workpermSz) (b0 .workperm) ⋆ DynBlock 8 (b0 .worksetSz) (b0 .workset)) ⋆
      (Heap ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 144 t.regs.rsp.toBitVec ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
      (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ R))))))) :=
    ⟨m1, m2, hu, hd, hX, hY⟩
  have hcall : SysV.Call 144 (naugraphR.At b0 ⋆ (DynBlock 4 (b0 .workpermSz) (b0 .workperm) ⋆
      (Heap ⋆ (DynBlock 8 (b0 .worksetSz) (b0 .workset) ⋆
      (DynBlock 4 (b0 .bucketSz) (b0 .bucket) ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
      (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ R))))))))) ra t :=
    ⟨hal, hdf, sep_conv (by ac_rfl) h2⟩
  unfold denseTestcanlab
  rw [← chunk046_addrOf' 0 (by decide)]
  refine run046 (pro_spec t ra n M c pl g psr b0 _ hcall hrdi hrsi hrdx hrcx hr8 hr9 (by omega))
    hinv ?_
  intro st hst hinv1
  refine wp_proc t ra n M c pl g psr b0 _ hal' (by omega) ?_ st hst hinv1
  rintro ⟨d1, pc1⟩ ⟨hpc1, a1, iv1, nv1, bb1, ng1, hsl1, hR1, hrsp1, hag1, hle1, hmem1⟩ hinv2
  simp only at hpc1 hR1 hrsp1 hle1 hmem1 hinv2
  subst hpc1
  rw [← hag1 .worksetSz (by decide) (by decide), ← hag1 .workset (by decide) (by decide),
    ← hag1 .bucketSz (by decide) (by decide), ← hag1 .bucket (by decide) (by decide)] at hmem1
  have hmem1' := body_mono hmem1 (Q := naugraphR.At ng1 ⋆
    (DynBlock 8 (ng1 .worksetSz) (ng1 .workset) ⋆ (Heap ⋆
    (DynBlock 4 (ng1 .workpermSz) (ng1 .workperm) ⋆ (DynBlock 4 (ng1 .bucketSz) (ng1 .bucket) ⋆
    (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 8 c (words cw) (M * n) ⋆
    (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ R))))))))) fun _ h => sep_conv (by ac_rfl) h
  refine run046 (ws_spec t ra n M c pl g psr ng1 _ a1 iv1 nv1 bb1 hsl1 d1 hR1 hrsp1 (by omega)
    hmem1') hinv2 ?_
  intro st2 hst2 hinv3
  refine ws_proc t ra n M c pl g psr ng1 _ hal' (by omega) ?_ st2 hst2 hinv3
  rintro ⟨d2, pc2⟩ ⟨hpc2, a2, iv2, nv2, bb2, ng2, hsl2, hR2, hr12, hrsp2, hag2, hle2, hmem2⟩ hinv4
  simp only at hpc2 hR2 hr12 hrsp2 hle2 hmem2 hinv4
  subst hpc2
  rw [← hag2 .workpermSz (by decide) (by decide), ← hag2 .workperm (by decide) (by decide),
    ← hag2 .bucketSz (by decide) (by decide), ← hag2 .bucket (by decide) (by decide)] at hmem2
  rw [← hag2 .workpermSz (by decide) (by decide)] at hle1
  have hdS' : ng2 .dnworkSz = dnSz := by
    rw [hag2 .dnworkSz (by decide) (by decide), hag1 .dnworkSz (by decide) (by decide)]; exact hdS
  have hdn' : ng2 .dnwork = dn := by
    rw [hag2 .dnwork (by decide) (by decide), hag1 .dnwork (by decide) (by decide)]; exact hdn
  have hblc := body_loop_conv (R := R) hmem2 hle1 hle2
  obtain ⟨hb4, hb8, vals, w, hL⟩ := hblc
  obtain ⟨hs1, rfl, hs3, hs4⟩ := hsl2
  have hwsb : (BitVec.ofInt 64 (ng2 .workset)).toNat + 8 * M < 2 ^ 64 := by
    rcases hb8.2 with h | ⟨h0, h47⟩
    · omega
    · rw [ofInt_toNat64 h0 (by omega)]; omega
  refine run046 (s40_spec t ra n M c pl g psr vals a2 iv2 bb2 ⟨hs1, rfl, hs3, hs4⟩ (by omega)
    (by omega) hsz hlab hsurj hTI d2 hR2 hr12 hrsp2 hL) hinv4 ?_
  intro st3 hQ hinv5
  have hL2 : Eventually (Proc.step denseImage) (fun σ => σ.exit = none ∧ σ.os = os ∧
      LDone t ra (cell 4 psr res.2 ⋆ LX n M g c pl gw cw lab ng2 (JR n M ng2 R)) res.1 σ.m ∧
      RomInv denseImage.romMem nautilBit 512 σ.m.data) ⟨st3, os, none⟩ := by
    rcases hQ with hdone | ⟨i, -, hi, hTI', hpc⟩
    · exact .done _ ⟨rfl, rfl, hdone, hinv5⟩
    · exact loop_proc t ra n M c pl g psr os hal' (by omega) hM0 (by omega) hsz hlab hg hc hwsb
        (n - i) st3 ⟨i, rfl, hi, hTI', hpc⟩ hinv5
  refine eventually_weaken _ _ _ _ ?_ hL2
  rintro σ ⟨hex, hos, ⟨hpc, ⟨hrsp, hdf', hsv, hmem⟩, hrax⟩, hinv'⟩
  refine ⟨hex, hpc, hos, ⟨hrsp, hdf', hsv, ?_⟩, hrax, hinv'⟩
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fin_mem (rows := rows) (canong := canong) hg hc hdS' hdn' hle1 hle2 hb4 hb8 _) h) hmem

end Chunk

end Track4.Fn
