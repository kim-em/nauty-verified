import Track4.Fn.Refine1.Common
import Track4.Fn.Refine1.PlacePure
import Track4.Fn.Memcpy

/-!
# Memory of the rest of a nontrivial cell

`Bd E lab ptn nc w cnt bk WP`: the memory below the frame while `L408b6c`–`L408d7e` runs, with
`lab`, `ptn`, `*numcells`, the `active` word, `count`, `bucket` as values and `workperm` as `WP`
(its `DynBlock`, or its cells). At `NtCounted` it is `BodyS … (CntScratch …)` (`bd_of_counted`);
at the end it closes to `Body` (`body_of_bd`). The `*_focus` lemmas split out one component
with a frame that does not mention it (for a load and the store back).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat} (E : Env n)

/-- The memory below the frame and the stack arguments. -/
def Bd (lab ptn : Nat → Int) (nc : Int) (w : BitVec 64) (cnt bk : Nat → Int)
    (WP : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl lab n ⋆ (CellsAt 4 E.pp ptn n ⋆
    (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆ (CellsAt 4 E.pcnt cnt n ⋆
      (naugraphR.At E.nb ⋆ (CellsAt 4 E.bkp bk E.bkN ⋆ (WP ⋆
        (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆ (Owned 4 E.pcode ⋆ E.Rest))))))))))

theorem bd_of_counted (st : RefineSt n) (w : BitVec 64) (cnt bk : Nat → Int) :
    BodyS E st w (CntScratch E cnt bk) =
      Bd E (arrInt st.lab) (arrInt st.ptn) st.numcells w cnt bk
        (DynBlock 4 (E.nb .workpermSz) (E.nb .workperm)) := rfl

/-- Without `lab`. -/
def BdL (ptn : Nat → Int) (nc : Int) (w : BitVec 64) (cnt bk : Nat → Int)
    (WP : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pp ptn n ⋆
    (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆ (CellsAt 4 E.pcnt cnt n ⋆
      (naugraphR.At E.nb ⋆ (CellsAt 4 E.bkp bk E.bkN ⋆ (WP ⋆
        (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆ (Owned 4 E.pcode ⋆ E.Rest)))))))))

/-- Without `ptn`. -/
def BdP (lab : Nat → Int) (nc : Int) (w : BitVec 64) (cnt bk : Nat → Int)
    (WP : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl lab n ⋆
    (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆ (CellsAt 4 E.pcnt cnt n ⋆
      (naugraphR.At E.nb ⋆ (CellsAt 4 E.bkp bk E.bkN ⋆ (WP ⋆
        (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆ (Owned 4 E.pcode ⋆ E.Rest)))))))))

/-- Without `*numcells`. -/
def BdN (lab ptn : Nat → Int) (w : BitVec 64) (cnt bk : Nat → Int)
    (WP : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl lab n ⋆ (CellsAt 4 E.pp ptn n ⋆
    (cell 8 E.pact w.toInt ⋆ (CellsAt 4 E.pcnt cnt n ⋆
      (naugraphR.At E.nb ⋆ (CellsAt 4 E.bkp bk E.bkN ⋆ (WP ⋆
        (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆ (Owned 4 E.pcode ⋆ E.Rest)))))))))

/-- Without the `active` word. -/
def BdW (lab ptn : Nat → Int) (nc : Int) (cnt bk : Nat → Int)
    (WP : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl lab n ⋆ (CellsAt 4 E.pp ptn n ⋆
    (cell 4 E.pnc nc ⋆ (CellsAt 4 E.pcnt cnt n ⋆
      (naugraphR.At E.nb ⋆ (CellsAt 4 E.bkp bk E.bkN ⋆ (WP ⋆
        (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆ (Owned 4 E.pcode ⋆ E.Rest)))))))))

/-- Without `count`. -/
def BdC (lab ptn : Nat → Int) (nc : Int) (w : BitVec 64) (bk : Nat → Int)
    (WP : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl lab n ⋆ (CellsAt 4 E.pp ptn n ⋆
    (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆
      (naugraphR.At E.nb ⋆ (CellsAt 4 E.bkp bk E.bkN ⋆ (WP ⋆
        (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆ (Owned 4 E.pcode ⋆ E.Rest)))))))))

/-- Without `bucket`. -/
def BdK (lab ptn : Nat → Int) (nc : Int) (w : BitVec 64) (cnt : Nat → Int)
    (WP : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl lab n ⋆ (CellsAt 4 E.pp ptn n ⋆
    (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆ (CellsAt 4 E.pcnt cnt n ⋆
      (naugraphR.At E.nb ⋆ (WP ⋆
        (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆ (Owned 4 E.pcode ⋆ E.Rest)))))))))

/-- Without `workperm`. -/
def BdQ (lab ptn : Nat → Int) (nc : Int) (w : BitVec 64) (cnt bk : Nat → Int) :
    Mem 64 → Prop :=
  CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl lab n ⋆ (CellsAt 4 E.pp ptn n ⋆
    (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆ (CellsAt 4 E.pcnt cnt n ⋆
      (naugraphR.At E.nb ⋆ (CellsAt 4 E.bkp bk E.bkN ⋆
        (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆ (Owned 4 E.pcode ⋆ E.Rest)))))))))

section
variable (lab ptn : Nat → Int) (nc : Int) (w : BitVec 64) (cnt bk : Nat → Int)
  (WP : Mem 64 → Prop)

theorem bd_lab : Bd E lab ptn nc w cnt bk WP = CellsAt 4 E.pl lab n ⋆ BdL E ptn nc w cnt bk WP := by
  unfold Bd BdL; ecancel
theorem bd_ptn : Bd E lab ptn nc w cnt bk WP = CellsAt 4 E.pp ptn n ⋆ BdP E lab nc w cnt bk WP := by
  unfold Bd BdP; ecancel
theorem bd_nc : Bd E lab ptn nc w cnt bk WP = cell 4 E.pnc nc ⋆ BdN E lab ptn w cnt bk WP := by
  unfold Bd BdN; ecancel
theorem bd_act : Bd E lab ptn nc w cnt bk WP = cell 8 E.pact w.toInt ⋆ BdW E lab ptn nc cnt bk WP := by
  unfold Bd BdW; ecancel
theorem bd_cnt : Bd E lab ptn nc w cnt bk WP = CellsAt 4 E.pcnt cnt n ⋆ BdC E lab ptn nc w bk WP := by
  unfold Bd BdC; ecancel
theorem bd_bk : Bd E lab ptn nc w cnt bk WP = CellsAt 4 E.bkp bk E.bkN ⋆ BdK E lab ptn nc w cnt WP := by
  unfold Bd BdK; ecancel
theorem bd_wp : Bd E lab ptn nc w cnt bk WP = WP ⋆ BdQ E lab ptn nc w cnt bk := by
  unfold Bd BdQ; ecancel

end

/-- A component of the memory below the frame, with a frame. -/
theorem memAt_focus {b : FrameF → Int} {B X R : Mem 64 → Prop} {s : MachineData}
    (e : B = X ⋆ R) : MemAt E b B s ↔ s.dmem =⋆ X ⋆ ((frameR E.a).At b ⋆ (Above E ⋆ R)) := by
  rw [MemAt, e, sep_comm_l (Above E), sep_comm_l ((frameR E.a).At b)]

theorem memAt_focus' {b : FrameF → Int} {B X R : Mem 64 → Prop} {m : Mem 64}
    (e : B = X ⋆ R) : (m =⋆ (frameR E.a).At b ⋆ (Above E ⋆ B)) ↔
      m =⋆ X ⋆ ((frameR E.a).At b ⋆ (Above E ⋆ R)) := by
  rw [e, sep_comm_l (Above E), sep_comm_l ((frameR E.a).At b)]

/-- The stack argument `active`, at `a + 0xe0`. -/
theorem memAt_pact {b : FrameF → Int} {B : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frameR E.a).At b ⋆ (Above E ⋆ B)) :
    m =⋆ cell 8 (E.r + 8) (ptr E.pact) ⋆
      ((frameR E.a).At b ⋆ (RetCell E.ra E.r ⋆ (cell 8 (E.r + 16) (ptr E.pcode) ⋆
        StackInt (E.r + 24) (1 : Nat) ⋆ StackInt (E.r + 32) n) ⋆ B)) := by
  unfold Above StackArgs at h
  ecancel

end Track4.Fn.Refine1.Place

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat} (E : Env n)

theorem dyn_open {k : Nat} {c p : Int} {m : Mem 64} (h : DynBlock k c p m) (hk : 0 < k) :
    ∃ vs, CellsAt k (BitVec.ofInt 64 p) vs c.toNat m := by
  refine CellsAt.of_owned k _ c.toNat m ?_ h.owned
  rcases h.2.1 with h0 | ⟨_, hb⟩
  · rw [h0]; simp
  · omega

theorem dyn_close {k : Nat} {c p : Int} {m : Mem 64} {vs : Nat → Int} (hc : 0 ≤ c)
    (hb : c.toNat = 0 ∨ (0 ≤ p ∧ p + k * c.toNat ≤ 2 ^ 47))
    (h : CellsAt k (BitVec.ofInt 64 p) vs c.toNat m) : DynBlock k c p m := by
  refine DynBlock.intro hc hb (CellsAt.owned k _ vs c.toNat m ?_ h)
  rcases hb with h0 | ⟨_, hb⟩
  · rw [h0]; simp
  · omega

theorem sep_mono_r {P Q Q' : Mem 64 → Prop} {m : Mem 64} (hQ : ∀ m, Q m → Q' m)
    (h : (P ⋆ Q) m) : (P ⋆ Q') m := sep_mono (fun _ h => h) hQ h

/-- The memory below the frame closes to `Body`. -/
theorem body_of_bd (hok : E.Ok) (hbB : 0 ≤ E.nb .bucket ∧ E.nb .bucket + 4 * E.bkN ≤ 2 ^ 47)
    (st : RefineSt n) (w : BitVec 64) (cnt bk : Nat → Int) {WP : Mem 64 → Prop}
    (hWP : ∀ m, WP m → DynBlock 4 (E.nb .workpermSz) (E.nb .workperm) m) {m : Mem 64}
    (h : Bd E (arrInt st.lab) (arrInt st.ptn) st.numcells w cnt bk WP m) : Body E st w m := by
  have hn64 := hok.n64
  have hbc := hok.bcap
  unfold Bd at h
  unfold Body BodyS Scratch WorkB
  refine sep_mono_r (fun _ h => sep_mono_r (fun _ h => sep_mono_r (fun _ h => sep_mono_r
    (fun _ h => sep_mono_r (fun _ h => ?_) h) h) h) h) h
  refine sep_mono (fun _ h => CellsAt.owned 4 E.pcnt cnt n _ (by omega) h) (fun _ h => ?_) h
  rw [sep_assoc, sep_assoc, sep_assoc]
  exact sep_mono_r (fun _ h => sep_mono (fun _ h => dyn_close (k := 4) (by omega) (Or.inr hbB) h)
    (fun _ h => sep_mono hWP (fun _ h => h) h) h) h

end Track4.Fn.Refine1.Place
