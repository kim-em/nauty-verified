import Track4.Sp.Lib.Canon
import Track4.Sp.Fn.Free
import Track4.Sp.Lib.Memset
import Track4.Sp.Fn.KStep
import NautyVerified.Spec.Fmperm
import NautyVerified.Spec.Cycle
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `fmperm`

`fmperm(perm, fix, mcr, m, n)` (nautil.c): `fix` becomes the set of fixed points of `perm`,
`mcr` the set of least elements of its cycles. gcc reuses nautil.c's `workperm` (`DYNALLOC1`):
if its size `workperm_sz` is below `n` it is freed (if nonempty) and reallocated with
`nauty_zalloc(4 n)`; `alloc_error` (`0x407436`) is only reached if `nauty_zalloc` returns 0,
which its contract excludes (`after_zalloc_spec`). Then `EMPTYSET(fix)`, `EMPTYSET(mcr)` and the
clearing of `workperm` (three `memset`s), and the loop over the vertices, with the cycle walk
marking `workperm` (HexGraphIso's `seen`, `mark`). The result is HexGraphIso's `fmperm perm n`
(`fmperm_eq`).

Segments are proved on `chunk041` with its concrete layout and moved to the sparse program with
`chunk041_eventually'`; the calls to `free` and `nauty_zalloc` are composed in the process
(`call_proc`), the `memset`s in Kraken (`memset_cells_sparse`).
-/


open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn
open Track4.Sparse Track4.Dense Track4.Sp.NautyState
namespace Fmperm

def Body (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (Q : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 (r - 56) vs 7 ⋆ (RetCell ra r ⋆ Q)

def Fr (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (Q : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆ Body r vs ra Q)

def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 1 = t.regs.rbx.toBitVec.toInt ∧ vs 2 = t.regs.rbp.toBitVec.toInt ∧
  vs 3 = t.regs.r12.toBitVec.toInt ∧ vs 4 = t.regs.r13.toBitVec.toInt ∧
  vs 5 = t.regs.r14.toBitVec.toInt ∧ vs 6 = t.regs.r15.toBitVec.toInt

theorem sep_at_eq' {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

theorem fr_eq (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (Q : Mem 64 → Prop) :
    Fr r vs ra Q = (CellsAt 8 (r - 56) vs 7 ⋆ (Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆
      (RetCell ra r ⋆ Q)))) := by
  unfold Fr Body; ac_rfl

theorem slot_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {Q : Mem 64 → Prop}
    (h : m =⋆ Fr r vs ra Q) {i : Nat} (hi : i < 7) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 56) i)) ⋆ F := by
  rw [fr_eq] at h
  exact CellsAt.load h hi

theorem slot_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {Q : Mem 64 → Prop}
    (h : m =⋆ Fr r vs ra Q) {i : Nat} (hi : i < 7) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 56) i) (v : Int) :
    m.storeInt a 8 v =⋆ Fr r (upd vs i v) ra Q := by
  subst ha
  rw [fr_eq] at h ⊢
  exact CellsAt.store h hi v

theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {Q : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 88 r ⋆ Q)) : ∃ vs, m =⋆ Fr r vs ra Q := by
  have e1 : Reserve 88 r = Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆ Owned 56 (r - 56)) := by
    rw [Reserve, show (88 : Nat) = 24 + (8 + 56) from rfl, Owned.split 24 (8 + 56) _ (by omega),
      Owned.split 8 56 _ (by omega)]
    congr 2
    · congr 1; bv_omega
    · congr 2 <;> bv_omega
  rw [e1] at h
  have e : (RetCell ra r ⋆ ((Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆ Owned 56 (r - 56))) ⋆ Q)) =
      (Owned 56 (r - 56) ⋆ (Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆ (RetCell ra r ⋆ Q)))) := by
    ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 56) 7 m1 (by omega) h1
  refine ⟨vs, ?_⟩
  have e' : Fr r vs ra Q = (CellsAt 8 (r - 56) vs 7 ⋆ (Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆
      (RetCell ra r ⋆ Q)))) := by
    unfold Fr Body; ac_rfl
  rw [e']
  exact ⟨m1, m2, hu, hd, hvs, h2⟩

theorem ret_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {Q : Mem 64 → Prop}
    (h : m =⋆ Fr r vs ra Q) : m =⋆ Owned 8 r ⋆ (Reserve 88 r ⋆ Q) := by
  have e1 : Reserve 88 r = Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆ Owned (8 * 7) (r - 56)) := by
    rw [Reserve, show (88 : Nat) = 24 + (8 + 8 * 7) from rfl, Owned.split 24 (8 + 8 * 7) _ (by omega),
      Owned.split 8 (8 * 7) _ (by omega)]
    congr 2
    · congr 1; bv_omega
    · congr 2 <;> bv_omega
  rw [e1]
  unfold Fr Body at h
  have h' := sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun m' h => CellsAt.owned 8 _ vs 7 m' (by omega) h)
      (fun _ h => sep_mono (fun _ h => (⟨_, Int.toBytes_length _ _, h⟩ : Owned 8 r _))
        (fun _ h => h) h) h) h) h
  have e : (Owned 8 r ⋆ ((Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆ Owned (8 * 7) (r - 56))) ⋆ Q)) =
      (Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆ (Owned (8 * 7) (r - 56) ⋆ (Owned 8 r ⋆ Q)))) := by
    ac_rfl
  rw [e]; exact h'


/-- The caller's memory: `perm`, `fix`, `mcr`, then `X`. -/
abbrev Args (pp pf pm : BitVec 64) (perm : Array Nat) (n M : Nat) (wf wm : Nat → BitVec 64)
    (X : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 4 pp (arrInt perm) n ⋆ (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 pm (words wm) M ⋆ X))

/-- nautil.c's statics with `b`, its `workperm` block, the heap and the frame. -/
abbrev NS (b : NautilF → Int) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  nautilR.At b ⋆ (DynBlock 4 (b .workpermSz) (b .workperm) ⋆ (Heap ⋆ R))

theorem fr_pull (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (pp pf pm : BitVec 64)
    (perm : Array Nat) (n M : Nat) (wf wm : Nat → BitVec 64) (A Y : Mem 64 → Prop) :
    Fr r vs ra (Args pp pf pm perm n M wf wm (A ⋆ Y)) = (A ⋆ Fr r vs ra (Args pp pf pm perm n M wf wm Y)) := by
  unfold Fr Body Args; ac_rfl

theorem fr_nautil {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {pp pf pm : BitVec 64}
    {perm : Array Nat} {n M : Nat} {wf wm : Nat → BitVec 64} {b : NautilF → Int} {Y : Mem 64 → Prop}
    (h : m =⋆ Fr r vs ra (Args pp pf pm perm n M wf wm (nautilR.At b ⋆ Y))) :
    ∃ F, m =⋆ nautilR.At b ⋆ F := by
  unfold Fr Body Args at h
  have e : (Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆ (CellsAt 8 (r - 56) vs 7 ⋆ (RetCell ra r ⋆
      (CellsAt 4 pp (arrInt perm) n ⋆ (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 pm (words wm) M ⋆
        (nautilR.At b ⋆ Y)))))))) = (nautilR.At b ⋆ (Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆
          (CellsAt 8 (r - 56) vs 7 ⋆ (RetCell ra r ⋆ (CellsAt 4 pp (arrInt perm) n ⋆
            (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 pm (words wm) M ⋆ Y)))))))) := by ac_rfl
  rw [e] at h; exact ⟨_, h⟩

theorem be_cond (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 a - BitVec.ofNat 64 b).unsigned != (BitVec.ofNat 64 a).unsigned -
      (BitVec.ofNat 64 b).unsigned || (BitVec.ofNat 64 a - BitVec.ofNat 64 b) == BitVec.zero 64)
      = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp only [h, decide_true]
    rcases Nat.lt_or_eq_of_le h with h | h
    · have : ((BitVec.ofNat 64 a - BitVec.ofNat 64 b).unsigned != (BitVec.ofNat 64 a).unsigned -
        (BitVec.ofNat 64 b).unsigned) = true := by
        simp [BitVec.unsigned, BitVec.toNat_sub, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; omega
      rw [this]; rfl
    · subst h; simp
  · simp only [h, decide_false]
    have h1 : ((BitVec.ofNat 64 a - BitVec.ofNat 64 b).unsigned != (BitVec.ofNat 64 a).unsigned -
        (BitVec.ofNat 64 b).unsigned) = false := by
      simp [BitVec.unsigned, BitVec.toNat_sub, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; omega
    have h2 : (BitVec.ofNat 64 a - BitVec.ofNat 64 b == BitVec.zero 64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro he
      have := congrArg BitVec.toNat he
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; omega
    rw [h1, h2]; rfl

/-- After the prologue (`rsp = r - 56`): the registers and the frame. -/
structure E0 (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat) (n M : Nat)
    (wf wm : Nat → BitVec 64) (b : NautilF → Int) (R : Mem 64 → Prop) (vs : Nat → Int)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56
  df : s.df = false
  inv : RomInv sparseImage.romMem nautilBit 512 s
  mem : s.dmem =⋆ Fr t.regs.rsp.toBitVec vs ra (Args pp pf pm perm n M wf wm (NS b R))
  rbx : s.regs.rbx.toBitVec = pp
  rbp : s.regs.rbp.toBitVec = pm
  r12 : s.regs.r12.toBitVec = pf
  r13 : s.regs.r13.toBitVec = BitVec.ofNat 64 n
  r14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 M

/-- At a callee's entry from `fmperm`'s body (`rsp = r - 64`): the return address `retA` pushed,
and the callee-saved registers those of `s0`. The callee's reservation is the 24 bytes below. -/
structure AtCall (t : MachineData) (retA : Int64) (s0 : MachineData) (X : Mem 64 → Prop)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 64
  df : s.df = false
  inv : RomInv sparseImage.romMem nautilBit 512 s
  mem : s.dmem =⋆ RetCell retA (t.regs.rsp.toBitVec - 64) ⋆ X
  saved : SysV.SavedRegs s0 s

theorem call_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {Q : Mem 64 → Prop}
    (h : m =⋆ Fr r vs ra Q) :
    ∃ bs : List UInt8, bs.length = 8 ∧ m =⋆ Eq (bs.At (r - 64)) ⋆ (Owned 24 (r - 88) ⋆ Body r vs ra Q) := by
  unfold Fr at h
  rw [sep_comm_l] at h
  exact Owned.elim h

theorem reserve24 (r : BitVec 64) : Reserve 24 (r - 64) = Owned 24 (r - 88) := by
  rw [Reserve]; congr 1; bv_omega

/-- Back from a callee: the frame again. -/
theorem ret_fr {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {Q : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (r - 64) ⋆ (Owned 24 (r - 88) ⋆ Body r vs ra Q)) : m =⋆ Fr r vs ra Q := by
  unfold Fr; rw [sep_comm_l]; exact h

section
attribute [local instance] chunk041_layout

set_option maxRecDepth 100000 in
theorem rip14 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk041.toExecutable.addrOf 14).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 184505)) = nautilR.addr .workpermSz := by
  rw [Track4.Sp.IO.rip_addr]; decide

set_option maxHeartbeats 4000000 in
theorem entry_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (R : Mem 64 → Prop)
    (hcall : SysV.Call 88 (Args pp pf pm perm n M wf wm (NS b R)) ra t)
    (hinv : RomInv sparseImage.romMem nautilBit 512 t)
    (hrdi : t.regs.rdi.toBitVec = pp) (hrsi : t.regs.rsi.toBitVec = pf) (hrdx : t.regs.rdx.toBitVec = pm)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 31) (hM : M < 2 ^ 31) (hc0 : 0 ≤ b .workpermSz)
    (hc47 : b .workpermSz < 2 ^ 47) :
    Eventually (step1 chunk041.toExecutable)
      (fun st => ∃ vs, SavedOk t vs ∧ E0 t ra pp pf pm perm n M wf wm b R vs st.data ∧
        ((st.pc = chunk041.toExecutable.addrOf 25 ∧ n ≤ (b .workpermSz).toNat) ∨
         (st.pc = chunk041.toExecutable.addrOf 113 ∧ (b .workpermSz).toNat < n ∧ b .workpermSz ≠ 0) ∨
         (st.pc = chunk041.toExecutable.addrOf 18 ∧ b .workpermSz = 0 ∧ 0 < n)))
      ⟨t, chunk041.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  obtain ⟨vs0, hm0⟩ := entry_mem hmem
  obtain ⟨F6, hF6⟩ := slot_load hm0 (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF6 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a6
  have ha6 : a6 = cellAddr 8 (t.regs.rsp.toBitVec - 56) 6 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a6; subst ha6
  have hab1 := hinv.2.store hF6 (Int.toBytes_length _ _) t.regs.r15.toBitVec.toInt
  have hm1 := slot_store hm0 (i := 6) (by omega) rfl t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hab1 hm1 ⊢
  obtain ⟨F5, hF5⟩ := slot_load hm1 (i := 5) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hF5 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (t.regs.rsp.toBitVec - 56) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a5; subst ha5
  have hab2 := hab1.store hF5 (Int.toBytes_length _ _) t.regs.r14.toBitVec.toInt
  have hm2 := slot_store hm1 (i := 5) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hab2 hm2 ⊢
  obtain ⟨F4, hF4⟩ := slot_load hm2 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF4 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (t.regs.rsp.toBitVec - 56) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a4; subst ha4
  have hab3 := hab2.store hF4 (Int.toBytes_length _ _) t.regs.r13.toBitVec.toInt
  have hm3 := slot_store hm2 (i := 4) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hab3 hm3 ⊢
  obtain ⟨F3, hF3⟩ := slot_load hm3 (i := 3) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hF3 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (t.regs.rsp.toBitVec - 56) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a3; subst ha3
  have hab4 := hab3.store hF3 (Int.toBytes_length _ _) t.regs.r12.toBitVec.toInt
  have hm4 := slot_store hm3 (i := 3) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hab4 hm4 ⊢
  obtain ⟨F2, hF2⟩ := slot_load hm4 (i := 2) (by omega)
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq' hF2 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = cellAddr 8 (t.regs.rsp.toBitVec - 56) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a2; subst ha2
  have hab5 := hab4.store hF2 (Int.toBytes_length _ _) t.regs.rbp.toBitVec.toInt
  have hm5 := slot_store hm4 (i := 2) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hab5 hm5 ⊢
  obtain ⟨F1, hF1⟩ := slot_load hm5 (i := 1) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hF1 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = cellAddr 8 (t.regs.rsp.toBitVec - 56) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a1; subst ha1
  have hab6 := hab5.store hF1 (Int.toBytes_length _ _) t.regs.rbx.toBitVec.toInt
  have hm6 := slot_store hm5 (i := 1) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at hab6 hm6 ⊢
  simp only [ofNat32_toNat, hr8, hrcx, signExtend_ofNat32' hn, signExtend_ofNat32' hM, ofNat_toNat_bv]
  obtain ⟨Fn, hFn⟩ := fr_nautil hm6
  have hl := nautilR.load hFn .workpermSz
  sym =>
  kstep 3
  case h_mem => tactic =>
    simp only [address_size, rip14]; exact hl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vr _
  have hvr : vr = t.regs.rsp.toBitVec - 56 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value vr; subst hvr
  have hcap : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautilR.width NautilF.workpermSz)
      (b NautilF.workpermSz))) = BitVec.ofNat 64 (b .workpermSz).toNat := by
    rw [show nautilR.width NautilF.workpermSz = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]
    rw [← Int.toNat_of_nonneg hc0, BitVec.ofInt_natCast, Int.toNat_natCast]
  simp only [hcap]
  have hct : (b .workpermSz).toNat < 2 ^ 64 := by omega
  have hsav : SavedOk t (upd (upd (upd (upd (upd (upd vs0 6 t.regs.r15.toBitVec.toInt) 5
      t.regs.r14.toBitVec.toInt) 4 t.regs.r13.toBitVec.toInt) 3 t.regs.r12.toBitVec.toInt) 2
      t.regs.rbp.toBitVec.toInt) 1 t.regs.rbx.toBitVec.toInt) := by
    simp [SavedOk, upd]
  generalize upd (upd (upd (upd (upd (upd vs0 6 t.regs.r15.toBitVec.toInt) 5
      t.regs.r14.toBitVec.toInt) 4 t.regs.r13.toBitVec.toInt) 3 t.regs.r12.toBitVec.toInt) 2
      t.regs.rbp.toBitVec.toInt) 1 t.regs.rbx.toBitVec.toInt = vs1 at hsav hm6
  sym => kstep 2; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 n - BitVec.ofNat 64 (b .workpermSz).toNat := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, ofNat_toNat_shr0']
  clear_value v; subst hv
  simp only [ofNat_toNat_bv, be_cond n _ (by omega) hct]
  by_cases hle : n ≤ (b .workpermSz).toNat
  · simp only [show decide (n ≤ (b .workpermSz).toNat) = true from decide_eq_true hle, ↓reduceIte]
    refine .done _ ⟨vs1, hsav, ⟨rfl, hdf, ⟨hinv.1, hab6⟩, hm6, hrdi, hrdx, hrsi, rfl, rfl, rfl⟩,
      .inl ⟨rfl, hle⟩⟩
  · simp only [show decide (n ≤ (b .workpermSz).toNat) = false from decide_eq_false hle,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (b .workpermSz).toNat := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.and_self]
    clear_value w; subst hw
    by_cases hz : b .workpermSz = 0
    · have hc : (!(BitVec.ofNat 64 (b .workpermSz).toNat == BitVec.zero 64)) = false := by
        rw [hz]; rfl
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨vs1, hsav, ⟨rfl, hdf, ⟨hinv.1, hab6⟩, hm6, hrdi, hrdx, hrsi, rfl, rfl, rfl⟩, .inr (.inr ⟨rfl, hz, by omega⟩)⟩
    · have hc : (!(BitVec.ofNat 64 (b .workpermSz).toNat == BitVec.zero 64)) = true := by
        have : (b .workpermSz).toNat ≠ 0 := by omega
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, BitVec.zero]
        intro he; have := congrArg BitVec.toNat he
        simp [Nat.mod_eq_of_lt hct] at this; omega
      simp only [hc, ↓reduceIte]
      exact .done _ ⟨vs1, hsav, ⟨rfl, hdf, ⟨hinv.1, hab6⟩, hm6, hrdi, hrdx, hrsi, rfl, rfl, rfl⟩, .inr (.inl ⟨rfl, by omega, hz⟩)⟩

set_option maxRecDepth 100000 in
theorem rip115 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk041.toExecutable.addrOf 115).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 184193)) = nautilR.addr .workperm := by
  rw [Track4.Sp.IO.rip_addr]; decide

set_option maxHeartbeats 4000000 in
/-- `L4073d0: mov workperm, %rdi; call free`. -/
theorem free_seg (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (R : Mem 64 → Prop) (vs : Nat → Int)
    (s : MachineData) (he : E0 t ra pp pf pm perm n M wf wm b R vs s) :
    Eventually (step1 chunk041.toExecutable)
      (fun st => st.pc = chunk041.toExecutable.addrOf 116 + -21948 ∧
        AtCall t (chunk041.toExecutable.addrOf 116) s
          (Owned 24 (t.regs.rsp.toBitVec - 88) ⋆ Body t.regs.rsp.toBitVec vs ra
            (Args pp pf pm perm n M wf wm (NS b R))) st.data)
      ⟨s, chunk041.toExecutable.addrOf 113⟩ := by
  obtain ⟨Fn, hFn⟩ := fr_nautil he.mem
  have hl := nautilR.load hFn .workperm
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip115]; exact hl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨bs, hbs, hm⟩ := call_mem he.mem
  have hr := he.rsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hm (by simp (config := { zetaDelta := true }) only [hr] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = t.regs.rsp.toBitVec - 64 := by
    simp (config := { zetaDelta := true }) only [hr]; bv_omega
  clear_value r; subst hr'
  refine .done _ ⟨rfl, ?_⟩
  exact { rsp := rfl, df := he.df, inv := ⟨he.inv.1, he.inv.2.store hm hbs _⟩,
          mem := Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbs⟩ _,
          saved := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ }


set_option maxRecDepth 100000 in
theorem rip21 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk041.toExecutable.addrOf 21).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 184476)) = nautilR.addr .workpermSz := by
  rw [Track4.Sp.IO.rip_addr]; decide

theorem absorb_fr {m : Mem 64} {b : NautilF → Int} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pp pf pm : BitVec 64} {perm : Array Nat} {n M : Nat} {wf wm : Nat → BitVec 64}
    {D R : Mem 64 → Prop}
    (h : m =⋆ nautilR.At b ⋆ Fr r vs ra (Args pp pf pm perm n M wf wm (D ⋆ (Heap ⋆ R)))) :
    m =⋆ nautilR.At b ⋆ Fr r vs ra (Args pp pf pm perm n M wf wm (Heap ⋆ R)) := by
  have e1 : (nautilR.At b ⋆ Fr r vs ra (Args pp pf pm perm n M wf wm (D ⋆ (Heap ⋆ R)))) =
      (Heap ⋆ D ⋆ (nautilR.At b ⋆ Fr r vs ra (Args pp pf pm perm n M wf wm R))) := by
    unfold Fr Body Args; ac_rfl
  have e2 : (nautilR.At b ⋆ Fr r vs ra (Args pp pf pm perm n M wf wm (Heap ⋆ R))) =
      (Heap ⋆ (nautilR.At b ⋆ Fr r vs ra (Args pp pf pm perm n M wf wm R))) := by
    unfold Fr Body Args; ac_rfl
  rw [e1] at h; rw [e2]; exact Heap.absorb h

theorem toInt_ofNat64 {n : Nat} (hn : n < 2 ^ 31) : (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

set_option maxHeartbeats 4000000 in
/-- `L4072a5: lea 0(,%r13,4), %rdi; mov %r13, workperm_sz; call nauty_zalloc`; the old
`workperm` block goes back to the heap. -/
theorem alloc_seg (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (R : Mem 64 → Prop) (vs : Nat → Int)
    (s : MachineData) (he : E0 t ra pp pf pm perm n M wf wm b R vs s) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk041.toExecutable)
      (fun st => st.pc = chunk041.toExecutable.addrOf 22 + -21145 ∧
        st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * n) ∧
        AtCall t (chunk041.toExecutable.addrOf 22) s
          (Owned 24 (t.regs.rsp.toBitVec - 88) ⋆ Body t.regs.rsp.toBitVec vs ra
            (Args pp pf pm perm n M wf wm (nautilR.At (setF b .workpermSz n) ⋆ (Heap ⋆ R))))
          st.data)
      ⟨s, chunk041.toExecutable.addrOf 18⟩ := by
  have hm := he.mem
  unfold NS at hm
  rw [fr_pull] at hm
  have hl := nautilR.load hm .workpermSz
  have hA := absorb_fr hm
  have hst := nautilR.store hA .workpermSz s.regs.r13.toBitVec.toInt
  rw [← fr_pull, he.r13, toInt_ofNat64 hn] at hst
  have hst' : Mem.storeInt s.dmem (BitVec.setWidth 64 (BitVec.ofInt 64
      (chunk041.toExecutable.addrOf 21).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 184476))) 8 s.regs.r13.toBitVec.toInt =⋆
      Fr t.regs.rsp.toBitVec vs ra (Args pp pf pm perm n M wf wm
        (nautilR.At (setF b .workpermSz n) ⋆ (Heap ⋆ R))) := by
    rw [rip21, he.r13, toInt_ofNat64 hn]; exact hst
  clear hst
  sym =>
  kstep 3
  case h_mem => tactic =>
    simp only [address_size, rip21]; exact hl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨bs, hbs, hm2⟩ := call_mem hst'
  have hr := he.rsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size]
    exact sep_at_eq' hm2 (by simp (config := { zetaDelta := true }) only [hr] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = t.regs.rsp.toBitVec - 64 := by
    simp (config := { zetaDelta := true }) only [hr]; bv_omega
  clear_value r; subst hr'
  simp only [address_size]
  rw [← rip21] at hl
  have habs := he.inv.2.store hl (Int.toBytes_length _ _) s.regs.r13.toBitVec.toInt
  refine .done _ ⟨rfl, ?_, ?_⟩
  · simp only [he.r13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
      toInt_ofNat64 hn]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show 4 * n < 2 ^ 64 by omega)]
    rw [he.r13, toInt_ofNat64 hn]; omega
  · exact ⟨rfl, he.df, ⟨he.inv.1, habs.store hm2 hbs _⟩,
      Mem.storeInt_sep _ 8 bs _ _ ⟨hm2, hbs⟩ _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩


/-- `workperm`'s address. -/
abbrev wpA (b : NautilF → Int) : BitVec 64 := BitVec.ofInt 64 (b .workperm)

/-- The caller's memory in the body, with `workperm`'s `n` cells split out. -/
abbrev TA (pp pf pm : BitVec 64) (perm : Array Nat) (n M : Nat) (wf wm : Nat → BitVec 64)
    (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop) : Mem 64 → Prop :=
  Args pp pf pm perm n M wf wm (nautilR.At b ⋆ (CellsAt 4 (wpA b) wv n ⋆ Q))

/-- In the body after the allocation (`rsp = r - 56`). -/
structure TS (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat) (n M : Nat)
    (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56
  df : s.df = false
  inv : RomInv sparseImage.romMem nautilBit 512 s
  mem : s.dmem =⋆ Fr t.regs.rsp.toBitVec vs ra (TA pp pf pm perm n M wf wm b wv Q)
  rbx : s.regs.rbx.toBitVec = pp
  rbp : s.regs.rbp.toBitVec = pm
  r12 : s.regs.r12.toBitVec = pf
  r13 : s.regs.r13.toBitVec = BitVec.ofNat 64 n

/-- At `memset`'s entry from the body: `memset(d, 0, k)`, `r15 = 8 M`. -/
structure TC (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat) (n M : Nat)
    (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (retA : Int64) (d : BitVec 64) (k : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 64
  df : s.df = false
  inv : RomInv sparseImage.romMem nautilBit 512 s
  mem : s.dmem =⋆ RetCell retA (t.regs.rsp.toBitVec - 64) ⋆ (Owned 24 (t.regs.rsp.toBitVec - 88) ⋆
    Body t.regs.rsp.toBitVec vs ra (TA pp pf pm perm n M wf wm b wv Q))
  rbx : s.regs.rbx.toBitVec = pp
  rbp : s.regs.rbp.toBitVec = pm
  r12 : s.regs.r12.toBitVec = pf
  r13 : s.regs.r13.toBitVec = BitVec.ofNat 64 n
  r14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (8 * M)
  rdi : s.regs.rdi.toBitVec = d
  rsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8
  rdx : s.regs.rdx.toBitVec.toNat = k

set_option maxHeartbeats 4000000 in
/-- `L4072c9: shl $3, %r15; lea (%r12,%r15), %rdi; cmp %rdi, %r12; jae` (not taken),
`mov %r15, %rdx; sub %r15, %rdi; xor %esi, %esi; call memset`. -/
theorem ms1_seg (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (s : MachineData) (hs : TS t ra pp pf pm perm n M wf wm b wv Q vs s)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 M)
    (hM : 0 < M) (hM2 : M < 2 ^ 31) (hpf : pf.toNat + 8 * M < 2 ^ 64) :
    Eventually (step1 chunk041.toExecutable)
      (fun st => st.pc = chunk041.toExecutable.addrOf 34 + -23011 ∧
        TC t ra pp pf pm perm n M wf wm b wv Q vs (chunk041.toExecutable.addrOf 34) pf (8 * M)
          st.data)
      ⟨s, chunk041.toExecutable.addrOf 25⟩ := by
  sym => kstep 2; tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((3 : Nat) == 1) = false from rfl, show (3 : Nat) < 64 from by decide,
    Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  rw [hr15]
  have h8 : BitVec.ofNat 64 M <<< 3 = BitVec.ofNat 64 (8 * M) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]; apply BitVec.eq_of_toNat_eq; simp; omega
  simp only [h8]
  sym => kstep 3; tactic =>
  kaddr
  simp only [hs.r12, ofNat_toNat_shr0', show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
    BitVec.mul_one]
  have hlt : (pf + BitVec.ofNat 64 (8 * M)).toNat = pf.toNat + 8 * M := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * M < 2 ^ 64),
      Nat.mod_eq_of_lt hpf]
  have hc : (!((pf - (pf + BitVec.ofNat 64 (8 * M))).unsigned !=
      pf.unsigned - (pf + BitVec.ofNat 64 (8 * M)).unsigned)) = false := by
    have := pf.isLt
    simp only [BitVec.unsigned, hlt]
    simp [BitVec.toNat_sub, hlt]
    omega
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨bs, hbs, hm⟩ := call_mem hs.mem
  have hr := hs.rsp
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at_eq' hm (by simp (config := { zetaDelta := true }) only [hr] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = t.regs.rsp.toBitVec - 64 := by
    simp (config := { zetaDelta := true }) only [hr]; bv_omega
  clear_value r; subst hr'
  rename_i vdi _ vsi _
  have hvdi : vdi = pf := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hs.r12]; bv_omega
  have hvsi : vsi = 0#32 := by
    simp (config := { zetaDelta := true })
  clear_value vdi vsi; subst vdi vsi
  refine .done _ ⟨rfl, ?_⟩
  exact { rsp := rfl, df := hs.df, inv := ⟨hs.inv.1, hs.inv.2.store hm hbs _⟩,
          mem := Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbs⟩ _,
          rbx := hs.rbx, rbp := hs.rbp, r12 := hs.r12, r13 := hs.r13, r14 := hr14, r15 := rfl,
          rdi := rfl, rsi := by simp, rdx := by simp; omega }

set_option maxHeartbeats 4000000 in
/-- `L4072e3: lea (%rbp,%r15), %rdi; cmp %rdi, %rbp; jae` (not taken),
`mov %r15, %rdx; sub %r15, %rdi; xor %esi, %esi; call memset`. -/
theorem ms2_seg (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (s : MachineData) (hs : TS t ra pp pf pm perm n M wf wm b wv Q vs s)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (8 * M))
    (hM : 0 < M) (hM2 : M < 2 ^ 31) (hpm : pm.toNat + 8 * M < 2 ^ 64) :
    Eventually (step1 chunk041.toExecutable)
      (fun st => st.pc = chunk041.toExecutable.addrOf 42 + -23034 ∧
        TC t ra pp pf pm perm n M wf wm b wv Q vs (chunk041.toExecutable.addrOf 42) pm (8 * M)
          st.data)
      ⟨s, chunk041.toExecutable.addrOf 34⟩ := by
  sym => kstep 4; tactic =>
  kaddr
  simp only [hs.rbp, hr15, ofNat_toNat_shr0', show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
    BitVec.mul_one]
  have hlt : (pm + BitVec.ofNat 64 (8 * M)).toNat = pm.toNat + 8 * M := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * M < 2 ^ 64),
      Nat.mod_eq_of_lt hpm]
  have hc : (!((pm - (pm + BitVec.ofNat 64 (8 * M))).unsigned !=
      pm.unsigned - (pm + BitVec.ofNat 64 (8 * M)).unsigned)) = false := by
    have := pm.isLt
    simp only [BitVec.unsigned, hlt]
    simp [BitVec.toNat_sub, hlt]
    omega
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨bs, hbs, hm⟩ := call_mem hs.mem
  have hr := hs.rsp
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at_eq' hm (by simp (config := { zetaDelta := true }) only [hr] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = t.regs.rsp.toBitVec - 64 := by
    simp (config := { zetaDelta := true }) only [hr]; bv_omega
  clear_value r; subst hr'
  rename_i vdi _ vsi _
  have hvdi : vdi = pm := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hs.rbp, hr15]; bv_omega
  have hvsi : vsi = 0#32 := by
    simp (config := { zetaDelta := true })
  clear_value vdi vsi; subst vdi vsi
  refine .done _ ⟨rfl, ?_⟩
  exact { rsp := rfl, df := hs.df, inv := ⟨hs.inv.1, hs.inv.2.store hm hbs _⟩,
          mem := Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbs⟩ _,
          rbx := hs.rbx, rbp := hs.rbp, r12 := hs.r12, r13 := hs.r13, r14 := hr14, r15 := hr15,
          rdi := rfl, rsi := by simp, rdx := by simp [hr15]; omega }

end

end Fmperm
end Track4.Sp.Fn


open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn
open Track4.Sparse Track4.Dense Track4.Sp.NautyState
namespace Fmperm

theorem ofInt_toInt_bytes' (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 1)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 2)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 3)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 4)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 5)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 6)))) = t.regs.r15 := by
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := h
  rw [h3, h4, h5, h6, h7, h8]
  exact ⟨ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _,
    ofInt_toInt_bytes' _, ofInt_toInt_bytes' _⟩

theorem fr_ret {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {Q : Mem 64 → Prop}
    (h : m =⋆ Fr r vs ra Q) : ∃ F, m =⋆ RetCell ra r ⋆ F := by
  have e : Fr r vs ra Q = (RetCell ra r ⋆ (Owned 24 (r - 88) ⋆ (Owned 8 (r - 64) ⋆
      (CellsAt 8 (r - 56) vs 7 ⋆ Q)))) := by unfold Fr Body; ac_rfl
  rw [e] at h; exact ⟨_, h⟩

/-- The end: back at `ra` with the sets holding `fx` and `mc`. -/
def FDone (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat) (n M : Nat)
    (b : NautilF → Int) (Q : Mem 64 → Prop) (fx mc : Hex.GraphIso.Nauty.VSet n)
    (st : MachineState) : Prop :=
  st.pc = ra ∧ ∃ (wf' wm' : Nat → BitVec 64) (wv' : Nat → Int), SetRep wf' M fx ∧ SetRep wm' M mc ∧
    SysV.Ret 88 (TA pp pf pm perm n M wf' wm' b wv' Q) ra t st.data ∧
    RomInv sparseImage.romMem nautilBit 512 st.data

section
attribute [local instance] chunk041_layout

theorem setW_ofNat32' {x : Nat} (hx : x < 2 ^ 32) :
    (BitVec.ofNat 32 x).setWidth 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxRecDepth 100000 in
theorem rip52 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk041.toExecutable.addrOf 52).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 184382)) = nautilR.addr .workperm := by
  rw [Track4.Sp.IO.rip_addr]; decide

set_option maxHeartbeats 4000000 in
/-- `L4072fa: mov %r14d, %eax; sub $1, %eax; js L407326`; for `n > 0`,
`memset(workperm, 0, 4 n)`. -/
theorem ms3_seg (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (s : MachineData) (hs : TS t ra pp pf pm perm n M wf wm b wv Q vs s)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (8 * M)) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk041.toExecutable)
      (fun st => (n = 0 ∧ st.pc = chunk041.toExecutable.addrOf 55 ∧
          TS t ra pp pf pm perm n M wf wm b wv Q vs st.data ∧
          st.data.regs.r14.toBitVec = BitVec.ofNat 64 n) ∨
        (0 < n ∧ st.pc = chunk041.toExecutable.addrOf 55 + -23078 ∧
          TC t ra pp pf pm perm n M wf wm b wv Q vs (chunk041.toExecutable.addrOf 55) (wpA b) (4 * n)
            st.data))
      ⟨s, chunk041.toExecutable.addrOf 42⟩ := by
  sym => kstep 3; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 n - 1#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat32_toNat, setWidth_setWidth32, hr14]
    congr 1; apply BitVec.eq_of_toNat_eq; simp
  rename_i st
  have hsf : st.sf = v.msb := by simp (config := { zetaDelta := true })
  clear_value st v; subst hv
  by_cases h0 : n = 0
  · subst h0
    have hm : (BitVec.ofNat 32 0 - 1#32).msb = true := by decide
    sym => kstep 1; tactic =>
    simp only [hsf, hm, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨trivial, rfl, ⟨hs.rsp, hs.df, hs.inv, hs.mem, hs.rbx, hs.rbp, hs.r12, hs.r13⟩,
      hr14⟩)
  · have hm : (BitVec.ofNat 32 n - 1#32).msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    sym => kstep 1; tactic =>
    simp only [hsf, hm, Bool.false_eq_true, ↓reduceIte]
    rw [ofNat32_sub_one n (by omega)]
    obtain ⟨Fn, hFn⟩ := fr_nautil hs.mem
    have hl := nautilR.load hFn .workperm
    sym =>
    kstep 6
    case h_mem => tactic =>
      simp only [address_size, rip52]; exact hl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    obtain ⟨bs, hbs, hm2⟩ := call_mem hs.mem
    have hr := hs.rsp
    sym =>
    kstep 3
    case h_mem => tactic =>
      exact sep_at_eq' hm2 (by simp (config := { zetaDelta := true }) only [hr] <;> bv_omega)
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr' : r = t.regs.rsp.toBitVec - 64 := by
      simp (config := { zetaDelta := true }) only [hr]; bv_omega
    clear_value r; subst hr'
    have e1 : (BitVec.ofNat 64 (n - 1)).setWidth 32 = BitVec.ofNat 32 (n - 1) := by
      apply BitVec.eq_of_toNat_eq; simp; try omega
    have e2 : (BitVec.ofNat 64 (n - 1)).toNat = n - 1 := by simp; omega
    refine .done _ (Or.inr ⟨by omega, rfl, ?_⟩)
    refine ⟨rfl, hs.df, ⟨hs.inv.1, hs.inv.2.store hm2 hbs _⟩,
      Mem.storeInt_sep _ 8 bs _ _ ⟨hm2, hbs⟩ _, hs.rbx, hs.rbp, hs.r12, hs.r13, hr14, hr15, ?_, ?_, ?_⟩
    all_goals kaddr
    all_goals simp only [ofNat_toNat_shr0', ofNat_toNat_bv, ofNat32_toNat, setWidth_setWidth32,
      setW_ofNat32' (show n - 1 < 2 ^ 32 by omega), signExtend_ofNat32' (show n - 1 < 2 ^ 31 by omega),
      BitVec.sub_self, BitVec.zero_mul, BitVec.add_zero, show nautilR.width .workperm = 8 from rfl,
      ofInt_ofBytes_toBytes 64 8 rfl]
    all_goals simp only [e1, e2, signExtend_ofNat32' (show n - 1 < 2 ^ 31 by omega),
      setW_ofNat32' (show n - 1 < 2 ^ 32 by omega), BitVec.sub_self, BitVec.zero_mul, BitVec.add_zero,
      BitVec.xor_self, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from by decide, BitVec.zero_add]
    · rfl
    · rw [BitVec.toNat_add, BitVec.toNat_mul]; simp; omega

set_option maxRecDepth 100000 in
theorem rip57 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk041.toExecutable.addrOf 57).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 184363)) = nautilR.addr .workperm := by
  rw [Track4.Sp.IO.rip_addr]; decide

set_option maxHeartbeats 4000000 in
/-- `L407326: mov workperm, %rdi; xor %eax, %eax; test %r14d, %r14d; jg L407350; jmp L407385`. -/
theorem seg55 (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (s : MachineData) (hs : TS t ra pp pf pm perm n M wf wm b wv Q vs s)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk041.toExecutable)
      (fun st => st.pc = chunk041.toExecutable.addrOf (if 0 < n then 70 else 87) ∧
        TS t ra pp pf pm perm n M wf wm b wv Q vs st.data ∧
        st.data.regs.rdi.toBitVec = wpA b ∧ st.data.regs.rax.toBitVec = 0#64)
      ⟨s, chunk041.toExecutable.addrOf 55⟩ := by
  obtain ⟨Fn, hFn⟩ := fr_nautil hs.mem
  have hl := nautilR.load hFn .workperm
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip57]; exact hl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym => kstep 2; tactic =>
  rename_i vx _ vt _
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true })
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat32_toNat, hr14, BitVec.and_self]
    apply BitVec.eq_of_toNat_eq; simp
  clear_value vx vt; subst hvx hvt
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = decide (n = 0) := by
    by_cases h : n = 0
    · subst h; rfl
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he; have := congrArg BitVec.toNat he; simp at this; omega
  simp only [hmsb, hz]
  have hrdi : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautilR.width NautilF.workperm)
      (b NautilF.workperm))) = wpA b := ofInt_ofBytes_toBytes 64 8 rfl _
  have hts : ∀ (rg : Reg64s) (st : StatusFlags), rg.rsp = s.regs.rsp → rg.rbx = s.regs.rbx →
      rg.rbp = s.regs.rbp → rg.r12 = s.regs.r12 → rg.r13 = s.regs.r13 →
      TS t ra pp pf pm perm n M wf wm b wv Q vs { s with regs := rg, status := st } :=
    fun rg st h1 h2 h3 h4 h5 => ⟨h1 ▸ hs.rsp, hs.df, hs.inv, hs.mem, h2 ▸ hs.rbx, h3 ▸ hs.rbp,
      h4 ▸ hs.r12, h5 ▸ hs.r13⟩
  by_cases h0 : n = 0
  · subst h0
    simp only [decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg (Nat.lt_irrefl 0)]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    sym => kstep 1; tactic =>
    exact .done _ ⟨rfl, hts _ _ rfl rfl rfl rfl rfl, hrdi, rfl⟩
  · simp only [h0, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
    sym => kstep 1; tactic =>
    rw [if_pos (by omega)]
    exact .done _ ⟨rfl, hts _ _ rfl rfl rfl rfl rfl, hrdi, rfl⟩

set_option maxHeartbeats 4000000 in
/-- `L407385: add $8, %rsp`, the six `pop`s and `ret`. -/
theorem exit_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (hsl : SavedOk t vs) (fx mc : Hex.GraphIso.Nauty.VSet n)
    (hf : SetRep wf M fx) (hm : SetRep wm M mc) (s : MachineData)
    (hs : TS t ra pp pf pm perm n M wf wm b wv Q vs s) :
    Eventually (step1 chunk041.toExecutable) (FDone t ra pp pf pm perm n M b Q fx mc)
      ⟨s, chunk041.toExecutable.addrOf 87⟩ := by
  have hmem := hs.mem
  have hrsp := hs.rsp
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 1) (by omega)
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := slot_load hmem (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 5) (by omega)
  obtain ⟨F6, h6⟩ := slot_load hmem (i := 6) (by omega)
  obtain ⟨Fr', hr⟩ := fr_ret hmem
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := slots_regs hsl
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq' h1 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h2 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, wf, wm, wv, hf, hm, ⟨?_, hs.df, ⟨e1, e2, e3, e4, e5, e6⟩, ret_mem hmem⟩, hs.inv⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega

end

end Fmperm
end Track4.Sp.Fn


open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn
open Track4.Sparse Track4.Dense Track4.Sp.NautyState
namespace Fmperm

theorem ta_perm (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (pp pf pm : BitVec 64)
    (perm : Array Nat) (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int)
    (Q : Mem 64 → Prop) :
    Fr r vs ra (TA pp pf pm perm n M wf wm b wv Q) = (CellsAt 4 pp (arrInt perm) n ⋆
      Fr r vs ra (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 pm (words wm) M ⋆
        (nautilR.At b ⋆ (CellsAt 4 (wpA b) wv n ⋆ Q))))) := by
  unfold Fr Body TA Args; ac_rfl

theorem ta_wp (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (pp pf pm : BitVec 64)
    (perm : Array Nat) (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int)
    (Q : Mem 64 → Prop) :
    Fr r vs ra (TA pp pf pm perm n M wf wm b wv Q) = (CellsAt 4 (wpA b) wv n ⋆
      Fr r vs ra (CellsAt 4 pp (arrInt perm) n ⋆ (CellsAt 8 pf (words wf) M ⋆
        (CellsAt 8 pm (words wm) M ⋆ (nautilR.At b ⋆ Q))))) := by
  unfold Fr Body TA Args; ac_rfl

theorem ta_f (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (pp pf pm : BitVec 64)
    (perm : Array Nat) (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int)
    (Q : Mem 64 → Prop) :
    Fr r vs ra (TA pp pf pm perm n M wf wm b wv Q) = (CellsAt 8 pf (words wf) M ⋆
      Fr r vs ra (CellsAt 4 pp (arrInt perm) n ⋆ (CellsAt 8 pm (words wm) M ⋆
        (nautilR.At b ⋆ (CellsAt 4 (wpA b) wv n ⋆ Q))))) := by
  unfold Fr Body TA Args; ac_rfl

theorem ta_m (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (pp pf pm : BitVec 64)
    (perm : Array Nat) (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int)
    (Q : Mem 64 → Prop) :
    Fr r vs ra (TA pp pf pm perm n M wf wm b wv Q) = (CellsAt 8 pm (words wm) M ⋆
      Fr r vs ra (CellsAt 4 pp (arrInt perm) n ⋆ (CellsAt 8 pf (words wf) M ⋆
        (nautilR.At b ⋆ (CellsAt 4 (wpA b) wv n ⋆ Q))))) := by
  unfold Fr Body TA Args; ac_rfl

/-- `workperm` holding `seen` as 0/1. -/
def seenI (seen : Array Bool) (k : Nat) : Int := if seen[k]! then 1 else 0

theorem seenI_set {seen : Array Bool} {l : Nat} (hl : l < seen.size) :
    seenI (seen.set! l true) = upd (seenI seen) l 1 := by
  funext k
  simp only [seenI, upd]
  by_cases h : k = l
  · subst h; simp [hl]
  · rw [if_neg h, Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)]

theorem seenI_replicate (n : Nat) : seenI (Array.replicate n false) = fun _ => 0 := by
  funext k
  simp only [seenI]
  by_cases h : k < n <;> simp [h]

/-- A hypothesis kept out of `sym`'s sight. -/
def Hide (p : Prop) : Prop := p
theorem Hide.mk {p : Prop} (h : p) : Hide p := h
theorem Hide.out {p : Prop} (h : Hide p) : p := h

/-- In the main loop, at vertex `i` (`rax = i`, `rdi = workperm`). -/
structure LS (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat) (n M : Nat)
    (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (i : Nat) (s : MachineData) : Prop where
  ts : TS t ra pp pf pm perm n M wf wm b wv Q vs s
  rdi : s.regs.rdi.toBitVec = wpA b
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 i

theorem perm_val (perm : Array Nat) (c : Nat) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt perm c))) = BitVec.ofNat 32 perm[c]! := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]

/-- The address of `or %rdx,(base,%rcx,1)` with `rcx = 8 i`. -/
theorem or_addr {b p : BitVec 64} (hb : b = p) (i : Nat) :
    b + BitVec.ofNat 64 (8 * i) * BitVec.ofInt 64 ((1 : Nat) : Int) = cellAddr 8 p i := by
  subst hb; rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one, cellAddr]

/-- The `or` of a loaded set word. -/
theorem or_val (ws : Nat → BitVec 64) (i : Nat) (x : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (words ws i))) ||| x = ws i ||| x := by
  rw [words, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem idx_cell (p : BitVec 64) (k c : Nat) :
    p + BitVec.ofNat 64 c * BitVec.ofInt 64 ((k : Nat) : Int) = cellAddr k p c := by
  rw [cellAddr, BitVec.ofInt_natCast, ← BitVec.ofNat_mul, Nat.mul_comm]

section
attribute [local instance] chunk041_layout

set_option maxHeartbeats 4000000 in
/-- `movslq %ecx, %rcx; shl $3, %rcx; or %rdx, (%r12,%rcx); or %rdx, (%rbp,%rcx); cmp %rax, %r13;
jne L407350`: `ADDELEMENT` of a fixed point `i` to both sets. -/
theorem fix2_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (i : Nat) (s : MachineData) (hts : TS t ra pp pf pm perm n M wf wm b wv Q vs s)
    (hrdi : s.regs.rdi.toBitVec = wpA b) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1))
    (hrcx : s.regs.rcx.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 (i / 64)))
    (hrdx : s.regs.rdx.toBitVec = bitAt (i % 64))
    (hi : i < n) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31) {P : MachineState → Prop}
    (hK : ∀ s', LS t ra pp pf pm perm n M (addW wf i) (addW wm i) b wv Q vs (i + 1) s' →
      Eventually (step1 chunk041.toExecutable) P
        ⟨s', chunk041.toExecutable.addrOf (if i + 1 < n then 70 else 87)⟩) :
    Eventually (step1 chunk041.toExecutable) P ⟨s, chunk041.toExecutable.addrOf 81⟩ := by
  replace hK := Hide.mk hK
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [ofNat32_toNat, hrcx, setWidth_setWidth32,
    signExtend_ofNat32' (show i / 64 < 2 ^ 31 by omega)]
  simp only [show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
    show (3 : Nat) < 64 from by decide, Bool.false_eq_true, ↓reduceIte]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [Kraken.Effects.All]
  intro _ _
  have hw : BitVec.ofNat 64 (i / 64) <<< 3 = BitVec.ofNat 64 (8 * (i / 64)) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  simp only [hw]
  have hvM : i / 64 < M := by omega
  have hf := hts.mem
  rw [ta_f] at hf
  obtain ⟨Ff, hFf⟩ := CellsAt.load hf hvM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hFf ?_
    kaddr
    exact (or_addr hts.r12 _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq' hFf ?_
    kaddr
    exact (or_addr hts.r12 _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [or_addr hts.r12, or_val, hrdx]
  have hm1 := CellsAt.addW hf hvM
  rw [← ta_f, ta_m] at hm1
  have hab1 := hts.inv.2.store hFf (Int.toBytes_length _ _) (wf (i / 64) ||| bitAt (i % 64)).toInt
  generalize Mem.storeInt s.dmem (cellAddr 8 pf (i / 64)) 8 (wf (i / 64) ||| bitAt (i % 64)).toInt = dm1 at hm1 hab1 ⊢
  obtain ⟨Fm, hFm⟩ := CellsAt.load hm1 hvM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hFm ?_
    kaddr
    exact (or_addr hts.rbp _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq' hFm ?_
    kaddr
    exact (or_addr hts.rbp _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [or_addr hts.rbp, or_val, hrdx]
  have hm2 := CellsAt.addW hm1 hvM
  rw [← ta_m] at hm2
  have hab2 := hab1.store hFm (Int.toBytes_length _ _) (wm (i / 64) ||| bitAt (i % 64)).toInt
  generalize Mem.storeInt dm1 (cellAddr 8 pm (i / 64)) 8 (wm (i / 64) ||| bitAt (i % 64)).toInt = dm2 at hm2 hab2 ⊢
  sym => kstep 2; tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 64 n - BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hts.r13, hrax]
  clear_value vc; subst hvc
  have hz : (BitVec.ofNat 64 n - BitVec.ofNat 64 (i + 1) == BitVec.zero 64) = decide (n = i + 1) := by
    by_cases h : n = i + 1
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro he; have := congrArg BitVec.toNat he
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)] at this; omega
  simp only [hz]
  have hl' : LS t ra pp pf pm perm n M (addW wf i) (addW wm i) b wv Q vs (i + 1)
      { s with regs := { s.regs with rcx := { toBitVec := BitVec.ofNat 64 (8 * (i / 64)) } },
               status := ‹_›, dmem := dm2 } :=
    ⟨⟨hts.rsp, hts.df, ⟨hts.inv.1, hab2⟩, hm2, hts.rbx, hts.rbp, hts.r12, hts.r13⟩, hrdi, hrax⟩
  by_cases hend : n = i + 1
  · simp only [hend, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simpa [show ¬ i + 1 < n by omega] using hK.out _ hl'
  · simp only [hend, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    simpa [show i + 1 < n by omega] using hK.out _ hl'


end

section Bit
attribute [local instance] chunk041_layout
use_load_rom

set_option maxHeartbeats 4000000 in
/-- `L40735f` (a fixed point `i`): `ADDELEMENT(fix, i); ADDELEMENT(mcr, i)`, `++i`, and the loop
test. -/
theorem fix_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (i : Nat) (s : MachineData) (hl : LS t ra pp pf pm perm n M wf wm b wv Q vs i s)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hi : i < n) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31) {P : MachineState → Prop}
    (hK : ∀ s', LS t ra pp pf pm perm n M (addW wf i) (addW wm i) b wv Q vs (i + 1) s' →
      Eventually (step1 chunk041.toExecutable) P
        ⟨s', chunk041.toExecutable.addrOf (if i + 1 < n then 70 else 87)⟩) :
    Eventually (step1 chunk041.toExecutable) P ⟨s, chunk041.toExecutable.addrOf 76⟩ := by
  replace hK := Hide.mk hK
  sym =>
  kstep 4
  tactic =>
  rename_i va _ vd _ cnt
  have hva : va = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hl.rax]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hvd : vd = BitVec.ofNat 32 (i % 64) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat32_toNat, hrdx]
    exact and63_ofNat32 i
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value va vd cnt; subst hva hvd hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((6 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32, ofNat32_toNat, hrdx,
    sar6_ofNat32 (show i < 2 ^ 31 by omega), setW_ofNat32' (show i % 64 < 2 ^ 32 by omega)]
  have hj : i % 64 < 64 := Nat.mod_lt _ (by omega)
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv]
    rw [nautilBit_addr hj]
    exact loadInt_none (by decide) (hl.ts.inv.2 (8 * (i % 64)) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv]
    rw [nautilBit_addr hj, hl.ts.inv.1]
    exact sparse_nautilBit _ hj
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  refine fix2_spec t ra pp pf pm perm n M wf wm b wv Q vs i _ ?_ ?_ ?_ ?_ ?_ hi hn hnM hM hK.out
  · exact ⟨hl.ts.rsp, hl.ts.df, hl.ts.inv, hl.ts.mem, hl.ts.rbx, hl.ts.rbp, hl.ts.r12, hl.ts.r13⟩
  · exact hl.rdi
  all_goals rfl

end Bit

end Fmperm
end Track4.Sp.Fn


open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn
open Track4.Sparse Track4.Dense Track4.Sp.NautyState
namespace Fmperm

theorem seen_val (S : Array Bool) (i : Nat) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (seenI S i))) = if S[i]! then 1#32 else 0#32 := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, seenI]
  split <;> rfl

/-- In the cycle walk from `i0`: `workperm` holds `S`, `edx` the vertex `c` to mark next. -/
structure WS (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat) (n M : Nat)
    (wf wm : Nat → BitVec 64) (b : NautilF → Int) (S : Array Bool) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (i0 c : Nat) (s : MachineData) : Prop where
  ts : TS t ra pp pf pm perm n M wf wm b (seenI S) Q vs s
  rdi : s.regs.rdi.toBitVec = wpA b
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 i0
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 i0
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 i0
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c

section
attribute [local instance] chunk041_layout

set_option maxHeartbeats 4000000 in
/-- `L407347: add $1, %rax; cmp %rax, %r13; je L407385`: the next vertex. -/
theorem inc_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (i : Nat) (s : MachineData) (hts : TS t ra pp pf pm perm n M wf wm b wv Q vs s)
    (hrdi : s.regs.rdi.toBitVec = wpA b) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hi : i < n) (hn : n < 2 ^ 31) {P : MachineState → Prop}
    (hK : ∀ s', LS t ra pp pf pm perm n M wf wm b wv Q vs (i + 1) s' →
      Eventually (step1 chunk041.toExecutable) P
        ⟨s', chunk041.toExecutable.addrOf (if i + 1 < n then 70 else 87)⟩) :
    Eventually (step1 chunk041.toExecutable) P ⟨s, chunk041.toExecutable.addrOf 66⟩ := by
  replace hK := Hide.mk hK
  sym => kstep 2; tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrax]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value va; subst hva
  sym => kstep 2; tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 64 n - BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hts.r13]
  clear_value vc; subst hvc
  have hz : (BitVec.ofNat 64 n - BitVec.ofNat 64 (i + 1) == BitVec.zero 64) = decide (n = i + 1) := by
    by_cases h : n = i + 1
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro he; have := congrArg BitVec.toNat he
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)] at this; omega
  simp only [hz]
  have hl' : LS t ra pp pf pm perm n M wf wm b wv Q vs (i + 1)
      { s with regs := { s.regs with rax := { toBitVec := BitVec.ofNat 64 (i + 1) } },
               status := ‹_› } :=
    ⟨⟨hts.rsp, hts.df, hts.inv, hts.mem, hts.rbx, hts.rbp, hts.r12, hts.r13⟩, hrdi, rfl⟩
  by_cases hend : n = i + 1
  · simp only [hend, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simpa [show ¬ i + 1 < n by omega] using hK.out _ hl'
  · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simpa [show i + 1 < n by omega] using hK.out _ hl'

end

section
attribute [local instance] chunk041_layout

set_option maxHeartbeats 4000000 in
/-- `L4073a0: movslq %edx, %rcx; mov (%rbx,%rcx,4), %edx; movl $1, (%rdi,%rcx,4); cmp %edx, %esi;
jne L4073a0`: mark `c`, move to `perm[c]`. -/
theorem walk_step (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (S : Array Bool) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (i0 c : Nat) (s : MachineData)
    (hw : WS t ra pp pf pm perm n M wf wm b S Q vs i0 c s) (hc : c < n) (hS : S.size = n)
    (hi0 : i0 < n) (hn : n < 2 ^ 31) (hsm : ∀ x < n, perm[x]! < n) {P : MachineState → Prop}
    (hK : ∀ s', WS t ra pp pf pm perm n M wf wm b (S.set! c true) Q vs i0 perm[c]! s' →
      Eventually (step1 chunk041.toExecutable) P
        ⟨s', chunk041.toExecutable.addrOf (if perm[c]! = i0 then 106 else 100)⟩) :
    Eventually (step1 chunk041.toExecutable) P ⟨s, chunk041.toExecutable.addrOf 100⟩ := by
  replace hK := Hide.mk hK
  obtain ⟨Fp, hp⟩ := CellsAt.load (by rw [← ta_perm]; exact hw.ts.mem) hc
  have hrcx : BitVec.signExtend 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) = BitVec.ofNat 64 c := by
    rw [hw.rdx, signExtend_ofNat32' (by omega)]
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq' hp ?_
    kaddr
    simp only [ofNat32_toNat, hrcx, hw.ts.rbx, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [perm_val, ofNat32_toNat, hrcx]
  have hwq := hw.ts.mem
  rw [ta_wp] at hwq
  obtain ⟨Fq, hq⟩ := CellsAt.load hwq hc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hq ?_
    kaddr
    simp only [hw.rdi, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  simp only [hw.rdi, idx_cell]
  have hm1 := CellsAt.store hwq hc 1
  rw [← seenI_set (by omega), ← ta_wp] at hm1
  have hab1 := hw.ts.inv.2.store hq (Int.toBytes_length _ _) 1
  generalize Mem.storeInt s.dmem (cellAddr 4 (wpA b) c) 4 1 = dm1 at hm1 hab1 ⊢
  sym => kstep 2; tactic =>
  rename_i vc _
  have hpc := hsm c hc
  have hvc : vc = BitVec.ofNat 32 i0 - BitVec.ofNat 32 perm[c]! := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat32_toNat, hw.rsi, setWidth_setWidth32]
  clear_value vc; subst hvc
  have hz : (BitVec.ofNat 32 i0 - BitVec.ofNat 32 perm[c]! == BitVec.zero 32) =
      decide (perm[c]! = i0) := by
    by_cases h : perm[c]! = i0
    · rw [h]; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro he; have := congrArg BitVec.toNat he
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show i0 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show perm[c]! < 2 ^ 32 by omega)] at this; omega
  simp only [hz]
  have hw' : WS t ra pp pf pm perm n M wf wm b (S.set! c true) Q vs i0 perm[c]!
      { s with regs := { s.regs with rcx := { toBitVec := BitVec.ofNat 64 c }, rdx := { toBitVec := BitVec.setWidth 64 (BitVec.ofNat 32 perm[c]!) } },
               status := ‹_›, dmem := dm1 } :=
    ⟨⟨hw.ts.rsp, hw.ts.df, ⟨hw.ts.inv.1, hab1⟩, hm1, hw.ts.rbx, hw.ts.rbp, hw.ts.r12, hw.ts.r13⟩,
      hw.rdi, hw.rax, hw.rsi, hw.r8, setWidth_setWidth32 _⟩
  by_cases hend : perm[c]! = i0
  · simp only [hend, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simpa [hend] using hK.out _ hw'
  · simp only [hend, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    simpa [hend] using hK.out _ hw'

end

section
attribute [local instance] chunk041_layout
open NautyVerified.Spec (mark iter iter_lt)

/-- The cycle walk from `i0`, with `c = perm^(j+1) i0` next and `r` the cycle's length: it ends at
`L4073b5` with `workperm` holding `Rf = mark …`. -/
theorem walk_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (i0 r : Nat) (Rf : Array Bool) (hr : iter (fun x => perm[x]!) r i0 = i0)
    (hi0 : i0 < n) (hn : n < 2 ^ 31) (hsm : ∀ x < n, perm[x]! < n) {P : MachineState → Prop}
    (hK : ∀ s', WS t ra pp pf pm perm n M wf wm b Rf Q vs i0 i0 s' →
      Eventually (step1 chunk041.toExecutable) P ⟨s', chunk041.toExecutable.addrOf 106⟩) :
    ∀ k j (S : Array Bool) (F : List Nat) s, r - (j + 1) = k → j + 1 < r → r - (j + 1) ≤ F.length →
      mark perm i0 F S (iter (fun x => perm[x]!) (j + 1) i0) = Rf → S.size = n →
      WS t ra pp pf pm perm n M wf wm b S Q vs i0 (iter (fun x => perm[x]!) (j + 1) i0) s →
      Eventually (step1 chunk041.toExecutable) P ⟨s, chunk041.toExecutable.addrOf 100⟩ := by
  intro k
  induction k with
  | zero => intro j S F s hk hj; omega
  | succ k ih =>
    intro j S F s hk hj hF hmark hS hw
    have hc : iter (fun x => perm[x]!) (j + 1) i0 < n := iter_lt hsm (j + 1) i0 hi0
    obtain ⟨f0, F', rfl⟩ : ∃ f0 F', F = f0 :: F' := by
      cases F with
      | nil => simp at hF; omega
      | cons f0 F' => exact ⟨f0, F', rfl⟩
    refine walk_step t ra pp pf pm perm n M wf wm b S Q vs i0 _ s hw hc hS hi0 hn hsm fun s' hw' => ?_
    have hstep : iter (fun x => perm[x]!) (j + 2) i0 = perm[iter (fun x => perm[x]!) (j + 1) i0]! := rfl
    by_cases hback : perm[iter (fun x => perm[x]!) (j + 1) i0]! = i0
    · rw [if_pos hback]
      rw [mark, hback, beq_self_eq_true, if_pos rfl] at hmark
      subst hmark
      rw [hback] at hw'
      exact hK s' hw'
    · rw [if_neg hback]
      rw [mark, if_neg (by simpa using hback)] at hmark
      have hj2 : j + 2 < r := by
        rcases Nat.lt_or_ge (j + 2) r with h1 | h1
        · exact h1
        · have : j + 2 = r := by omega
          exact absurd (hstep ▸ this ▸ hr) hback
      refine ih (j + 1) (S.set! (iter (fun x => perm[x]!) (j + 1) i0) true) F' s' (by omega) hj2 (by simp at hF; omega) ?_
        (by rw [Array.size_set!, hS]) (by rw [← hstep] at hw'; exact hw')
      rw [← hstep] at hmark; exact hmark

end

section
attribute [local instance] chunk041_layout

set_option maxHeartbeats 4000000 in
/-- `movslq %edx, %rdx; or %rcx, (%rbp,%rdx,8); jmp L407347`: `ADDELEMENT(mcr, i)`, then the next
vertex. -/
theorem mcr2_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (i : Nat) (s : MachineData) (hts : TS t ra pp pf pm perm n M wf wm b wv Q vs s)
    (hrdi : s.regs.rdi.toBitVec = wpA b) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 (i / 64)))
    (hrcx : s.regs.rcx.toBitVec = bitAt (i % 64))
    (hi : i < n) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31) {P : MachineState → Prop}
    (hK : ∀ s', LS t ra pp pf pm perm n M wf (addW wm i) b wv Q vs (i + 1) s' →
      Eventually (step1 chunk041.toExecutable) P
        ⟨s', chunk041.toExecutable.addrOf (if i + 1 < n then 70 else 87)⟩) :
    Eventually (step1 chunk041.toExecutable) P ⟨s, chunk041.toExecutable.addrOf 110⟩ := by
  replace hK := Hide.mk hK
  have hvM : i / 64 < M := by omega
  have hm := hts.mem
  rw [ta_m] at hm
  obtain ⟨Fm, hFm⟩ := CellsAt.load hm hvM
  sym =>
  kstep 1
  tactic =>
  simp only [ofNat32_toNat, hrdx, setWidth_setWidth32,
    signExtend_ofNat32' (show i / 64 < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hFm ?_
    kaddr
    simp only [hts.rbp, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq' hFm ?_
    kaddr
    simp only [hts.rbp, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  simp only [hts.rbp, idx_cell, or_val, hrcx]
  have hm2 := CellsAt.addW hm hvM
  rw [← ta_m] at hm2
  have hab2 := hts.inv.2.store hFm (Int.toBytes_length _ _) (wm (i / 64) ||| bitAt (i % 64)).toInt
  generalize Mem.storeInt s.dmem (cellAddr 8 pm (i / 64)) 8 (wm (i / 64) ||| bitAt (i % 64)).toInt = dm2 at hm2 hab2 ⊢
  sym => kstep 1; tactic =>
  refine inc_spec t ra pp pf pm perm n M wf (addW wm i) b wv Q vs i _ ?_ ?_ ?_ hi hn hK.out
  · exact ⟨hts.rsp, hts.df, ⟨hts.inv.1, hab2⟩, hm2, hts.rbx, hts.rbp, hts.r12, hts.r13⟩
  · exact hrdi
  · exact hrax

end

section Bit2
attribute [local instance] chunk041_layout
use_load_rom

set_option maxHeartbeats 4000000 in
/-- `L4073b5: mov %r8d, %edx; and $63, %r8d; sar $6, %edx; mov bit(,%r8,8), %rcx`, then
`mcr2_spec`. -/
theorem mcr1_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (S : Array Bool) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (i : Nat) (s : MachineData) (hw : WS t ra pp pf pm perm n M wf wm b S Q vs i i s)
    (hi : i < n) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31) {P : MachineState → Prop}
    (hK : ∀ s', LS t ra pp pf pm perm n M wf (addW wm i) b (seenI S) Q vs (i + 1) s' →
      Eventually (step1 chunk041.toExecutable) P
        ⟨s', chunk041.toExecutable.addrOf (if i + 1 < n then 70 else 87)⟩) :
    Eventually (step1 chunk041.toExecutable) P ⟨s, chunk041.toExecutable.addrOf 106⟩ := by
  replace hK := Hide.mk hK
  sym =>
  kstep 3
  tactic =>
  rename_i vd _ cnt
  have hvd : vd = BitVec.ofNat 32 (i % 64) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat32_toNat, hw.r8]
    exact and63_ofNat32 i
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value vd cnt; subst hvd hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((6 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32, ofNat32_toNat, hw.r8,
    sar6_ofNat32 (show i < 2 ^ 31 by omega), setW_ofNat32' (show i % 64 < 2 ^ 32 by omega)]
  have hj : i % 64 < 64 := Nat.mod_lt _ (by omega)
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv]
    rw [nautilBit_addr hj]
    exact loadInt_none (by decide) (hw.ts.inv.2 (8 * (i % 64)) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv]
    rw [nautilBit_addr hj, hw.ts.inv.1]
    exact sparse_nautilBit _ hj
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  refine mcr2_spec t ra pp pf pm perm n M wf wm b (seenI S) Q vs i _ ?_ ?_ ?_ ?_ ?_ hi hn hnM hM
    hK.out
  · exact ⟨hw.ts.rsp, hw.ts.df, hw.ts.inv, hw.ts.mem, hw.ts.rbx, hw.ts.rbp, hw.ts.r12, hw.ts.r13⟩
  · exact hw.rdi
  · exact hw.rax
  all_goals rfl

end Bit2

section
attribute [local instance] chunk041_layout
open NautyVerified.Spec (mark iter iter_lt permStep cycle_return)

set_option maxHeartbeats 4000000 in
/-- `L407340` (`perm[i] ≠ i`): `if (workperm[i] == 0)` the cycle of `i` (marked in `workperm`,
`ADDELEMENT(mcr, i)`), then the next vertex. -/
theorem nf_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (i : Nat) (st : Hex.GraphIso.Nauty.VSet n × Hex.GraphIso.Nauty.VSet n × Array Bool)
    (s : MachineData) (hts : TS t ra pp pf pm perm n M wf wm b (seenI st.2.2) Q vs s)
    (hrdi : s.regs.rdi.toBitVec = wpA b) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 perm[i]!)
    (hne : perm[i]! ≠ i) (hS : st.2.2.size = n) (hwm : SetRep wm M st.2.1)
    (hi : i < n) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31)
    (hsm : ∀ x < n, perm[x]! < n) (hinj : ∀ x y, x < n → y < n → perm[x]! = perm[y]! → x = y)
    {P : MachineState → Prop}
    (hK : ∀ s' wm', LS t ra pp pf pm perm n M wf wm' b (seenI (permStep perm st i).2.2) Q vs (i + 1) s' →
      SetRep wm' M (permStep perm st i).2.1 →
      Eventually (step1 chunk041.toExecutable) P
        ⟨s', chunk041.toExecutable.addrOf (if i + 1 < n then 70 else 87)⟩) :
    Eventually (step1 chunk041.toExecutable) P ⟨s, chunk041.toExecutable.addrOf 62⟩ := by
  replace hK := Hide.mk hK
  have hwq := hts.mem
  rw [ta_wp] at hwq
  obtain ⟨Fq, hq⟩ := CellsAt.load hwq hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hq ?_
    kaddr
    simp only [hrdi, hrax, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [seen_val]
  have hst : permStep perm st i = if ¬ st.2.2[i]! then
      (st.1, st.2.1.insert i, mark perm i (List.range n) st.2.2 i) else st := by
    simp only [permStep, show (perm[i]! == i) = false from by simpa using hne, Bool.false_eq_true,
      ↓reduceIte]
  by_cases hseen : st.2.2[i]! = true
  · simp only [hseen, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i vt _
    have hvt : vt = 1#32 := by simp (config := { zetaDelta := true })
    clear_value vt; subst hvt
    sym => kstep 1; tactic =>
    simp only [show (1#32 == BitVec.zero 32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine inc_spec t ra pp pf pm perm n M wf wm b (seenI st.2.2) Q vs i _ ?_ ?_ ?_ hi hn
      fun s' hl' => ?_
    · exact ⟨hts.rsp, hts.df, hts.inv, hts.mem, hts.rbx, hts.rbp, hts.r12, hts.r13⟩
    · exact hrdi
    · exact hrax
    · have e : permStep perm st i = st := by rw [hst, if_neg (by simpa using hseen)]
      exact hK.out s' wm (by rw [e]; exact hl') (by rw [e]; exact hwm)
  · simp only [hseen, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i vt _
    have hvt : vt = 0#32 := by simp (config := { zetaDelta := true })
    clear_value vt; subst hvt
    sym => kstep 1; tactic =>
    simp only [show (0#32 == BitVec.zero 32) = true from rfl, ↓reduceIte]
    sym =>
    kstep 2
    case h_mem => tactic =>
      refine sep_at_eq' hq ?_
      kaddr
      simp only [hrdi, hrax, idx_cell]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    kaddr
    simp only [hrdi, hrax, idx_cell]
    have hm1 := CellsAt.store hwq hi 1
    rw [← seenI_set (by omega), ← ta_wp] at hm1
    have hab1 := hts.inv.2.store hq (Int.toBytes_length _ _) 1
    generalize Mem.storeInt s.dmem (cellAddr 4 (wpA b) i) 4 1 = dm1 at hm1 hab1 ⊢
    sym => kstep 1; tactic =>
    obtain ⟨r, hr1, hrn, hret⟩ := cycle_return (p := fun x => perm[x]!) hsm hinj hi
    obtain ⟨f0, F', hF'⟩ : ∃ f0 F', List.range n = f0 :: F' := by
      cases h : List.range n with
      | nil => simp at h; omega
      | cons f0 F' => exact ⟨f0, F', rfl⟩
    have hF'l : F'.length = n - 1 := by
      have := congrArg List.length hF'; simp at this; omega
    have h1r : 0 + 1 < r := by
      rcases Nat.lt_or_ge 1 r with h | h
      · exact h
      · have h1 : r = 1 := by omega
        subst h1; exact absurd hret hne
    have hmark : mark perm i F' (st.2.2.set! i true) (iter (fun x => perm[x]!) (0 + 1) i) =
        mark perm i (List.range n) st.2.2 i := by
      rw [hF', mark, if_neg (by simpa using hne)]; rfl
    refine walk_spec t ra pp pf pm perm n M wf wm b Q vs i r _ hret hi hn hsm (fun s' hw' => ?_)
      (r - 1) 0 (st.2.2.set! i true) F' _ (by omega) h1r (by omega) hmark
      (by rw [Array.size_set!, hS]) ?_
    · refine mcr1_spec t ra pp pf pm perm n M wf wm b _ Q vs i s' hw' hi hn hnM hM fun s'' hl'' => ?_
      have e : permStep perm st i = (st.1, st.2.1.insert i, mark perm i (List.range n) st.2.2 i) := by
        rw [hst, if_pos (by simpa using hseen)]
      exact hK.out s'' (addW wm i) (by rw [e]; exact hl'') (by rw [e]; exact setRep_addW hwm hi)
    · exact ⟨⟨hts.rsp, hts.df, ⟨hts.inv.1, hab1⟩, hm1, hts.rbx, hts.rbp, hts.r12, hts.r13⟩, hrdi, hrax,
        hrsi, hr8, hrdx⟩

end

section
attribute [local instance] chunk041_layout

set_option maxHeartbeats 4000000 in
/-- `L407350`: vertex `i` of the main loop, one `permStep`. -/
theorem head_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (i : Nat) (st : Hex.GraphIso.Nauty.VSet n × Hex.GraphIso.Nauty.VSet n × Array Bool)
    (s : MachineData) (hl : LS t ra pp pf pm perm n M wf wm b (seenI st.2.2) Q vs i s)
    (hwf : SetRep wf M st.1) (hwm : SetRep wm M st.2.1) (hS : st.2.2.size = n)
    (hi : i < n) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31)
    (hsm : ∀ x < n, perm[x]! < n) (hinj : ∀ x y, x < n → y < n → perm[x]! = perm[y]! → x = y)
    {P : MachineState → Prop}
    (hK : ∀ s' wf' wm', LS t ra pp pf pm perm n M wf' wm' b (seenI (NautyVerified.Spec.permStep perm st i).2.2) Q vs (i + 1) s' →
      SetRep wf' M (NautyVerified.Spec.permStep perm st i).1 →
      SetRep wm' M (NautyVerified.Spec.permStep perm st i).2.1 →
      Eventually (step1 chunk041.toExecutable) P
        ⟨s', chunk041.toExecutable.addrOf (if i + 1 < n then 70 else 87)⟩) :
    Eventually (step1 chunk041.toExecutable) P ⟨s, chunk041.toExecutable.addrOf 70⟩ := by
  replace hK := Hide.mk hK
  have hpi := hsm i hi
  obtain ⟨Fp, hp⟩ := CellsAt.load (by rw [← ta_perm]; exact hl.ts.mem) hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hp ?_
    kaddr
    rw [hl.ts.rbx, hl.rax, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [perm_val]
  sym => kstep 4; tactic =>
  rename_i v _
  have hax : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 i := by
    rw [ofNat32_toNat, hl.rax]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hv : v = BitVec.ofNat 32 perm[i]! - BitVec.ofNat 32 i := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat32_toNat, setWidth_setWidth32]
    rw [← ofNat32_toNat, hax]
  clear_value v; subst hv
  have hz : (BitVec.ofNat 32 perm[i]! - BitVec.ofNat 32 i == BitVec.zero 32) =
      decide (perm[i]! = i) := by
    by_cases h : perm[i]! = i
    · rw [h]; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro he; have := congrArg BitVec.toNat he
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show perm[i]! < 2 ^ 32 by omega)] at this; omega
  simp only [hz, hax]
  by_cases hfix : perm[i]! = i
  · simp only [hfix, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have e : NautyVerified.Spec.permStep perm st i = (st.1.insert i, st.2.1.insert i, st.2.2) := by
      simp only [NautyVerified.Spec.permStep, hfix, beq_self_eq_true, ↓reduceIte]
    refine fix_spec t ra pp pf pm perm n M wf wm b (seenI st.2.2) Q vs i _ ?_ ?_ hi hn hnM hM fun s' hl' => ?_
    · exact ⟨⟨hl.ts.rsp, hl.ts.df, hl.ts.inv, hl.ts.mem, hl.ts.rbx, hl.ts.rbp, hl.ts.r12, hl.ts.r13⟩,
        hl.rdi, hl.rax⟩
    · exact setWidth_setWidth32 _
    · exact hK.out s' _ _ (by rw [e]; exact hl') (by rw [e]; exact setRep_addW hwf hi)
        (by rw [e]; exact setRep_addW hwm hi)
  · simp only [hfix, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine nf_spec t ra pp pf pm perm n M wf wm b Q vs i st _ ?_ ?_ ?_ ?_ ?_ ?_ hfix hS hwm hi hn hnM hM
      hsm hinj fun s' wm' hl' hwm' => ?_
    · exact ⟨hl.ts.rsp, hl.ts.df, hl.ts.inv, hl.ts.mem, hl.ts.rbx, hl.ts.rbp, hl.ts.r12, hl.ts.r13⟩
    · exact hl.rdi
    · exact hl.rax
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 i)).setWidth 32 = _
      rw [setWidth_setWidth32]
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 i)).setWidth 32 = _
      rw [setWidth_setWidth32]
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 perm[i]!)).setWidth 32 = _
      rw [setWidth_setWidth32]
    · have e : (NautyVerified.Spec.permStep perm st i).1 = st.1 := by
        simp only [NautyVerified.Spec.permStep, show (perm[i]! == i) = false from by simpa using hfix,
          Bool.false_eq_true, ↓reduceIte]
        split <;> rfl
      exact hK.out s' wf wm' hl' (by rw [e]; exact hwf) hwm'

end

/-- The state of HexGraphIso's `fmperm` loop after vertices `0 .. i-1`. -/
def fst (perm : Array Nat) (n i : Nat) :
    Hex.GraphIso.Nauty.VSet n × Hex.GraphIso.Nauty.VSet n × Array Bool :=
  (List.range i).foldl (NautyVerified.Spec.permStep perm)
    (Hex.GraphIso.Nauty.VSet.empty, Hex.GraphIso.Nauty.VSet.empty, Array.replicate n false)

theorem fst_succ (perm : Array Nat) (n i : Nat) :
    fst perm n (i + 1) = NautyVerified.Spec.permStep perm (fst perm n i) i := by
  simp only [fst, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem fst_size (perm : Array Nat) (n : Nat) : ∀ i, (fst perm n i).2.2.size = n
  | 0 => by simp [fst]
  | i + 1 => by
    rw [fst_succ]
    have ih := fst_size perm n i
    simp only [NautyVerified.Spec.permStep]
    split
    · exact ih
    · split
      · rw [NautyVerified.Spec.mark_size]; exact ih
      · exact ih

section
attribute [local instance] chunk041_layout

/-- The main loop from vertex `i`, then the exit. -/
theorem loop_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (b : NautilF → Int) (Q : Mem 64 → Prop) (vs : Nat → Int) (hsl : SavedOk t vs)
    (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31)
    (hsm : ∀ x < n, perm[x]! < n) (hinj : ∀ x y, x < n → y < n → perm[x]! = perm[y]! → x = y) :
    ∀ k i s (wf wm : Nat → BitVec 64), n - i = k → i ≤ n →
      LS t ra pp pf pm perm n M wf wm b (seenI (fst perm n i).2.2) Q vs i s →
      SetRep wf M (fst perm n i).1 → SetRep wm M (fst perm n i).2.1 →
      Eventually (step1 chunk041.toExecutable)
        (FDone t ra pp pf pm perm n M b Q (fst perm n n).1 (fst perm n n).2.1)
        ⟨s, chunk041.toExecutable.addrOf (if i < n then 70 else 87)⟩ := by
  intro k
  induction k with
  | zero =>
    intro i s wf wm hk hin hl hwf hwm
    have hi : i = n := by omega
    subst hi
    rw [if_neg (Nat.lt_irrefl _)]
    exact exit_spec t ra pp pf pm perm i M wf wm b _ Q vs hsl _ _ hwf hwm s hl.ts
  | succ k ih =>
    intro i s wf wm hk hin hl hwf hwm
    have hi : i < n := by omega
    rw [if_pos hi]
    refine head_spec t ra pp pf pm perm n M wf wm b Q vs i (fst perm n i) s hl hwf hwm
      (fst_size perm n i) hi hn hnM hM hsm hinj fun s' wf' wm' hl' hwf' hwm' => ?_
    rw [← fst_succ] at hl' hwf' hwm'
    exact ih (i + 1) s' wf' wm' (by omega) hi hl' hwf' hwm'

end

end Fmperm
end Track4.Sp.Fn


open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn
open Track4.Sparse Track4.Dense Track4.Sp.NautyState
namespace Fmperm

section
attribute [local instance] chunk041_layout

/-- From `L407326` with both sets and `workperm` cleared: the main loop from `i = 0`, then the
exit. -/
theorem from55_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (b : NautilF → Int) (Q : Mem 64 → Prop) (vs : Nat → Int) (hsl : SavedOk t vs)
    (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31)
    (hsm : ∀ x < n, perm[x]! < n) (hinj : ∀ x y, x < n → y < n → perm[x]! = perm[y]! → x = y)
    (s : MachineData)
    (hs : TS t ra pp pf pm perm n M (fun _ => 0#64) (fun _ => 0#64) b (fun _ => 0) Q vs s)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n) :
    Eventually (step1 chunk041.toExecutable)
      (FDone t ra pp pf pm perm n M b Q (fst perm n n).1 (fst perm n n).2.1)
      ⟨s, chunk041.toExecutable.addrOf 55⟩ := by
  refine eventually_trans _ _ _ _ (seg55 t ra pp pf pm perm n M _ _ b _ Q vs s hs hr14 hn)
    fun ⟨d, pc⟩ ⟨hpc, hts, hrdi, hrax⟩ => ?_
  simp only at hpc hts hrdi hrax
  subst hpc
  have h0 : seenI (fst perm n 0).2.2 = fun _ => 0 := by
    simp only [fst, List.range_zero, List.foldl_nil]; exact seenI_replicate n
  refine loop_spec t ra pp pf pm perm n M b Q vs hsl hn hnM hM hsm hinj (n - 0) 0 d _ _ rfl
    (Nat.zero_le _) ⟨by rw [h0]; exact hts, hrdi, hrax⟩ ?_ ?_
  · exact NautyVerified.Spec.setRep_empty hnM
  · exact NautyVerified.Spec.setRep_empty hnM

end

set_option maxRecDepth 100000 in
theorem ms1_target :
    (letI := chunk041_layout; chunk041.toExecutable.addrOf 34) + -23011 =
      (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [chunk004_exe]; decide

set_option maxRecDepth 100000 in
theorem ms2_target :
    (letI := chunk041_layout; chunk041.toExecutable.addrOf 42) + -23034 =
      (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [chunk004_exe]; decide

set_option maxRecDepth 100000 in
theorem ms3_target :
    (letI := chunk041_layout; chunk041.toExecutable.addrOf 55) + -23078 =
      (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [chunk004_exe]; decide

theorem eq_f (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (pp pf pm : BitVec 64)
    (perm : Array Nat) (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int)
    (Q : Mem 64 → Prop) :
    (Owned 24 (r - 88) ⋆ Body r vs ra (TA pp pf pm perm n M wf wm b wv Q)) =
      (CellsAt 8 pf (words wf) M ⋆ (Owned 24 (r - 88) ⋆ Body r vs ra (CellsAt 4 pp (arrInt perm) n ⋆
        (CellsAt 8 pm (words wm) M ⋆ (nautilR.At b ⋆ (CellsAt 4 (wpA b) wv n ⋆ Q)))))) := by
  unfold Body TA Args; ac_rfl

theorem eq_m (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (pp pf pm : BitVec 64)
    (perm : Array Nat) (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int)
    (Q : Mem 64 → Prop) :
    (Owned 24 (r - 88) ⋆ Body r vs ra (TA pp pf pm perm n M wf wm b wv Q)) =
      (CellsAt 8 pm (words wm) M ⋆ (Owned 24 (r - 88) ⋆ Body r vs ra (CellsAt 4 pp (arrInt perm) n ⋆
        (CellsAt 8 pf (words wf) M ⋆ (nautilR.At b ⋆ (CellsAt 4 (wpA b) wv n ⋆ Q)))))) := by
  unfold Body TA Args; ac_rfl

theorem eq_w (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (pp pf pm : BitVec 64)
    (perm : Array Nat) (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int)
    (Q : Mem 64 → Prop) :
    (Owned 24 (r - 88) ⋆ Body r vs ra (TA pp pf pm perm n M wf wm b wv Q)) =
      (CellsAt 4 (wpA b) wv n ⋆ (Owned 24 (r - 88) ⋆ Body r vs ra (CellsAt 4 pp (arrInt perm) n ⋆
        (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 pm (words wm) M ⋆ (nautilR.At b ⋆ Q)))))) := by
  unfold Body TA Args; ac_rfl

theorem res0 (x : BitVec 64) (P : Mem 64 → Prop) : (Reserve 0 x ⋆ P) = P := by
  simp only [Reserve, Owned.zero, emp_sep]

/-- A `memset` of `K` cells of `k` bytes, called from the body, in the sparse program. -/
theorem ms_call (k K : Nat) (d : BitVec 64) (cells : Nat → Int) (X : Mem 64 → Prop) (retA : Int64)
    (s : MachineData) {P : MachineState → Prop}
    (hcall : SysV.Call 0 (CellsAt k d cells K ⋆ X) retA s)
    (hrdi : s.regs.rdi.toBitVec = d) (hrsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8)
    (hrdx : s.regs.rdx.toBitVec.toNat = k * K) (hkK : k * K ≤ 2 ^ 64)
    (habs : Absent nautilBit 512 s.dmem)
    (hk : ∀ s', SysV.Ret 0 (CellsAt k d (fun _ => 0) K ⋆ X) retA s s' → s'.rom = s.rom →
      Absent nautilBit 512 s'.dmem → Eventually (step1 sparseProg.toExecutable) P ⟨s', retA⟩) :
    Eventually (step1 sparseProg.toExecutable) P
      ⟨s, (letI := chunk004_WF; chunk004.toExecutable.addrOf 0)⟩ :=
  eventually_trans _ _ _ _ (memset_cells_sparse k K d cells X retA s hcall hrdi hrsi hrdx hkK
      nautilBit 512 habs)
    fun ⟨d', pc⟩ ⟨hpc, hret, _, hrom, hab⟩ => by
      simp only at hpc hret hrom hab
      subst hpc
      exact hk d' hret hrom hab

/-- Back from a `memset`: the body's state again. -/
theorem back_ts {t : MachineData} {ra : Int64} {pp pf pm : BitVec 64} {perm : Array Nat} {n M : Nat}
    {wf wm wf' wm' : Nat → BitVec 64} {b : NautilF → Int} {wv wv' : Nat → Int} {Q : Mem 64 → Prop}
    {vs : Nat → Int} {retA : Int64} {d : BitVec 64} {k : Nat} {c s' : MachineData}
    (htc : TC t ra pp pf pm perm n M wf wm b wv Q vs retA d k c)
    (hrsp : s'.regs.rsp.toBitVec = c.regs.rsp.toBitVec + 8) (hdf : s'.df = false)
    (hsv : SysV.SavedRegs c s') (hrom : s'.rom = c.rom) (hab : Absent nautilBit 512 s'.dmem)
    (hm : s'.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 64) ⋆ (Owned 24 (t.regs.rsp.toBitVec - 88) ⋆
      Body t.regs.rsp.toBitVec vs ra (TA pp pf pm perm n M wf' wm' b wv' Q))) :
    TS t ra pp pf pm perm n M wf' wm' b wv' Q vs s' ∧
      s'.regs.r14.toBitVec = BitVec.ofNat 64 n ∧ s'.regs.r15.toBitVec = BitVec.ofNat 64 (8 * M) := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  refine ⟨⟨?_, hdf, ⟨by rw [hrom]; exact htc.inv.1, hab⟩, ret_fr hm, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hrsp, htc.rsp]; bv_omega
  · rw [hbx]; exact htc.rbx
  · rw [hbp]; exact htc.rbp
  · rw [h12]; exact htc.r12
  · rw [h13]; exact htc.r13
  · rw [h14]; exact htc.r14
  · rw [h15]; exact htc.r15

set_option maxHeartbeats 1000000 in
/-- From `L4072c9` (the `workperm` block in place): the three `memset`s, the main loop and the
exit, in the sparse program. -/
theorem tail_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (wv : Nat → Int) (Q : Mem 64 → Prop)
    (vs : Nat → Int) (hsl : SavedOk t vs) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (s : MachineData) (hs : TS t ra pp pf pm perm n M wf wm b wv Q vs s)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 n) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 M)
    (hM0 : 0 < M) (hM : M < 2 ^ 31) (hpf : pf.toNat + 8 * M < 2 ^ 64)
    (hpm : pm.toNat + 8 * M < 2 ^ 64) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M)
    (hsm : ∀ x < n, perm[x]! < n) (hinj : ∀ x y, x < n → y < n → perm[x]! = perm[y]! → x = y) :
    Eventually (step1 sparseProg.toExecutable)
      (FDone t ra pp pf pm perm n M b Q (fst perm n n).1 (fst perm n n).2.1)
      ⟨s, (letI := chunk041_layout; chunk041.toExecutable.addrOf 25)⟩ := by
  refine eventually_trans _ _ _ _ (chunk041_eventually'
    (ms1_seg t ra pp pf pm perm n M wf wm b wv Q vs s hs hr14 hr15 hM0 hM hpf))
    fun ⟨c1, pc⟩ ⟨hpc, htc⟩ => ?_
  simp only at hpc htc
  subst hpc
  rw [ms1_target]
  have hm1 := htc.mem
  rw [eq_f] at hm1
  refine ms_call 8 M pf (words wf) _ _ c1
    ⟨by show c1.regs.rsp.toBitVec.toNat % 16 = 8; rw [htc.rsp]; bv_omega, htc.df,
      by rw [res0, htc.rsp]; exact hm1⟩ htc.rdi htc.rsi htc.rdx (by omega) htc.inv.2
    fun d1 hret hrom hab => ?_
  obtain ⟨hrsp, hdf, hsv, hm⟩ := hret
  rw [res0, htc.rsp, words_zero, ← eq_f] at hm
  obtain ⟨hs1, h14, h15⟩ := back_ts htc hrsp hdf hsv hrom hab hm
  refine eventually_trans _ _ _ _ (chunk041_eventually'
    (ms2_seg t ra pp pf pm perm n M _ wm b wv Q vs d1 hs1 h14 h15 hM0 hM hpm))
    fun ⟨c2, pc⟩ ⟨hpc, htc2⟩ => ?_
  simp only at hpc htc2
  subst hpc
  rw [ms2_target]
  have hm2 := htc2.mem
  rw [eq_m] at hm2
  refine ms_call 8 M pm (words wm) _ _ c2
    ⟨by show c2.regs.rsp.toBitVec.toNat % 16 = 8; rw [htc2.rsp]; bv_omega, htc2.df,
      by rw [res0, htc2.rsp]; exact hm2⟩ htc2.rdi htc2.rsi htc2.rdx (by omega) htc2.inv.2
    fun d2 hret2 hrom2 hab2 => ?_
  obtain ⟨hrsp2, hdf2, hsv2, hm2'⟩ := hret2
  rw [res0, htc2.rsp, words_zero, ← eq_m] at hm2'
  obtain ⟨hs2, h142, h152⟩ := back_ts htc2 hrsp2 hdf2 hsv2 hrom2 hab2 hm2'
  refine eventually_trans _ _ _ _ (chunk041_eventually'
    (ms3_seg t ra pp pf pm perm n M _ _ b wv Q vs d2 hs2 h142 h152 hn))
    fun ⟨c3, pc⟩ h3 => ?_
  rcases h3 with ⟨hn0, hpc, hs3, h143⟩ | ⟨hnpos, hpc, htc3⟩
  · simp only at hpc hs3 h143
    subst hpc hn0
    have e : CellsAt 4 (wpA b) wv 0 = CellsAt 4 (wpA b) (fun _ => 0) 0 :=
      CellsAt.congr fun _ h => absurd h (Nat.not_lt_zero _)
    have hs3' : TS t ra pp pf pm perm 0 M (fun _ => 0#64) (fun _ => 0#64) b (fun _ => 0) Q vs c3 := by
      refine ⟨hs3.rsp, hs3.df, hs3.inv, ?_, hs3.rbx, hs3.rbp, hs3.r12, hs3.r13⟩
      have := hs3.mem
      unfold TA at this ⊢
      rw [e] at this; exact this
    exact chunk041_eventually' (from55_spec t ra pp pf pm perm 0 M b Q vs hsl hn hnM hM hsm hinj c3
      hs3' h143)
  · simp only at hpc htc3
    subst hpc
    rw [ms3_target]
    have hm3 := htc3.mem
    rw [eq_w] at hm3
    refine ms_call 4 n (wpA b) wv _ _ c3
      ⟨by show c3.regs.rsp.toBitVec.toNat % 16 = 8; rw [htc3.rsp]; bv_omega, htc3.df,
        by rw [res0, htc3.rsp]; exact hm3⟩ htc3.rdi htc3.rsi htc3.rdx (by omega) htc3.inv.2
      fun d3 hret3 hrom3 hab3 => ?_
    obtain ⟨hrsp3, hdf3, hsv3, hm3'⟩ := hret3
    rw [res0, htc3.rsp, ← eq_w] at hm3'
    obtain ⟨hs4, h144, _⟩ := back_ts htc3 hrsp3 hdf3 hsv3 hrom3 hab3 hm3'
    exact chunk041_eventually' (from55_spec t ra pp pf pm perm n M b Q vs hsl hn hnM hM hsm hinj d3
      hs4 h144)

section
attribute [local instance] chunk041_layout

set_option maxRecDepth 100000 in
theorem rip23 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk041.toExecutable.addrOf 23).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 184472)) = nautilR.addr .workperm := by
  rw [Track4.Sp.IO.rip_addr]; decide

theorem wpA_setF (b : NautilF → Int) (p : Nat) :
    wpA (setF b .workperm (BitVec.ofNat 64 p).toInt) = BitVec.ofNat 64 p := by
  simp only [wpA, setF_self, BitVec.ofInt_toInt]

set_option maxHeartbeats 4000000 in
/-- After `nauty_zalloc`: `mov %rax, workperm; test %rax, %rax; je L4073e1`. The branch to
`L4073e1` (`alloc_error`, `0x407436`) is not taken: `nauty_zalloc`'s contract gives `rax = p` with
`0 < p`. -/
theorem after_zalloc_spec (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (R : Mem 64 → Prop) (vs : Nat → Int)
    (p : Nat) (hp0 : 0 < p) (hp : p + 4 * n ≤ 2 ^ 47) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56) (hdf : s.df = false)
    (hinv : RomInv sparseImage.romMem nautilBit 512 s)
    (hmem : s.dmem =⋆ Fr t.regs.rsp.toBitVec vs ra (Args pp pf pm perm n M wf wm
      (nautilR.At b ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ (Heap ⋆ R)))))
    (hrbx : s.regs.rbx.toBitVec = pp) (hrbp : s.regs.rbp.toBitVec = pm)
    (hr12 : s.regs.r12.toBitVec = pf) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 n)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) :
    Eventually (step1 chunk041.toExecutable)
      (fun st => st.pc = chunk041.toExecutable.addrOf 25 ∧
        TS t ra pp pf pm perm n M wf wm (setF b .workperm (BitVec.ofNat 64 p).toInt) (fun _ => 0)
          (Heap ⋆ R) vs st.data ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk041.toExecutable.addrOf 22⟩ := by
  have hm := hmem
  rw [fr_pull] at hm
  have hl := nautilR.load hm .workperm
  have hst := nautilR.store hm .workperm s.regs.rax.toBitVec.toInt
  rw [← fr_pull, hrax] at hst
  have hst' : Mem.storeInt s.dmem (BitVec.setWidth 64 (BitVec.ofInt 64
      (chunk041.toExecutable.addrOf 23).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 184472))) 8 s.regs.rax.toBitVec.toInt =⋆
      Fr t.regs.rsp.toBitVec vs ra (TA pp pf pm perm n M wf wm
        (setF b .workperm (BitVec.ofNat 64 p).toInt) (fun _ => 0) (Heap ⋆ R)) := by
    rw [rip23, hrax]
    unfold TA
    rw [wpA_setF b p]
    exact hst
  rw [← rip23] at hl
  have habs := hinv.2.store hl (Int.toBytes_length _ _) s.regs.rax.toBitVec.toInt
  rw [show nautilR.width .workperm = 8 from rfl] at habs
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size]; exact hl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size]
  generalize Mem.storeInt s.dmem _ 8 s.regs.rax.toBitVec.toInt = dm1 at hst' habs ⊢
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrax, BitVec.and_self]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    intro he; have := congrArg BitVec.toNat he
    simp [Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega)] at this; omega
  sym => kstep 1; tactic =>
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, ⟨hrsp, hdf, ⟨hinv.1, habs⟩, hst', hrbx, hrbp, hr12, hr13⟩, rfl, rfl⟩

end

section
attribute [local instance] chunk041_layout

/-- `jmp L4072a5` after `free(workperm)`. -/
theorem seg116 (s : MachineData) :
    Eventually (step1 chunk041.toExecutable)
      (fun st => st.pc = chunk041.toExecutable.addrOf 18 ∧ st.data = s)
      ⟨s, chunk041.toExecutable.addrOf 116⟩ := by
  sym => kstep 1; tactic =>
  exact .done _ ⟨rfl, rfl⟩

end

end Fmperm
end Track4.Sp.Fn


open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn
open Track4.Sparse Track4.Dense Track4.Sp.NautyState
namespace Fmperm

/-! ## The `workperm` block -/

theorem dyn_facts {k : Nat} {c p : Int} {Y : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ DynBlock k c p ⋆ Y) : 0 ≤ c ∧ (c.toNat = 0 ∨ (0 ≤ p ∧ p + k * c.toNat ≤ 2 ^ 47)) := by
  obtain ⟨_, _, _, _, h1, _⟩ := h; exact ⟨h1.1, h1.2.1⟩

/-- The kept block: its first `n` cells, and the rest. -/
theorem keep_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {pp pf pm : BitVec 64}
    {perm : Array Nat} {n M : Nat} {wf wm : Nat → BitVec 64} {b : NautilF → Int}
    {Y : Mem 64 → Prop} (hn : n ≤ (b .workpermSz).toNat)
    (hc : 4 * (b .workpermSz).toNat ≤ 2 ^ 64)
    (h : m =⋆ Fr r vs ra (Args pp pf pm perm n M wf wm
      (nautilR.At b ⋆ (DynBlock 4 (b .workpermSz) (b .workperm) ⋆ Y)))) :
    ∃ wv, m =⋆ Fr r vs ra (TA pp pf pm perm n M wf wm b wv
      (Owned (4 * ((b .workpermSz).toNat - n)) (wpA b + BitVec.ofNat 64 (4 * n)) ⋆ Y)) := by
  have e1 : Fr r vs ra (Args pp pf pm perm n M wf wm
      (nautilR.At b ⋆ (DynBlock 4 (b .workpermSz) (b .workperm) ⋆ Y))) =
      (DynBlock 4 (b .workpermSz) (b .workperm) ⋆ Fr r vs ra (Args pp pf pm perm n M wf wm
        (nautilR.At b ⋆ Y))) := by unfold Fr Body Args; ac_rfl
  rw [e1] at h
  obtain ⟨m1, m2, hu, hd, hD, hG⟩ := h
  have ho := hD.owned
  rw [show 4 * (b .workpermSz).toNat = 4 * n + 4 * ((b .workpermSz).toNat - n) by omega,
    Owned.split _ _ _ (by omega)] at ho
  obtain ⟨m11, m12, hu', hd', h11, h12⟩ := ho
  obtain ⟨wv, hwv⟩ := CellsAt.of_owned 4 (BitVec.ofInt 64 (b .workperm)) n m11 (by omega) h11
  refine ⟨wv, ?_⟩
  have e2 : Fr r vs ra (TA pp pf pm perm n M wf wm b wv
      (Owned (4 * ((b .workpermSz).toNat - n)) (wpA b + BitVec.ofNat 64 (4 * n)) ⋆ Y)) =
      ((CellsAt 4 (wpA b) wv n ⋆ Owned (4 * ((b .workpermSz).toNat - n))
        (wpA b + BitVec.ofNat 64 (4 * n))) ⋆ Fr r vs ra (Args pp pf pm perm n M wf wm
          (nautilR.At b ⋆ Y))) := by unfold Fr Body TA Args; ac_rfl
  rw [e2]
  exact ⟨m1, m2, hu, hd, ⟨m11, m12, hu', hd', hwv, h12⟩, hG⟩

/-- `workperm`'s cells and the rest of the block are the block again. -/
theorem close_dyn {b : NautilF → Int} {n c : Nat} {wv : Nat → Int} {Y : Mem 64 → Prop}
    {m : Mem 64} (hcap : b .workpermSz = ((n + c : Nat) : Int))
    (hb : n + c = 0 ∨ (0 ≤ b .workperm ∧ b .workperm + 4 * (n + c : Nat) ≤ 2 ^ 47))
    (h : (CellsAt 4 (wpA b) wv n ⋆ (Owned (4 * c) (wpA b + BitVec.ofNat 64 (4 * n)) ⋆ Y)) m) :
    (DynBlock 4 (b .workpermSz) (b .workperm) ⋆ Y) m := by
  have hle : 4 * (n + c) ≤ 2 ^ 64 := by
    rcases hb with h0 | ⟨h1, h2⟩
    · omega
    · omega
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨m21, m22, hu2, hd2, h21, h22⟩ := h2
  have hO := CellsAt.owned 4 (wpA b) wv n m1 (by omega) h1
  have hsplit : (Owned (4 * n) (wpA b) ⋆ Owned (4 * c) (wpA b + BitVec.ofNat 64 (4 * n))) =
      Owned (4 * (b .workpermSz).toNat) (BitVec.ofInt 64 (b .workperm)) := by
    rw [hcap, Int.toNat_natCast, show 4 * (n + c) = 4 * n + 4 * c by omega,
      Owned.split _ _ _ (by omega)]
  have hm : (Owned (4 * n) (wpA b) ⋆ Owned (4 * c) (wpA b + BitVec.ofNat 64 (4 * n)) ⋆ Y) m := by
    rw [sep_assoc]; exact ⟨m1, m2, hu, hd, hO, ⟨m21, m22, hu2, hd2, h21, h22⟩⟩
  rw [hsplit] at hm
  refine sep_mono (fun m' h' => DynBlock.intro (by rw [hcap]; omega) ?_ h') (fun _ h => h) hm
  rw [hcap, Int.toNat_natCast]
  exact hb

/-- The caller's memory at the end: the arrays, nautil.c's statics with the block, the rest. -/
theorem fin_mem {pp pf pm : BitVec 64} {perm : Array Nat} {n M : Nat} {wf wm : Nat → BitVec 64}
    {b : NautilF → Int} {wv : Nat → Int} {c : Nat} {Y : Mem 64 → Prop}
    (hcap : b .workpermSz = ((n + c : Nat) : Int))
    (hb : n + c = 0 ∨ (0 ≤ b .workperm ∧ b .workperm + 4 * (n + c : Nat) ≤ 2 ^ 47)) (m : Mem 64)
    (h : TA pp pf pm perm n M wf wm b wv (Owned (4 * c) (wpA b + BitVec.ofNat 64 (4 * n)) ⋆ Y) m) :
    Args pp pf pm perm n M wf wm (NautilAt ⋆ Y) m := by
  unfold TA at h
  unfold Args at h ⊢
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun m' h' => ?_) h) h) h
  have h2 := sep_mono (fun _ h => h) (fun m'' h'' => close_dyn hcap hb h'') h'
  rw [← sep_assoc] at h2
  exact sep_ex.2 ⟨b, h2⟩

section
attribute [local instance] chunk041_layout

set_option maxRecDepth 100000 in
theorem zalloc_target :
    (letI := chunk041_layout; chunk041.toExecutable.addrOf 22) + -21145 = sparseNautyZalloc := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

set_option maxRecDepth 100000 in
theorem free_target :
    (letI := chunk041_layout; chunk041.toExecutable.addrOf 116) + -21948 = sparseFree := by
  rw [sparseFree, ← chunk008_addrOf' 0 (by decide)]; decide

theorem run041 {P : Proc → Prop} {os : OS} {s : MachineData} {k : Nat} {Q : MachineState → Prop}
    (h : Eventually (step1 chunk041.toExecutable) Q ⟨s, chunk041.toExecutable.addrOf k⟩)
    (hQ : ∀ m, Q m → Eventually (Proc.step sparseImage) P ⟨m, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk041.toExecutable.addrOf k⟩, os, none⟩ :=
  lift (by rw [sparseImage_exe]; exact chunk041_eventually' h) hQ

end

theorem zalloc_pre {m : Mem 64} {retA : Int64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pp pf pm : BitVec 64} {perm : Array Nat} {n M : Nat} {wf wm : Nat → BitVec 64}
    {b : NautilF → Int} {R : Mem 64 → Prop}
    (h : m =⋆ RetCell retA (r - 64) ⋆ (Owned 24 (r - 88) ⋆ Body r vs ra
      (Args pp pf pm perm n M wf wm (nautilR.At b ⋆ (Heap ⋆ R))))) :
    m =⋆ RetCell retA (r - 64) ⋆ (Reserve 24 (r - 64) ⋆ (Heap ⋆
      Body r vs ra (Args pp pf pm perm n M wf wm (nautilR.At b ⋆ R)))) := by
  rw [reserve24]
  have e : (Owned 24 (r - 88) ⋆ Body r vs ra (Args pp pf pm perm n M wf wm
      (nautilR.At b ⋆ (Heap ⋆ R)))) = (Owned 24 (r - 88) ⋆ (Heap ⋆
        Body r vs ra (Args pp pf pm perm n M wf wm (nautilR.At b ⋆ R)))) := by
    unfold Body Args; ac_rfl
  rw [← e]; exact h

theorem zalloc_post {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pp pf pm : BitVec 64} {perm : Array Nat} {n M : Nat} {wf wm : Nat → BitVec 64}
    {b : NautilF → Int} {R : Mem 64 → Prop} {p : Nat}
    (h : m =⋆ Owned 8 (r - 64) ⋆ (Reserve 24 (r - 64) ⋆ (Heap ⋆
      (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆
        Body r vs ra (Args pp pf pm perm n M wf wm (nautilR.At b ⋆ R)))))) :
    m =⋆ Fr r vs ra (Args pp pf pm perm n M wf wm
      (nautilR.At b ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ (Heap ⋆ R)))) := by
  rw [reserve24] at h
  refine ret_fr ?_
  have e : (Owned 24 (r - 88) ⋆ (Heap ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆
        Body r vs ra (Args pp pf pm perm n M wf wm (nautilR.At b ⋆ R))))) =
      (Owned 24 (r - 88) ⋆ Body r vs ra (Args pp pf pm perm n M wf wm
        (nautilR.At b ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ (Heap ⋆ R))))) := by
    unfold Body Args; ac_rfl
  rw [← e]; exact h

/-- What `fmperm` guarantees at its return. -/
def FPost (perm : Array Nat) (n M : Nat) (pp pf pm : BitVec 64) (R : Mem 64 → Prop) (ra : Int64)
    (os : OS) (t : MachineData) (σ : Proc) : Prop :=
  σ.exit = none ∧ σ.m.pc = ra ∧ (σ.os = os ∧ ∃ wf' wm' : Nat → BitVec 64,
    SetRep wf' M (Hex.GraphIso.Nauty.fmperm perm n).1 ∧
    SetRep wm' M (Hex.GraphIso.Nauty.fmperm perm n).2 ∧
    SysV.Ret 88 (Args pp pf pm perm n M wf' wm' (NautilAt ⋆ (Heap ⋆ R))) ra t σ.m.data ∧
    RomInv sparseImage.romMem nautilBit 512 σ.m.data)

/-- The tail's end is `fmperm`'s. -/
theorem fdone_post {t : MachineData} {ra : Int64} {pp pf pm : BitVec 64} {perm : Array Nat}
    {n M : Nat} {b : NautilF → Int} {c : Nat} {R : Mem 64 → Prop} {os : OS} {m : MachineState}
    (hcap : b .workpermSz = ((n + c : Nat) : Int))
    (hb : n + c = 0 ∨ (0 ≤ b .workperm ∧ b .workperm + 4 * (n + c : Nat) ≤ 2 ^ 47))
    (h : FDone t ra pp pf pm perm n M b (Owned (4 * c) (wpA b + BitVec.ofNat 64 (4 * n)) ⋆
      (Heap ⋆ R)) (fst perm n n).1 (fst perm n n).2.1 m) :
    Eventually (Proc.step sparseImage) (FPost perm n M pp pf pm R ra os t) ⟨m, os, none⟩ := by
  obtain ⟨hpc, wf', wm', wv', hf, hm, ⟨hrsp, hdf, hsv, hmem⟩, hinv⟩ := h
  refine .done _ ⟨rfl, hpc, rfl, wf', wm', ?_, ?_, ⟨hrsp, hdf, hsv, ?_⟩, hinv⟩
  · rw [NautyVerified.Spec.fmperm_eq]; exact hf
  · rw [NautyVerified.Spec.fmperm_eq]; exact hm
  · exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fin_mem hcap hb) h) hmem

theorem owned0_sep (x : BitVec 64) (Y : Mem 64 → Prop) : (Owned (4 * 0) x ⋆ Y) = Y := by
  rw [Nat.mul_zero, Owned.zero, emp_sep]

section
attribute [local instance] chunk041_layout

set_option maxHeartbeats 4000000 in
/-- From `L4072a5`: `workperm` is (re)allocated with `nauty_zalloc(4 n)`, then the tail. -/
theorem alloc_path (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (R : Mem 64 → Prop) (vs : Nat → Int)
    (hsl : SavedOk t vs) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hM0 : 0 < M) (hM : M < 2 ^ 31) (hpf : pf.toNat + 8 * M < 2 ^ 64)
    (hpm : pm.toNat + 8 * M < 2 ^ 64) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M)
    (hsm : ∀ x < n, perm[x]! < n) (hinj : ∀ x y, x < n → y < n → perm[x]! = perm[y]! → x = y)
    (os : OS) (s : MachineData) (he : E0 t ra pp pf pm perm n M wf wm b R vs s) :
    Eventually (Proc.step sparseImage) (FPost perm n M pp pf pm R ra os t)
      ⟨⟨s, chunk041.toExecutable.addrOf 18⟩, os, none⟩ := by
  have hseg := alloc_seg t ra pp pf pm perm n M wf wm b R vs s he hn
  simp only [zalloc_target] at hseg
  have hseg' := chunk041_eventually' hseg
  rw [← sparseImage_exe] at hseg'
  refine call_proc (Q := fun d => d.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * n) ∧
      AtCall t (chunk041.toExecutable.addrOf 22) s (Owned 24 (t.regs.rsp.toBitVec - 88) ⋆
        Body t.regs.rsp.toBitVec vs ra (Args pp pf pm perm n M wf wm
          (nautilR.At (setF b .workpermSz n) ⋆ (Heap ⋆ R)))) d) hseg'
    (sparse_nauty_zalloc_cells_romInv nautilBit 512 sparse_nautilBit_inRom 4 n
      (Body t.regs.rsp.toBitVec vs ra (Args pp pf pm perm n M wf wm
        (nautilR.At (setF b .workpermSz n) ⋆ R))) (chunk041.toExecutable.addrOf 22))
    (fun st ⟨hrdi, hat⟩ => ⟨⟨⟨by show st.regs.rsp.toBitVec.toNat % 16 = 8; rw [hat.rsp]; bv_omega,
      hat.df, by rw [hat.rsp]; exact zalloc_pre hat.mem⟩,
      by have := congrArg BitVec.toNat hrdi; simp at this ⊢; omega, by omega⟩, hat.inv⟩) ?_
  rintro st os' s' ⟨hrdi, hat⟩ ⟨⟨rfl, p, hrax, -, hp0, hp, hrsp, hdf, hsv, hm⟩, hinv'⟩
  rw [hat.rsp] at hm hrsp
  have hm' := zalloc_post hm
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := hat.saved
  refine run041 (after_zalloc_spec t ra pp pf pm perm n M wf wm (setF b .workpermSz n) R vs p hp0 hp
    s' (by rw [hrsp]; bv_omega) hdf hinv' hm' (by rw [hbx, hbx0]; exact he.rbx)
    (by rw [hbp, hbp0]; exact he.rbp) (by rw [h12, h120]; exact he.r12)
    (by rw [h13, h130]; exact he.r13) hrax) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hts, h14', h15'⟩
  simp only at hpc hts h14' h15'
  subst hpc
  rw [← owned0_sep (wpA (setF (setF b .workpermSz n) .workperm (BitVec.ofNat 64 p).toInt) +
    BitVec.ofNat 64 (4 * n)) (Heap ⋆ R)] at hts
  have htail := tail_spec t ra pp pf pm perm n M wf wm _ _ _ vs hsl
    hal d hts (by rw [h14', h14, h140]; exact he.r14) (by rw [h15', h15, h150]; exact he.r15)
    hM0 hM hpf hpm hn hnM hsm hinj
  refine lift (by rw [sparseImage_exe]; exact htail) fun m hm => ?_
  have hpv : (BitVec.ofNat 64 p).toInt = (p : Int) := Track4.Sp.toInt_ofNat64 (by omega)
  refine fdone_post (c := 0) ?_ ?_ hm
  · simp [setF]
  · right
    simp only [setF_self, hpv]
    omega

end

section
attribute [local instance] chunk041_layout

set_option maxHeartbeats 4000000 in
/-- `L4073d0` (a nonempty block too small): `free(workperm)`, then `alloc_path`. -/
theorem free_path (t : MachineData) (ra : Int64) (pp pf pm : BitVec 64) (perm : Array Nat)
    (n M : Nat) (wf wm : Nat → BitVec 64) (b : NautilF → Int) (R : Mem 64 → Prop) (vs : Nat → Int)
    (hsl : SavedOk t vs) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hM0 : 0 < M) (hM : M < 2 ^ 31) (hpf : pf.toNat + 8 * M < 2 ^ 64)
    (hpm : pm.toNat + 8 * M < 2 ^ 64) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M)
    (hsm : ∀ x < n, perm[x]! < n) (hinj : ∀ x y, x < n → y < n → perm[x]! = perm[y]! → x = y)
    (os : OS) (s : MachineData) (he : E0 t ra pp pf pm perm n M wf wm b R vs s) :
    Eventually (Proc.step sparseImage) (FPost perm n M pp pf pm R ra os t)
      ⟨⟨s, chunk041.toExecutable.addrOf 113⟩, os, none⟩ := by
  have hseg := free_seg t ra pp pf pm perm n M wf wm b R vs s he
  simp only [free_target] at hseg
  have hseg' := chunk041_eventually' hseg
  rw [← sparseImage_exe] at hseg'
  refine call_proc (Q := fun d => AtCall t (chunk041.toExecutable.addrOf 116) s
      (Owned 24 (t.regs.rsp.toBitVec - 88) ⋆ Body t.regs.rsp.toBitVec vs ra
        (Args pp pf pm perm n M wf wm (NS b R))) d) hseg'
    (sparse_free_spec _ (chunk041.toExecutable.addrOf 116))
    (fun st hat => ⟨by show st.regs.rsp.toBitVec.toNat % 16 = 8; rw [hat.rsp]; bv_omega,
      hat.df, by rw [res0, hat.rsp]; exact hat.mem⟩) ?_
  rintro st os' s' hat ⟨rfl, ⟨hrsp, hdf, hsv, hm⟩, hdm, hrom⟩
  rw [res0, hat.rsp] at hm
  rw [hat.rsp] at hrsp
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := hat.saved
  have he' : E0 t ra pp pf pm perm n M wf wm b R vs s' :=
    ⟨by rw [hrsp]; bv_omega, hdf, ⟨by rw [hrom]; exact hat.inv.1, by rw [hdm]; exact hat.inv.2⟩,
      ret_fr hm, by rw [hbx, hbx0]; exact he.rbx, by rw [hbp, hbp0]; exact he.rbp,
      by rw [h12, h120]; exact he.r12, by rw [h13, h130]; exact he.r13,
      by rw [h14, h140]; exact he.r14, by rw [h15, h150]; exact he.r15⟩
  refine run041 (seg116 s') ?_
  rintro ⟨d, pc⟩ ⟨hpc, hd⟩
  simp only at hpc hd
  subst hpc hd
  exact alloc_path t ra pp pf pm perm n M wf wm b R vs hsl hal hM0 hM hpf hpm hn hnM hsm hinj _ _ he'

end

end Fmperm
end Track4.Sp.Fn

namespace Track4.Sp.Fn
open Track4.Sparse Track4.Dense Track4.Sp.NautyState

/-- `fmperm`'s entry in the sparse image (`chunk041`, `0x4072c0`). -/
noncomputable def sparseFmperm : Int64 := sparseProg.toExecutable.addrOf 6860

set_option maxHeartbeats 4000000 in
open Fmperm in
/-- **`fmperm` in the sparse image.** `perm` is a permutation of `0 .. n-1` (an `int` array), `fix`
and `mcr` are `M` setwords each (any contents). nautil.c's `workperm` is reused if it has room
for `n` entries, otherwise freed (if any) and reallocated with `nauty_zalloc(4 n)`, whose result is
nonzero by its contract, so the `alloc_error` branch is not taken. `fix` and `mcr` end as words
representing HexGraphIso's `fmperm perm n`. -/
theorem sparse_fmperm_spec (perm : Array Nat) (n M : Nat) (pp pf pm : BitVec 64)
    (wf wm : Nat → BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseFmperm ra
      (fun _ t => SysV.Call 88 (CellsAt 4 pp (arrInt perm) n ⋆ (CellsAt 8 pf (words wf) M ⋆
          (CellsAt 8 pm (words wm) M ⋆ (NautilAt ⋆ (Heap ⋆ R))))) ra t ∧
        t.regs.rdi.toBitVec = pp ∧ t.regs.rsi.toBitVec = pf ∧ t.regs.rdx.toBitVec = pm ∧
        t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
        t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
        perm.size = n ∧ (∀ x < n, perm[x]! < n) ∧
        (∀ x y, x < n → y < n → perm[x]! = perm[y]! → x = y) ∧
        n < 2147483648 ∧ 0 < M ∧ M < 2147483648 ∧ n ≤ 64 * M ∧
        pf.toNat + 8 * M < 2 ^ 64 ∧ pm.toNat + 8 * M < 2 ^ 64 ∧
        RomInv sparseImage.romMem nautilBit 512 t)
      (fun os t os' s => os' = os ∧ ∃ wf' wm' : Nat → BitVec 64,
        SetRep wf' M (Hex.GraphIso.Nauty.fmperm perm n).1 ∧ SetRep wm' M (Hex.GraphIso.Nauty.fmperm perm n).2 ∧
        SysV.Ret 88 (CellsAt 4 pp (arrInt perm) n ⋆ (CellsAt 8 pf (words wf') M ⋆
          (CellsAt 8 pm (words wm') M ⋆ (NautilAt ⋆ (Heap ⋆ R))))) ra t s ∧
        RomInv sparseImage.romMem nautilBit 512 s) := by
  rintro os t ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, -, hsm, hinj, hn, hM0, hM, hnM, hpf, hpm,
    hinv⟩
  have e1 : (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 88 t.regs.rsp.toBitVec ⋆
      Args pp pf pm perm n M wf wm (NautilAt ⋆ (Heap ⋆ R)))) =
      (NautilAt ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 88 t.regs.rsp.toBitVec ⋆
        Args pp pf pm perm n M wf wm (Heap ⋆ R)))) := by unfold Args; ac_rfl
  rw [e1] at hm
  obtain ⟨b, hb⟩ := sep_ex.1 hm
  have e2 : ((nautilR.At b ⋆ DynBlock 4 (b .workpermSz) (b .workperm)) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 88 t.regs.rsp.toBitVec ⋆
        Args pp pf pm perm n M wf wm (Heap ⋆ R)))) =
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 88 t.regs.rsp.toBitVec ⋆
        Args pp pf pm perm n M wf wm (NS b R))) := by unfold Args NS; ac_rfl
  have e3 : ((nautilR.At b ⋆ DynBlock 4 (b .workpermSz) (b .workperm)) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 88 t.regs.rsp.toBitVec ⋆
        Args pp pf pm perm n M wf wm (Heap ⋆ R)))) =
      (DynBlock 4 (b .workpermSz) (b .workperm) ⋆ (nautilR.At b ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 88 t.regs.rsp.toBitVec ⋆
        Args pp pf pm perm n M wf wm (Heap ⋆ R))))) := by ac_rfl
  obtain ⟨hc0, hcb⟩ := Fmperm.dyn_facts (by rw [← e3]; exact hb)
  rw [e2] at hb
  have hcall : SysV.Call 88 (Args pp pf pm perm n M wf wm (NS b R)) ra t := ⟨hal, hdf, hb⟩
  have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  have hc47 : b .workpermSz < 2 ^ 47 := by
    rcases hcb with h | ⟨h1, h2⟩ <;> omega
  unfold sparseFmperm
  rw [← chunk041_addrOf' 0 (by decide)]
  refine Fmperm.run041 (Fmperm.entry_spec t ra pp pf pm perm n M wf wm b R hcall hinv hrdi hrsi hrdx hrcx hr8
    hn hM hc0 hc47) ?_
  rintro ⟨s, pc⟩ ⟨vs, hsl, he, hcase⟩
  simp only at hcase he
  rcases hcase with ⟨rfl, hle⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
  · obtain ⟨wv, hmw⟩ := Fmperm.keep_mem hle (by rcases hcb with h | ⟨h1, h2⟩ <;> omega) he.mem
    have hts : TS t ra pp pf pm perm n M wf wm b wv _ vs s :=
      ⟨he.rsp, he.df, he.inv, hmw, he.rbx, he.rbp, he.r12, he.r13⟩
    have htail := Fmperm.tail_spec t ra pp pf pm perm n M wf wm b wv _ vs hsl hal' s hts he.r14 he.r15
      hM0 hM hpf hpm hn hnM hsm hinj
    refine lift (by rw [sparseImage_exe]; exact htail) fun m hm => ?_
    refine Fmperm.fdone_post (c := (b .workpermSz).toNat - n) ?_ ?_ hm
    · rw [show n + ((b .workpermSz).toNat - n) = (b .workpermSz).toNat by omega]; omega
    · rw [show n + ((b .workpermSz).toNat - n) = (b .workpermSz).toNat by omega]; exact hcb
  · exact Fmperm.free_path t ra pp pf pm perm n M wf wm b R vs hsl hal' hM0 hM hpf hpm hn hnM hsm hinj
      os s he
  · exact Fmperm.alloc_path t ra pp pf pm perm n M wf wm b R vs hsl hal' hM0 hM hpf hpm hn hnM hsm hinj
      os s he

end Track4.Sp.Fn
