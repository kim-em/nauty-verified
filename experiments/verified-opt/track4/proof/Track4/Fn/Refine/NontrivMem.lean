import Track4.Fn.Refine.NontrivInit
import Track4.Lib.Memset

/-!
# The nontrivial pass: `memset` of a bucket window

The member loop widens the count window `[bmin, bmax]` by zeroing `bucket[lo, lo + M)` with a
`call memset` (`L408161`, `L4081a8`). Here: the body split around such a window, the `call`'s
push of the return address, and the call itself in the dense program (`memset_cells_dense`).
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)

/-- The body without `bucket` and the callees' stack. -/
def ntR11 (P : RP) (V : BV) : Mem 64 → Prop := sepList (((items P V).eraseIdx 11).drop 1)

theorem ntR11_bk (P : RP) (V : BV) (x : Nat → Int) : ntR11 P { V with bk := x } = ntR11 P V := by
  simp only [ntR11, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.drop]

theorem nt_own32 (r : BitVec 64) :
    Owned 32 (r - 280#64) = Owned 24 (r - 280#64) ⋆ Owned 8 (r - 256#64) := by
  rw [show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show r - 280#64 + BitVec.ofNat 64 24 = r - 256#64 by bv_omega]

/-- `bk` with the cells `[lo, lo + M)` zeroed. -/
def ntZero (bk : Nat → Int) (lo M : Nat) : Nat → Int :=
  fun v => if lo ≤ v ∧ v < lo + M then 0 else bk v

theorem nt_cells_split (a : BitVec 64) (bk : Nat → Int) {lo M N : Nat} (h : lo + M ≤ N) :
    CellsAt 4 a bk N = CellsAt 4 (cellAddr 4 a lo) (fun x => bk (lo + x)) M ⋆
      (CellsAt 4 a bk lo ⋆
        CellsAt 4 (cellAddr 4 a (lo + M)) (fun x => bk (lo + M + x)) (N - (lo + M))) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = lo + (M + r) := ⟨N - (lo + M), by omega⟩
  rw [show lo + (M + r) - (lo + M) = r by omega, CellsAt.append, CellsAt.append 4 _ _ M]
  have e2 : cellAddr 4 (cellAddr 4 a lo) M = cellAddr 4 a (lo + M) := by
    simp only [cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e2, sep_comm_l]
  simp only [Nat.add_assoc]

theorem nt_cells_zero (a : BitVec 64) (bk : Nat → Int) {lo M N : Nat} (h : lo + M ≤ N) :
    CellsAt 4 (cellAddr 4 a lo) (fun _ => 0) M ⋆
      (CellsAt 4 a bk lo ⋆
        CellsAt 4 (cellAddr 4 a (lo + M)) (fun x => bk (lo + M + x)) (N - (lo + M))) =
      CellsAt 4 a (ntZero bk lo M) N := by
  rw [nt_cells_split a (ntZero bk lo M) h,
    CellsAt.congr (n := M) (vs := fun x => ntZero bk lo M (lo + x)) (ws := fun _ => 0)
      (fun i hi => by simp only [ntZero]; rw [if_pos (by omega)]),
    CellsAt.congr (n := lo) (vs := ntZero bk lo M) (ws := bk)
      (fun i hi => by simp only [ntZero]; rw [if_neg (by omega)]),
    CellsAt.congr (n := N - (lo + M)) (vs := fun x => ntZero bk lo M (lo + M + x))
      (ws := fun x => bk (lo + M + x)) (fun i hi => by simp only [ntZero]; rw [if_neg (by omega)])]

/-- The body around `bucket[lo, lo + M)`, without the return-address slot. -/
def ntWin (P : RP) (V : BV) (lo M : Nat) : Mem 64 → Prop :=
  CellsAt 4 P.pB V.bk lo ⋆
    (CellsAt 4 (cellAddr 4 P.pB (lo + M)) (fun x => V.bk (lo + M + x)) (P.n + 2 - (lo + M)) ⋆
      (Owned 24 (P.r - 280#64) ⋆ ntR11 P V))

theorem nt_body_win (P : RP) (V : BV) {lo M : Nat} (h : lo + M ≤ P.n + 2) :
    Body P V = Owned 8 (P.r - 256#64) ⋆
      (CellsAt 4 (cellAddr 4 P.pB lo) (fun x => V.bk (lo + x)) M ⋆ ntWin P V lo M) := by
  rw [body_focus P V 11 (by decide)]
  have e : rest P V 11 = Owned 32 (P.r - 280#64) ⋆ ntR11 P V := rfl
  rw [e, nt_own32]
  show CellsAt 4 P.pB V.bk (P.n + 2) ⋆ ((Owned 24 (P.r - 280#64) ⋆ Owned 8 (P.r - 256#64)) ⋆
    ntR11 P V) = _
  rw [nt_cells_split P.pB V.bk h]
  simp only [ntWin]
  ac_rfl

theorem nt_body_zero (P : RP) (V : BV) {lo M : Nat} (h : lo + M ≤ P.n + 2) :
    Owned 8 (P.r - 256#64) ⋆ (CellsAt 4 (cellAddr 4 P.pB lo) (fun _ => 0) M ⋆ ntWin P V lo M) =
      Body P { V with bk := ntZero V.bk lo M } := by
  rw [body_focus _ _ 11 (by decide), rest_bk]
  have e : rest P V 11 = Owned 32 (P.r - 280#64) ⋆ ntR11 P V := rfl
  rw [e, nt_own32]
  show _ = CellsAt 4 P.pB (ntZero V.bk lo M) (P.n + 2) ⋆
    ((Owned 24 (P.r - 280#64) ⋆ Owned 8 (P.r - 256#64)) ⋆ ntR11 P V)
  rw [← nt_cells_zero P.pB V.bk h]
  simp only [ntWin]
  ac_rfl

/-- The `call`'s push of the return address into the callees' stack, with `bucket[lo, lo + M)`
split out for `memset`. -/
theorem nt_push {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) (habs : Absent bitTbl 512 m)
    {lo M : Nat} (hlo : lo + M ≤ P.n + 2)
    (a : BitVec 64) (ha : a = P.r - 256#64) (ret : Int64) (v : Int) (hv : v = ret.toBitVec.toInt) :
    (m.storeInt a 8 v =⋆ RetCell ret a ⋆ (Reserve 0 a ⋆
      (CellsAt 4 (cellAddr 4 P.pB lo) (fun x => V.bk (lo + x)) M ⋆ ntWin P V lo M))) ∧
      Absent bitTbl 512 (m.storeInt a 8 v) := by
  subst ha hv
  rw [nt_body_win P V hlo] at h
  obtain ⟨bs, hl, h⟩ := Owned.elim h
  have e : ∀ X : Mem 64 → Prop, Reserve 0 (P.r - 256#64) ⋆ X = X := fun X => by
    simp only [Reserve, Owned.zero, emp_sep]
  rw [e]
  exact ⟨Mem.storeInt_sep _ 8 _ _ m ⟨h, hl⟩ _, habs.store h hl _⟩

/-- **`memset` of `bucket[lo, lo + M)`, in the dense image**: from `memset`'s entry after a `call`
from the body, back at the return address `ra` with the window zeroed, `rsp` at the frame, `df`,
read-only memory, `bit[]` absent and the callee-saved registers kept. -/
theorem nt_memset (P : RP) (V : BV) (lo M : Nat) (ra : Int64) (s : MachineData)
    (hlo : lo + M ≤ P.n + 2) (hrsp : s.regs.rsp.toBitVec = P.r - 256#64)
    (hal : P.r.toNat % 16 = 8) (hdf : s.df = false) (habs : Absent bitTbl 512 s.dmem)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ (Reserve 0 s.regs.rsp.toBitVec ⋆
      (CellsAt 4 (cellAddr 4 P.pB lo) (fun x => V.bk (lo + x)) M ⋆ ntWin P V lo M)))
    (hrdi : s.regs.rdi.toBitVec = cellAddr 4 P.pB lo)
    (hrsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8) (hrdx : s.regs.rdx.toBitVec.toNat = 4 * M)
    (hM : 4 * M ≤ 2 ^ 64) :
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = ra ∧ st'.data.regs.rsp.toBitVec = P.r - 248#64 ∧ st'.data.df = false ∧
        st'.data.rom = s.rom ∧ Absent bitTbl 512 st'.data.dmem ∧ SysV.SavedRegs s st'.data ∧
        st'.data.dmem =⋆ Body P { V with bk := ntZero V.bk lo M })
      ⟨s, (letI := chunk004_WF; chunk004.toExecutable.addrOf 0)⟩ := by
  have hcall : SysV.Call 0 (CellsAt 4 (cellAddr 4 P.pB lo) (fun x => V.bk (lo + x)) M ⋆
      ntWin P V lo M) ra s := by
    refine ⟨?_, hdf, hmem⟩
    show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; bv_omega
  refine eventually_weaken _ _ _ _ ?_
    (memset_cells_dense 4 M _ _ _ ra s hcall hrdi hrsi hrdx hM bitTbl 512 habs)
  rintro ⟨d, pc⟩ ⟨hpc, ⟨hrsp', hdf', hsv, hm'⟩, _, hrom, hab⟩
  refine ⟨hpc, ?_, hdf', hrom, hab, hsv, ?_⟩
  · show d.regs.rsp.toBitVec = P.r - 248#64
    rw [hrsp', hrsp]; bv_omega
  · simp only [Reserve, Owned.zero, emp_sep] at hm'
    rw [hrsp] at hm'
    show Body P { V with bk := ntZero V.bk lo M } d.dmem
    rw [← nt_body_zero P V hlo]; exact hm'

/-- The return addresses of the member loop's `call memset`s reach `memset`'s entry. -/
theorem nt_call263 : dA 264 + -26726 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [dA, ← chunk048_addrOf' 264 (by decide), chunk004_exe]
  decide +kernel

theorem nt_call284 : dA 285 + -26797 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [dA, ← chunk048_addrOf' 285 (by decide), chunk004_exe]
  decide +kernel

end Track4.Fn.RefineP
