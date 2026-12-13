import Track4.Sp.Fn.TargetcellSg.K109
import Track4.Sp.Fn.Memset

/-!
# `targetcell_sg`: the two `memset`s (chunk 52 indices 163–175), frame part

From `L409843` the code clears `COUNT` (`work4`) and then `HITS` (`work3`), `4 nnt` bytes each,
through `memset`. Here: the memory with the first `k` cells of `work3`/`work4` open (`SJ`), its
opening from the scan's `SM` (`sm_sj`) and closing back (`sj_sm`), and `memset` from a `call`
at the process level (`call_memset`), with the call targets `tgt170`/`tgt174`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (DynBlock16 SgLoc HeapS NausparseF nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)

/-! ## `HITS` and `COUNT` with their first `k` cells open -/

/-- `HITS` past its first `k` cells. -/
def H3T (cap p : Int) (k : Nat) : Mem 64 → Prop := fun m =>
  ∃ T : Nat → Int, (∀ i < cap.toNat - k, 0 ≤ T i ∧ T i < 2 ^ 31) ∧
    CellsAt 4 (BitVec.ofInt 64 p + BitVec.ofNat 64 (4 * k)) T (cap.toNat - k) m

theorem hits_open {cap p : Int} {k : Nat} {m : Mem 64} (h : HitsAt cap p m) (hk : k ≤ cap.toNat) :
    (0 ≤ cap ∧ (cap.toNat = 0 ∨ (0 ≤ p ∧ p + 4 * cap.toNat ≤ 2 ^ 47))) ∧
    ∃ H, (∀ i < k, 0 ≤ H i ∧ H i < 2 ^ 31) ∧ (CellsAt 4 (BitVec.ofInt 64 p) H k ⋆ H3T cap p k) m := by
  obtain ⟨T, hT, hc0, hb, hc⟩ := h
  refine ⟨⟨hc0, hb⟩, T, fun i hi => hT i (by omega), ?_⟩
  rw [show cap.toNat = k + (cap.toNat - k) by omega, CellsAt.append] at hc
  obtain ⟨x, y, hu, hd, hx, hy⟩ := hc
  exact ⟨x, y, hu, hd, hx, fun i => T (k + i), fun i hi => hT _ (by omega), hy⟩

theorem hits_close {cap p : Int} {k : Nat} {m : Mem 64} {H : Nat → Int}
    (h : (CellsAt 4 (BitVec.ofInt 64 p) H k ⋆ H3T cap p k) m) (hH : ∀ i < k, 0 ≤ H i ∧ H i < 2 ^ 31)
    (hk : k ≤ cap.toNat) (hb : 0 ≤ cap ∧ (cap.toNat = 0 ∨ (0 ≤ p ∧ p + 4 * cap.toNat ≤ 2 ^ 47))) :
    HitsAt cap p m := by
  obtain ⟨x, y, hu, hd, hx, T, hT, hy⟩ := h
  refine ⟨fun i => if i < k then H i else T (i - k), fun i hi => ?_, hb.1, hb.2, ?_⟩
  · by_cases hik : i < k
    · simp only [hik, ite_true]; exact hH i hik
    · simp only [hik, ite_false]; exact hT _ (by omega)
  · rw [show cap.toNat = k + (cap.toNat - k) by omega, CellsAt.append]
    refine ⟨x, y, hu, hd, ?_, ?_⟩
    · rw [CellsAt.congr (ws := H) fun i hi => by simp [hi]]; exact hx
    · rw [CellsAt.congr (ws := T) fun i _ => by
        simp only [show ¬ (k + i < k) by omega, ite_false, Nat.add_sub_cancel_left]]
      exact hy

/-- The statics with `work1`/`work2` open to `n` cells and `work3`/`work4` to `k`, minus those. -/
def SJR (b : NausparseF → Int) (n k : Nat) : Mem 64 → Prop :=
  nausparseR.At b ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
    (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
      (Owned (4 * ((b .work1Sz).toNat - n)) (BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * n)) ⋆
      (Owned (4 * ((b .work2Sz).toNat - n)) (BitVec.ofInt 64 (b .work2) + BitVec.ofNat 64 (4 * n)) ⋆
        (H3T (b .work3Sz) (b .work3) k ⋆
          Owned (4 * ((b .work4Sz).toNat - k)) (BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * k)))))))

/-- `START`/`SIZE` (`W1`) and `nntcell` (`W2`) with the rest but `HITS`/`COUNT`'s first cells. -/
def SJ0 (b : NausparseF → Int) (n k : Nat) (W1 W2 : Nat → Int) : Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofInt 64 (b .work1)) W1 n ⋆
    (CellsAt 4 (BitVec.ofInt 64 (b .work2)) W2 n ⋆ SJR b n k)

/-- The joins' memory: `HITS` (`H`, `work3`) and `COUNT` (`C`, `work4`), `k` cells each. -/
def SJ (b : NausparseF → Int) (n k : Nat) (W1 W2 H C : Nat → Int) : Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofInt 64 (b .work3)) H k ⋆
    (CellsAt 4 (BitVec.ofInt 64 (b .work4)) C k ⋆ SJ0 b n k W1 W2)

/-- `work3`/`work4`'s bounds. -/
structure WB34 (b : NausparseF → Int) (n : Nat) : Prop where
  c3 : (n : Int) ≤ b .work3Sz
  c4 : (n : Int) ≤ b .work4Sz
  b3 : 0 ≤ b .work3 ∧ b .work3 + 4 * (b .work3Sz).toNat ≤ 2 ^ 47
  b4 : 0 ≤ b .work4 ∧ b .work4 + 4 * (b .work4Sz).toNat ≤ 2 ^ 47
  /-- `work4` is at least 16 (`DynBlock16`) -/
  lo4 : 16 ≤ b .work4

private theorem sm_split (b : NausparseF → Int) (n : Nat) (W1 W2 : Nat → Int) :
    SM b n W1 W2 = (HitsAt (b .work3Sz) (b .work3) ⋆ DynBlock16 4 (b .work4Sz) (b .work4)) ⋆
      (CellsAt 4 (BitVec.ofInt 64 (b .work1)) W1 n ⋆
        (CellsAt 4 (BitVec.ofInt 64 (b .work2)) W2 n ⋆
        (nausparseR.At b ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
        (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
        (Owned (4 * ((b .work1Sz).toNat - n)) (BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * n)) ⋆
        Owned (4 * ((b .work2Sz).toNat - n)) (BitVec.ofInt 64 (b .work2) + BitVec.ofNat 64 (4 * n)))))))) := by
  unfold SM SnR; ac_rfl

private theorem sj_split (b : NausparseF → Int) (n k : Nat) (W1 W2 H C : Nat → Int) :
    SJ b n k W1 W2 H C = ((CellsAt 4 (BitVec.ofInt 64 (b .work3)) H k ⋆ H3T (b .work3Sz) (b .work3) k) ⋆
      (CellsAt 4 (BitVec.ofInt 64 (b .work4)) C k ⋆
        Owned (4 * ((b .work4Sz).toNat - k)) (BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * k)))) ⋆
      (CellsAt 4 (BitVec.ofInt 64 (b .work1)) W1 n ⋆
        (CellsAt 4 (BitVec.ofInt 64 (b .work2)) W2 n ⋆
        (nausparseR.At b ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
        (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
        (Owned (4 * ((b .work1Sz).toNat - n)) (BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * n)) ⋆
        Owned (4 * ((b .work2Sz).toNat - n)) (BitVec.ofInt 64 (b .work2) + BitVec.ofNat 64 (4 * n)))))))) := by
  unfold SJ SJ0 SJR; ac_rfl

/-- Open the first `k` cells of `HITS` and `COUNT`. -/
theorem sm_sj {b : NausparseF → Int} {n k : Nat} {W1 W2 : Nat → Int} {m : Mem 64}
    (h : SM b n W1 W2 m) (h3 : (n : Int) ≤ b .work3Sz) (h4 : (n : Int) ≤ b .work4Sz) (hk0 : 0 < k)
    (hkn : k ≤ n) :
    WB34 b n ∧ ∃ H C, (∀ i < k, 0 ≤ H i ∧ H i < 2 ^ 31) ∧ SJ b n k W1 W2 H C m := by
  rw [sm_split] at h
  obtain ⟨x, y, hu, hd, ⟨x3, x4, hu', hd', hx3, hx4⟩, hy⟩ := h
  obtain ⟨hb3, H, hH, hx3'⟩ := hits_open hx3 (k := k) (by omega)
  obtain ⟨hb4, C, hx4'⟩ := dyn_open hx4.dyn (n := k) (by omega) hk0
  have hb3' := hb3.2.resolve_left (by omega)
  have hlo4 : 16 ≤ b .work4 := hx4.1.resolve_left (by omega)
  refine ⟨⟨h3, h4, hb3', hb4, hlo4⟩, H, C, hH, ?_⟩
  rw [sj_split]
  exact ⟨x, y, hu, hd, ⟨x3, x4, hu', hd', hx3', hx4'⟩, hy⟩

/-- Close `HITS` and `COUNT` back. -/
theorem sj_sm {b : NausparseF → Int} {n k : Nat} {W1 W2 H C : Nat → Int} {m : Mem 64}
    (h : SJ b n k W1 W2 H C m) (hw : WB34 b n) (hH : ∀ i < k, 0 ≤ H i ∧ H i < 2 ^ 31)
    (hkn : k ≤ n) : SM b n W1 W2 m := by
  rw [sj_split] at h
  obtain ⟨x, y, hu, hd, ⟨x3, x4, hu', hd', hx3, hx4⟩, hy⟩ := h
  have c3 := hw.c3
  have c4 := hw.c4
  rw [sm_split]
  exact ⟨x, y, hu, hd, ⟨x3, x4, hu', hd', hits_close hx3 hH (by omega) ⟨by omega, .inr hw.b3⟩,
    DynBlock16.intro (.inr hw.lo4) (dyn_close hx4 (by omega) hw.b4)⟩, hy⟩

/-! ## `memset` from a `call` -/

theorem memset_eqS : sparseMemset = (letI := chunk004_layout; chunk004.toExecutable.addrOf 0) := by
  rw [sparseMemset, ← chunk004_addrOf' 0 (by decide)]

section
attribute [local instance] chunk052_layout

theorem tgt170 : A 171 + (-32529 : Int64) = sparseMemset := by rw [memset_eqS]; decide

theorem tgt174 : A 175 + (-32544 : Int64) = sparseMemset := by rw [memset_eqS]; decide

end

/-- `memset(p, 0, nb)` from a `call`: back at `ret` with `nb` zero bytes at `p`. -/
theorem call_memset {P : Proc → Prop} (os : OS) (d : MachineData) (ret : Int64) (p : BitVec 64)
    (nb : Nat) (Q : Mem 64 → Prop) (hal : d.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : d.df = false)
    (hm : d.dmem =⋆ RetCell ret d.regs.rsp.toBitVec ⋆ (Owned nb p ⋆ Q))
    (hdi : d.regs.rdi.toBitVec = p) (hsi : d.regs.rsi.toBitVec.setWidth 8 = 0#8)
    (hdx : d.regs.rdx.toBitVec.toNat = nb)
    (hk : ∀ s', s'.regs.rsp.toBitVec = d.regs.rsp.toBitVec + 8 → s'.df = false →
      SavedRegs d s' →
      (s'.dmem =⋆ Owned 8 d.regs.rsp.toBitVec ⋆ (Eq ((List.replicate nb 0).At p) ⋆ Q)) →
      Eventually (Proc.step sparseImage) P ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨d, sparseMemset⟩, os, none⟩ := by
  have e0 : Reserve 0 d.regs.rsp.toBitVec = emp := by simp [Reserve]
  refine ProcSpec.call (sparse_memset_spec p 0 nb Q ret)
    ⟨⟨hal, hdf, by rw [e0, emp_sep]; exact hm⟩, hdi, hsi, hdx⟩ fun os' s' hpost => ?_
  obtain ⟨hos, ⟨hrsp, hdf', hsv, hm'⟩, -⟩ := hpost
  subst hos
  have e0' : Reserve 0 d.regs.rsp.toBitVec = emp := by simp [Reserve]
  rw [e0', emp_sep] at hm'
  exact hk s' hrsp hdf' hsv hm'

end Track4.Sp.Fn.TargetcellSg

namespace Track4.Sp.Fn.TargetcellSg
open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (DynBlock16 SgLoc HeapS NausparseF nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)
open Track4.Targetcell (sep_at_eq' setW setW_length window_setW_self window_setW_ne)

section
attribute [local instance] chunk052_layout

theorem setW8L {bs : List UInt8} (hbl : bs.length = 72) {o : Nat} (ho : o + 8 ≤ 72) (v : Int) :
    (setW bs o (Int.toBytes 8 v)).length = 72 := by
  rw [setW_length (by rw [Int.toBytes_length, hbl]; omega)]; exact hbl

/-- The four spills before the first `memset`. -/
def spill4 (bs : List UInt8) (r8 rcx r9 rdx : BitVec 64) : List UInt8 :=
  setW (setW (setW (setW bs 56 (Int.toBytes 8 r8.toInt)) 48 (Int.toBytes 8 rcx.toInt)) 8
    (Int.toBytes 8 r9.toInt)) 40 (Int.toBytes 8 rdx.toInt)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 163–170: `rdi = work4`, `esi = 0`, four spills, `call memset`. -/
theorem p163 {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64} {Ab : Mem 64 → Prop}
    (s : MachineData) (hrsp : s.regs.rsp.toBitVec = r - 120) (hbl : bs.length = 72)
    (hm : s.dmem =⋆ TFr r bs vs ra Ab) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = sparseMemset ∧
      st.data.regs.rsp.toBitVec = r - 128 ∧ st.data.df = s.df ∧
      (st.data.dmem =⋆ RetCell (A 171) (r - 128) ⋆ (Reserve 24 (r - 128) ⋆
        Rest r (spill4 bs s.regs.r8.toBitVec s.regs.rcx.toBitVec s.regs.r9.toBitVec
          s.regs.rdx.toBitVec) vs ra Ab)) ∧
      st.data.regs.rdi = s.regs.r9 ∧ st.data.regs.rsi.toBitVec.setWidth 8 = 0#8 ∧
      st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rbx = s.regs.rbx ∧
      st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r12 = s.regs.r12 ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
      st.data.regs.r15 = s.regs.r15) ⟨s, A 163⟩ := by
  obtain ⟨F1, h1⟩ := loc_load hm hbl (o := 56) (k := 8) (by omega)
  sym =>
  kstep 1
  kstep 1
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h1 ?_
    kaddr; rw [hrsp, show (56 : Int64).toInt = 56 by decide]; bv_omega
  case h_len => tactic => simp [window, hbl]
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := loc_st hd1 hm hbl (o := 56) (by omega)
    (by kaddr; rw [hrsp, show (56 : Int64).toInt = 56 by decide]; bv_omega)
  clear hd1 h1 F1
  have hl1 := setW8L hbl (o := 56) (by omega) s.regs.r8.toBitVec.toInt
  obtain ⟨F2, h2⟩ := loc_load hm1 hl1 (o := 48) (k := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h2 ?_
    kaddr; rw [hrsp, show (48 : Int64).toInt = 48 by decide]; bv_omega
  case h_len => tactic => simp [window, hl1]
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := loc_st hd2 hm1 hl1 (o := 48) (by omega)
    (by kaddr; rw [hrsp, show (48 : Int64).toInt = 48 by decide]; bv_omega)
  clear hd2 h2 F2
  have hl2 := setW8L hl1 (o := 48) (by omega) s.regs.rcx.toBitVec.toInt
  obtain ⟨F3, h3⟩ := loc_load hm2 hl2 (o := 8) (k := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h3 ?_
    kaddr; rw [hrsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => tactic => simp [window, hl2]
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ 8 _ = dm3
  have hm3 := loc_st hd3 hm2 hl2 (o := 8) (by omega)
    (by kaddr; rw [hrsp, show (8 : Int64).toInt = 8 by decide]; bv_omega)
  clear hd3 h3 F3
  have hl3 := setW8L hl2 (o := 8) (by omega) s.regs.r9.toBitVec.toInt
  obtain ⟨F4, h4⟩ := loc_load hm3 hl3 (o := 40) (k := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h4 ?_
    kaddr; rw [hrsp, show (40 : Int64).toInt = 40 by decide]; bv_omega
  case h_len => tactic => simp [window, hl3]
  kstep 0
  tactic =>
  generalize hd4 : Mem.storeInt dm3 _ 8 _ = dm4
  have hm4 := loc_st hd4 hm3 hl3 (o := 40) (by omega)
    (by kaddr; rw [hrsp, show (40 : Int64).toInt = 40 by decide]; bv_omega)
  clear hd4 h4 F4
  rw [tfr_call] at hm4
  obtain ⟨b8, hb8, hm5⟩ := Owned.elim hm4
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hm5 ?_
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  case h_len => exact hb8
  kstep 0
  tactic =>
  rename_i rsp'
  have hrsp' : rsp' = r - 128 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value rsp'; subst hrsp'
  have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩ (A 171).toBitVec.toInt
  refine .done _ ⟨tgt170, rfl, rfl, hm6, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true })

end
