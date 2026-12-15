import Track4.Sp.Fn.T3NvReadE.Loop

/-!
# `t3s_nv_read_e`: `.Lre_done` and `.Lre_old` (any layout)
-/

namespace Track3.SpNvReadE

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell CellsAt cellAddr upd)
open Track4.Sp.IO Track4.Sp.Fn
open Track3.SpNvRead (Hid In Fix Old cf_sub64 zf_sub64 add8 disp_eq addr_k c_inpos c8 imem_front
  imem_back)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- After `.Lre_done`'s `ret`: the slot `24(%rsp)` (the caller's `16`) holds `c`, `inpos = p`. -/
def ExitE (t : MachineData) (ra : Int64) (G : Mem 64 → Prop) (p len eof : Nat) (buf : List UInt8)
    (c : Nat) (rax : UInt64) (m0 : Mem 64) (st : MachineState) : Prop :=
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 ∧ st.data.df = false ∧
    SavedRegs t st.data ∧ st.data.rom = t.rom ∧ st.data.regs.rax = rax ∧
    (st.data.dmem =⋆ IMem (Owned 8 t.regs.rsp.toBitVec ⋆
      (cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆ G)) p len eof buf) ∧
    SameKeys m0 st.data.dmem

theorem imem_slot {A B G : Mem 64 → Prop} {q len eof : Nat} {buf : List UInt8} {m : Mem 64}
    (h : m =⋆ IMem (A ⋆ (B ⋆ G)) q len eof buf) : m =⋆ B ⋆ IMem (A ⋆ G) q len eof buf := by
  unfold IMem at h ⊢; ecancel

theorem imem_unslot {A B G : Mem 64 → Prop} {q len eof : Nat} {buf : List UInt8} {m : Mem 64}
    (h : m =⋆ B ⋆ IMem (A ⋆ G) q len eof buf) : m =⋆ IMem (A ⋆ (B ⋆ G)) q len eof buf := by
  unfold IMem at h ⊢; ecancel

section
variable [WellFormedLayout neProg]

set_option maxHeartbeats 20000000 in
/-- 156..159 (`.Lre_done`): `mov %r8, 24(%rsp); mov %rcx, inpos; ret`. -/
theorem ne_done {t : MachineData} {ra : Int64} {G : Mem 64 → Prop} {q len eof p c k0 : Nat}
    {buf : List UInt8} {m0 : Mem 64} (s : MachineData) (hrsp : s.regs.rsp = t.regs.rsp)
    (hdf : s.df = false) (hsv : SavedRegs t s) (hrom : s.rom = t.rom) (hc : c < 2 ^ 63)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hm : s.dmem =⋆ IMem (RetCell ra t.regs.rsp.toBitVec ⋆
      (cell 8 (t.regs.rsp.toBitVec + 24) (k0 : Int) ⋆ G)) q len eof buf)
    (hk : SameKeys m0 s.dmem) :
    Eventually (step1 neProg.toExecutable) (ExitE t ra G p len eof buf c s.regs.rax m0)
      ⟨s, neProg.toExecutable.addrOf 156⟩ := by
  have hm1 := imem_slot hm
  obtain ⟨hst1, hsk1⟩ := cell_store 8 hm1 c
  have hm2 : Mem.storeInt s.dmem (t.regs.rsp.toBitVec + 24) 8 (BitVec.ofNat (8 * 8) c).toInt =⋆
      IMem (RetCell ra t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆ G))
        q len eof buf := imem_unslot hst1
  generalize hD1 : Mem.storeInt s.dmem (t.regs.rsp.toBitVec + 24) 8 (BitVec.ofNat (8 * 8) c).toInt
    = dm1 at hm2 hsk1
  obtain ⟨hm3, hsk2⟩ := IMem.store_pos hm2 p
  have hret := imem_front hm3
  have hcell : s.dmem =⋆ Eq ((Int.toBytes 8 (k0 : Int)).At (t.regs.rsp.toBitVec + 24)) ⋆ _ := hm1
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.sep_at_eq hcell (by simp (config := { zetaDelta := true }) [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1'
  have hdm : dm1' = dm1 := by
    rw [← hA, ← hD1]
    congr 1
    · simp (config := { zetaDelta := true }) [hrsp]
    · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hr8]
  subst hdm
  clear hA
  sym =>
  kstep 1
  case h_mem => tactic =>
    kaddr
    exact IMem.fpos hm2
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_bv, BitVec.ofInt_toInt,
    ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, BitVec.ofInt_ofNat, Nat.shiftRight_zero,
    BitVec.zero_add, c_inpos, hrcx]
  sym =>
  kstep 1
  case h_mem => tactic =>
    kaddr
    rw [hrsp]
    exact hret
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ?_, hdf, hsv, hrom, rfl, ?_, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) [hrsp]
  · exact imem_back (Owned.intro hret (Int.toBytes_length _ _))
  · exact sameKeys_trans hk (sameKeys_trans hsk1 hsk2)

set_option maxHeartbeats 4000000 in
/-- 160..161 (`.Lre_old: jmp 0x4016c0`). -/
theorem ne_old {t : MachineData} (s : MachineData) (hfx : Fix t s) (tgt : Int64)
    (htgt : neProg.toExecutable.addrOf 162 + -54990 = tgt) :
    Eventually (step1 neProg.toExecutable) (Old t tgt) ⟨s, neProg.toExecutable.addrOf 160⟩ := by
  sym => kstep 0; kstep 1; tactic =>
  rw [htgt]
  exact .done _ ⟨rfl, hfx⟩

end
end Track3.SpNvReadE
