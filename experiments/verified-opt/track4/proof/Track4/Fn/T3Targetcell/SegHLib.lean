import Track4.Fn.T3Targetcell.Segs

/-!
# Helpers shared by the H, F, S and I segment proofs of `t3_targetcell` (agent KA)
-/

namespace Track3.Targetcell.KA

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (cell8_split ofInt_ofBytes_toBytes ofInt32_toInt)

/-- `AtE` only depends on `rsp`, `df`, `rom`, memory and the callee-saved registers. -/
theorem _root_.Track3.Targetcell.AtE.ka_congr {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {d d' : MachineData}
    (h : AtE t P s fr d) (hr : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df)
    (hrom : d'.rom = d.rom) (hm : d'.dmem = d.dmem) (h1 : d'.regs.rbx = d.regs.rbx)
    (h2 : d'.regs.rbp = d.regs.rbp) (h3 : d'.regs.r12 = d.regs.r12)
    (h4 : d'.regs.r13 = d.regs.r13) (h5 : d'.regs.r14 = d.regs.r14)
    (h6 : d'.regs.r15 = d.regs.r15) : AtE t P s fr d' := by
  obtain ⟨a1, a2, a3, a4, s1, s2, s3, s4, s5, s6⟩ := h
  exact ⟨hr ▸ a1, hdf ▸ a2, hrom ▸ a3, hm ▸ a4,
    h1.trans s1, h2.trans s2, h3.trans s3, h4.trans s4, h5.trans s5, h6.trans s6⟩

/-- `MapE` only depends on `rdi rsi rdx rcx r8 rax r10`. -/
theorem _root_.Track3.Targetcell.MapE.ka_congr {P : TP} {d d' : MachineData} (h : MapE P d)
    (h1 : d'.regs.rdi = d.regs.rdi) (h2 : d'.regs.rsi = d.regs.rsi)
    (h3 : d'.regs.rdx = d.regs.rdx) (h4 : d'.regs.rcx = d.regs.rcx)
    (h5 : d'.regs.r8 = d.regs.r8) (h6 : d'.regs.rax = d.regs.rax)
    (h7 : d'.regs.r10 = d.regs.r10) : MapE P d' :=
  ⟨h1 ▸ h.rdi, h2 ▸ h.rsi, h3 ▸ h.rdx, h4 ▸ h.rcx, h5 ▸ h.r8, h6 ▸ h.rax, h7 ▸ h.r10⟩

/-- `MapS` with a new `rax`. -/
theorem _root_.Track3.Targetcell.MapS.ka_rax {P : TP} {i nnt i' : Nat} {d d' : MachineData}
    (h : MapS P i nnt d) (h1 : d'.regs.rbp = d.regs.rbp) (h2 : d'.regs.r9 = d.regs.r9)
    (h3 : d'.regs.r13 = d.regs.r13) (h4 : d'.regs.rcx = d.regs.rcx)
    (h5 : d'.regs.r14 = d.regs.r14) (h6 : d'.regs.r15 = d.regs.r15)
    (h7 : d'.regs.r12 = d.regs.r12) (hax : d'.regs.rax.toBitVec = BitVec.ofNat 64 i') :
    MapS P i' nnt d' :=
  ⟨hax, h1 ▸ h.rbp, h2 ▸ h.r9, h3 ▸ h.r13, h4 ▸ h.rcx, h5 ▸ h.r14, h6 ▸ h.r15, h7 ▸ h.r12⟩

/-- `At` only depends on `rsp`, `df`, `rom` and memory. -/
theorem _root_.Track3.Targetcell.At.ka_congr {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {d d' : MachineData}
    (h : At t P s fr d) (hr : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df)
    (hrom : d'.rom = d.rom) (hm : d'.dmem = d.dmem) : At t P s fr d' :=
  ⟨hr ▸ h.rsp, hdf ▸ h.df, hrom ▸ h.rom, hm ▸ h.mem, h.fix⟩

/-- The low 4 bytes of the stack word of `hint` (`movslq 8(%rsp)`). -/
theorem vH_load {P : TP} {s : St} {fr : SF → Int} {m : Mem 64} (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 P.vH.toInt).At (P.r + 8#64)) ⋆ F := by
  have := args_get h
  simp only [ArgCells] at this
  rw [cell8_split (P.r + 8#64)] at this
  simp only [sep_assoc] at this
  exact ⟨_, this⟩

/-- `movslq 8(%rsp), %r9` is `hint`. -/
theorem hint_val {P : TP} (hP : Fx P) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 P.vH.toInt))) =
      BitVec.ofInt 64 P.hint := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, ofInt32_toInt, hP.vH]
  apply BitVec.eq_of_toInt_eq
  have h1 := hP.hintge; have h2 := hP.hintlt; have h3 := hP.nlt
  rw [Track3.Refine.toInt_sx32 (by omega) (by omega), BitVec.toInt_ofInt, Int.bmod_def]
  split <;> omega

theorem toInt_ofInt64_small {x : Int} (h1 : -2^63 ≤ x) (h2 : x < 2^63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega

/-- A storeable naming of the memory after a store (as `T3Refine.State.gen_body`). -/
theorem gen_body {q : Program} [Kraken.WellFormedLayout q] {Q : MachineState → Prop}
    {P : TP} {s : St} {fr : SF → Int} (d : MachineData) (pc : Int64)
    (hP : d.dmem =⋆ Body P s fr)
    (h : ∀ m : Mem 64, (m =⋆ Body P s fr) →
      Eventually (step1 q.toExecutable) Q ⟨{ d with dmem := m }, pc⟩) :
    Eventually (step1 q.toExecutable) Q ⟨d, pc⟩ := h _ hP

theorem fr_store_eq {P : TP} {s : St} {fr : SF → Int} {m : Mem 64}
    (h : m =⋆ Body P s fr) (f : SF) {a : BitVec 64}
    (ha : P.r - 120#64 + BitVec.ofNat 64 f.off = a) (v : Int) :
    m.storeInt a 8 v =⋆ Body P s (setF fr f v) :=
  ha ▸ fr_store h f v

theorem sep_second {m : Mem 64} {A B R : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ R)) :
    m =⋆ B ⋆ (A ⋆ R) := by
  rwa [sep_comm_l A] at h

theorem sep_third {m : Mem 64} {A B C R : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ R))) :
    m =⋆ C ⋆ (A ⋆ (B ⋆ R)) := by
  rwa [sep_comm_l B, sep_comm_l A] at h

section Ng
variable {P : TP} {s : St} {fr : SF → Int} {m : Mem 64}

theorem ngB_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.pB)).At 0x4303a8#64) ⋆ F := by
  have := ng_get h
  simp only [NgPtrs, sep_assoc] at this
  exact ⟨_, this⟩

theorem ngW_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.pW)).At 0x4303b8#64) ⋆ F := by
  have := ng_get h
  simp only [NgPtrs, sep_assoc] at this
  exact ⟨_, sep_second this⟩

theorem ngS_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.pS)).At 0x4303c8#64) ⋆ F := by
  have := ng_get h
  simp only [NgPtrs, sep_assoc] at this
  exact ⟨_, sep_third this⟩

end Ng

theorem ptr_val (p : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (p.toNat : Int))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Track3.Targetcell.KA
