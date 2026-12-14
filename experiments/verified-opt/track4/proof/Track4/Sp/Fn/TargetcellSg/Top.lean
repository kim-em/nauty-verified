import Track4.Sp.Fn.TargetcellSg.AllocPh

/-!
# `targetcell_sg`: the contract from what follows the allocations

`targetcell_sg_of_k109`: `TargetcellSgC` holds if, for every entry state, `K109` (from `L409791`,
index 109, with the four work arrays of at least `n` entries) reaches `TGoalS`. The front
(`push_spec`, `front_spec`) covers indices 0–53, `ph1` the allocations 53–109. `done260` and
`done35` are the two exits of `bestcell_sg`'s part (index 260: `eax = work1[best]`; index 35, via
`L4099f0`: no nontrivial cell, `eax = n`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (TArgsS SgAt SgLoc SgBounds NausparseAt HeapS targetcellSgD NausparseF
  nausparseR MarksAt HitsAt vmark1ValA vmark2ValA TargetcellSgC oldTargetcellSgA)
open Track4.Targetcell (sep_at_eq' slots_regs)

section
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
/-- Index 260 (after `bestcell_sg`'s `mov (%r8),%eax`): `add $0x48, %rsp`, the `pop`s and `ret`:
returns `eax`. -/
theorem exitb_spec (t : MachineData) (ra : Int64) (Ar : Mem 64 → Prop)
    (bs : List UInt8) (vs : Nat → Int) (hbl : bs.length = 72) (hsl : NautyState.SavedOk t vs)
    (s : MachineData) (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s.df = false)
    (hmem : s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra Ar) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = ra ∧
      SysV.Ret 152 Ar ra t st.data ∧ st.data.regs.rax = s.regs.rax)
      ⟨s, A 260⟩ := by
  obtain ⟨F0, h0⟩ := saved_load hmem (i := 0) (by omega)
  obtain ⟨F1, h1⟩ := saved_load hmem (i := 1) (by omega)
  obtain ⟨F2, h2⟩ := saved_load hmem (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := saved_load hmem (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := saved_load hmem (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := saved_load hmem (i := 5) (by omega)
  obtain ⟨Fr, hr⟩ := ret_load hmem
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := slots_regs hsl
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' h0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h3 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h4 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h5 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hr (by
      simp (config := { zetaDelta := true }) only [hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e0, e1, e2, e3, e4, e5⟩, ret_mem hbl hmem⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp, ofNat_toNat_shr0']; bv_omega
  · rfl


/-- `targetcell_sg`'s postcondition, as a predicate on the process. -/
def TGoalS {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (snSz sn : Int)
    (R : Mem 64 → Prop) (ra : Int64) (os : OS) (t : MachineData) (σ : Proc) : Prop :=
  σ.exit = none ∧ σ.m.pc = ra ∧ (σ.os = os ∧
    SysV.Ret targetcellSgD
      (TArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M snSz sn R) ra t σ.m.data ∧
    σ.m.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32
      (Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint))

variable {n : Nat} {t : MachineData} {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64}
    {L : SgLoc} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level tcLevel : Nat} {hint : Int}
    {M : Nat} {R : Mem 64 → Prop} {vs : Nat → Int} {snSz sn : Int} {os : OS}

/-- The exit at index 260 with `eax = bestcell`. -/
theorem done260
    (heq : Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint =
      Hex.GraphIso.Nauty.Sparse.bestcell (.ofGraph G) labv ptnv level)
    (b : NausparseF → Int) (bs : List UInt8) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s.df = false)
    (hbl : bs.length = 72) (hsl : NautyState.SavedOk t vs)
    (hm : s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra
      (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M (SnOpen b) (HeapS ⋆ R)))
    (hd1 : b .snworkSz = snSz) (hd2 : b .snwork = sn)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32
      (Hex.GraphIso.Nauty.Sparse.bestcell (.ofGraph G) labv ptnv level)) :
    Eventually (Proc.step sparseImage)
      (TGoalS G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra os t)
      ⟨⟨s, A 260⟩, os, none⟩ :=
  seg52 (exitb_spec t ra _ bs vs hbl hsl s hrsp hdf (close_sn hd1 hd2 hm))
    fun ⟨_, _⟩ ⟨hpc, hret, hrax'⟩ => .done _ ⟨rfl, hpc, rfl, hret, by rw [hrax', heq]; exact hrax⟩

/-- The exit at index 35 (from `L4099f0`) with `eax = bestcell`. -/
theorem done35
    (heq : Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint =
      Hex.GraphIso.Nauty.Sparse.bestcell (.ofGraph G) labv ptnv level)
    (b : NausparseF → Int) (bs : List UInt8) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s.df = false)
    (hbl : bs.length = 72) (hsl : NautyState.SavedOk t vs)
    (hm : s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra
      (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M (SnOpen b) (HeapS ⋆ R)))
    (hd1 : b .snworkSz = snSz) (hd2 : b .snwork = sn)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32
      (Hex.GraphIso.Nauty.Sparse.bestcell (.ofGraph G) labv ptnv level)) :
    Eventually (Proc.step sparseImage)
      (TGoalS G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra os t)
      ⟨⟨s, A 35⟩, os, none⟩ :=
  seg52 (exitv_spec t ra _ bs vs hbl hsl s hrsp hdf (close_sn hd1 hd2 hm))
    fun ⟨_, _⟩ ⟨hpc, hret, hrax'⟩ => .done _ ⟨rfl, hpc, rfl, hret, by rw [hrax', heq]; exact hrax⟩

theorem entryS : Int64.ofInt oldTargetcellSgA = A 0 := by decide

/-- **`targetcell_sg`'s contract** from what follows the allocations. -/
theorem targetcell_sg_of_k109 (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
    (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (hK : ∀ os t vs, TBounds n M level tcLevel hint → t.regs.rsp.toBitVec.toNat % 16 = 8 →
      Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint =
        Hex.GraphIso.Nauty.Sparse.bestcell (.ofGraph G) labv ptnv level →
      K109 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os
        (TGoalS G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra os t)) :
    TargetcellSgC (Int64.ofInt oldTargetcellSgA) G sg L lab ptn labv ptnv level tcLevel hint M snSz
      sn R ra := by
  rintro os t ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hb⟩
  have hal : t.regs.rsp.toBitVec.toNat % 16 = 8 := hcall.1
  rw [entryS]
  refine seg52 (Q := fun st => ∃ bs vs,
    FrontPost t ra G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R bs vs st)
    (push_spec t ra _ hcall fun s bs vs hbl hsv hrsp hdf hm hrdi' hr13 hr12 hrdx' hr8' =>
      eventually_weaken _ _ _ _ (fun m h => ⟨bs, vs, h⟩)
        (front_spec t ra G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R bs vs s hb
          ⟨hrsp, hdf, hbl, hsv, hm, by rw [hrdi']; exact hrdi, by rw [hr13]; exact hrsi,
            by rw [hr12]; exact hrdx, by rw [hrdx']; exact hrcx, by rw [hr8']; exact hr8⟩)) ?_
  rintro ⟨d, pc⟩ ⟨bs, vs, ⟨hpc, hret, hrax⟩ | ⟨hpc, hf, hrbx, heq⟩⟩
  · exact .done _ ⟨rfl, hpc, rfl, hret, hrax⟩
  · simp only at hpc; subst hpc
    obtain ⟨b, hd1, hd2, hm⟩ := open_sn hf.mem
    exact ph1 hal (by have := hb.nlt; omega) (by have := hb.levlt; omega) (hK os t vs hb hal heq)
      b bs d hf.rsp hf.df hf.bsLen hf.saved hm hf.rdi hf.r13 hf.r12 hf.rdx hrbx hd1 hd2

end

end Track4.Sp.Fn.TargetcellSg
