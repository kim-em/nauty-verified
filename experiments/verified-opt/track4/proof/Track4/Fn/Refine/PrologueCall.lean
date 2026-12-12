import Track4.Fn.Refine.Prologue0

/-!
# `refine`'s prologue: the calls to `free` and `nauty_zalloc`

From a callee's entry (`pr_K`) to the return address (`pr_B`), through the callees' contracts.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList DynBlock)
open Track4.RefineC (StackArgs)

theorem pr_own32 (r : BitVec 64) :
    Owned 32 (r - 280#64) = Owned 24 (r - 280#64) ⋆ Owned 8 (r - 256#64) := by
  rw [show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show r - 280#64 + BitVec.ofNat 64 24 = r - 256#64 by bv_omega]

theorem pr_call24 {t : MachineData} {P : RP} {fr : RF → Int} {nb : NaugraphF → Int}
    {G : Mem 64 → Prop} {ret : Int64} {s : MachineData} (h : pr_K t P fr nb G ret s)
    (hal : P.r.toNat % 16 = 8) :
    SysV.Call 24 (Heap ⋆ ((frameR P.r).At fr ⋆ (naugraphR.At nb ⋆
      (StackArgs P.r P.pact P.pcode P.M P.n ⋆ G)))) ret s := by
  obtain ⟨hrsp, hdf, hm, -, -⟩ := h
  refine ⟨?_, hdf, ?_⟩
  · show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := P.r.isLt
    omega
  · rw [hrsp, Reserve, show P.r - 256#64 - BitVec.ofNat 64 24 = P.r - 280#64 by bv_omega]
    have e : pr_CM P fr nb G ret = RetCell ret (P.r - 256#64) ⋆ (Owned 24 (P.r - 280#64) ⋆
        (Heap ⋆ ((frameR P.r).At fr ⋆ (naugraphR.At nb ⋆
          (StackArgs P.r P.pact P.pcode P.M P.n ⋆ G))))) := by
      unfold pr_CM; ac_rfl
    rw [e] at hm; exact hm

theorem pr_ret24 {t : MachineData} {P : RP} {fr : RF → Int} {nb : NaugraphF → Int}
    {G Z : Mem 64 → Prop} {ret : Int64} {s s' : MachineData} (h : pr_K t P fr nb G ret s)
    (h' : SysV.Ret 24 (Heap ⋆ (Z ⋆ ((frameR P.r).At fr ⋆ (naugraphR.At nb ⋆
      (StackArgs P.r P.pact P.pcode P.M P.n ⋆ G))))) ret s s') :
    pr_B t P fr nb (Z ⋆ G) s' := by
  obtain ⟨hrsp, -, -, hsv, har⟩ := h
  obtain ⟨hrsp', hdf', -, hm'⟩ := h'
  refine ⟨by rw [hrsp', hrsp]; bv_omega, hdf', ?_, hsv, har⟩
  rw [hrsp, Reserve, show P.r - 256#64 - BitVec.ofNat 64 24 = P.r - 280#64 by bv_omega] at hm'
  have e : Owned 8 (P.r - 256#64) ⋆ (Owned 24 (P.r - 280#64) ⋆ (Heap ⋆ (Z ⋆
      ((frameR P.r).At fr ⋆ (naugraphR.At nb ⋆ (StackArgs P.r P.pact P.pcode P.M P.n ⋆ G)))))) =
      pr_PM P fr nb (Z ⋆ G) := by
    unfold pr_PM; rw [pr_own32]; ac_rfl
  rw [e] at hm'; exact hm'

theorem pr_call0 {t : MachineData} {P : RP} {fr : RF → Int} {nb : NaugraphF → Int}
    {G : Mem 64 → Prop} {ret : Int64} {s : MachineData} (h : pr_K t P fr nb G ret s)
    (hal : P.r.toNat % 16 = 8) :
    SysV.Call 0 (Owned 24 (P.r - 280#64) ⋆ ((frameR P.r).At fr ⋆ (naugraphR.At nb ⋆
      (StackArgs P.r P.pact P.pcode P.M P.n ⋆ (Heap ⋆ G))))) ret s := by
  obtain ⟨hrsp, hdf, hm, -, -⟩ := h
  refine ⟨?_, hdf, ?_⟩
  · show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := P.r.isLt
    omega
  · rw [hrsp, Reserve, Owned.zero, emp_sep]; exact hm

theorem pr_ret0 {t : MachineData} {P : RP} {fr : RF → Int} {nb : NaugraphF → Int}
    {G : Mem 64 → Prop} {ret : Int64} {s s' : MachineData} (h : pr_K t P fr nb G ret s)
    (h' : SysV.Ret 0 (Owned 24 (P.r - 280#64) ⋆ ((frameR P.r).At fr ⋆ (naugraphR.At nb ⋆
      (StackArgs P.r P.pact P.pcode P.M P.n ⋆ (Heap ⋆ G))))) ret s s') :
    pr_B t P fr nb G s' := by
  obtain ⟨hrsp, -, -, hsv, har⟩ := h
  obtain ⟨hrsp', hdf', -, hm'⟩ := h'
  refine ⟨by rw [hrsp', hrsp]; bv_omega, hdf', ?_, hsv, har⟩
  rw [hrsp, Reserve, Owned.zero, emp_sep] at hm'
  have e : Owned 8 (P.r - 256#64) ⋆ (Owned 24 (P.r - 280#64) ⋆ ((frameR P.r).At fr ⋆
      (naugraphR.At nb ⋆ (StackArgs P.r P.pact P.pcode P.M P.n ⋆ (Heap ⋆ G))))) =
      pr_PM P fr nb G := by
    unfold pr_PM; rw [pr_own32]; ac_rfl
  rw [e] at hm'; exact hm'

/-- `nauty_zalloc(sz)` from the body: back at `ret` with a block of `sz` zero bytes at `p`. -/
theorem pr_zal {t : MachineData} {P : RP} {fr : RF → Int} {nb : NaugraphF → Int}
    {G : Mem 64 → Prop} {ret : Int64} {s : MachineData} {os : OS} {Q : Proc → Prop} (sz : Nat)
    (h : pr_K t P fr nb G ret s) (hal : P.r.toNat % 16 = 8) (hrdi : s.regs.rdi.toNat = sz)
    (hsz : sz ≤ 2 ^ 40)
    (hk : ∀ s' (p : Nat), pr_B t P fr nb (Zeros sz (BitVec.ofNat 64 p) ⋆ G) s' →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 p → 0 < p → p + sz ≤ 2 ^ 47 →
      Eventually (Proc.step denseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, Track4.Fn.denseNautyZalloc⟩, os, none⟩ := by
  refine ProcSpec.call (Track4.Fn.dense_nauty_zalloc_spec sz _ ret) ⟨pr_call24 h hal, hrdi, hsz⟩ ?_
  rintro os' s' ⟨rfl, p, hrax, -, hp0, hp1, hret⟩
  exact hk s' p (pr_ret24 h hret) hrax hp0 hp1

/-- `free(…)` from the body: back at `ret`, memory and the callee-saved registers unchanged. -/
theorem pr_fre {t : MachineData} {P : RP} {fr : RF → Int} {nb : NaugraphF → Int}
    {G : Mem 64 → Prop} {ret : Int64} {s : MachineData} {os : OS} {Q : Proc → Prop}
    (h : pr_K t P fr nb G ret s) (hal : P.r.toNat % 16 = 8)
    (hk : ∀ s', pr_B t P fr nb G s' → s'.regs.rbx = s.regs.rbx →
      Eventually (Proc.step denseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, Track4.Fn.denseFree⟩, os, none⟩ := by
  refine ProcSpec.call (Track4.Fn.dense_free_spec _ ret) (pr_call0 h hal) ?_
  rintro os' s' ⟨rfl, hret, -, -⟩
  exact hk s' (pr_ret0 h hret) hret.2.2.1.1

end Track4.Fn.RefineP
