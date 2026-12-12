import Track4.Fn.Refine1.Prologue

/-!
# `refine1`'s prologue in the process

The block lemmas of `Prologue.lean` lifted to the dense image (`liftR`), the calls to `free` and
`nauty_zalloc` through their contracts, and the chain from the entry to the end of the init
block (`run0`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Pro

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

variable {n : Nat}

/-- A block proof on `refine1Prog`, for any layout with the prologue's `rip` operands, holds in
the dense program with `chunk049`'s addresses. -/
theorem liftR {F : (Nat → Int64) → MachineState → Prop} {s : MachineData} {k : Nat}
    (h : ∀ [WellFormedLayout refine1Prog], Rip (fun j => refine1Prog.toExecutable.addrOf j) →
      Eventually (step1 refine1Prog.toExecutable) (F fun j => refine1Prog.toExecutable.addrOf j)
        ⟨s, refine1Prog.toExecutable.addrOf k⟩) :
    Eventually (step1 denseProg.toExecutable) (F A049) ⟨s, A049 k⟩ := by
  have key : ∀ (q : Program), q = refine1Prog → ∀ [WellFormedLayout q],
      Rip (fun j => q.toExecutable.addrOf j) →
      Eventually (step1 q.toExecutable) (F fun j => q.toExecutable.addrOf j)
        ⟨s, q.toExecutable.addrOf k⟩ := by
    intro q hq; subst hq; intro _; exact h
  exact chunk049_eventually (@key chunk049 chunk049_eq chunk049_WF rip049)

/-- A dense block proof, then the process. -/
theorem liftP {Q : MachineState → Prop} {P : Proc → Prop} {m : MachineState} {os : OS}
    (h : Eventually (step1 denseProg.toExecutable) Q m)
    (hQ : ∀ m', Q m' → Eventually (Proc.step denseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨m, os, none⟩ :=
  lift (img := denseImage) (by rw [denseImage_exe]; exact h) hQ

/-! ## The calls -/

section Calls
variable {E : Env n} {st : RefineSt n} {w : BitVec 64} {b : FrameF → Int}
  {nb : NaugraphF → Int} {Z : Mem 64 → Prop} {d : Nat} {R : Mem 64 → Prop} {ret : Int64}
  {s : MachineData}

theorem call_al (hC : AtCall E st w b nb Z d R ret s) (hal : E.r.toNat % 16 = 8) :
    EntryAligned s := by
  show s.regs.rsp.toBitVec.toNat % 16 = 8
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  rw [hC.rsp]
  show (E.t.regs.rsp.toBitVec - 216#64 - 8#64).toNat % 16 = 8
  rw [show E.t.regs.rsp.toBitVec - 216#64 - 8#64 = E.t.regs.rsp.toBitVec - 224#64 by bv_omega,
    BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  have := E.t.regs.rsp.toBitVec.isLt
  omega

theorem call24 (hC : AtCall E st w b nb Z d R ret s) (hal : E.r.toNat % 16 = 8) :
    SysV.Call 24 (Heap ⋆ CR E st w b nb Z d R) ret s ∧ RomInv denseImage.romMem bitTbl 512 s := by
  refine ⟨⟨call_al hC hal, hC.df, ?_⟩, hC.rom, hC.abs⟩
  rw [hC.rsp]; exact hC.mem

theorem ret24 (hR : RestCut E d R) (hC : AtCall E st w b nb Z d R ret s) {X : Mem 64 → Prop}
    {s' : MachineData} (h : SysV.Ret 24 (Heap ⋆ (X ⋆ CR E st w b nb Z d R)) ret s s')
    (hri : RomInv denseImage.romMem bitTbl 512 s') :
    PS E st w b nb (X ⋆ Z) s' := by
  obtain ⟨hrsp', hdf', hsv, hm'⟩ := h
  refine ⟨by rw [hrsp', hC.rsp]; bv_omega, hdf', hri.1, hri.2, ?_, hC.sl, ?_⟩
  · rw [pmem_cut hR]
    rw [hC.rsp] at hm'
    have e : Heap ⋆ (X ⋆ CR E st w b nb Z d R) = Heap ⋆ CR E st w b nb (X ⋆ Z) d R := by
      simp only [CR, BodyS]; ac_rfl
    rw [e] at hm'; exact hm'
  · rw [hsv.2.2.1]; exact hC.r12

theorem call0 (hC : AtCall E st w b nb Z d R ret s) (hal : E.r.toNat % 16 = 8) :
    SysV.Call 0 (Reserve 24 (E.a - 8) ⋆ (Heap ⋆ CR E st w b nb Z d R)) ret s := by
  refine ⟨call_al hC hal, hC.df, ?_⟩
  rw [hC.rsp, Reserve, Owned.zero, emp_sep]; exact hC.mem

theorem ret0 (hR : RestCut E d R) (hC : AtCall E st w b nb Z d R ret s) {s' : MachineData}
    (h : SysV.Ret 0 (Reserve 24 (E.a - 8) ⋆ (Heap ⋆ CR E st w b nb Z d R)) ret s s')
    (hdm : s'.dmem = s.dmem) (hrom : s'.rom = s.rom) :
    PS E st w b nb Z s' := by
  obtain ⟨hrsp', hdf', hsv, hm'⟩ := h
  refine ⟨by rw [hrsp', hC.rsp]; bv_omega, hdf', by rw [hrom]; exact hC.rom,
    by rw [hdm]; exact hC.abs, ?_, hC.sl, ?_⟩
  · rw [pmem_cut hR]
    rw [hC.rsp, Reserve, Owned.zero, emp_sep] at hm'
    exact hm'
  · rw [hsv.2.2.1]; exact hC.r12

theorem bit_inRom : InRom denseImage.romMem bitTbl 512 := RomCells.inRom dense_bitTbl

/-- `nauty_zalloc(sz)` from `AtCall`: back at `ret` with `sz` zero bytes at `p`. -/
theorem zal {os : OS} {Q : Proc → Prop} (hR : RestCut E d R) (hal : E.r.toNat % 16 = 8)
    (hC : AtCall E st w b nb Z d R ret s) (sz : Nat) (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 sz)
    (hsz : sz ≤ 2 ^ 40)
    (hk : ∀ s' (p : Nat), PS E st w b nb (Zeros sz (BitVec.ofNat 64 p) ⋆ Z) s' →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 p → 0 < p → p + sz ≤ 2 ^ 47 →
      Eventually (Proc.step denseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, Track4.Fn.denseNautyZalloc⟩, os, none⟩ := by
  obtain ⟨hcall, hri⟩ := call24 hC hal
  refine ProcSpec.call (Track4.dense_nauty_zalloc_romInv bitTbl 512 bit_inRom sz _ ret)
    ⟨⟨hcall, ?_, hsz⟩, hri⟩ ?_
  · rw [← UInt64.toNat_toBitVec, hrdi, BitVec.toNat_ofNat]; omega
  · rintro os' s' ⟨⟨rfl, p, hrax, -, hp0, hp1, hret⟩, hri'⟩
    exact hk s' p (ret24 hR hC hret hri') hrax hp0 hp1

/-- `free(…)` from `AtCall`: back at `ret`, memory and the callee-saved registers unchanged. -/
theorem fre {os : OS} {Q : Proc → Prop} (hR : RestCut E d R) (hal : E.r.toNat % 16 = 8)
    (hC : AtCall E st w b nb Z d R ret s)
    (hk : ∀ s', PS E st w b nb Z s' → s'.regs.rbx = s.regs.rbx →
      Eventually (Proc.step denseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, Track4.Fn.denseFree⟩, os, none⟩ := by
  refine ProcSpec.call (Track4.Fn.dense_free_spec _ ret) (call0 hC hal) ?_
  rintro os' s' ⟨rfl, hret, hdm, hrom⟩
  exact hk s' (ret0 hR hC hret hdm hrom) hret.2.2.1.1

end Calls

/-! ## The chain -/

section Chain
variable (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
  (R : Mem 64 → Prop) (hR : RestCut E d R) (hal : E.r.toNat % 16 = 8) (hn : n < 2 ^ 30)
  (hnc : st.numcells ≤ n) {os : OS} {P : Proc → Prop}
  (K : ∀ m, Fin E st w dnSz dn A049 m → Eventually (Proc.step denseImage) P ⟨m, os, none⟩)
include hR hal hn hnc K

theorem zalB (m : MachineState) (hpc : m.pc = A049 569 + -28771)
    (hZ : ZallocB E st w dnSz dn d R A049 m.data) :
    Eventually (Proc.step denseImage) P ⟨m, os, none⟩ := by
  obtain ⟨b, nb, hC, hrdi, hw1, hd1, hd2⟩ := hZ
  rcases m with ⟨sd, pc⟩
  simp only at hpc hC hrdi
  subst hpc
  rw [call568]
  refine zal hR hal hC (4 * (n + 2)) hrdi (by omega) fun s' p hP hrax hp0 hp1 => ?_
  exact liftP (liftR (F := Fin E st w dnSz dn) fun hrip =>
    az2 E st w dnSz dn hrip hn hnc s' ⟨b, nb, p, hP, hrax, hp0, hp1, hw1, hd1, hd2⟩) K

theorem run26 (s : MachineData) (h : At26 E st w dnSz dn s) :
    Eventually (Proc.step denseImage) P ⟨⟨s, A049 26⟩, os, none⟩ := by
  refine liftP (liftR (F := Out2 E st w dnSz dn d R) fun hrip =>
    b26 E st w dnSz dn d R hR hrip hn hnc s h) ?_
  rintro m (hF | ⟨hpc, hB⟩ | ⟨hpc, hB⟩)
  · exact K m hF
  · obtain ⟨b, nb, hC, hrbx, hw1, hd1, hd2⟩ := hB
    rcases m with ⟨sd, pc⟩
    simp only at hpc hC hrbx
    subst hpc
    rw [call578]
    refine fre hR hal hC fun s' hP hrbx' => ?_
    refine liftP (liftR (F := ZB1 E st w dnSz dn d R) fun hrip =>
      af2 E st w dnSz dn d R hR hrip hn s'
        ⟨b, nb, hP, by rw [hrbx']; exact hrbx, hw1, hd1, hd2⟩) ?_
    rintro m ⟨hpc, hZ⟩
    exact zalB E st w dnSz dn d R hR hal hn hnc K m hpc hZ
  · exact zalB E st w dnSz dn d R hR hal hn hnc K m hpc hB

theorem zalW (m : MachineState) (hpc : m.pc = A049 23 + -26657)
    (hZ : ZallocW E st w dnSz dn d R A049 m.data) :
    Eventually (Proc.step denseImage) P ⟨m, os, none⟩ := by
  obtain ⟨b, nb, hC, hrdi, hd1, hd2⟩ := hZ
  rcases m with ⟨sd, pc⟩
  simp only at hpc hC hrdi
  subst hpc
  rw [call22]
  refine zal hR hal hC (4 * n) hrdi (by omega) fun s' p hP hrax hp0 hp1 => ?_
  refine liftP (liftR (F := fun A m => m.pc = A 26 ∧ At26 E st w dnSz dn m.data) fun hrip =>
    az1 E st w dnSz dn hrip hn s' ⟨b, nb, p, hP, hrax, hp0, hp1, hd1, hd2⟩) ?_
  rintro ⟨sd', pc'⟩ ⟨hpc', hA⟩
  simp only at hpc' hA
  subst hpc'
  exact run26 E st w dnSz dn d R hR hal hn hnc K sd' hA

/-- From the entry to the end of the init block. -/
theorem run0 (b : FrameF → Int) (nb : NaugraphF → Int)
    (hm : E.t.dmem =⋆ PMem E st w b nb (WZ nb ⋆ Junk)) (habs : Absent bitTbl 512 E.t.dmem)
    (hF : B0Facts E nb dnSz dn) :
    Eventually (Proc.step denseImage) P ⟨⟨E.t, A049 0⟩, os, none⟩ := by
  refine liftP (liftR (F := Out1 E st w dnSz dn d R) fun hrip =>
    b0 E st w dnSz dn d R hR hrip hn b nb hm habs hF) ?_
  rintro ⟨sd, pc⟩ (⟨hpc, hA⟩ | ⟨hpc, hB⟩ | ⟨hpc, hB⟩)
  · simp only at hpc hA
    subst hpc
    exact run26 E st w dnSz dn d R hR hal hn hnc K sd hA
  · obtain ⟨b, nb, hC, hrbx, hd1, hd2⟩ := hB
    simp only at hpc hC hrbx
    subst hpc
    rw [call585]
    refine fre hR hal hC fun s' hP hrbx' => ?_
    refine liftP (liftR (F := ZW1 E st w dnSz dn d R) fun hrip =>
      af1 E st w dnSz dn d R hR hrip hn s' ⟨b, nb, hP, by rw [hrbx']; exact hrbx, hd1, hd2⟩) ?_
    rintro m ⟨hpc, hZ⟩
    exact zalW E st w dnSz dn d R hR hal hn hnc K m hpc hZ
  · exact zalW E st w dnSz dn d R hR hal hn hnc K _ hpc hB

end Chain

end Track4.Fn.Refine1.Pro
