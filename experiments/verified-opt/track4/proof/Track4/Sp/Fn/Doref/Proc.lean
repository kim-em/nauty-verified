import Track4.Sp.Fn.Doref.Glue
import Track4.Sp.Fn.Doref.Ref
import Track4.Sp.Fn.Doref.Tail
import Track4.Sp.Fn.Search.Spec

/-!
# `doref` in the process: the `refproc` call and the return

* `Cfg`: the contract's parameters; `Cfg.Goal`: the contract's postcondition, as a predicate on
  the process.
* `ref_proc`: from `refproc`'s entry (`RefAt`), through `refproc`'s contract (`Cfg.Ref`), the
  tail (`seg_tail`, the `invarproc` block not taken) and the `ret`, to the postcondition.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Doref

open Track4.Sparse Track4.Sp.NautyState Track4.Sp.RefineC
open Track4.SparseDispatch (sparseBit NausparseAt)

/-- `doref`'s parameters: `refine`'s (Clight `refineSpec`'s), `qinvar` (`pq`), the stack
arguments `refproc` (`rp`), `mininvarlev`, `maxinvarlev`, the reservation `176 + d`, the frame
and the return address. -/
structure Cfg where
  n : Nat
  ctx : Hex.SparseGraph n
  g : BitVec 64
  gl : SgLoc
  M : Nat
  pl : BitVec 64
  pp : BitVec 64
  level : Nat
  pnc : BitVec 64
  pq : BitVec 64
  pcnt : BitVec 64
  pact : BitVec 64
  pcode : BitVec 64
  lab : Array Nat
  ptn : Array Nat
  active : Hex.GraphIso.Nauty.VSet n
  numcells : Nat
  dnSz : Int
  dn : Int
  rp : Int
  mi : Int
  ma : Int
  R : Mem 64 → Prop
  ra : Int64

namespace Cfg
variable (C : Cfg)

/-- `refproc`'s stack depth: `refine_sg`'s. -/
abbrev d (_C : Cfg) : Nat := refineSgD

/-- The run's fixed parameters, from the entry `rsp` `r`. -/
def P (r : BitVec 64) : DP := ⟨r, C.d, C.ra, C.pcnt, C.pact, C.pcode, C.rp, C.mi, C.ma, C.M, C.n⟩

/-- `refproc`'s result. -/
noncomputable def res : Hex.GraphIso.Nauty.Sparse.RefineSt C.n :=
  Track4.Sp.Hx.refine C.ctx C.level C.lab C.ptn C.active C.numcells

/-- `refine`'s memory at the entry, `*code`, `*qinvar` and the frame. -/
def W0 : Mem 64 → Prop :=
  RefineMemS C.ctx C.g C.gl C.M C.pl C.pp C.pnc C.pcnt C.pact
    C.lab C.ptn C.active C.numcells C.dnSz C.dn ⋆ (Owned 4 C.pcode ⋆ (Owned 4 C.pq ⋆ C.R))

/-- The memory at the `ret`. -/
def Fin : Mem 64 → Prop :=
  RefineMemS C.ctx C.g C.gl C.M C.pl C.pp C.pnc C.pcnt C.pact C.res.lab C.res.ptn C.res.active C.res.numcells C.dnSz C.dn ⋆
    (cell 4 C.pcode C.res.longcode ⋆ (cell 4 C.pq 0 ⋆ (NautilAt ⋆ (Heap ⋆ C.R))))

/-- The postcondition on the machine. -/
def Post (t s : MachineData) : Prop :=
  SysV.Ret (176 + C.d) (DArgs t.regs.rsp.toBitVec C.pcnt C.pact C.pcode C.rp C.mi C.ma C.M C.n ⋆
    C.Fin) C.ra t s

/-- The postcondition on the process. -/
def Goal (os : OS) (t : MachineData) (σ : Proc) : Prop :=
  σ.exit = none ∧ σ.m.pc = C.ra ∧ σ.os = os ∧ C.Post t σ.m.data

/-- `refproc` satisfies `refine_sg`'s contract (`RefineSgC`), for every frame and return
address, and its extra preconditions (`SRefinePre`, the `lab` pointer's bounds) hold. -/
def Ref : Prop :=
  (SRefinePre C.n C.level C.lab C.ptn C.active C.numcells ∧
    4 ≤ C.pl.toNat ∧ C.pl.toNat + 4 * C.n ≤ 2 ^ 47) ∧
  ∀ (R' : Mem 64 → Prop) (ra' : Int64),
    RefineSgC (Int64.ofBitVec (BitVec.ofInt 64 C.rp)) C.ctx C.g C.gl C.M C.pl C.pp
      C.level C.pnc C.pcnt C.pact C.pcode C.lab C.ptn C.active C.numcells C.dnSz C.dn R' ra'

/-- The register arguments at the entry `t`. -/
structure Args (t : MachineData) : Prop where
  rdi : t.regs.rdi.toBitVec = C.g
  rsi : t.regs.rsi.toBitVec = C.pl
  rdx : t.regs.rdx.toBitVec = C.pp
  rcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 C.level
  r8 : t.regs.r8.toBitVec = C.pnc
  r9 : t.regs.r9.toBitVec = C.pq

end Cfg

/-- The saved-register slots, with `qinvar` in `ws 0`. -/
def WS (t : MachineData) (ws : Nat → Int) : Nat → Int := upd (wsE t ws) 0 t.regs.r9.toBitVec.toInt

/-- The locals `lab`, `numcells`, `g`. -/
def VsOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 6 = t.regs.rsi.toBitVec.toInt ∧ vs 7 = t.regs.r8.toBitVec.toInt ∧
    vs 8 = t.regs.rdi.toBitVec.toInt

/-- The registers the body keeps, from the entry `t`. -/
structure Mid (C : Cfg) (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 136
  df : s.df = false
  rbx : s.regs.rbx.toBitVec = 0
  r13 : s.regs.r13.toBitVec.setWidth 32 = t.regs.rcx.toBitVec.setWidth 32
  r14 : s.regs.r14.toBitVec = t.regs.rdx.toBitVec
  r15 : s.regs.r15.toBitVec = C.pact

/-- nautil.c's statics from the three cells. -/
def nautilB (lo c q : Int) : NautilF → Int
  | .labelorg => lo
  | .workpermSz => c
  | .workperm => q

theorem nautilAt_of {lo c q : Int} {m : Mem 64}
    (h : ((cell 4 0x43439c#64 lo ⋆ (cell 8 0x4343a0#64 c ⋆ cell 8 0x4343a8#64 q)) ⋆
      DynBlock 4 c q) m) : NautilAt m :=
  ⟨nautilB lo c q, by rw [nautil_cells]; exact h⟩

theorem bit_rom : InRom sparseImage.romMem sparseBit 512 := Track4.Sp.Search.sparse_sparseBit_inRom

theorem u64_of {x y : UInt64} (h : x.toBitVec = BitVec.ofInt 64 y.toBitVec.toInt) : x = y := by
  rw [BitVec.ofInt_toInt] at h
  exact UInt64.toBitVec_inj.mp h

/-- A segment of `chunk042` in the process, keeping `RomInv`. -/
theorem run042 {Q : MachineState → Prop} {G : Proc → Prop} {m : MachineState} {os : OS}
    (h : letI := chunk042_layout; Eventually (step1 chunk042.toExecutable) Q m)
    (hs : RomInv sparseImage.romMem sparseBit 512 m.data)
    (hQ : ∀ m', Q m' → RomInv sparseImage.romMem sparseBit 512 m'.data →
      Eventually (Proc.step sparseImage) G ⟨m', os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨m, os, none⟩ :=
  lift_romInv bit_rom (by rw [sparseImage_exe]; exact chunk042_eventually' h) hs hQ

/-- The memory of the body before `refproc`: `XW` the `workperm` pair, the heap, `labelorg`, the
block and `W0`. -/
def XB (C : Cfg) (lo c q : Int) : Mem 64 → Prop :=
  XW c q (Heap ⋆ (cell 4 0x43439c#64 lo ⋆ (DynBlock 4 c q ⋆ C.W0)))

set_option maxHeartbeats 1000000 in
/-- **From `refproc`'s entry to the postcondition.** -/
theorem ref_proc (C : Cfg) (hC : C.Ref) (os : OS) (t : MachineData) (ws0 : Nat → Int)
    (hA : C.Args t) (hpre : RefinePre C.n C.M C.level C.lab C.ptn C.numcells)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hd : C.d < 2 ^ 32)
    (s : MachineData) (hs : Mid C t s) (vs : Nat → Int) (hv : VsOk t vs) (lo c q : Int)
    (st : MachineState)
    (hst : RefAt (C.P t.regs.rsp.toBitVec) s vs (WS t ws0) (XB C lo c q) st)
    (hinv : RomInv sparseImage.romMem sparseBit 512 st.data) :
    Eventually (Proc.step sparseImage) (C.Goal os t) ⟨st, os, none⟩ := by
  obtain ⟨d0, pc0⟩ := st
  obtain ⟨hpc, hrsp, hdf, hrbx, -, -, -, hr15, hrdi, hrsi, hrdx, hrcx, hr8, hr9, vs1, hvs1, hv0,
    hv1, hv2, hv3, hv4, hm⟩ := hst
  simp only at hpc hrsp hdf hrbx hr15 hrdi hrsi hrdx hrcx hr8 hr9 hm hinv
  subst hpc
  have hm1 := body_mono hm (X' := RefineMemS C.ctx C.g C.gl C.M C.pl C.pp C.pnc C.pcnt C.pact
      C.lab C.ptn C.active C.numcells C.dnSz C.dn ⋆ (Owned 4 C.pcode ⋆ (Heap ⋆
      XW c q (cell 4 0x43439c#64 lo ⋆ (DynBlock 4 c q ⋆ (Owned 4 C.pq ⋆ C.R))))))
    (fun _ h => dsep_conv (by simp only [XB, XW, Cfg.W0]; ac_rfl) h)
  have hcall := ref_call_mem (C.P t.regs.rsp.toBitVec) vs1 (WS t ws0) hm1 hv0
    (by rw [hv1, hs.r15]; exact toBytes_toInt (n := 8) C.pact)
    (by rw [hv2, toBytes_toInt (n := 8)]; simp [Cfg.P, ptr])
    hv3 hv4
  rw [← hrsp] at hcall
  obtain ⟨hinvr, hinva⟩ := hinv
  refine call_romInv bit_rom (hC.2 _ refRet)
    ⟨⟨by show d0.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp]; simp only [Cfg.P]; bv_omega,
      by rw [hdf, hs.df], hcall⟩,
     by rw [hrdi, hv.2.2, BitVec.ofInt_toInt, hA.rdi],
     by rw [hrsi, hv.1, BitVec.ofInt_toInt, hA.rsi],
     by rw [hrdx, hs.r14, hA.rdx],
     by rw [hrcx, hs.r13, hA.rcx],
     by rw [hr8, hv.2.1, BitVec.ofInt_toInt, hA.r8],
     hr9, ⟨hinvr, hinva⟩, hpre, hC.1⟩ ⟨hinvr, hinva⟩ ?_
  rintro os' s' ⟨rfl, ⟨hrsp', hdf', hsv, hm'⟩, -⟩ hinv'
  rw [hrsp] at hm' hrsp'
  obtain ⟨vs2, -, hb⟩ := ref_ret_mem (C.P t.regs.rsp.toBitVec) vs1 (WS t ws0) hm'
  have hb2 := body_mono hb (X' := Owned 4 C.pq ⋆ (RefineMemS C.ctx C.g C.gl C.M C.pl C.pp C.pnc
      C.pcnt C.pact C.res.lab C.res.ptn C.res.active C.res.numcells C.dnSz C.dn ⋆ (cell 4 C.pcode C.res.longcode ⋆ (Heap ⋆
      XW c q (cell 4 0x43439c#64 lo ⋆ (DynBlock 4 c q ⋆ C.R))))))
    (fun _ h => dsep_conv (by simp only [Cfg.res, XW]; ac_rfl) h)
  have hw0 : WS t ws0 0 = C.pq.toInt := by simp [WS, upd, hA.r9]
  refine run042 (seg_tail (C.P t.regs.rsp.toBitVec) s' vs2 (WS t ws0) C.pq _
    (by rw [hrsp']; simp only [Cfg.P]; bv_omega) (by rw [hsv.1, hrbx]; exact hs.rbx) hw0 hb2)
    hinv' ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hbx, hbp, h12, h13, h14, h15, hm2⟩ -
  simp only at hpc2 hrsp2 hdf2 hbx hbp h12 h13 h14 h15 hm2
  refine .done _ ⟨rfl, hpc2, rfl, hrsp2, by rw [hdf2, hdf'], ?_, ?_⟩
  · simp only [WS, wsE, upd] at hbx hbp h12 h13 h14 h15
    exact ⟨u64_of hbx, u64_of hbp, u64_of h12, u64_of h13, u64_of h14, u64_of h15⟩
  · have hr := ret_mem (C.P t.regs.rsp.toBitVec) hd hm2
    refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono (fun _ h => h) (fun _ h => ?_) h) h) hr
    have h' : (((cell 4 0x43439c#64 lo ⋆ (cell 8 0x4343a0#64 c ⋆ cell 8 0x4343a8#64 q)) ⋆
        DynBlock 4 c q) ⋆ (RefineMemS C.ctx C.g C.gl C.M C.pl C.pp C.pnc C.pcnt C.pact C.res.lab C.res.ptn C.res.active C.res.numcells C.dnSz
        C.dn ⋆ (cell 4 C.pcode C.res.longcode ⋆ (cell 4 C.pq 0 ⋆ (Heap ⋆ C.R))))) _ :=
      dsep_conv (by simp only [XW]; ac_rfl) h
    have h'' : (NautilAt ⋆ (RefineMemS C.ctx C.g C.gl C.M C.pl C.pp C.pnc C.pcnt C.pact C.res.lab C.res.ptn C.res.active C.res.numcells C.dnSz
        C.dn ⋆ (cell 4 C.pcode C.res.longcode ⋆ (cell 4 C.pq 0 ⋆ (Heap ⋆ C.R))))) _ :=
      sep_mono (fun _ h => nautilAt_of h) (fun _ h => h) h'
    exact dsep_conv (by simp only [Cfg.Fin]; ac_rfl) h''

end Track4.Sp.Fn.Doref
