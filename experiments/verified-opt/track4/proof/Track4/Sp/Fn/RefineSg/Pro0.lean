import Track4.Sp.Fn.RefineSg.ProEntry
import Track4.Sp.Fn.RefineSg.Base
import Track4.Sp.Fn.Free
import Track4.Sp.Fn.Calloc
import Track4.Sp.Lib.Dispatch
import Track4.Sp.Fn.Search.Spec
import Track4.Fn.Refine.Prologue0

/-!
# `refine_sg`'s prologue, part 2: states, memory and the calls (directives 20-115)

The `DYNALLOC1`s and `PREPAREMARKS`s touch the frame, nausparse.c's statics, the callees'
stack and the heap: `PM` puts those in front of the rest `G`. `PB` is a state in the body
(`rsp = r - 184`), `PK` one at a callee's entry (the return address pushed at `r - 192`). The
registers the prologue keeps (`r12 = g`, `r14 = ptn`, `r15d = level`, `rbp = n`, `ebx = m`) are
callee-saved (`PRegs`); `r11 = lab` is spilled to slot `0x08` around each call.
`RomInv` is not carried by the states: the process-level steps keep it (`pro_lift`,
`pro_call`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch

/-! ## Memory and states -/

/-- The prologue's memory: the frame, nausparse.c's statics, the callees' 32 bytes below the
frame (the return-address slot and `nauty_zalloc`'s 24), the heap, the rest `G`. -/
abbrev PM (r : BitVec 64) (fr : RSF → Int) (b : NausparseF → Int) (G : Mem 64 → Prop) :
    Mem 64 → Prop :=
  (frameS r).At fr ⋆ (nausparseR.At b ⋆ (Owned 32 (r - 216#64) ⋆ (Track4.Sp.Heap ⋆ G)))

/-- At a callee's entry: the return address `ret` at `r - 192`, the callee's `24` bytes. -/
abbrev CM (r : BitVec 64) (fr : RSF → Int) (b : NausparseF → Int) (G : Mem 64 → Prop)
    (ret : Int64) : Mem 64 → Prop :=
  RetCell ret (r - 192#64) ⋆ (Owned 24 (r - 216#64) ⋆ ((frameS r).At fr ⋆
    (nausparseR.At b ⋆ (Track4.Sp.Heap ⋆ G))))

/-- The callee-saved registers the prologue keeps. -/
def PRegs (t : MachineData) (n M : Nat) (s : MachineData) : Prop :=
  s.regs.r12 = t.regs.rdi ∧ s.regs.r14 = t.regs.rdx ∧
    s.regs.r15.toBitVec.setWidth 32 = t.regs.rcx.toBitVec.setWidth 32 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 n ∧ s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 M

/-- The frame's saved registers and constant slots (`g->v`, `g->d`, `numcells`, `g->e`). -/
def FrC (t : MachineData) (L : SgLoc) (fr : RSF → Int) : Prop :=
  Saved t fr ∧ BitVec.ofInt 64 (fr .s50) = L.v ∧ BitVec.ofInt 64 (fr .s58) = L.d ∧
    BitVec.ofInt 64 (fr .s60) = t.regs.r8.toBitVec ∧ BitVec.ofInt 64 (fr .s68) = L.e

/-- Slot `0x08` holds `lab` (spilled `r11`). -/
def S08 (t : MachineData) (fr : RSF → Int) : Prop :=
  BitVec.ofInt 64 (fr .s08) = t.regs.rsi.toBitVec

/-- A state in the body. -/
structure PB (t : MachineData) (n M : Nat) (L : SgLoc) (fr : RSF → Int) (b : NausparseF → Int)
    (G : Mem 64 → Prop) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 184#64
  df : s.df = false
  mem : s.dmem =⋆ PM t.regs.rsp.toBitVec fr b G
  fc : FrC t L fr
  regs : PRegs t n M s

/-- At a callee's entry, called from the body to return to `ret`. -/
structure PK (t : MachineData) (n M : Nat) (L : SgLoc) (fr : RSF → Int) (b : NausparseF → Int)
    (G : Mem 64 → Prop) (ret : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 192#64
  df : s.df = false
  mem : s.dmem =⋆ CM t.regs.rsp.toBitVec fr b G ret
  fc : FrC t L fr
  regs : PRegs t n M s

theorem frC_set {t : MachineData} {L : SgLoc} {fr : RSF → Int} (h : FrC t L fr) {f : RSF}
    (hf : f ≠ .rbx ∧ f ≠ .rbp ∧ f ≠ .r12 ∧ f ≠ .r13 ∧ f ≠ .r14 ∧ f ≠ .r15 ∧ f ≠ .s50 ∧
      f ≠ .s58 ∧ f ≠ .s60 ∧ f ≠ .s68) (v : Int) : FrC t L (setF fr f v) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hf
  exact ⟨⟨by rw [setF_ne _ _ (Ne.symm e1)]; exact h1, by rw [setF_ne _ _ (Ne.symm e2)]; exact h2,
    by rw [setF_ne _ _ (Ne.symm e3)]; exact h3, by rw [setF_ne _ _ (Ne.symm e4)]; exact h4,
    by rw [setF_ne _ _ (Ne.symm e5)]; exact h5, by rw [setF_ne _ _ (Ne.symm e6)]; exact h6⟩,
    by rw [setF_ne _ _ (Ne.symm e7)]; exact h7, by rw [setF_ne _ _ (Ne.symm e8)]; exact h8,
    by rw [setF_ne _ _ (Ne.symm e9)]; exact h9, by rw [setF_ne _ _ (Ne.symm e10)]; exact h10⟩

theorem frC_s08 {t : MachineData} {L : SgLoc} {fr : RSF → Int} (h : FrC t L fr) (v : Int) :
    FrC t L (setF fr .s08 v) := frC_set h (by decide) v

theorem s08_set (t : MachineData) (fr : RSF → Int) (x : UInt64) (hx : x = t.regs.rsi) :
    S08 t (setF fr .s08 x.toBitVec.toInt) := by
  subst hx; unfold S08; rw [setF_self, BitVec.ofInt_toInt]

theorem nausparse_width (f : NausparseF) : nausparseR.width f = 8 := rfl

section MemL
variable {r : BitVec 64} {fr : RSF → Int} {b : NausparseF → Int} {G : Mem 64 → Prop} {m : Mem 64}

theorem PM_nb (r : BitVec 64) (fr : RSF → Int) (b : NausparseF → Int) (G : Mem 64 → Prop) :
    PM r fr b G = nausparseR.At b ⋆ ((frameS r).At fr ⋆ (Owned 32 (r - 216#64) ⋆
      (Track4.Sp.Heap ⋆ G))) := by
  unfold PM; rw [sep_comm_l]

theorem pm_nb_load (h : m =⋆ PM r fr b G) (f : NausparseF) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (b f)).At (nausparseR.addr f)) ⋆ F := by
  rw [PM_nb] at h
  exact ⟨_, nausparseR.load h f⟩

theorem pm_nb_store (h : m =⋆ PM r fr b G) (f : NausparseF) {x : BitVec 64} {v : Int}
    {m' : Mem 64} (hm' : m.storeInt x 8 v = m') (hx : x = nausparseR.addr f) :
    m' =⋆ PM r fr (setF b f v) G := by
  subst hm' hx
  rw [PM_nb] at h ⊢
  exact nausparseR.store h f v

theorem pm_fr_load (h : m =⋆ PM r fr b G) (f : RSF) :
    ∃ F, m =⋆ Eq ((Int.toBytes f.width (fr f)).At (r - 184#64 + BitVec.ofNat 64 f.off)) ⋆ F :=
  ⟨_, (frameS r).load h f⟩

theorem pm_fr_store (h : m =⋆ PM r fr b G) (f : RSF) {x : BitVec 64} {k : Nat} {v : Int}
    {m' : Mem 64} (hm' : m.storeInt x k v = m') (hx : x = r - 184#64 + BitVec.ofNat 64 f.off)
    (hk : f.width = k) : m' =⋆ PM r (setF fr f v) b G := by
  subst hm' hx hk
  exact (frameS r).store h f v

/-- A component of `G`, 2 bytes wide (the mark stamps). -/
theorem pm_g_store2 {a : BitVec 64} {v0 : Int} {G' : Mem 64 → Prop}
    (h : m =⋆ PM r fr b (cell 2 a v0 ⋆ G')) (v : Int) :
    m.storeInt a 2 v =⋆ PM r fr b (cell 2 a v ⋆ G') := by
  unfold PM at h ⊢
  have e : ∀ C : Mem 64 → Prop, (frameS r).At fr ⋆ (nausparseR.At b ⋆ (Owned 32 (r - 216#64) ⋆
      (Track4.Sp.Heap ⋆ (C ⋆ G')))) = C ⋆ ((frameS r).At fr ⋆ (nausparseR.At b ⋆
      (Owned 32 (r - 216#64) ⋆ (Track4.Sp.Heap ⋆ G')))) := fun C => by ac_rfl
  rw [e] at h ⊢
  exact Mem.storeInt_sep _ _ _ _ _ ⟨h, Int.toBytes_length _ _⟩ _

/-- The callees' stack cut at the return-address slot `r - 192`. -/
theorem pm_cut (h : m =⋆ PM r fr b G) :
    m =⋆ Owned 8 (r - 192#64) ⋆ (Owned 24 (r - 216#64) ⋆ ((frameS r).At fr ⋆
      (nausparseR.At b ⋆ (Track4.Sp.Heap ⋆ G)))) := by
  unfold PM at h
  rw [show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show r - 216#64 + BitVec.ofNat 64 24 = r - 192#64 by bv_omega] at h
  have e : (frameS r).At fr ⋆ (nausparseR.At b ⋆ ((Owned 24 (r - 216#64) ⋆
      Owned 8 (r - 192#64)) ⋆ (Track4.Sp.Heap ⋆ G))) =
      Owned 8 (r - 192#64) ⋆ (Owned 24 (r - 216#64) ⋆ ((frameS r).At fr ⋆
      (nausparseR.At b ⋆ (Track4.Sp.Heap ⋆ G)))) := by ac_rfl
  rw [e] at h; exact h

/-- The `call`'s push of the return address. -/
theorem pm_push_ret (h : m =⋆ PM r fr b G) (ret : Int64) {x : BitVec 64} {m' : Mem 64}
    (hm' : m.storeInt x 8 ret.toBitVec.toInt = m') (hx : x = r - 192#64) :
    m' =⋆ CM r fr b G ret := by
  subst hm' hx
  obtain ⟨bs, hbs, hmc⟩ := Owned.elim (pm_cut h)
  exact Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _

end MemL

/-! ## The calls, in the process -/

theorem pro_own32 (r : BitVec 64) :
    Owned 32 (r - 216#64) = Owned 24 (r - 216#64) ⋆ Owned 8 (r - 192#64) := by
  rw [show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show r - 216#64 + BitVec.ofNat 64 24 = r - 192#64 by bv_omega]

theorem pregs_saved {t s s' : MachineData} {n M : Nat} (h : PRegs t n M s) (hs : SavedRegs s s') :
    PRegs t n M s' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hs
  exact ⟨e3.trans h1, e5.trans h2, by rw [e6]; exact h3, by rw [e2]; exact h4, by rw [e1]; exact h5⟩

/-- **A Kraken segment in the process, keeping `RomInv`** (as `Doref.lift_romInv`). -/
theorem pro_lift {Q : MachineState → Prop} {P : Proc → Prop} {m : MachineState} {os : OS}
    (h : Eventually (step1 sparseProg.toExecutable) Q m)
    (hs : RomInv sparseImage.romMem sparseBit 512 m.data)
    (hQ : ∀ m', Q m' → RomInv sparseImage.romMem sparseBit 512 m'.data →
      Eventually (Proc.step sparseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨m, os, none⟩ := by
  have h1 := eventually_romInv Track4.Sp.Search.sparse_sparseBit_inRom
    (lift (img := sparseImage) (P := fun σ => σ.exit = none ∧ σ.os = os ∧ Q σ.m)
      (by rw [sparseImage_exe]; exact h) fun m' hm' => .done _ ⟨rfl, rfl, hm'⟩) hs
  refine eventually_trans _ _ _ _ h1 fun ⟨m', os', e⟩ ⟨⟨he, hos, hq⟩, hr⟩ => ?_
  simp only at he hos hq hr
  subst he hos
  exact hQ m' hq hr

/-- `nauty_zalloc(sz)` from the body: back at `ret` with `sz` zero bytes at `p`, `p` 16-aligned. -/
theorem pro_zal16 {t : MachineData} {n M : Nat} {L : SgLoc} {fr : RSF → Int}
    {b : NausparseF → Int} {G : Mem 64 → Prop} {ret : Int64} {s : MachineData} {os : OS}
    {Q : Proc → Prop} (sz : Nat) (h : PK t n M L fr b G ret s)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hrdi : s.regs.rdi.toNat = sz)
    (hsz : sz ≤ 2 ^ 40) (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s' (p : Nat), PB t n M L fr b (Zeros sz (BitVec.ofNat 64 p) ⋆ G) s' →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 p → 0 < p → p + sz ≤ 2 ^ 47 →
      RomInv sparseImage.romMem sparseBit 512 s' → p % 16 = 0 →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sparseNautyZalloc⟩, os, none⟩ := by
  obtain ⟨hrsp, hdf, hm, hfc, hrg⟩ := h
  have hcall : SysV.Call 24 (Track4.Sp.Heap ⋆ ((frameS t.regs.rsp.toBitVec).At fr ⋆
      (nausparseR.At b ⋆ G))) ret s := by
    refine ⟨?_, hdf, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hrsp, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt
      omega
    · rw [hrsp, Reserve, show t.regs.rsp.toBitVec - 192#64 - BitVec.ofNat 64 24 =
        t.regs.rsp.toBitVec - 216#64 by bv_omega]
      have e : CM t.regs.rsp.toBitVec fr b G ret = RetCell ret (t.regs.rsp.toBitVec - 192#64) ⋆
          (Owned 24 (t.regs.rsp.toBitVec - 216#64) ⋆ (Track4.Sp.Heap ⋆
            ((frameS t.regs.rsp.toBitVec).At fr ⋆ (nausparseR.At b ⋆ G)))) := by
        unfold CM; ac_rfl
      rw [e] at hm; exact hm
  refine ProcSpec.call (ProcSpec.romInv (sparse_nauty_zalloc_spec sz _ ret)
    Track4.Sp.Search.sparse_sparseBit_inRom) ⟨⟨hcall, hrdi, hsz⟩, hrom⟩ ?_
  rintro os' s' ⟨⟨rfl, p, hrax, hp16, hp0, hp1, hret⟩, hrom'⟩
  obtain ⟨hrsp', hdf', hsv, hm'⟩ := hret
  refine hk s' p ⟨by rw [hrsp', hrsp]; bv_omega, hdf', ?_, hfc, pregs_saved hrg hsv⟩ hrax hp0 hp1
    hrom' hp16
  rw [hrsp, Reserve, show t.regs.rsp.toBitVec - 192#64 - BitVec.ofNat 64 24 =
    t.regs.rsp.toBitVec - 216#64 by bv_omega] at hm'
  have e : Owned 8 (t.regs.rsp.toBitVec - 192#64) ⋆ (Owned 24 (t.regs.rsp.toBitVec - 216#64) ⋆
      (Track4.Sp.Heap ⋆ (Zeros sz (BitVec.ofNat 64 p) ⋆ ((frameS t.regs.rsp.toBitVec).At fr ⋆
        (nausparseR.At b ⋆ G))))) =
      PM t.regs.rsp.toBitVec fr b (Zeros sz (BitVec.ofNat 64 p) ⋆ G) := by
    unfold PM; rw [pro_own32]; ac_rfl
  rw [e] at hm'; exact hm'

/-- `nauty_zalloc(sz)` from the body: back at `ret` with `sz` zero bytes at `p`. -/
theorem pro_zal {t : MachineData} {n M : Nat} {L : SgLoc} {fr : RSF → Int}
    {b : NausparseF → Int} {G : Mem 64 → Prop} {ret : Int64} {s : MachineData} {os : OS}
    {Q : Proc → Prop} (sz : Nat) (h : PK t n M L fr b G ret s)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hrdi : s.regs.rdi.toNat = sz)
    (hsz : sz ≤ 2 ^ 40) (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s' (p : Nat), PB t n M L fr b (Zeros sz (BitVec.ofNat 64 p) ⋆ G) s' →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 p → 0 < p → p + sz ≤ 2 ^ 47 →
      RomInv sparseImage.romMem sparseBit 512 s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sparseNautyZalloc⟩, os, none⟩ :=
  pro_zal16 sz h hal hrdi hsz hrom fun s' p hB hrax hp0 hp1 hrom' _ => hk s' p hB hrax hp0 hp1 hrom'

/-- `free(…)` from the body: back at `ret`, memory unchanged. -/
theorem pro_fre {t : MachineData} {n M : Nat} {L : SgLoc} {fr : RSF → Int}
    {b : NausparseF → Int} {G : Mem 64 → Prop} {ret : Int64} {s : MachineData} {os : OS}
    {Q : Proc → Prop} (h : PK t n M L fr b G ret s)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s', PB t n M L fr b G s' → RomInv sparseImage.romMem sparseBit 512 s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sparseFree⟩, os, none⟩ := by
  obtain ⟨hrsp, hdf, hm, hfc, hrg⟩ := h
  have hcall : SysV.Call 0 (Owned 24 (t.regs.rsp.toBitVec - 216#64) ⋆
      ((frameS t.regs.rsp.toBitVec).At fr ⋆ (nausparseR.At b ⋆ (Track4.Sp.Heap ⋆ G)))) ret s := by
    refine ⟨?_, hdf, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hrsp, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt
      omega
    · rw [hrsp, Reserve, Owned.zero, emp_sep]; exact hm
  refine ProcSpec.call (ProcSpec.romInv (sparse_free_spec _ ret)
    Track4.Sp.Search.sparse_sparseBit_inRom) ⟨hcall, hrom⟩ ?_
  rintro os' s' ⟨⟨rfl, hret, -, -⟩, hrom'⟩
  obtain ⟨hrsp', hdf', hsv, hm'⟩ := hret
  refine hk s' ⟨by rw [hrsp', hrsp]; bv_omega, hdf', ?_, hfc, pregs_saved hrg hsv⟩ hrom'
  rw [hrsp, Reserve, Owned.zero, emp_sep] at hm'
  have e : Owned 8 (t.regs.rsp.toBitVec - 192#64) ⋆ (Owned 24 (t.regs.rsp.toBitVec - 216#64) ⋆
      ((frameS t.regs.rsp.toBitVec).At fr ⋆ (nausparseR.At b ⋆ (Track4.Sp.Heap ⋆ G)))) =
      PM t.regs.rsp.toBitVec fr b G := by
    unfold PM; rw [pro_own32]; ac_rfl
  rw [e] at hm'; exact hm'

/-! ## Fresh blocks: the old one goes to the heap -/

theorem pb_mem {t : MachineData} {n M : Nat} {L : SgLoc} {fr : RSF → Int} {b : NausparseF → Int}
    {G G' : Mem 64 → Prop} {s : MachineData} (h : PB t n M L fr b G s)
    (k : ∀ m, (Track4.Sp.Heap ⋆ G) m → (Track4.Sp.Heap ⋆ G') m) : PB t n M L fr b G' s :=
  ⟨h.rsp, h.df, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) k h) h) h.mem, h.fc, h.regs⟩

/-- `Z ⋆ (O ⋆ G1)` with the heap absorbing `O` and `Z` becoming `N`. -/
theorem heap_fresh {Z O N G1 : Mem 64 → Prop} (hZ : ∀ m, Z m → N m) (m : Mem 64)
    (h : (Track4.Sp.Heap ⋆ (Z ⋆ (O ⋆ G1))) m) : (Track4.Sp.Heap ⋆ (N ⋆ G1)) m := by
  have e : Track4.Sp.Heap ⋆ (Z ⋆ (O ⋆ G1)) = Track4.Sp.Heap ⋆ O ⋆ (Z ⋆ G1) := by ac_rfl
  rw [e] at h
  have h1 := Track4.Sp.Heap.absorb h
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono hZ (fun _ h => h) h) h1

theorem zeros_owned {k : Nat} {a : BitVec 64} {m : Mem 64} (h : Zeros k a m) : Owned k a m := by
  have := Track4.Sp.Owned.of_eq h
  rwa [List.length_replicate] at this

/-- A fresh `DynBlock`. -/
theorem zeros_dyn {k n p : Nat} (hp : p + k * n ≤ 2 ^ 47) (m : Mem 64)
    (h : Zeros (k * n) (BitVec.ofNat 64 p) m) : DynBlock k (n : Int) (p : Int) m := by
  refine ⟨by omega, Or.inr ⟨by omega, by simp; omega⟩, ?_⟩
  rw [BitVec.ofInt_natCast, Int.toNat_natCast]
  exact zeros_owned h

/-- A fresh `HitsAt` (all zeros). -/
theorem zeros_hits {n p : Nat} (hp : p + 4 * n ≤ 2 ^ 47) (m : Mem 64)
    (h : Zeros (4 * n) (BitVec.ofNat 64 p) m) : HitsAt (n : Int) (p : Int) m := by
  refine ⟨fun _ => 0, fun _ _ => by simp, by omega, Or.inr ⟨by omega, by simp; omega⟩, ?_⟩
  rw [BitVec.ofInt_natCast, Int.toNat_natCast, ← Track4.Sp.CellsAt.zeros 4 n _ (by omega)]
  exact h

/-! ## Call targets -/

theorem sA_tgt {k : Nat} (hk : k ≤ 1555) {d x : Int64} (h : (sgA k + d).toBitVec = x.toBitVec) :
    sA k + d = x := by
  rw [sA, ← chunk060_addrOf k hk]; exact Int64.toBitVec_inj.1 h

theorem zalloc_bv : sparseNautyZalloc.toBitVec = 0x402070#64 := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide +kernel

theorem free_bv : sparseFree.toBitVec = 0x401e70#64 := by
  rw [sparseFree, ← chunk008_addrOf' 0 (by decide)]; decide +kernel

theorem tZ29 : sA 30 + -35402 = sparseNautyZalloc := sA_tgt (by omega) (by rw [calls_sgA.c29, zalloc_bv])
theorem tZ44 : sA 45 + -35469 = sparseNautyZalloc := sA_tgt (by omega) (by rw [calls_sgA.c44, zalloc_bv])
theorem tZ59 : sA 60 + -35536 = sparseNautyZalloc := sA_tgt (by omega) (by rw [calls_sgA.c59, zalloc_bv])
theorem tZ74 : sA 75 + -35603 = sparseNautyZalloc := sA_tgt (by omega) (by rw [calls_sgA.c74, zalloc_bv])
theorem tZ90 : sA 91 + -35674 = sparseNautyZalloc := sA_tgt (by omega) (by rw [calls_sgA.c90, zalloc_bv])
theorem tZ108 : sA 109 + -35759 = sparseNautyZalloc := sA_tgt (by omega) (by rw [calls_sgA.c108, zalloc_bv])
theorem tF314 : sA 315 + -37033 = sparseFree := sA_tgt (by omega) (by rw [calls_sgA.c314, free_bv])
theorem tF1242 : sA 1243 + -40701 = sparseFree := sA_tgt (by omega) (by rw [calls_sgA.c1242, free_bv])
theorem tF1248 : sA 1249 + -40728 = sparseFree := sA_tgt (by omega) (by rw [calls_sgA.c1248, free_bv])
theorem tF1254 : sA 1255 + -40755 = sparseFree := sA_tgt (by omega) (by rw [calls_sgA.c1254, free_bv])
theorem tF1259 : sA 1260 + -40775 = sparseFree := sA_tgt (by omega) (by rw [calls_sgA.c1259, free_bv])
theorem tF1264 : sA 1265 + -40795 = sparseFree := sA_tgt (by omega) (by rw [calls_sgA.c1264, free_bv])

end Track4.Sp.Fn.RefineSg
