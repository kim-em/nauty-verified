import Track4.Fn.T3Refa.Contract
import Track4.Fn.T3Refa.GrowWS
import Track4.Fn.T3Refa.GrowB
import Track4.Fn.T3Refa.GrowPP
import Track4.Fn.Free
import Track4.Fn.Calloc

/-!
# `t3_refa`'s grow path in the process: the three `DYNALLOC1`s (Tier C)

The block lemmas of `GrowWS.lean` and `GrowB.lean` run in the dense image (`g_run`) and chained
through the contracts of `free` (`g_fre`) and `nauty_zalloc` (`g_zal`). Before each
`nauty_zalloc` the old block goes back to the heap (`Heap.absorb`: `free` is a no-op); after it,
the fresh zero block is the new `DynBlock` (`g_buildW`, `g_buildS`, `g_buildB`). `g_st1`,
`g_st2`, `g_st3`: one `DYNALLOC1` each, from its head to the next one's. `alloc_error` is not
reached: `nauty_zalloc` returns a non-null block (`g_wp`, `g_sp`, `g_bp`).
-/

namespace Track3.Refa

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 Track4.Dense
open Track4.NautyState (setF NaugraphF naugraphR DynBlock)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## Addresses -/

/-- `chunk060`'s directive addresses. -/
noncomputable abbrev gA (k : Nat) : Int64 :=
  (letI := chunk060_layout; chunk060.toExecutable.addrOf k)

/-- A block proof on `refaProg`, for any layout, run in the process with `chunk060`'s
addresses. -/
theorem g_run {F : (Nat → Int64) → MachineState → Prop} {s : MachineData} {k : Nat} {os : OS}
    {Q : Proc → Prop}
    (h : ∀ [WellFormedLayout refaProg],
      Eventually (step1 refaProg.toExecutable) (F fun j => refaProg.toExecutable.addrOf j)
        ⟨s, refaProg.toExecutable.addrOf k⟩)
    (hk : ∀ m, F gA m → Eventually (Proc.step denseImage) Q ⟨m, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, gA k⟩, os, none⟩ := by
  have key : ∀ (q : Program), q = refaProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable) (F fun j => q.toExecutable.addrOf j)
        ⟨s, q.toExecutable.addrOf k⟩ := by
    intro q hq; subst hq; intro _; exact h
  exact lift (img := denseImage)
    (by rw [denseImage_exe]; exact chunk060_eventually' (@key chunk060 chunk060_eq chunk060_layout))
    hk

theorem g_free_entry :
    (letI := chunk008_layout; chunk008.toExecutable.addrOf 0) = 0x401e20 := by
  decide +kernel

theorem g_zalloc_entry :
    (letI := chunk017_layout; chunk017.toExecutable.addrOf 0) = 0x402020 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem g_cf1 : gA 26 + -34305 = Track4.Fn.denseFree := by
  rw [Track4.Fn.denseFree, ← chunk008_addrOf' 0 (by decide), g_free_entry]
  letI := chunk060_layout; decide +kernel

set_option maxHeartbeats 0 in
theorem g_cf2 : gA 43 + -34384 = Track4.Fn.denseFree := by
  rw [Track4.Fn.denseFree, ← chunk008_addrOf' 0 (by decide), g_free_entry]
  letI := chunk060_layout; decide +kernel

set_option maxHeartbeats 0 in
theorem g_cf3 : gA 61 + -34463 = Track4.Fn.denseFree := by
  rw [Track4.Fn.denseFree, ← chunk008_addrOf' 0 (by decide), g_free_entry]
  letI := chunk060_layout; decide +kernel

set_option maxHeartbeats 0 in
theorem g_cz1 : gA 31 + -33819 = Track4.Fn.denseNautyZalloc := by
  rw [Track4.Fn.denseNautyZalloc, ← chunk017_addrOf' 0 (by decide), g_zalloc_entry]
  letI := chunk060_layout; decide +kernel

set_option maxHeartbeats 0 in
theorem g_cz2 : gA 48 + -33898 = Track4.Fn.denseNautyZalloc := by
  rw [Track4.Fn.denseNautyZalloc, ← chunk017_addrOf' 0 (by decide), g_zalloc_entry]
  letI := chunk060_layout; decide +kernel

set_option maxHeartbeats 0 in
theorem g_cz3 : gA 67 + -33981 = Track4.Fn.denseNautyZalloc := by
  rw [Track4.Fn.denseNautyZalloc, ← chunk017_addrOf' 0 (by decide), g_zalloc_entry]
  letI := chunk060_layout; decide +kernel

set_option maxHeartbeats 0 in
theorem g_t3 : gA 79 + -3131 = Int64.ofInt 0x4098c0 := by
  letI := chunk060_layout; decide +kernel

theorem g_grow : gA 10 = Int64.ofInt 0x40a3f1 := ra_grow

/-! ## The calls -/

theorem sv_trans {a b c : MachineData} (h1 : SavedRegs a b) (h2 : SavedRegs b c) :
    SavedRegs a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

/-- What the callees see of the body's memory besides the heap. -/
abbrev GR (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop) : Mem 64 → Prop :=
  naugraphR.At nb ⋆ (Track4.cell 8 (P.r + 24#64) P.vM.toInt ⋆
    (Track4.cell 8 (P.r + 32#64) P.vn.toInt ⋆ G))

theorem g_al {r : BitVec 64} (hal : r.toNat % 16 = 8) : (r - 64#64).toNat % 16 = 8 := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := r.isLt; omega

theorem g_gm (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop) :
    Owned 8 (P.r - 64#64) ⋆ (Owned 24 (P.r - 88#64) ⋆ (Heap ⋆ GR P nb G)) = GM P nb G := by
  unfold GM GR
  rw [show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show P.r - 88#64 + BitVec.ofNat 64 24 = P.r - 64#64 by bv_omega]
  ac_rfl

section Calls
variable {t : MachineData} {P : GP} {nb : NaugraphF → Int} {G : Mem 64 → Prop} {ret : Int64}
  {s : MachineData}

theorem g_call24 (h : GK t P nb G ret s) (hal : P.r.toNat % 16 = 8) :
    SysV.Call 24 (Heap ⋆ GR P nb G) ret s := by
  obtain ⟨hrsp, hdf, hm, -⟩ := h
  refine ⟨?_, hdf, ?_⟩
  · show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; exact g_al hal
  · rw [hrsp, Reserve, show P.r - 64#64 - BitVec.ofNat 64 24 = P.r - 88#64 by bv_omega]
    have e : GC P nb G ret = RetCell ret (P.r - 64#64) ⋆ (Owned 24 (P.r - 88#64) ⋆
        (Heap ⋆ GR P nb G)) := by
      unfold GC GR; ac_rfl
    rw [e] at hm; exact hm

theorem g_ret24 {Z : Mem 64 → Prop} {s' : MachineData} (h : GK t P nb G ret s)
    (h' : SysV.Ret 24 (Heap ⋆ (Z ⋆ GR P nb G)) ret s s') : GB t P nb (Z ⋆ G) s' := by
  obtain ⟨hrsp, -, -, hsv⟩ := h
  obtain ⟨hrsp', hdf', hsv', hm'⟩ := h'
  refine ⟨by rw [hrsp', hrsp]; bv_omega, hdf', ?_, sv_trans hsv hsv'⟩
  rw [hrsp, Reserve, show P.r - 64#64 - BitVec.ofNat 64 24 = P.r - 88#64 by bv_omega] at hm'
  have e : Heap ⋆ (Z ⋆ GR P nb G) = Heap ⋆ GR P nb (Z ⋆ G) := by unfold GR; ac_rfl
  rw [e, g_gm] at hm'; exact hm'

theorem g_call0 (h : GK t P nb G ret s) (hal : P.r.toNat % 16 = 8) :
    SysV.Call 0 (Owned 24 (P.r - 88#64) ⋆ (Heap ⋆ GR P nb G)) ret s := by
  obtain ⟨hrsp, hdf, hm, -⟩ := h
  refine ⟨?_, hdf, ?_⟩
  · show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; exact g_al hal
  · rw [hrsp, Reserve, Owned.zero, emp_sep]
    have e : GC P nb G ret = RetCell ret (P.r - 64#64) ⋆ (Owned 24 (P.r - 88#64) ⋆
        (Heap ⋆ GR P nb G)) := by
      unfold GC GR; ac_rfl
    rw [e] at hm; exact hm

theorem g_ret0 {s' : MachineData} (h : GK t P nb G ret s)
    (h' : SysV.Ret 0 (Owned 24 (P.r - 88#64) ⋆ (Heap ⋆ GR P nb G)) ret s s') :
    GB t P nb G s' := by
  obtain ⟨hrsp, -, -, hsv⟩ := h
  obtain ⟨hrsp', hdf', hsv', hm'⟩ := h'
  refine ⟨by rw [hrsp', hrsp]; bv_omega, hdf', ?_, sv_trans hsv hsv'⟩
  rw [hrsp, Reserve, Owned.zero, emp_sep, g_gm] at hm'
  exact hm'

/-- `nauty_zalloc(sz)` from the body: back at `ret` with `sz` zero bytes at `p`. -/
theorem g_zal {os : OS} {Q : Proc → Prop} (sz : Nat) (h : GK t P nb G ret s)
    (hal : P.r.toNat % 16 = 8) (hrdi : s.regs.rdi.toNat = sz) (hsz : sz ≤ 2 ^ 40)
    (hk : ∀ s' (p : Nat), GB t P nb (Zeros sz (BitVec.ofNat 64 p) ⋆ G) s' →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 p → 0 < p → p + sz ≤ 2 ^ 47 →
      Eventually (Proc.step denseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, Track4.Fn.denseNautyZalloc⟩, os, none⟩ := by
  refine ProcSpec.call (Track4.Fn.dense_nauty_zalloc_spec sz _ ret) ⟨g_call24 h hal, hrdi, hsz⟩ ?_
  rintro os' s' ⟨rfl, p, hrax, -, hp0, hp1, hret⟩
  exact hk s' p (g_ret24 h hret) hrax hp0 hp1

/-- `free(…)` from the body: back at `ret`, the memory unchanged. -/
theorem g_fre {os : OS} {Q : Proc → Prop} (h : GK t P nb G ret s) (hal : P.r.toNat % 16 = 8)
    (hk : ∀ s', GB t P nb G s' → Eventually (Proc.step denseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, Track4.Fn.denseFree⟩, os, none⟩ := by
  refine ProcSpec.call (Track4.Fn.dense_free_spec _ ret) (g_call0 h hal) ?_
  rintro os' s' ⟨rfl, hret, -, -⟩
  exact hk s' (g_ret0 h hret)

end Calls

/-! ## The blocks -/

/-- naugraph.c's three blocks. -/
abbrev NB3 (nb : NaugraphF → Int) : Mem 64 → Prop :=
  DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆
    DynBlock 8 (nb .worksetSz) (nb .workset))

theorem heap_drop {A X : Mem 64 → Prop} {m : Mem 64} (h : (Heap ⋆ (A ⋆ X)) m) : (Heap ⋆ X) m :=
  Heap.absorb (by rw [sep_assoc]; exact h)

/-- A fresh block of `c` zero cells of `k` bytes at `p`, as a `DynBlock`. -/
theorem g_dyn_zeros {k c p : Nat} {m : Mem 64} (hp : p + k * c ≤ 2 ^ 47)
    (h : Zeros (k * c) (BitVec.ofNat 64 p) m) : DynBlock k (c : Int) (p : Int) m := by
  refine DynBlock.intro (by omega) (Or.inr ⟨by omega, by simp only [Int.toNat_natCast]; omega⟩) ?_
  rw [Int.toNat_natCast, BitVec.ofInt_natCast]
  exact ⟨_, List.length_replicate .., h⟩

section Blocks
variable {nb : NaugraphF → Int} {X : Mem 64 → Prop} {m : Mem 64}

theorem g_dropW (h : (Heap ⋆ (NB3 nb ⋆ X)) m) :
    (Heap ⋆ (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X))) m := by
  have e : NB3 nb ⋆ X = DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆
      (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X)) := by
    unfold NB3; ac_rfl
  rw [e] at h; exact heap_drop h

theorem g_dropS (h : (Heap ⋆ (NB3 nb ⋆ X)) m) :
    (Heap ⋆ (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ X))) m := by
  have e : NB3 nb ⋆ X = DynBlock 8 (nb .worksetSz) (nb .workset) ⋆
      (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ X)) := by
    unfold NB3; ac_rfl
  rw [e] at h; exact heap_drop h

theorem g_dropB (h : (Heap ⋆ (NB3 nb ⋆ X)) m) :
    (Heap ⋆ (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆
      (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X))) m := by
  have e : NB3 nb ⋆ X = DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X)) := by
    unfold NB3; ac_rfl
  rw [e] at h; exact heap_drop h

theorem g_buildW {n p : Nat} (hp : p + 4 * n ≤ 2 ^ 47)
    (h : (Heap ⋆ (Zeros (4 * n) (BitVec.ofNat 64 p) ⋆ (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X)))) m) :
    (Heap ⋆ (NB3 (setF (setF nb .workpermSz n) .workperm p) ⋆ X)) m := by
  have h1 := sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => g_dyn_zeros hp h)
    (fun _ h => h) h) h
  have e : NB3 (setF (setF nb .workpermSz n) .workperm p) ⋆ X =
      DynBlock 4 (n : Int) (p : Int) ⋆ (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
        (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X)) := by
    simp only [NB3, setF, reduceCtorEq, ↓reduceIte]; ac_rfl
  rw [e]; exact h1

theorem g_buildS {M p : Nat} (hp : p + 8 * M ≤ 2 ^ 47)
    (h : (Heap ⋆ (Zeros (8 * M) (BitVec.ofNat 64 p) ⋆ (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ X)))) m) :
    (Heap ⋆ (NB3 (setF (setF nb .worksetSz M) .workset p) ⋆ X)) m := by
  have h1 := sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => g_dyn_zeros hp h)
    (fun _ h => h) h) h
  have e : NB3 (setF (setF nb .worksetSz M) .workset p) ⋆ X =
      DynBlock 8 (M : Int) (p : Int) ⋆ (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
        (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ X)) := by
    simp only [NB3, setF, reduceCtorEq, ↓reduceIte]; ac_rfl
  rw [e]; exact h1

theorem g_buildB {n p : Nat} (hp : p + 4 * (n + 2) ≤ 2 ^ 47)
    (h : (Heap ⋆ (Zeros (4 * (n + 2)) (BitVec.ofNat 64 p) ⋆
      (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆
      (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X)))) m) :
    (Heap ⋆ (NB3 (setF (setF nb .bucketSz ((n : Int) + 2)) .bucket p) ⋆ X)) m := by
  have h1 := sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => g_dyn_zeros hp h)
    (fun _ h => h) h) h
  rw [show ((n + 2 : Nat) : Int) = (n : Int) + 2 by omega] at h1
  have e : NB3 (setF (setF nb .bucketSz ((n : Int) + 2)) .bucket p) ⋆ X =
      DynBlock 4 ((n : Int) + 2) (p : Int) ⋆ (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆
        (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X)) := by
    simp only [NB3, setF, reduceCtorEq, ↓reduceIte]; ac_rfl
  rw [e]; exact h1

end Blocks

/-! ## The three `DYNALLOC1`s -/

section Stages
variable {t : MachineData} {P : GP} {X : Mem 64 → Prop} {os : OS} {Q : Proc → Prop}

set_option maxHeartbeats 2000000 in
/-- **`workperm`'s `DYNALLOC1`**, from directive 18 to `.Lra_ws` (34). -/
theorem g_st1 {nb : NaugraphF → Int} {s : MachineData} (hok : P.Ok)
    (hB : GB t P nb (NB3 nb ⋆ X) s)
    (hk : ∀ s' nb', GB t P nb' (NB3 nb' ⋆ X) s' →
      (∀ f, f ≠ .workpermSz → f ≠ .workperm → nb' f = nb f) →
      Eventually (Proc.step denseImage) Q ⟨⟨s', gA 34⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, gA 18⟩, os, none⟩ := by
  have hal : P.r.toNat % 16 = 8 := hok.2.2.2.2
  have hn : P.n < 2 ^ 30 := hok.2.2.1
  have hz : ∀ s1, GB t P nb (NB3 nb ⋆ X) s1 →
      Eventually (Proc.step denseImage) Q ⟨⟨s1, gA 26⟩, os, none⟩ := by
    intro s1 hB1
    refine g_run (F := fun A m => m.pc = A 31 + -33819 ∧
        GK t P (setF nb .workpermSz P.n) (NB3 nb ⋆ X) (A 31) m.data ∧
        m.data.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * P.n))
      (g_wa t P hok nb _ s1 hB1) ?_
    rintro ⟨s2, pc⟩ ⟨hpc, hK, hrdi⟩
    obtain rfl : pc = _ := hpc
    rw [g_cz1]
    refine g_zal (4 * P.n) (GK.mono hK fun _ h => g_dropW h) hal ?_ (by omega)
      fun s3 p hB3 hrax hp0 hp1 => ?_
    · show s2.regs.rdi.toBitVec.toNat = _
      rw [hrdi, BitVec.toNat_ofNat]; omega
    refine g_run (F := fun A m => m.pc = A 34 ∧
        GB t P (setF (setF nb .workpermSz P.n) .workperm p) (Zeros (4 * P.n) (BitVec.ofNat 64 p) ⋆
          (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X)))
          m.data)
      (g_wp t P _ _ s3 p hB3 hrax hp0 (by omega)) ?_
    rintro ⟨s4, pc⟩ ⟨hpc, hB4⟩
    obtain rfl : pc = _ := hpc
    refine hk s4 _ (GB.mono hB4 fun _ h => ?_) (by intro f h1 h2; simp [setF, h1, h2])
    exact g_buildW (by omega) h
  refine g_run (F := fun A m => ((m.pc = A 34 ∨ m.pc = A 26) ∧ GB t P nb (NB3 nb ⋆ X) m.data) ∨
      (m.pc = A 26 + -34305 ∧ GK t P nb (NB3 nb ⋆ X) (A 26) m.data))
    (g_wh t P nb _ s hB) ?_
  rintro ⟨s1, pc⟩ (⟨hpc | hpc, hB1⟩ | ⟨hpc, hK⟩)
  · obtain rfl : pc = _ := hpc
    exact hk s1 nb hB1 fun _ _ _ => rfl
  · obtain rfl : pc = _ := hpc
    exact hz s1 hB1
  · obtain rfl : pc = _ := hpc
    rw [g_cf1]
    exact g_fre hK hal fun s2 hB2 => hz s2 hB2

set_option maxHeartbeats 2000000 in
/-- **`workset`'s `DYNALLOC1`**, from `.Lra_ws` (34) to `.Lra_bk` (51). -/
theorem g_st2 {nb : NaugraphF → Int} {s : MachineData} (hok : P.Ok)
    (hB : GB t P nb (NB3 nb ⋆ X) s)
    (hk : ∀ s' nb', GB t P nb' (NB3 nb' ⋆ X) s' →
      (∀ f, f ≠ .worksetSz → f ≠ .workset → nb' f = nb f) →
      Eventually (Proc.step denseImage) Q ⟨⟨s', gA 51⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, gA 34⟩, os, none⟩ := by
  have hal : P.r.toNat % 16 = 8 := hok.2.2.2.2
  have hn : P.M < 2 ^ 25 := hok.2.2.2.1
  have hz : ∀ s1, GB t P nb (NB3 nb ⋆ X) s1 →
      Eventually (Proc.step denseImage) Q ⟨⟨s1, gA 43⟩, os, none⟩ := by
    intro s1 hB1
    refine g_run (F := fun A m => m.pc = A 48 + -33898 ∧
        GK t P (setF nb .worksetSz P.M) (NB3 nb ⋆ X) (A 48) m.data ∧
        m.data.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * P.M))
      (g_sa t P hok nb _ s1 hB1) ?_
    rintro ⟨s2, pc⟩ ⟨hpc, hK, hrdi⟩
    obtain rfl : pc = _ := hpc
    rw [g_cz2]
    refine g_zal (8 * P.M) (GK.mono hK fun _ h => g_dropS h) hal ?_ (by omega)
      fun s3 p hB3 hrax hp0 hp1 => ?_
    · show s2.regs.rdi.toBitVec.toNat = _
      rw [hrdi, BitVec.toNat_ofNat]; omega
    refine g_run (F := fun A m => m.pc = A 51 ∧
        GB t P (setF (setF nb .worksetSz P.M) .workset p) (Zeros (8 * P.M) (BitVec.ofNat 64 p) ⋆
          (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ X)))
          m.data)
      (g_sp t P _ _ s3 p hB3 hrax hp0 (by omega)) ?_
    rintro ⟨s4, pc⟩ ⟨hpc, hB4⟩
    obtain rfl : pc = _ := hpc
    refine hk s4 _ (GB.mono hB4 fun _ h => ?_) (by intro f h1 h2; simp [setF, h1, h2])
    exact g_buildS (by omega) h
  refine g_run (F := fun A m => ((m.pc = A 51 ∨ m.pc = A 43) ∧ GB t P nb (NB3 nb ⋆ X) m.data) ∨
      (m.pc = A 43 + -34384 ∧ GK t P nb (NB3 nb ⋆ X) (A 43) m.data))
    (g_sh t P nb _ s hB) ?_
  rintro ⟨s1, pc⟩ (⟨hpc | hpc, hB1⟩ | ⟨hpc, hK⟩)
  · obtain rfl : pc = _ := hpc
    exact hk s1 nb hB1 fun _ _ _ => rfl
  · obtain rfl : pc = _ := hpc
    exact hz s1 hB1
  · obtain rfl : pc = _ := hpc
    rw [g_cf2]
    exact g_fre hK hal fun s2 hB2 => hz s2 hB2

set_option maxHeartbeats 2000000 in
/-- **`bucket`'s `DYNALLOC1`**, from `.Lra_bk` (51) to `.Lra_done` (70). -/
theorem g_st3 {nb : NaugraphF → Int} {s : MachineData} (hok : P.Ok)
    (hB : GB t P nb (NB3 nb ⋆ X) s)
    (hk : ∀ s' nb', GB t P nb' (NB3 nb' ⋆ X) s' →
      (∀ f, f ≠ .bucketSz → f ≠ .bucket → nb' f = nb f) →
      Eventually (Proc.step denseImage) Q ⟨⟨s', gA 70⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, gA 51⟩, os, none⟩ := by
  have hal : P.r.toNat % 16 = 8 := hok.2.2.2.2
  have hn : P.n < 2 ^ 30 := hok.2.2.1
  have hz : ∀ s1, GB t P nb (NB3 nb ⋆ X) s1 →
      Eventually (Proc.step denseImage) Q ⟨⟨s1, gA 61⟩, os, none⟩ := by
    intro s1 hB1
    refine g_run (F := fun A m => m.pc = A 67 + -33981 ∧
        GK t P (setF nb .bucketSz ((P.n : Int) + 2)) (NB3 nb ⋆ X) (A 67) m.data ∧
        m.data.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * (P.n + 2)))
      (g_ba t P hok nb _ s1 hB1) ?_
    rintro ⟨s2, pc⟩ ⟨hpc, hK, hrdi⟩
    obtain rfl : pc = _ := hpc
    rw [g_cz3]
    refine g_zal (4 * (P.n + 2)) (GK.mono hK fun _ h => g_dropB h) hal ?_ (by omega)
      fun s3 p hB3 hrax hp0 hp1 => ?_
    · show s2.regs.rdi.toBitVec.toNat = _
      rw [hrdi, BitVec.toNat_ofNat]; omega
    refine g_run (F := fun A m => m.pc = A 70 ∧
        GB t P (setF (setF nb .bucketSz ((P.n : Int) + 2)) .bucket p) (Zeros (4 * (P.n + 2)) (BitVec.ofNat 64 p) ⋆
          (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X)))
          m.data)
      (g_bp t P _ _ s3 p hB3 hrax hp0 (by omega)) ?_
    rintro ⟨s4, pc⟩ ⟨hpc, hB4⟩
    obtain rfl : pc = _ := hpc
    refine hk s4 _ (GB.mono hB4 fun _ h => ?_) (by intro f h1 h2; simp [setF, h1, h2])
    exact g_buildB (by omega) h
  refine g_run (F := fun A m => ((m.pc = A 70 ∨ m.pc = A 61) ∧ GB t P nb (NB3 nb ⋆ X) m.data) ∨
      (m.pc = A 61 + -34463 ∧ GK t P nb (NB3 nb ⋆ X) (A 61) m.data))
    (g_bh t P nb _ s hB) ?_
  rintro ⟨s1, pc⟩ (⟨hpc | hpc, hB1⟩ | ⟨hpc, hK⟩)
  · obtain rfl : pc = _ := hpc
    exact hk s1 nb hB1 fun _ _ _ => rfl
  · obtain rfl : pc = _ := hpc
    exact hz s1 hB1
  · obtain rfl : pc = _ := hpc
    rw [g_cf3]
    exact g_fre hK hal fun s2 hB2 => hz s2 hB2

end Stages

end Track3.Refa
