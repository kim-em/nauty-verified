import Track4.Sp.Fn.IsautomSgConv
import Track4.Sp.Fn.Free
import Track4.Sp.Fn.Calloc

/-!
# `isautom_sg` meets `IsautomSgC`

The prologue (`pro1_spec`, `pro2_spec`), `preparemarks1(n)`'s reallocation (`free` through
`sparse_free_spec` when `vmark1_sz > 0`, then `nauty_zalloc(2 n)` through
`sparse_nauty_zalloc_cells`; the old block goes back to the heap), the setup (`setup_spec`) and
the rows (`rows_proc`, with its `memset` calls).

Unreached branches: `alloc_error` (index 30 -> 154; `zb_spec`: `nauty_zalloc` returns `p > 0`),
`n <= 0` (index 36; `setup_spec`: `n > 0`), the `memset` skip (index 124; `ms_call_spec`:
`vmark1_sz >= n > 0`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.IsautomSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

attribute [local instance] chunk053_layout

set_option maxRecDepth 100000 in
theorem free_entry : chunk053.toExecutable.addrOf 147 + (-32263 : Int64) = sparseFree := by
  rw [show sparseFree = (letI := chunk008_layout; chunk008.toExecutable.addrOf 0) by
    unfold sparseFree; rw [chunk008_addrOf' 0 (by decide)]]
  decide

set_option maxRecDepth 100000 in
theorem zalloc_entry : chunk053.toExecutable.addrOf 26 + (-31340 : Int64) = sparseNautyZalloc := by
  rw [show sparseNautyZalloc = (letI := chunk017_layout; chunk017.toExecutable.addrOf 0) by
    unfold sparseNautyZalloc; rw [chunk017_addrOf' 0 (by decide)]]
  decide

set_option maxRecDepth 100000 in
theorem entry53 : Int64.ofInt oldIsautomSgA = chunk053.toExecutable.addrOf 0 := by decide

theorem res24 (r : BitVec 64) : Reserve 24 (r - 128) = Owned 24 (r - 152) := by
  unfold Reserve; rw [show r - 128 - BitVec.ofNat 64 24 = r - 152 by bv_omega]

theorem heap_eq' : Track4.Sp.Heap = HeapS := rfl

theorem oth_set (b : NausparseF → Int) (v w : Int) :
    Oth (setF (setF b .vmark1Sz v) .vmark1 w) = Oth b := by
  simp [Oth, setF]

section Proc
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (R : Mem 64 → Prop)

theorem free_pre {m : Mem 64} {r : BitVec 64} {x : Int64} {vs : Nat → Int} {X : Mem 64 → Prop}
    (h : m =⋆ CallMem r x vs ra X) :
    m =⋆ RetCell x (r - 128) ⋆ (Reserve 0 (r - 128) ⋆ (Owned 24 (r - 152) ⋆ Fr r vs ra X)) := by
  simp only [Reserve, Owned.zero, emp_sep]
  unfold CallMem at h
  exact sep_conv (by ac_rfl) h

theorem free_post {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {X : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (r - 128) ⋆ (Reserve 0 (r - 128) ⋆ (Owned 24 (r - 152) ⋆ Fr r vs ra X))) :
    m =⋆ BodyMem r vs ra X := by
  simp only [Reserve, Owned.zero, emp_sep] at h
  unfold BodyMem
  exact sep_conv (by ac_rfl) h

theorem za_pre {m : Mem 64} {r : BitVec 64} {x : Int64} {vs : Nat → Int} {b : NausparseF → Int}
    {MK ST Z0 : Mem 64 → Prop}
    (h : m =⋆ CallMem r x vs ra (IsoX G sg L pp perm b MK ST (Z0 ⋆ (HeapS ⋆ R)))) :
    m =⋆ RetCell x (r - 128) ⋆ (Reserve 24 (r - 128) ⋆ (Track4.Sp.Heap ⋆
      (MK ⋆ Fr r vs ra (IsoX G sg L pp perm b emp ST (Z0 ⋆ R))))) := by
  rw [res24, heap_eq']
  unfold CallMem Fr IsoX at h; unfold Fr IsoX
  simp only [emp_sep]
  exact sep_conv (by ac_rfl) h

theorem za_post {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {b : NausparseF → Int}
    {MK ST Z0 : Mem 64 → Prop} {p : BitVec 64}
    (h : m =⋆ Owned 8 (r - 128) ⋆ (Reserve 24 (r - 128) ⋆ (Track4.Sp.Heap ⋆
      (CellsAt 2 p (fun _ => 0) n ⋆ (MK ⋆ Fr r vs ra (IsoX G sg L pp perm b emp ST (Z0 ⋆ R))))))) :
    m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b (CellsAt 2 p (fun _ => 0) n) ST
      (Z0 ⋆ (HeapS ⋆ R))) := by
  rw [res24] at h
  have h1 : m =⋆ Track4.Sp.Heap ⋆ MK ⋆ (CellsAt 2 p (fun _ => 0) n ⋆ (Owned 8 (r - 128) ⋆
      (Owned 24 (r - 152) ⋆ Fr r vs ra (IsoX G sg L pp perm b emp ST (Z0 ⋆ R))))) :=
    sep_conv (by ac_rfl) h
  have h2 := Track4.Sp.Heap.absorb h1
  rw [heap_eq'] at h2
  unfold BodyMem Fr IsoX; unfold Fr IsoX at h2
  simp only [emp_sep] at h2
  exact sep_conv (by ac_rfl) h2

/-- The contract's postcondition, from `Fin0`. -/
theorem fin_proc (M : Nat) (snSz sn : Int) (os : OS) (b : NausparseF → Int)
    (hb1 : b .snworkSz = snSz) (hb2 : b .snwork = sn) (hc0 : 0 ≤ b .vmark1Sz)
    (hcb : (b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47))
    (hB : SgBounds sg L n G.neighbors.size) (st : MachineState)
    (hF : Fin0 t ra G sg L pp perm (Oth b ⋆ (HeapS ⋆ R)) b st) :
    Eventually (Proc.step sparseImage) (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧
      (σ.os = os ∧
        SysV.Ret isautomSgD (SgAt sg L G ⋆ (CellsAt 4 pp (arrInt perm) n ⋆
          (NausparseAt snSz sn ⋆ (HeapS ⋆ R)))) ra t σ.m.data ∧
        σ.m.data.regs.rax.toBitVec.setWidth 32 =
          (if Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph G) perm then 1#32 else 0#32)))
      ⟨st, os, none⟩ := by
  obtain ⟨hpc, ⟨h1, h2, h3, h4⟩, hrax⟩ := hF
  exact .done _ ⟨rfl, hpc, rfl, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => close_post G sg L pp perm R hb1 hb2 hc0 hcb hB h) h) h4⟩, hrax⟩

set_option maxHeartbeats 4000000 in
/-- `nauty_zalloc(2 n)` and on: the rows with the new block. -/
theorem zcall_proc (Z0 : Mem 64 → Prop) (b : NausparseF → Int) (MK : Mem 64 → Prop) (ST0 : Int)
    (P : Proc → Prop) (os : OS) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn0 : 0 < n)
    (hn30 : n < 2 ^ 30) (hperm : ∀ x < n, perm[x]! < n) (hB : SgBounds sg L n G.neighbors.size)
    (hfin : ∀ p : Nat, 0 < p → p + 2 * n ≤ 2 ^ 47 → ∀ st,
      Fin0 t ra G sg L pp perm (Z0 ⋆ (HeapS ⋆ R)) (setF (setF b .vmark1Sz n) .vmark1 p) st →
      Eventually (Proc.step sparseImage) P ⟨st, os, none⟩)
    (st : MachineState)
    (h : ZCall t ra G sg L pp perm (Z0 ⋆ (HeapS ⋆ R)) b MK (cell 2 vmark1ValA ST0) st) :
    Eventually (Proc.step sparseImage) P ⟨st, os, none⟩ := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, vs, hsv, h1, h2, hZR, hrdi, hm⟩ := h
  simp only at hpc hm hrdi hZR
  subst hpc
  have hr : d.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 128 := hZR.rsp
  rw [zalloc_entry]
  refine ProcSpec.call (sparse_nauty_zalloc_cells 2 n (MK ⋆ Fr t.regs.rsp.toBitVec vs ra
    (IsoX G sg L pp perm (setF b .vmark1Sz n) emp (cell 2 vmark1ValA ST0) (Z0 ⋆ R)))
    (chunk053.toExecutable.addrOf 26))
    ⟨⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hr]; bv_omega, hZR.df,
      by rw [hr]; exact za_pre ra G sg L pp perm R hm⟩, hrdi, by omega⟩ ?_
  rintro os' s' ⟨hos, p, hrax, -, hp0, hp, hrsp', hdf', hsv', hm2⟩
  rw [hos]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv'
  rw [hr] at hm2
  have hm3 := za_post ra G sg L pp perm R hm2
  refine seg53 (zb_spec t ra G sg L pp perm (Z0 ⋆ (HeapS ⋆ R))
    (Head t ra G sg L pp perm (Z0 ⋆ (HeapS ⋆ R)) (setF (setF b .vmark1Sz n) .vmark1 p) 0)
    (setF b .vmark1Sz n) ST0 vs hsv h1 h2 s'
    ⟨hdf', by rw [hrsp', hr]; bv_omega, by rw [e2]; exact hZR.rbp, by rw [e6]; exact hZR.r15,
      by rw [e1]; exact hZR.rbx, by rw [e3]; exact hZR.r12, by rw [e5]; exact hZR.r14⟩
    hn30 p hrax hp0 hp hm3 ?_) ?_
  · intro s'' hR hr9 hm4
    have ea : (setF (setF b .vmark1Sz n) .vmark1 p) .vmark1Sz = (n : Int) := by simp [setF]
    have eb : (setF (setF b .vmark1Sz n) .vmark1 p) .vmark1 = (p : Int) := by simp [setF]
    refine setup_spec t ra G sg L pp perm (Z0 ⋆ (HeapS ⋆ R)) _ vs hsv s'' hR
      (by rw [hr9, ea, Int.toNat_natCast]) (by rw [ea, Int.toNat_natCast]; exact Nat.le_refl _)
      (by rw [eb]; omega) (by rw [ea, eb, Int.toNat_natCast, Int.toNat_natCast]; exact hp)
      hn0 hn30 hperm hB 32000 (fun _ => 0)
      ⟨by decide, by decide, fun _ _ => ⟨Int.le_refl _, by decide⟩⟩ ?_
    rw [ea, eb, Int.toNat_natCast, BitVec.ofInt_natCast]
    exact hm4
  · intro st hH
    exact rows_proc t ra G sg L pp perm (Z0 ⋆ (HeapS ⋆ R)) _ P os hal (hfin p hp0 hp) _ 0 st rfl hH

end Proc

set_option maxHeartbeats 4000000 in
/-- **`isautom_sg`** (`0x409a80`) meets its dispatch contract `IsautomSgC`. -/
theorem sparse_isautom_sg_spec {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (pp : BitVec 64) (perm : Array Nat) (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop)
    (ra : Int64) :
    IsautomSgC (Int64.ofInt oldIsautomSgA) G sg L pp perm M snSz sn R ra := by
  rintro os t ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, -, hr8, -, hperm, hnm⟩
  have hn0 := hnm.n0
  have hn30 : n < 2 ^ 30 := hnm.nlt
  rw [← sep_assoc] at hm
  obtain ⟨b, val, mk, hb1, hb2, hv1, hv2, hmk, hc0, hcb, hB, hm1⟩ := open_pre G sg L pp perm R hm
  rw [sep_assoc] at hm1
  obtain ⟨vs0, hm2⟩ := entry_mem hm1
  have hval : ((val.toNat : Nat) : Int) = val := Int.toNat_of_nonneg (by omega)
  have hcap' : b .vmark1Sz < 2 ^ 63 := by rcases hcb with h | ⟨h1, h2⟩ <;> omega
  have hfin2 : ∀ p : Nat, 0 < p → p + 2 * n ≤ 2 ^ 47 → ∀ st,
      Fin0 t ra G sg L pp perm (Oth b ⋆ (HeapS ⋆ R)) (setF (setF b .vmark1Sz n) .vmark1 p) st →
      Eventually (Proc.step sparseImage) _ ⟨st, os, none⟩ := fun p hp0 hp st hF =>
    fin_proc t ra G sg L pp perm R M snSz sn os (setF (setF b .vmark1Sz n) .vmark1 p)
      (by simp [setF, hb1]) (by simp [setF, hb2])
      (by simp [setF]) (Or.inr ⟨by simp [setF], by simp [setF]; omega⟩) hB st
      (by rw [oth_set]; exact hF)
  rw [entry53]
  refine seg53 (Q := fun st =>
    Head t ra G sg L pp perm (Oth b ⋆ (HeapS ⋆ R)) b 0 st ∨
    ZCall t ra G sg L pp perm (Oth b ⋆ (HeapS ⋆ R)) b
      (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val) st ∨
    FCall t ra G sg L pp perm (Oth b ⋆ (HeapS ⋆ R)) b
      (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val) st)
    (pro1_spec t ra _ sg pp n _ vs0 hdf hm2 hrdi hrsi hrdx hr8 hn30
      fun vs s hsv hP hm => pro2_spec t ra G sg L pp perm _ _ b _ _ vs s hP hm hc0 hcap' hn30
        (fun s' hR hr9 hncap hdm => by
          have hcb' := hcb.resolve_left (by omega)
          exact ev_mono (setup_spec t ra G sg L pp perm _ b vs hsv s' hR hr9 hncap hcb'.1 (by omega)
            hn0 hn30 hperm hB val.toNat mk
            ⟨by omega, by omega, fun i hi => by rw [hval]; exact hmk i hi⟩
            (by rw [hdm, hval]; exact hm)) fun _ h => Or.inl h)
        (fun s' hR _ hdm => ev_mono (za_spec t ra G sg L pp perm _ b _ _ vs hsv s' hR hn30
          (by rw [hdm]; exact hm)) fun _ h => Or.inr (Or.inl h))
        (fun s' hR _ hdm => ev_mono (fcall_spec t ra G sg L pp perm _ b _ _ vs hsv s' hR
          (by rw [hdm]; exact hm)) fun _ h => Or.inr (Or.inr h))) ?_
  rintro st (hH | hZ | hF)
  · exact rows_proc t ra G sg L pp perm _ b _ os hal
      (fin_proc t ra G sg L pp perm R M snSz sn os b hb1 hb2 hc0 hcb hB) _ 0 st rfl hH
  · exact zcall_proc t ra G sg L pp perm R (Oth b) b _ val _ os hal hn0 hn30 hperm hB hfin2 st hZ
  · obtain ⟨d, pc⟩ := st
    obtain ⟨hpc, vs, hsv, h1, h2, hZR, hm⟩ := hF
    simp only at hpc hm hZR
    subst hpc
    have hr : d.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 128 := hZR.rsp
    rw [free_entry]
    refine ProcSpec.call (sparse_free_spec (Owned 24 (t.regs.rsp.toBitVec - 152) ⋆
      Fr t.regs.rsp.toBitVec vs ra _) (chunk053.toExecutable.addrOf 147))
      ⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hr]; bv_omega, hZR.df,
        by rw [hr]; exact free_pre ra hm⟩ ?_
    rintro os' s' ⟨hos, ⟨hrsp', hdf', hsv', hm3⟩, -, -⟩
    rw [hos]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv'
    rw [hr] at hm3
    refine seg53 (fb_spec t ra G sg L pp perm _ b _ _ vs hsv h1 h2 s'
      ⟨hdf', by rw [hrsp', hr]; bv_omega, by rw [e2]; exact hZR.rbp, by rw [e6]; exact hZR.r15,
        by rw [e1]; exact hZR.rbx, by rw [e3]; exact hZR.r12, by rw [e5]; exact hZR.r14⟩
      hn30 (free_post ra hm3)) ?_
    intro st hZ
    exact zcall_proc t ra G sg L pp perm R (Oth b) b _ val _ os hal hn0 hn30 hperm hB hfin2 st hZ

end Track4.Sp.Fn.IsautomSg
