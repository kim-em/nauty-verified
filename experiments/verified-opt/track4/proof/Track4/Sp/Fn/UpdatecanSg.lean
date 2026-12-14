import Track4.Sp.Fn.UpdatecanSgConv
import Track4.Sp.Fn.Free
import Track4.Sp.Fn.Calloc
import Track4.Lift

/-!
# `updatecan_sg` meets `UpdatecanSgC`

The prologue (`pro1_spec`, `pro2_spec`), `DYNALLOC1(work1, n)` (`free` through
`sparse_free_spec` when `0 < work1_sz < n`, then `nauty_zalloc(4 n)` through
`sparse_nauty_zalloc_cells`; the old block goes back to the heap), `canong->nde`/`nv` and
`INVLAB` (`s44_spec`, `inv_loop`), the `samerows` dispatch and the rows (`rows_exit`), and the
store as `CanonSgAt c cl (updatecan …) n` (`upd_canon`).

Unreached branches: `alloc_error` (index 43 -> 151; `zb_spec`: `nauty_zalloc` returns `p > 0`),
`n <= 0` (index 49; `s44_spec`: `n > 0`), the weighted copy (indices 79..99; `head_spec`:
`r12 = g->w = 0`, the `je` at 78 is taken).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.UpdatecanSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (BodyMem CallMem Fr SgS VC DC EC sep_conv entry_mem res24 heap_eq')

attribute [local instance] chunk048_layout

set_option maxRecDepth 100000 in
theorem free_entry48 : chunk048.toExecutable.addrOf 143 + (-30079 : Int64) = sparseFree := by
  rw [show sparseFree = (letI := chunk008_layout; chunk008.toExecutable.addrOf 0) by
    unfold sparseFree; rw [chunk008_addrOf' 0 (by decide)]]
  decide

set_option maxRecDepth 100000 in
theorem zalloc_entry48 : chunk048.toExecutable.addrOf 38 + (-29214 : Int64) = sparseNautyZalloc := by
  rw [show sparseNautyZalloc = (letI := chunk017_layout; chunk017.toExecutable.addrOf 0) by
    unfold sparseNautyZalloc; rw [chunk017_addrOf' 0 (by decide)]]
  decide

set_option maxRecDepth 100000 in
theorem entry48 : Int64.ofInt updatecanSgA = chunk048.toExecutable.addrOf 0 := by decide

/-- A chunk-048 segment, lifted to the process. -/
theorem seg48 {Q : MachineState → Prop} {P : Proc → Prop} {st : MachineState} {os : OS}
    (h : Eventually (step1 chunk048.toExecutable) Q st)
    (hQ : ∀ m', Q m' → Eventually (Proc.step sparseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨st, os, none⟩ :=
  lift (by rw [sparseImage_exe]; exact chunk048_eventually' h) hQ

theorem ev48 {Q Q' : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1 chunk048.toExecutable) Q st) (f : ∀ s, Q s → Q' s) :
    Eventually (step1 chunk048.toExecutable) Q' st :=
  eventually_trans _ _ _ _ h fun s hs => .done _ (f s hs)

section Proc
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl : BitVec 64) (lab : Array Nat) (sr : Nat)
  (lens : Nat → Int) (R : Mem 64 → Prop)

theorem ux_split {r : BitVec 64} {vs : Nat → Int} {nde nv : Int} {vv dv ev : Nat → Int}
    {W : Mem 64 → Prop} {b : NausparseF → Int} {Z : Mem 64 → Prop} :
    BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z) =
      W ⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev emp b Z) := by
  unfold BodyMem Fr UX; simp only [emp_sep]; ac_rfl

theorem ux_cells {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {nde nv : Int} {vv dv ev : Nat → Int}
    {b : NausparseF → Int} {Z : Mem 64 → Prop} {k : Nat} {p : BitVec 64} (hk : 4 * k ≤ 2 ^ 64)
    (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev (Owned (4 * k) p) b Z)) :
    ∃ w, m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 p w k) b Z) := by
  rw [ux_split] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨w, hw⟩ := CellsAt.of_owned 4 p k m1 hk h1
  exact ⟨w, by rw [ux_split]; exact ⟨m1, m2, hu, hd, hw, h2⟩⟩

theorem free_pre48 {m : Mem 64} {r : BitVec 64} {x : Int64} {vs : Nat → Int} {X : Mem 64 → Prop}
    (h : m =⋆ CallMem r x vs ra X) :
    m =⋆ RetCell x (r - 128) ⋆ (Reserve 0 (r - 128) ⋆ (Owned 24 (r - 152) ⋆ Fr r vs ra X)) := by
  simp only [Reserve, Owned.zero, emp_sep]
  unfold CallMem at h
  exact sep_conv (by ac_rfl) h

theorem free_post48 {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {X : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (r - 128) ⋆ (Reserve 0 (r - 128) ⋆ (Owned 24 (r - 152) ⋆ Fr r vs ra X))) :
    m =⋆ BodyMem r vs ra X := by
  simp only [Reserve, Owned.zero, emp_sep] at h
  unfold BodyMem
  exact sep_conv (by ac_rfl) h

theorem za_pre48 {m : Mem 64} {r : BitVec 64} {x : Int64} {vs : Nat → Int} {nde nv : Int}
    {vv dv ev : Nat → Int} {b : NausparseF → Int} {W Z0 : Mem 64 → Prop}
    (h : m =⋆ CallMem r x vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b (Z0 ⋆ (HeapS ⋆ R)))) :
    m =⋆ RetCell x (r - 128) ⋆ (Reserve 24 (r - 128) ⋆ (Track4.Sp.Heap ⋆
      (W ⋆ Fr r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev emp b (Z0 ⋆ R))))) := by
  rw [res24, heap_eq']
  unfold CallMem Fr UX at h; unfold Fr UX
  simp only [emp_sep]
  exact sep_conv (by ac_rfl) h

theorem za_post48 {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {nde nv : Int}
    {vv dv ev : Nat → Int} {b : NausparseF → Int} {W Z0 : Mem 64 → Prop} {p : BitVec 64}
    (h : m =⋆ Owned 8 (r - 128) ⋆ (Reserve 24 (r - 128) ⋆ (Track4.Sp.Heap ⋆
      (CellsAt 4 p (fun _ => 0) n ⋆ (W ⋆ Fr r vs ra
        (UX G sg L c cl pl lab nde nv lens vv dv ev emp b (Z0 ⋆ R))))))) :
    m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 p (fun _ => 0) n) b
      (Z0 ⋆ (HeapS ⋆ R))) := by
  rw [res24] at h
  have h1 : m =⋆ Track4.Sp.Heap ⋆ W ⋆ (CellsAt 4 p (fun _ => 0) n ⋆ (Owned 8 (r - 128) ⋆
      (Owned 24 (r - 152) ⋆ Fr r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev emp b (Z0 ⋆ R))))) :=
    sep_conv (by ac_rfl) h
  have h2 := Track4.Sp.Heap.absorb h1
  rw [heap_eq'] at h2
  unfold BodyMem Fr UX; unfold Fr UX at h2
  simp only [emp_sep] at h2
  exact sep_conv (by ac_rfl) h2

/-- At the return, the rows rewritten. -/
def Done48 (Z : Mem 64 → Prop) (b : NausparseF → Int) (cap : Nat)
    (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (vv0 dv0 ev0 : Nat → Int) (st : MachineState) : Prop :=
  ∃ w vv dv ev, RowInv G lab sr Rw vv0 dv0 ev0 (n - sr) vv dv ev ∧
    UpdDone t (XU G sg L c cl pl lab Z lens b cap w vv dv ev) ra st

/-- Index 44 to the return: `canong->nde`, `nv`, `INVLAB`, the rows. -/
theorem from44 (Z : Mem 64 → Prop) (b : NausparseF → Int) (cap : Nat) (vs : Nat → Int)
    (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (vv0 dv0 ev0 : Nat → Int) (nde nv : Int)
    (w0 : Nat → Int) (s : MachineData) (hR : U31 t sg c pl sr n cl s) (hsl : SlOk t L cl vs)
    (hn0 : 0 < n) (hn : n < 2 ^ 30) (hsr : sr ≤ n) (hnde : G.neighbors.size ≤ 2 ^ 38)
    (hsz : Rw.neighbors.size = G.neighbors.size) (hRw : CanonRowsI Rw sr vv0 dv0 ev0)
    (hlab : LabOk n lab) (hcap : n ≤ cap) (hfits : Fits G Rw lab sr)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab nde nv lens vv0 dv0 ev0 (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w0 cap)
        b Z)) :
    Eventually (step1 chunk048.toExecutable)
      (Done48 t ra G sg L c cl pl lab sr lens Z b cap Rw vv0 dv0 ev0)
      ⟨s, chunk048.toExecutable.addrOf 44⟩ := by
  have hfit : SS G lab sr Rw (n - sr) ≤ G.neighbors.size := by
    have := hfits; unfold Fits at this; rw [hsz] at this; exact this
  refine s44_spec t ra G sg L c cl pl lab sr Z lens vv0 dv0 ev0 vs b cap _ nde nv w0 s hR hn0 hn
    (by omega) hmem ?_
  rintro ⟨s', pc'⟩ hA
  have hpc : pc' = chunk048.toExecutable.addrOf 53 := hA.1
  subst hpc
  refine inv_loop t ra G sg L c cl pl lab sr Z lens vv0 dv0 ev0 vs b cap hn hcap hlab _ ?_ n 0
    (by omega) hn0 s' hA
  rintro ⟨s'', pc''⟩ hD
  have hpc : pc'' = chunk048.toExecutable.addrOf 59 := hD.1
  subst hpc
  exact rows_exit t ra G sg L c cl pl lab sr Z lens vs b cap Rw vv0 dv0 ev0 s'' hn0 hn hsr hnde hsz
    hRw hlab hcap hfit hsl hD

/-- The contract's postcondition, from `Done48`. -/
theorem fin48 (os : OS) (snSz sn : Int) (b : NausparseF → Int) (cap : Nat)
    (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (vv0 dv0 ev0 : Nat → Int)
    (hb1 : b .snworkSz = snSz) (hb2 : b .snwork = sn) (hc0 : 0 ≤ b .work1Sz)
    (hcb : (b .work1Sz).toNat = 0 ∨ (0 ≤ b .work1 ∧ b .work1 + 4 * (b .work1Sz).toNat ≤ 2 ^ 47))
    (hcap : cap = (b .work1Sz).toNat) (hcap' : 4 * cap ≤ 2 ^ 64)
    (hB : SgBounds sg L n G.neighbors.size) (hBc : SgBounds c cl n G.neighbors.size)
    (hRw : CanonRowsI Rw sr vv0 dv0 ev0) (hRo : Rw.offsets.size = n + 1) (hsr : sr ≤ n)
    (hn0 : 0 < n) (hlab : LabOk n lab) (hfits : Fits G Rw lab sr)
    (hsz : Rw.neighbors.size = G.neighbors.size) (st : MachineState)
    (hD : Done48 t ra G sg L c cl pl lab sr lens (OthU b ⋆ (HeapS ⋆ R)) b cap Rw vv0 dv0 ev0 st) :
    Eventually (Proc.step sparseImage) (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧
      (σ.os = os ∧ SysV.Ret updatecanSgD (SgAt sg L G ⋆
        (CanonSgAt c cl (Hex.GraphIso.Nauty.Sparse.updatecan (.ofGraph G) Rw lab sr) n ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ (NausparseAt snSz sn ⋆ (HeapS ⋆ R))))) ra t σ.m.data))
      ⟨st, os, none⟩ := by
  obtain ⟨w, vv, dv, ev, hI, hpc, ⟨h1, h2, h3, h4⟩⟩ := hD
  obtain ⟨hU, hUo, hUn⟩ := upd_canon (.ofGraph G) Rw lab sr hsr hn0 hRo hfits hlab.size
    (fun k hk => IsautomSg.deg_le G (hlab.small _ (by omega))) hRw vv dv ev hI.v0 hI.d0 hI.e0
    hI.v hI.d hI.e
  exact .done _ ⟨rfl, hpc, rfl, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => close_post G sg L c cl pl lab R hb1 hb2 hc0 hcb hcap hcap' hB hBc hU
      hUo (hUn.trans hsz) h) h) h4⟩⟩

set_option maxHeartbeats 4000000 in
/-- `nauty_zalloc(4 n)` and on, with the new block. -/
theorem zcall48 (Z0 W : Mem 64 → Prop) (b : NausparseF → Int) (nde nv : Int)
    (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (vv0 dv0 ev0 : Nat → Int) (P : Proc → Prop) (os : OS)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn0 : 0 < n) (hn : n < 2 ^ 30) (hsr : sr ≤ n)
    (hnde : G.neighbors.size ≤ 2 ^ 38) (hsz : Rw.neighbors.size = G.neighbors.size)
    (hRw : CanonRowsI Rw sr vv0 dv0 ev0) (hlab : LabOk n lab) (hfits : Fits G Rw lab sr)
    (hfin : ∀ p : Nat, 0 < p → p + 4 * n ≤ 2 ^ 47 → ∀ st,
      Done48 t ra G sg L c cl pl lab sr lens (Z0 ⋆ (HeapS ⋆ R)) (setF (setF b .work1Sz n) .work1 p) n
        Rw vv0 dv0 ev0 st →
      Eventually (Proc.step sparseImage) P ⟨st, os, none⟩)
    (st : MachineState)
    (h : ZCall t ra G sg L c cl pl lab sr (Z0 ⋆ (HeapS ⋆ R)) nde nv lens vv0 dv0 ev0 W b st) :
    Eventually (Proc.step sparseImage) P ⟨st, os, none⟩ := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, vs, hsl, h5, h6, ⟨u, h7⟩, hZR, hrdi, hm⟩ := h
  simp only at hpc hm hrdi hZR
  subst hpc
  have hr : d.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 128 := hZR.rsp
  rw [zalloc_entry48]
  refine ProcSpec.call (sparse_nauty_zalloc_cells 4 n (W ⋆ Fr t.regs.rsp.toBitVec vs ra
    (UX G sg L c cl pl lab nde nv lens vv0 dv0 ev0 emp (setF b .work1Sz n) (Z0 ⋆ R)))
    (chunk048.toExecutable.addrOf 38))
    ⟨⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hr]; bv_omega, hZR.df,
      by rw [hr]; exact za_pre48 ra G sg L c cl pl lab lens R hm⟩, hrdi, by omega⟩ ?_
  rintro os' s' ⟨hos, p, hrax, -, hp0, hp, hrsp', hdf', hsv', hm2⟩
  rw [hos]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv'
  rw [hr] at hm2
  have hm3 := za_post48 ra G sg L c cl pl lab lens R hm2
  refine seg48 (zb_spec t ra G sg L c cl pl lab sr (Z0 ⋆ (HeapS ⋆ R)) nde nv lens vv0 dv0 ev0
    (Done48 t ra G sg L c cl pl lab sr lens (Z0 ⋆ (HeapS ⋆ R)) (setF (setF b .work1Sz n) .work1 p) n
      Rw vv0 dv0 ev0)
    (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n) (setF b .work1Sz n) vs h5 h6 u h7 s'
    ⟨hdf', by rw [hrsp', hr]; bv_omega, by rw [e6]; exact hZR.r15, by rw [e1]; exact hZR.rbx,
      by rw [e2]; exact hZR.rbp, by rw [e3]; exact hZR.r12, by rw [e4]; exact hZR.r13,
      by rw [e5]; exact hZR.r14⟩
    hn (by omega) p hrax hp0 (by omega) hm3 ?_) ?_
  · intro s'' hU hm4
    have ea : BitVec.ofInt 64 ((setF (setF b .work1Sz n) .work1 p) .work1) = BitVec.ofNat 64 p := by
      simp [setF]
    refine from44 t ra G sg L c cl pl lab sr lens _ _ n vs Rw vv0 dv0 ev0 nde nv (fun _ => 0) s'' hU
      hsl hn0 hn hsr hnde hsz hRw hlab (Nat.le_refl _) hfits ?_
    rw [ea]; exact hm4
  · intro st hD
    exact hfin p hp0 hp st hD

end Proc

set_option maxHeartbeats 4000000 in
/-- **`updatecan_sg`** (`0x409200`) meets its dispatch contract `UpdatecanSgC`. -/
theorem sparse_updatecan_sg_spec {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (c : BitVec 64) (cl : SgLoc) (lab : Array Nat)
    (pl : BitVec 64) (sr M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    UpdatecanSgC (Int64.ofInt updatecanSgA) G sg L Rw c cl lab pl sr M snSz sn R ra := by
  rintro os t ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, -, hr9, hlab, hsr, hsz, hfits, hnm⟩
  have hn0 := hnm.n0
  have hn30 : n < 2 ^ 30 := hnm.nlt
  rw [← sep_assoc] at hm
  obtain ⟨b, nde, nv, lens, vv0, dv0, ev0, hb1, hb2, hc0, hcb, hRw, hRo, hBc, hB, hm1⟩ :=
    open_pre G sg L c cl pl lab R hsz hm
  rw [sep_assoc] at hm1
  obtain ⟨vs0, hm2⟩ := entry_mem hm1
  have hnde : G.neighbors.size ≤ 2 ^ 38 := by have := hB.ndeLt; omega
  have hcap' : b .work1Sz < 2 ^ 63 := by rcases hcb with h | ⟨h1, h2⟩ <;> omega
  have hk : 4 * (b .work1Sz).toNat ≤ 2 ^ 64 := by rcases hcb with h | ⟨h1, h2⟩ <;> omega
  have hfin2 : ∀ p : Nat, 0 < p → p + 4 * n ≤ 2 ^ 47 → ∀ st,
      Done48 t ra G sg L c cl pl lab sr lens (OthU b ⋆ (HeapS ⋆ R))
        (setF (setF b .work1Sz n) .work1 p) n Rw vv0 dv0 ev0 st →
      Eventually (Proc.step sparseImage) _ ⟨st, os, none⟩ := fun p hp0 hp st hD =>
    fin48 t ra G sg L c cl pl lab sr lens R os snSz sn (setF (setF b .work1Sz n) .work1 p) n Rw vv0 dv0
      ev0 (by simp [setF, hb1]) (by simp [setF, hb2]) (by simp [setF])
      (Or.inr ⟨by simp [setF], by simp [setF]; omega⟩) (by simp [setF]) (by omega) hB hBc hRw hRo
      hsr hn0 hlab hfits hsz st (by rw [othU_set]; exact hD)
  rw [entry48]
  refine seg48 (Q := fun st =>
    Done48 t ra G sg L c cl pl lab sr lens (OthU b ⋆ (HeapS ⋆ R)) b (b .work1Sz).toNat Rw vv0 dv0
      ev0 st ∨
    ZCall t ra G sg L c cl pl lab sr (OthU b ⋆ (HeapS ⋆ R)) nde nv lens vv0 dv0 ev0
      (Owned (4 * (b .work1Sz).toNat) (BitVec.ofInt 64 (b .work1))) b st ∨
    FCall t ra G sg L c cl pl lab sr (OthU b ⋆ (HeapS ⋆ R)) nde nv lens vv0 dv0 ev0
      (Owned (4 * (b .work1Sz).toNat) (BitVec.ofInt 64 (b .work1))) b st)
    (pro1_spec t ra _ sg c pl sr n _ vs0 hdf hm2 hrdi hrsi hrdx hrcx hr9 hn30 (by omega)
      fun vs s hsv hP hm => pro2_spec t ra G sg L c cl pl lab sr _ _ nde nv lens vv0 dv0 ev0 _ b vs
        hsv s hP hm hc0 hcap' hn30
        (fun s' vs' hU hsl hm' => ⟨fun hle => by
          obtain ⟨w0, hmw⟩ := ux_cells ra G sg L c cl pl lab lens hk hm'
          exact ev48 (from44 t ra G sg L c cl pl lab sr lens _ b _ vs' Rw vv0 dv0 ev0 nde nv w0 s'
            hU.u31 hsl hn0 hn30 hsr hnde hsz hRw hlab hle hfits hmw) fun _ h => Or.inl h,
          fun _ _ => ev48 (za_spec t ra G sg L c cl pl lab sr _ nde nv lens vv0 dv0 ev0 _ b vs' hsl s'
            hU.u31 hn30 (by omega) hm') fun _ h => Or.inr (Or.inl h),
          fun _ _ => ev48 (fcall_spec t ra G sg L c cl pl lab sr _ nde nv lens vv0 dv0 ev0 _ b vs' hsl
            s' hU hn30 (by omega) hm') fun _ h => Or.inr (Or.inr h)⟩)) ?_
  rintro st (hD | hZ | hF)
  · exact fin48 t ra G sg L c cl pl lab sr lens R os snSz sn b _ Rw vv0 dv0 ev0 hb1 hb2 hc0 hcb rfl hk
      hB hBc hRw hRo hsr hn0 hlab hfits hsz st hD
  · exact zcall48 t ra G sg L c cl pl lab sr lens R (OthU b) _ b nde nv Rw vv0 dv0 ev0 _ os hal hn0
      hn30 hsr hnde hsz hRw hlab hfits hfin2 st hZ
  · obtain ⟨d, pc⟩ := st
    obtain ⟨hpc, vs, hsl, h5, h7, ⟨u, h6⟩, hZR, hm⟩ := hF
    simp only at hpc hm hZR
    subst hpc
    have hr : d.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 128 := hZR.rsp
    rw [free_entry48]
    refine ProcSpec.call (sparse_free_spec (Owned 24 (t.regs.rsp.toBitVec - 152) ⋆
      Fr t.regs.rsp.toBitVec vs ra _) (chunk048.toExecutable.addrOf 143))
      ⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hr]; bv_omega, hZR.df,
        by rw [hr]; exact free_pre48 ra hm⟩ ?_
    rintro os' s' ⟨hos, ⟨hrsp', hdf', hsv', hm3⟩, -, -⟩
    rw [hos]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv'
    rw [hr] at hm3
    refine seg48 (fb_spec t ra G sg L c cl pl lab sr _ nde nv lens vv0 dv0 ev0 _ b vs hsl h5 h7 u h6 s'
      ⟨hdf', by rw [hrsp', hr]; bv_omega, by rw [e6]; exact hZR.r15, by rw [e1]; exact hZR.rbx,
        by rw [e2]; exact hZR.rbp, by rw [e3]; exact hZR.r12, by rw [e4]; exact hZR.r13,
        by rw [e5]; exact hZR.r14⟩
      hn30 (by omega) (free_post48 ra hm3)) ?_
    intro st hZ
    exact zcall48 t ra G sg L c cl pl lab sr lens R (OthU b) _ b nde nv Rw vv0 dv0 ev0 _ os hal hn0
      hn30 hsr hnde hsz hRw hlab hfits hfin2 st hZ

end Track4.Sp.Fn.UpdatecanSg
