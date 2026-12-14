import Track4.Sp.Fn.TestcanlabSgRows
import Track4.Sp.Fn.TestcanlabSgConv
import Track4.Sp.Fn.Free
import Track4.Sp.Fn.Calloc
import Track4.Lift

/-!
# `testcanlab_sg` meets `TestcanlabSgC`

The prologue (`pro1_spec`, `pro2_spec`); `DYNALLOC1(work1, n)` (`free` through
`sparse_free_spec` when `0 < work1_sz < n`, then `nauty_zalloc(4 n)` through
`sparse_nauty_zalloc_cells`: `zcall1`); `preparemarks1(n)` (the same for `vmark1` with
`nauty_zalloc(2 n)`: `from33`, `zcall2`); the old blocks go back to the heap. Then `INVLAB` and
the row loop (`from51`: `s51_spec`, `inv_loop`, `s64_spec`, `rows_proc`), and the contract's
postcondition from `TFin` (`fin54`).

Unreached branches: `alloc_error` (indices 32, 47; `zb1_spec`, `zb2_spec`: `nauty_zalloc`
returns `p > 0`), `n <= 0` (index 54; `s51_spec`), `vmark1_sz = 0` before `memset` (index 153;
`ms_call_spec`). A kept `vmark1` block at pointer `0` with `2^46` marks would overlap the stamp
cell (`marks_big_false`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv heap_eq')
open NautyVerified.Proofs.Sparse (rowCode Scan stored)

attribute [local instance] chunk054_layout

set_option maxRecDepth 100000 in
theorem entry54 : Int64.ofInt testcanlabSgA = chunk054.toExecutable.addrOf 0 := by decide

set_option maxRecDepth 100000 in
theorem zalloc_entry54a : chunk054.toExecutable.addrOf 30 + (-31906 : Int64) = sparseNautyZalloc := by
  rw [show sparseNautyZalloc = (letI := chunk017_layout; chunk017.toExecutable.addrOf 0) by
    unfold sparseNautyZalloc; rw [chunk017_addrOf' 0 (by decide)]]
  decide

set_option maxRecDepth 100000 in
theorem zalloc_entry54b : chunk054.toExecutable.addrOf 45 + (-31971 : Int64) = sparseNautyZalloc := by
  rw [show sparseNautyZalloc = (letI := chunk017_layout; chunk017.toExecutable.addrOf 0) by
    unfold sparseNautyZalloc; rw [chunk017_addrOf' 0 (by decide)]]
  decide

set_option maxRecDepth 100000 in
theorem free_entry54a : chunk054.toExecutable.addrOf 197 + (-32992 : Int64) = sparseFree := by
  rw [show sparseFree = (letI := chunk008_layout; chunk008.toExecutable.addrOf 0) by
    unfold sparseFree; rw [chunk008_addrOf' 0 (by decide)]]
  decide

set_option maxRecDepth 100000 in
theorem free_entry54b : chunk054.toExecutable.addrOf 220 + (-33049 : Int64) = sparseFree := by
  rw [show sparseFree = (letI := chunk008_layout; chunk008.toExecutable.addrOf 0) by
    unfold sparseFree; rw [chunk008_addrOf' 0 (by decide)]]
  decide

theorem ev54 {Q Q' : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1 chunk054.toExecutable) Q st) (f : ∀ s, Q s → Q' s) :
    Eventually (step1 chunk054.toExecutable) Q' st :=
  eventually_trans _ _ _ _ h fun s hs => .done _ (f s hs)

theorem slT_upd6 {t : MachineData} {L cl : SgLoc} {psr : BitVec 64} {n : Nat} {vs : Nat → Int}
    (h : SlT t L cl psr n vs) (v : Int) : SlT t L cl psr n (upd vs 6 v) :=
  ⟨savedOk_upd h.sv (i := 6) (by omega) _, h.s0, h.s1, h.s2, h.s3, h.s9, h.s11⟩

/-! ## Memory plumbing around the calls -/

theorem res24T (r : BitVec 64) : Reserve 24 (r - 160) = Owned 24 (r - 184) := by
  unfold Reserve; rw [show r - 160 - BitVec.ofNat 64 24 = r - 184 by bv_omega]

theorem free_pre54 {m : Mem 64} {r : BitVec 64} {x ra : Int64} {vs : Nat → Int} {X : Mem 64 → Prop}
    (h : m =⋆ CallMem r x vs ra X) :
    m =⋆ RetCell x (r - 160) ⋆ (Reserve 0 (r - 160) ⋆ (Owned 24 (r - 184) ⋆ Fr r vs ra X)) := by
  simp only [Reserve, Owned.zero, emp_sep]
  unfold CallMem at h
  exact sep_conv (by ac_rfl) h

theorem free_post54 {m : Mem 64} {r : BitVec 64} {ra : Int64} {vs : Nat → Int} {X : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (r - 160) ⋆ (Reserve 0 (r - 160) ⋆ (Owned 24 (r - 184) ⋆ Fr r vs ra X))) :
    m =⋆ BodyMem r vs ra X := by
  simp only [Reserve, Owned.zero, emp_sep] at h
  unfold BodyMem
  exact sep_conv (by ac_rfl) h

section Plumb
variable {m : Mem 64} {r : BitVec 64} {x ra : Int64} {vs : Nat → Int} {n : Nat}
  {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {c : BitVec 64} {cl : SgLoc}
  {pl : BitVec 64} {lab : Array Nat} {nde nv : Int} {lens vv dv ev : Nat → Int}
  {W MK ST PS : Mem 64 → Prop} {b : NausparseF → Int} {Z0 R : Mem 64 → Prop}

theorem zaW_pre
    (h : m =⋆ CallMem r x vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b
      (Z0 ⋆ (HeapS ⋆ R)))) :
    m =⋆ RetCell x (r - 160) ⋆ (Reserve 24 (r - 160) ⋆ (Track4.Sp.Heap ⋆
      (W ⋆ Fr r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev emp MK ST PS b (Z0 ⋆ R))))) := by
  rw [res24T, heap_eq']
  unfold CallMem Fr TX at h; unfold Fr TX
  simp only [emp_sep]
  exact sep_conv (by ac_rfl) h

theorem zaW_post {p : BitVec 64}
    (h : m =⋆ Owned 8 (r - 160) ⋆ (Reserve 24 (r - 160) ⋆ (Track4.Sp.Heap ⋆
      (CellsAt 4 p (fun _ => 0) n ⋆ (W ⋆ Fr r vs ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev emp MK ST PS b (Z0 ⋆ R))))))) :
    m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 p (fun _ => 0) n)
      MK ST PS b (Z0 ⋆ (HeapS ⋆ R))) := by
  rw [res24T] at h
  have h1 : m =⋆ Track4.Sp.Heap ⋆ W ⋆ (CellsAt 4 p (fun _ => 0) n ⋆ (Owned 8 (r - 160) ⋆
      (Owned 24 (r - 184) ⋆ Fr r vs ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev emp MK ST PS b (Z0 ⋆ R))))) :=
    sep_conv (by ac_rfl) h
  have h2 := Track4.Sp.Heap.absorb h1
  rw [heap_eq'] at h2
  unfold BodyMem Fr TX; unfold Fr TX at h2
  simp only [emp_sep] at h2
  exact sep_conv (by ac_rfl) h2

theorem zaM_pre
    (h : m =⋆ CallMem r x vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b
      (Z0 ⋆ (HeapS ⋆ R)))) :
    m =⋆ RetCell x (r - 160) ⋆ (Reserve 24 (r - 160) ⋆ (Track4.Sp.Heap ⋆
      (MK ⋆ Fr r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W emp ST PS b (Z0 ⋆ R))))) := by
  rw [res24T, heap_eq']
  unfold CallMem Fr TX at h; unfold Fr TX
  simp only [emp_sep]
  exact sep_conv (by ac_rfl) h

theorem zaM_post {p : BitVec 64}
    (h : m =⋆ Owned 8 (r - 160) ⋆ (Reserve 24 (r - 160) ⋆ (Track4.Sp.Heap ⋆
      (CellsAt 2 p (fun _ => 0) n ⋆ (MK ⋆ Fr r vs ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev W emp ST PS b (Z0 ⋆ R))))))) :
    m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W (CellsAt 2 p (fun _ => 0) n)
      ST PS b (Z0 ⋆ (HeapS ⋆ R))) := by
  rw [res24T] at h
  have h1 : m =⋆ Track4.Sp.Heap ⋆ MK ⋆ (CellsAt 2 p (fun _ => 0) n ⋆ (Owned 8 (r - 160) ⋆
      (Owned 24 (r - 184) ⋆ Fr r vs ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev W emp ST PS b (Z0 ⋆ R))))) :=
    sep_conv (by ac_rfl) h
  have h2 := Track4.Sp.Heap.absorb h1
  rw [heap_eq'] at h2
  unfold BodyMem Fr TX; unfold Fr TX at h2
  simp only [emp_sep] at h2
  exact sep_conv (by ac_rfl) h2

theorem tx_split {Z : Mem 64 → Prop} :
    BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z) =
      W ⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev emp MK ST PS b Z) := by
  unfold BodyMem Fr TX; simp only [emp_sep]; ac_rfl

/-- `work1`'s kept block as cells. -/
theorem tx_cells {Z : Mem 64 → Prop} {k : Nat} {p : BitVec 64} (hk : 4 * k ≤ 2 ^ 64)
    (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev (Owned (4 * k) p) MK ST PS
      b Z)) :
    ∃ w, m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 p w k) MK ST PS
      b Z) := by
  rw [tx_split] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨w, hw⟩ := CellsAt.of_owned 4 p k m1 hk h1
  exact ⟨w, by rw [tx_split]; exact ⟨m1, m2, hu, hd, hw, h2⟩⟩

/-- Two 2-byte cells at one address cannot be separate. -/
theorem cell2_twice {a : BitVec 64} {u v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ cell 2 a u ⋆ (cell 2 a v ⋆ F)) : False := by
  have h1 := Mem.storeInt_sep a 2 _ _ m ⟨h, Int.toBytes_length _ _⟩ (v + 1)
  have h2 : m.storeInt a 2 (v + 1) =⋆ Eq ((Int.toBytes 2 v).At a) ⋆
      (Eq ((Int.toBytes 2 (v + 1)).At a) ⋆ F) := by
    unfold cell at h1; exact sep_conv (by ac_rfl) h1
  have l1 := Mem.loadInt_sep _ a 2 _ _ h1 (Int.toBytes_length _ _) (by decide)
  have l2 := Mem.loadInt_sep _ a 2 _ _ h2 (Int.toBytes_length _ _) (by decide)
  rw [l1] at l2
  have e := congrArg (fun o => BitVec.ofInt 16 (o.getD 0)) l2
  simp only [Option.getD_some, ofInt_ofBytes_toBytes 16 2 rfl] at e
  have e2 := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofInt] at e2
  omega

/-- `vmark1`'s marks at `0` with `2^46` cells would cover the stamp cell. -/
theorem marks_big_false {mk : Nat → Int} {cap : Nat} {v : Int} {Z : Mem 64 → Prop}
    (hcap : 2 ^ 46 ≤ cap)
    (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W
      (CellsAt 2 (BitVec.ofInt 64 0) mk cap) (cell 2 vmark1ValA v) PS b Z)) : False := by
  obtain ⟨F, hF⟩ := CellsAt.extract (k := 2) (a := BitVec.ofInt 64 0) (vs := mk)
    (i := 0x20a041) (show 0x20a041 < cap by omega)
  rw [hF] at h
  have ea : cellAddr 2 (BitVec.ofInt 64 0) 0x20a041 = vmark1ValA := by decide
  rw [ea] at h
  have h' : m =⋆ cell 2 vmark1ValA (mk 0x20a041) ⋆ (cell 2 vmark1ValA v ⋆
      (F ⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W emp emp PS b Z))) := by
    unfold BodyMem Fr TX at h ⊢; simp only [emp_sep]; exact sep_conv (by ac_rfl) h
  exact cell2_twice h'

end Plumb

/-! ## Facts -/

/-- The cap-free facts the rows need. -/
structure RB (n : Nat) (G : Hex.SparseGraph n) (lab : Array Nat)
    (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (vv dv ev : Nat → Int) : Prop where
  cr : CanonRowsI Rw n vv dv ev
  sz : Rw.neighbors.size = G.neighbors.size
  n30 : n < 2 ^ 30
  hlab : LabOk n lab
  off : ∀ i < n, Rw.offsets[i]! < 2 ^ 40
  goff : ∀ i < n, G.offsets[i]! < 2 ^ 40
  scan : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab)

theorem RB.ok {n : Nat} {G : Hex.SparseGraph n} {lab : Array Nat}
    {Rw : Hex.GraphIso.Nauty.Sparse.Rows n} {vv dv ev : Nat → Int} (h : RB n G lab Rw vv dv ev)
    {cap cap1 : Nat} (h1 : n ≤ cap) (h2 : n ≤ cap1) (h3 : 2 * cap < 2 ^ 64) :
    RowsOk n G lab Rw vv dv ev cap cap1 :=
  ⟨h1, h2, h3, h.cr, h.sz, h.n30, h.hlab, h.off, h.goff, h.scan⟩

theorem rb_of {n : Nat} {G : Hex.SparseGraph n} {lab : Array Nat}
    {Rw : Hex.GraphIso.Nauty.Sparse.Rows n} {vv dv ev : Nat → Int} {sg : BitVec 64} {L : SgLoc}
    (hCR : CanonRowsI Rw n vv dv ev) (hsz : Rw.neighbors.size = G.neighbors.size)
    (hB : SgBounds sg L n G.neighbors.size) (hlab : LabOk n lab) :
    RB n G lab Rw vv dv ev := by
  have hn0 := hB.n0
  have hnde := hB.ndeLt
  have hbase : baseRows Rw n ≤ G.neighbors.size := by rw [← hsz]; exact hCR.base_le
  refine ⟨hCR, hsz, hB.nlt, hlab, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · have h1 := rw_chain hCR i (n - i) (by omega)
    rw [show i + (n - i) = n by omega] at h1
    have h2 : baseRows Rw n = Rw.offsets[n]! := by unfold baseRows; rw [if_neg (by omega)]
    omega
  · have := G.offset_le (show i ≤ n by omega)
    omega
  · refine NautyVerified.Proofs.Sparse.testcanlab_rows (.ofGraph G) Rw lab ?_ hlab.size hn0
    intro i hi k hk
    rw [stored_eq] at hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    rw [List.mem_range'_1] at hj
    have := row_in hCR hi
    exact hCR.small j (by omega)

/-- `work1`'s block and the statics other than `vmark1`, relative to the entry's `b0`. -/
structure W1Ok (b0 b : NausparseF → Int) (cap1 : Nat) : Prop where
  sn1 : b .snworkSz = b0 .snworkSz
  sn2 : b .snwork = b0 .snwork
  oth : OthT b = OthT b0
  w1 : ∀ m, Owned (4 * cap1) (BitVec.ofInt 64 (b .work1)) m → DynBlock 4 (b .work1Sz) (b .work1) m
  c1 : 4 * cap1 ≤ 2 ^ 64

/-- What the postcondition needs of the final statics. -/
structure FinOk (b0 b : NausparseF → Int) (cap cap1 : Nat) : Prop where
  w : W1Ok b0 b cap1
  cap : cap = (b .vmark1Sz).toNat
  v0 : 0 ≤ b .vmark1Sz
  vb : (b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47)

theorem W1Ok.set2 {b0 b : NausparseF → Int} {cap1 : Nat} (h : W1Ok b0 b cap1) (v q : Int) :
    W1Ok b0 (setF (setF b .vmark1Sz v) .vmark1 q) cap1 := by
  have e1 : (setF (setF b .vmark1Sz v) .vmark1 q) .work1 = b .work1 := by simp [setF]
  have e2 : (setF (setF b .vmark1Sz v) .vmark1 q) .work1Sz = b .work1Sz := by simp [setF]
  refine ⟨by simp [setF, h.sn1], by simp [setF, h.sn2], by rw [othT_set2]; exact h.oth, ?_, h.c1⟩
  rw [e1, e2]; exact h.w1

/-! ## The postcondition -/

section Fin
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (R : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (b0 : NausparseF → Int)

/-- The contract's postcondition. -/
def Post54 (snSz sn : Int) (os : OS) : Proc → Prop := fun σ => σ.exit = none ∧ σ.m.pc = ra ∧
  (σ.os = os ∧ SysV.Ret testcanlabSgD (SgAt sg L G ⋆ (CanonSgAt c cl Rw n ⋆
    (CellsAt 4 pl (arrInt lab) n ⋆
    (cell 4 psr ((Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab).2 : Int) ⋆
      (NausparseAt snSz sn ⋆ (HeapS ⋆ R)))))) ra t σ.m.data ∧
  σ.m.data.regs.rax.toBitVec.setWidth 32 =
    BitVec.ofInt 32 (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab).1)

/-- The contract's postcondition, from `TFin`. -/
theorem fin54 (os : OS) (b : NausparseF → Int) (cap cap1 : Nat) (hF : FinOk b0 b cap cap1)
    (hB : SgBounds sg L n G.neighbors.size) (hBc : SgBounds c cl n G.neighbors.size)
    (hR : CanonRowsI Rw n vv dv ev) (hRo : Rw.offsets.size = n + 1)
    (hsz : Rw.neighbors.size = G.neighbors.size) (st : MachineState)
    (hT : TFin t ra G sg L c cl pl psr lab (OthT b0 ⋆ (HeapS ⋆ R)) nde nv lens vv dv ev b cap cap1
      Rw st) :
    Eventually (Proc.step sparseImage)
      (Post54 t ra G sg L c cl pl psr lab R Rw (b0 .snworkSz) (b0 .snwork) os) ⟨st, os, none⟩ := by
  obtain ⟨w, mk, sv, hM, hpc, ⟨h1, h2, h3, h4⟩, hrax⟩ := hT
  rw [← hF.w.oth] at h4
  exact .done _ ⟨rfl, hpc, rfl, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => close_post G sg L c cl pl psr lab R hF.w.sn1 hF.w.sn2 hF.w.w1
      hF.w.c1 hF.cap hF.v0 hF.vb hM hB hBc hR hRo hsz h) h) h4⟩, hrax⟩

end Fin

/-! ## The process -/

section Proc
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (R : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (x0 : Int) (b0 : NausparseF → Int) (P : Proc → Prop)
  (os : OS)

/-- The end, for every final state of the statics. -/
def HFin : Prop :=
  ∀ (b : NausparseF → Int) (cap cap1 : Nat), FinOk b0 b cap cap1 → ∀ st,
    TFin t ra G sg L c cl pl psr lab (OthT b0 ⋆ (HeapS ⋆ R)) nde nv lens vv dv ev b cap cap1 Rw st →
    Eventually (Proc.step sparseImage) P ⟨st, os, none⟩

set_option maxHeartbeats 4000000 in
/-- Index 51 on: `INVLAB`, the row loop, the end. -/
theorem from51 (b : NausparseF → Int) (cap cap1 : Nat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hRB : RB n G lab Rw vv dv ev) (vs : Nat → Int) (v0 : Nat) (w mk : Nat → Int) (s : MachineData)
    (hR : TR t L cl pl n s) (hsl : SlT t L cl psr n vs) (hs6 : vs 6 = cap) (hncap : n ≤ cap)
    (hcapl : cap < 2 ^ 46) (hncap1 : n ≤ cap1) (hM : MkOk cap v0 mk) (hn0 : 0 < n)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (v0 : Int))
        (cell 4 psr x0) b (OthT b0 ⋆ (HeapS ⋆ R))))
    (hfin : ∀ st, TFin t ra G sg L c cl pl psr lab (OthT b0 ⋆ (HeapS ⋆ R)) nde nv lens vv dv ev b
      cap cap1 Rw st → Eventually (Proc.step sparseImage) P ⟨st, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk054.toExecutable.addrOf 51⟩, os, none⟩ := by
  refine seg54 (s51_spec t ra G sg L c cl pl lab _ nde nv lens vv dv ev _ _ _ b vs cap1 psr
    (RowAt t ra G sg L c cl pl psr lab (OthT b0 ⋆ (HeapS ⋆ R)) nde nv lens vv dv ev (cell 4 psr x0) b
      cap cap1 Rw 0) w s hR hsl hn0 hRB.n30 hmem ?_) ?_
  · rintro ⟨s', pc'⟩ hA
    have hpc : pc' = chunk054.toExecutable.addrOf 58 := hA.1
    subst hpc
    refine inv_loop t ra G sg L c cl pl lab _ nde nv lens vv dv ev _ _ _ b vs cap1 hRB.n30 hncap1
      hRB.hlab _ ?_ n 0 (by omega) hn0 s' hA
    rintro ⟨s'', pc''⟩ hD
    have hpc : pc'' = chunk054.toExecutable.addrOf 64 := hD.1
    subst hpc
    exact s64_spec t ra G sg L c cl pl psr lab _ nde nv lens vv dv ev _ b cap cap1 Rw vs v0 mk s''
      hsl hs6 hncap hcapl hn0 hRB.n30 hM hD
  · intro st hRow
    exact rows_proc t ra G sg L c cl pl psr lab _ nde nv lens vv dv ev b cap cap1 Rw
      (hRB.ok hncap hncap1 (by omega)) x0 P os hal hfin n 0 st (by omega) hRow

set_option maxHeartbeats 4000000 in
/-- `nauty_zalloc(2 n)` for `vmark1` and on. -/
theorem zcall2 (b : NausparseF → Int) (cap1 : Nat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hRB : RB n G lab Rw vv dv ev) (hn0 : 0 < n) (hncap1 : n ≤ cap1) (hw : W1Ok b0 b cap1)
    (hfin : HFin t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw b0 P os)
    (vs : Nat → Int) (hsl : SlT t L cl psr n vs) (w : Nat → Int) (MK : Mem 64 → Prop) (val : Int)
    (st : MachineState)
    (h : ZCall2 t ra G sg L c cl pl lab (OthT b0 ⋆ (HeapS ⋆ R)) nde nv lens vv dv ev vs
      (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1) MK (cell 2 vmark1ValA val) (cell 4 psr x0) b st) :
    Eventually (Proc.step sparseImage) P ⟨st, os, none⟩ := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, hZR, hrdi, hm⟩ := h
  simp only at hpc hm hrdi hZR
  subst hpc
  have hn30 := hRB.n30
  have hr : d.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 160 := hZR.rsp
  rw [zalloc_entry54b]
  refine ProcSpec.call (sparse_nauty_zalloc_cells 2 n (MK ⋆ Fr t.regs.rsp.toBitVec vs ra
    (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1) emp
      (cell 2 vmark1ValA val) (cell 4 psr x0) (setF b .vmark1Sz n) (OthT b0 ⋆ R)))
    (chunk054.toExecutable.addrOf 45))
    ⟨⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hr]; bv_omega, hZR.df,
      by rw [hr]; exact zaM_pre hm⟩, hrdi, by omega⟩ ?_
  rintro os' s' ⟨hos, p, hrax, hp16, hp0, hp, hrsp', hdf', hsv', hm2⟩
  rw [hos]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv'
  rw [hr] at hm2
  have hm3 := zaM_post hm2
  have hZ' : ZT t L cl pl n 152 s' := ⟨hdf', by rw [hrsp', hr]; bv_omega, by rw [e3]; exact hZR.r12,
    by rw [e4]; exact hZR.r13, by rw [e5]; exact hZR.r14, by rw [e6]; exact hZR.r15⟩
  refine seg54 (zb2_spec t ra G sg L c cl pl lab (OthT b0 ⋆ (HeapS ⋆ R)) nde nv lens vv dv ev
    (fun st => st.pc = chunk054.toExecutable.addrOf 51 ∧ TR t L cl pl n st.data ∧
      st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 6 (n : Int)) ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
          (CellsAt 2 (BitVec.ofNat 64 p) (fun _ => 0) n) (cell 2 vmark1ValA 32000) (cell 4 psr x0)
          (setF (setF b .vmark1Sz n) .vmark1 (p : Int)) (OthT b0 ⋆ (HeapS ⋆ R))))
    _ _ _ val (setF b .vmark1Sz n) vs s' hZ' hn30 p hrax hp0 (by omega) hm3
    (fun s'' hR hm4 => .done _ ⟨rfl, hR, hm4⟩)) ?_
  rintro ⟨s'', pc''⟩ ⟨hpc, hR, hm4⟩
  simp only at hpc hR hm4
  subst hpc
  have ew : (setF (setF b .vmark1Sz n) .vmark1 (p : Int)) .work1 = b .work1 := by simp [setF]
  have ev' : BitVec.ofInt 64 ((setF (setF b .vmark1Sz n) .vmark1 (p : Int)) .vmark1) =
      BitVec.ofNat 64 p := by simp [setF]
  refine from51 t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw x0 b0 P os
    (setF (setF b .vmark1Sz n) .vmark1 (p : Int)) n cap1 hal hRB
    (upd vs 6 (n : Int)) 32000 w (fun _ => 0) s'' hR (slT_upd6 hsl _) (by simp [upd]) (Nat.le_refl _)
    (by omega) hncap1 ⟨by decide, by decide, fun _ _ => ⟨Int.le_refl _, by decide⟩⟩ hn0
    (by rw [ew, ev']; exact hm4) ?_
  exact hfin _ n cap1 ⟨hw.set2 _ _, by simp [setF], by simp [setF],
    Or.inr ⟨by simp [setF], by simp [setF]; omega⟩⟩

set_option maxHeartbeats 4000000 in
/-- Index 33 on: `preparemarks1(n)`, then the rest. -/
theorem from33 (b : NausparseF → Int) (cap1 : Nat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hRB : RB n G lab Rw vv dv ev) (hn0 : 0 < n) (hncap1 : n ≤ cap1) (hw : W1Ok b0 b cap1)
    (hfin : HFin t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw b0 P os)
    (vs : Nat → Int) (w mk : Nat → Int) (val : Int) (s : MachineData)
    (hR : TR t L cl pl n s) (hsl : SlT t L cl psr n vs)
    (hv1 : 1 ≤ val) (hv2 : val ≤ 32000) (hmk : ∀ i < (b .vmark1Sz).toNat, 0 ≤ mk i ∧ mk i ≤ val)
    (hc0 : 0 ≤ b .vmark1Sz)
    (hcb : (b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47))
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val)
        (cell 4 psr x0) b (OthT b0 ⋆ (HeapS ⋆ R)))) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk054.toExecutable.addrOf 33⟩, os, none⟩ := by
  have hn30 := hRB.n30
  have hcap' : b .vmark1Sz < 2 ^ 63 := by rcases hcb with h | ⟨h1, h2⟩ <;> omega
  refine seg54 (vm_spec t ra G sg L c cl pl lab (OthT b0 ⋆ (HeapS ⋆ R)) nde nv lens vv dv ev
    (fun st => (st.pc = chunk054.toExecutable.addrOf 51 ∧ TR t L cl pl n st.data ∧
        n ≤ (b .vmark1Sz).toNat ∧
        st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 6 (b .vmark1Sz)) ra
          (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
            (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val)
            (cell 4 psr x0) b (OthT b0 ⋆ (HeapS ⋆ R)))) ∨
      ZCall2 t ra G sg L c cl pl lab (OthT b0 ⋆ (HeapS ⋆ R)) nde nv lens vv dv ev (upd vs 6 (b .vmark1Sz))
        (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val)
        (cell 4 psr x0) b st ∨
      FCall2 t ra G sg L c cl pl lab (OthT b0 ⋆ (HeapS ⋆ R)) nde nv lens vv dv ev (upd vs 6 (b .vmark1Sz))
        (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val)
        (cell 4 psr x0) b st)
    _ _ _ _ b vs s hR hn30 hc0 hcap' hmem
    (fun s' hR' hrdi hm => ⟨fun hle => .done _ (Or.inl ⟨rfl, hR', hle, hm⟩),
      fun _ _ => ev54 (za2_spec t ra G sg L c cl pl lab _ nde nv lens vv dv ev _ _ _ _ b _ s' hR'.zt
        hn30 hm) fun _ h => Or.inr (Or.inl h),
      fun _ _ => ev54 (f2_spec t ra G sg L c cl pl lab _ nde nv lens vv dv ev _ _ _ _ b _ s' hR'.zt
        hrdi hm) fun _ h => Or.inr (Or.inr h)⟩)) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hR', hle, hm⟩ | hZ | hF)
  · simp only at hpc hR' hm
    subst hpc
    have hval : ((val.toNat : Nat) : Int) = val := Int.toNat_of_nonneg (by omega)
    have hcb' := hcb.resolve_left (by omega)
    have hcapl : (b .vmark1Sz).toNat < 2 ^ 46 := by
      refine Nat.lt_of_not_le fun hbig => ?_
      have hp0 : b .vmark1 = 0 := by omega
      rw [hp0] at hm
      exact marks_big_false (by omega) hm
    refine from51 t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw x0 b0 P os b
      (b .vmark1Sz).toNat cap1 hal hRB (upd vs 6 (b .vmark1Sz)) val.toNat w mk d hR'
      (slT_upd6 hsl _) (by simp only [upd, ↓reduceIte]; omega) hle hcapl hncap1
      ⟨by omega, by omega, fun i hi => by rw [hval]; exact hmk i hi⟩ hn0 (by rw [hval]; exact hm) ?_
    exact hfin b _ cap1 ⟨hw, rfl, hc0, hcb⟩
  · exact zcall2 t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw x0 b0 P os b cap1 hal hRB hn0
      hncap1 hw hfin _ (slT_upd6 hsl _) w _ val _ hZ
  · obtain ⟨hpc, hZR, hrdi, hm⟩ := hF
    simp only at hpc hm hZR
    subst hpc
    have hr : d.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 160 := hZR.rsp
    rw [free_entry54b]
    refine ProcSpec.call (sparse_free_spec (Owned 24 (t.regs.rsp.toBitVec - 184) ⋆
      Fr t.regs.rsp.toBitVec (upd vs 6 (b .vmark1Sz)) ra _) (chunk054.toExecutable.addrOf 220))
      ⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hr]; bv_omega, hZR.df,
        by rw [hr]; exact free_pre54 hm⟩ ?_
    rintro os' s' ⟨hos, ⟨hrsp', hdf', hsv', hm3⟩, -, -⟩
    rw [hos]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv'
    rw [hr] at hm3
    refine seg54 (fb2_spec t ra G sg L c cl pl lab _ nde nv lens vv dv ev _ _ _ _ b _ s'
      ⟨hdf', by rw [hrsp', hr]; bv_omega, by rw [e3]; exact hZR.r12, by rw [e4]; exact hZR.r13,
        by rw [e5]; exact hZR.r14, by rw [e6]; exact hZR.r15⟩
      hn30 (free_post54 hm3)) ?_
    intro st hZ
    exact zcall2 t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw x0 b0 P os b cap1 hal hRB hn0
      hncap1 hw hfin _ (slT_upd6 hsl _) w _ val st hZ

set_option maxHeartbeats 4000000 in
/-- `nauty_zalloc(4 n)` for `work1` and on. -/
theorem zcall1 (b : NausparseF → Int) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hRB : RB n G lab Rw vv dv ev) (hn0 : 0 < n)
    (hsn1 : b .snworkSz = b0 .snworkSz) (hsn2 : b .snwork = b0 .snwork) (hoth : OthT b = OthT b0)
    (hfin : HFin t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw b0 P os)
    (vs : Nat → Int) (hsl : SlT t L cl psr n vs) (W : Mem 64 → Prop) (mk : Nat → Int) (val : Int)
    (hv1 : 1 ≤ val) (hv2 : val ≤ 32000) (hmk : ∀ i < (b .vmark1Sz).toNat, 0 ≤ mk i ∧ mk i ≤ val)
    (hc0 : 0 ≤ b .vmark1Sz)
    (hcb : (b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47))
    (st : MachineState)
    (h : ZCall1 t ra G sg L c cl pl lab (OthT b0 ⋆ (HeapS ⋆ R)) nde nv lens vv dv ev vs W
      (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val)
      (cell 4 psr x0) b st) :
    Eventually (Proc.step sparseImage) P ⟨st, os, none⟩ := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, hZR, hrdi, hm⟩ := h
  simp only at hpc hm hrdi hZR
  subst hpc
  have hn30 := hRB.n30
  have hr : d.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 160 := hZR.rsp
  rw [zalloc_entry54a]
  refine ProcSpec.call (sparse_nauty_zalloc_cells 4 n (W ⋆ Fr t.regs.rsp.toBitVec vs ra
    (TX G sg L c cl pl lab nde nv lens vv dv ev emp
      (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val)
      (cell 4 psr x0) (setF b .work1Sz n) (OthT b0 ⋆ R)))
    (chunk054.toExecutable.addrOf 30))
    ⟨⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hr]; bv_omega, hZR.df,
      by rw [hr]; exact zaW_pre hm⟩, hrdi, by omega⟩ ?_
  rintro os' s' ⟨hos, p, hrax, hp16, hp0, hp, hrsp', hdf', hsv', hm2⟩
  rw [hos]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv'
  rw [hr] at hm2
  have hm3 := zaW_post hm2
  have hZ' : ZT t L cl pl n 152 s' := ⟨hdf', by rw [hrsp', hr]; bv_omega, by rw [e3]; exact hZR.r12,
    by rw [e4]; exact hZR.r13, by rw [e5]; exact hZR.r14, by rw [e6]; exact hZR.r15⟩
  refine seg54 (zb1_spec t ra G sg L c cl pl lab (OthT b0 ⋆ (HeapS ⋆ R)) nde nv lens vv dv ev
    (fun st => st.pc = chunk054.toExecutable.addrOf 33 ∧ TR t L cl pl n st.data ∧
      st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n)
          (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val)
          (cell 4 psr x0) (setF (setF b .work1Sz n) .work1 (p : Int)) (OthT b0 ⋆ (HeapS ⋆ R))))
    _ _ _ _ (setF b .work1Sz n) vs s' hZ' p hrax hp0 (by omega) hm3
    (fun s'' hR hm4 => .done _ ⟨rfl, hR, hm4⟩)) ?_
  rintro ⟨s'', pc''⟩ ⟨hpc, hR, hm4⟩
  simp only at hpc hR hm4
  subst hpc
  have ew : BitVec.ofInt 64 ((setF (setF b .work1Sz n) .work1 (p : Int)) .work1) =
      BitVec.ofNat 64 p := by simp [setF]
  have ev1 : (setF (setF b .work1Sz n) .work1 (p : Int)) .vmark1 = b .vmark1 := by simp [setF]
  have ev2 : (setF (setF b .work1Sz n) .work1 (p : Int)) .vmark1Sz = b .vmark1Sz := by simp [setF]
  have hw : W1Ok b0 (setF (setF b .work1Sz n) .work1 (p : Int)) n := by
    refine ⟨by simp [setF, hsn1], by simp [setF, hsn2], by rw [othT_set1]; exact hoth, ?_,
      by omega⟩
    have e1 : (setF (setF b .work1Sz n) .work1 (p : Int)) .work1 = (p : Int) := by simp [setF]
    have e2 : (setF (setF b .work1Sz n) .work1 (p : Int)) .work1Sz = (n : Int) := by simp [setF]
    rw [e1, e2]
    intro m hm'
    refine dyn_mk (by omega) (Or.inr ⟨by omega, by rw [Int.toNat_natCast]; omega⟩) ?_
    rw [Int.toNat_natCast]; exact hm'
  refine from33 t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw x0 b0 P os _ n hal hRB hn0
    (Nat.le_refl _) hw hfin vs (fun _ => 0) mk val s'' hR hsl hv1 hv2 (by rw [ev2]; exact hmk)
    (by rw [ev2]; exact hc0) (by rw [ev1, ev2]; exact hcb) (by rw [ew, ev1, ev2]; exact hm4)

end Proc

set_option maxHeartbeats 4000000 in
/-- **`testcanlab_sg`** (`0x409ca0`) meets its dispatch contract `TestcanlabSgC`. -/
theorem sparse_testcanlab_sg_spec {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (c : BitVec 64) (cl : SgLoc) (lab : Array Nat)
    (pl psr : BitVec 64) (sv : Int) (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    TestcanlabSgC (Int64.ofInt testcanlabSgA) G sg L Rw c cl lab pl psr sv M snSz sn R ra := by
  rintro os t ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, -, hr9, hlab, hsz, hnm⟩
  have hn0 := hnm.n0
  have hn30 : n < 2 ^ 30 := hnm.nlt
  rw [← sep_assoc] at hm
  obtain ⟨b, nde, nv, lens, vv, dv, ev, val, mk, hb1, hb2, hc0, hcb, hW, hv1, hv2, hmk, hvc0, hvcb,
    hCR, hRo, hBc, hB, hm1⟩ := open_pre G sg L c cl pl psr lab R hsz hm
  rw [sep_assoc] at hm1
  obtain ⟨vs0, hm2⟩ := entry_mem hm1
  have hRB := rb_of hCR hsz hB hlab
  have hcap' : b .work1Sz < 2 ^ 63 := by
    by_cases h0 : (b .work1Sz).toNat = 0
    · omega
    · have := hcb h0; omega
  have hk : 4 * (b .work1Sz).toNat ≤ 2 ^ 64 := by
    by_cases h0 : (b .work1Sz).toNat = 0
    · omega
    · have := hcb h0; omega
  have hfin : HFin t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw b
      (Post54 t ra G sg L c cl pl psr lab R Rw snSz sn os) os := by
    intro b' cap cap1 hF st hT
    have := fin54 t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw b os b' cap cap1 hF hB hBc
      hCR hRo hsz st hT
    rw [hb1, hb2] at this
    exact this
  rw [entry54]
  refine seg54 (Q := fun st =>
    (st.pc = chunk054.toExecutable.addrOf 33 ∧ ∃ vs, TR t L cl pl n st.data ∧ SlT t L cl psr n vs ∧
      n ≤ (b .work1Sz).toNat ∧
      st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev
          (Owned (4 * (b .work1Sz).toNat) (BitVec.ofInt 64 (b .work1)))
          (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val)
          (cell 4 psr sv) b (OthT b ⋆ (HeapS ⋆ R)))) ∨
    (∃ vs, SlT t L cl psr n vs ∧ ZCall1 t ra G sg L c cl pl lab (OthT b ⋆ (HeapS ⋆ R)) nde nv lens vv
      dv ev vs (Owned (4 * (b .work1Sz).toNat) (BitVec.ofInt 64 (b .work1)))
      (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val)
      (cell 4 psr sv) b st) ∨
    (∃ vs, SlT t L cl psr n vs ∧ FCall1 t ra G sg L c cl pl lab (OthT b ⋆ (HeapS ⋆ R)) nde nv lens vv
      dv ev vs (Owned (4 * (b .work1Sz).toNat) (BitVec.ofInt 64 (b .work1)))
      (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val)
      (cell 4 psr sv) b st))
    (pro1_spec t ra _ sg c pl psr n _ vs0 hdf hm2 hrdi hrsi hrdx hrcx hr9 hn30
      fun vs s hsv hP hm => pro2_spec t ra G sg L c cl pl psr lab _ _ nde nv lens vv dv ev _ _ _ _ b vs
        hsv s hP hm hc0 hcap' hn30
        (fun s' vs' hR hsl hm' => ⟨fun hle => .done _ (Or.inl ⟨rfl, vs', hR, hsl, hle, hm'⟩),
          fun _ _ => ev54 (za1_spec t ra G sg L c cl pl lab _ nde nv lens vv dv ev _ _ _ _ b vs' s'
            hR.zt hn30 hm') fun _ h => Or.inr (Or.inl ⟨vs', hsl, h⟩),
          fun _ _ => ev54 (f1_spec t ra G sg L c cl pl lab _ nde nv lens vv dv ev _ _ _ _ b vs' s'
            hR.zt hm') fun _ h => Or.inr (Or.inr ⟨vs', hsl, h⟩)⟩)) ?_
  rintro ⟨d, pc⟩ (⟨hpc, vs, hR, hsl, hle, hm3⟩ | ⟨vs, hsl, hZ⟩ | ⟨vs, hsl, hF⟩)
  · simp only at hpc hR hm3
    subst hpc
    obtain ⟨w, hm4⟩ := tx_cells hk hm3
    exact from33 t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw sv b _ os b _ hal hRB hn0 hle
      ⟨rfl, rfl, rfl, hW, hk⟩ hfin vs w mk val d hR hsl hv1 hv2 hmk hvc0 hvcb hm4
  · exact zcall1 t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw sv b _ os b hal hRB hn0 rfl rfl
      rfl hfin vs hsl _ mk val hv1 hv2 hmk hvc0 hvcb _ hZ
  · obtain ⟨hpc, hZR, hrdi, hm3⟩ := hF
    simp only at hpc hm3 hZR
    subst hpc
    have hr : d.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 160 := hZR.rsp
    rw [free_entry54a]
    refine ProcSpec.call (sparse_free_spec (Owned 24 (t.regs.rsp.toBitVec - 184) ⋆
      Fr t.regs.rsp.toBitVec vs ra _) (chunk054.toExecutable.addrOf 197))
      ⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hr]; bv_omega, hZR.df,
        by rw [hr]; exact free_pre54 hm3⟩ ?_
    rintro os' s' ⟨hos, ⟨hrsp', hdf', hsv', hm5⟩, -, -⟩
    rw [hos]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv'
    rw [hr] at hm5
    refine seg54 (fb1_spec t ra G sg L c cl pl lab _ nde nv lens vv dv ev _ _ _ _ b vs s'
      ⟨hdf', by rw [hrsp', hr]; bv_omega, by rw [e3]; exact hZR.r12, by rw [e4]; exact hZR.r13,
        by rw [e5]; exact hZR.r14, by rw [e6]; exact hZR.r15⟩
      hn30 (free_post54 hm5)) ?_
    intro st hZ
    exact zcall1 t ra G sg L c cl pl psr lab R nde nv lens vv dv ev Rw sv b _ os b hal hRB hn0 rfl rfl
      rfl hfin vs hsl _ mk val hv1 hv2 hmk hvc0 hvcb st hZ

end Track4.Sp.Fn.TestcanlabSg
