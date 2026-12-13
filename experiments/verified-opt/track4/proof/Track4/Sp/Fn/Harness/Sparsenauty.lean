import Track4.Sp.Fn.Harness.SparsenautyCall

/-!
# `sparsenauty` meets its contract (chunk 69, `0x40d580`)

The segments of `SparsenautyEntry`, `SparsenautyLoop` and `SparsenautyCall`, composed with
`nauty_zalloc`'s contract (`sparse_nauty_zalloc_spec`) and `nauty()`'s (`nautyContract`).

Not reached (each guard is proved false):
* `jne L40d700` (the `fwrite`/`exit` when `options->dispatch != &dispatch_sparse`):
  `optVals` has `dispatch = &dispatch_sparse` (`entry_seg1`);
* the `digraph != 0` branch: `options->digraph = 0` (`entry_seg4`);
* `jle` with `n ≤ 0`: `0 < n` (`entry_seg5`);
* `digraph = TRUE` at `L40d6f4`: `G` has no loops (`ScanG.noloop`, from `sg_noloop`; `inner1`);
* `jbe L40d6eb` (reuse of `snwork`) and `jne L40d6b4` (`free`): `snwork_sz = 0` (`alloc_a`);
* `je alloc_error` at `L40d725`: `nauty_zalloc` returns `p > 0` (`call_seg`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.SN
open Track4.Sparse Track4.Sp.NautyState Track4.Sp.Fn Track4.Sp.NautyTop Track4.Sp.Search
open Track4.Sp.IO Track4.Sp.Dispatch
open Track4.SparseDispatch (NausparseF nausparseR SgLoc SgAt SgBounds CanonSgAt SgInitAt
  NausparseAt)

/-! ## The memory at the entry -/

/-- nausparse.c's statics besides `snwork_sz`/`snwork` (as `NausparseAt` has them). -/
def NsB (b : NausparseF → Int) : Mem 64 → Prop :=
  Track4.SparseDispatch.MarksAt Track4.SparseDispatch.vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
    Track4.SparseDispatch.MarksAt Track4.SparseDispatch.vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
    Track4.NautyState.DynBlock 4 (b .work1Sz) (b .work1) ⋆
    Track4.NautyState.DynBlock 4 (b .work2Sz) (b .work2) ⋆
    Track4.SparseDispatch.HitsAt (b .work3Sz) (b .work3) ⋆
    Track4.SparseDispatch.DynBlock16 4 (b .work4Sz) (b .work4)

/-- What `sparsenauty` passes through to `nauty()` untouched (its `Z` is `Heap ⋆ QQ nb T`). -/
def QQ (nb : NausparseF → Int) (T : Mem 64 → Prop) : Mem 64 → Prop :=
  DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NsB nb ⋆ T))))

/-- The graph and the caller's arrays. -/
def TG {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (Lg : SgLoc)
    (pl pp po pc sb : BitVec 64) (out : List (Nat × List UInt8)) (O : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  SgAt sg Lg G.graph ⋆ SnTail G pl pp po pc sb out O R

theorem pre_conv {n k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {m : Mem 64} {r sg : BitVec 64}
    {Lg : SgLoc} {pl pp po pc sb : BitVec 64} {outf : Int} {out : List (Nat × List UInt8)}
    {O : List UInt8} {R : Mem 64 → Prop} {ra : Int64} {d : Nat}
    (h : m =⋆ RetCell ra r ⋆ (Reserve d r ⋆ SnMem G r sg Lg pl pp po pc sb outf out O R)) :
    ∃ fr nb, nb .snworkSz = 0 ∧ nb .snwork = 0 ∧
      m =⋆ RetCell ra r ⋆ (Reserve d r ⋆ (SArgs r pc ⋆ (optR.At (optVals outf fr) ⋆
        (nausparseR.At nb ⋆ (Heap ⋆ QQ nb (TG G sg Lg pl pp po pc sb out O R)))))) := by
  unfold SnMem at h
  have h0 := sep_cast h (Q := OptsAt outf ⋆ (RetCell ra r ⋆ (Reserve d r ⋆ (SArgs r pc ⋆
    (NausparseAt 0 0 ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆
      (SgAt sg Lg G.graph ⋆ SnTail G pl pp po pc sb out O (Heap ⋆ R))))))))))) (by ac_rfl)
  unfold OptsAt at h0
  obtain ⟨fr, h1⟩ := Track4.Sp.IO.sep_ex.1 h0
  have h2 := sep_cast h1 (Q := NausparseAt 0 0 ⋆ (optR.At (optVals outf fr) ⋆ (RetCell ra r ⋆
    (Reserve d r ⋆ (SArgs r pc ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆
      (NautilAt ⋆ (SgAt sg Lg G.graph ⋆ SnTail G pl pp po pc sb out O (Heap ⋆ R))))))))))) (by
    ac_rfl)
  unfold NausparseAt at h2
  obtain ⟨nb, h3⟩ := Track4.Sp.IO.sep_ex.1 h2
  obtain ⟨hs, h4⟩ := sep_pure.1 h3
  obtain ⟨hw, h5⟩ := sep_pure.1 h4
  refine ⟨fr, nb, hs, hw, sep_cast h5 ?_⟩
  unfold QQ NsB TG SnTail; ac_rfl

/-! ## The graph -/

/-- The cells of `SgAt`. -/
def SgCells {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  cell 8 sg (G.neighbors.size : Int) ⋆ cell 8 (sg + 8) (ptr L.v) ⋆ cell 4 (sg + 16) n ⋆
    Owned 4 (sg + 20) ⋆ cell 8 (sg + 24) (ptr L.d) ⋆ cell 8 (sg + 32) (ptr L.e) ⋆
    cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48) ⋆
    CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆
    CellsAt 4 L.d (fun i => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)) n ⋆
    CellsAt 4 L.e (fun j => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int))
      G.neighbors.size

theorem sg_of_mm {n k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {m : Mem 64} {L : Loc} {f : FV}
    {ov : OptF → Int} {nb : NausparseF → Int} {sg : BitVec 64} {Lg : SgLoc}
    {pl pp po pc sb : BitVec 64} {out : List (Nat × List UInt8)} {O : List UInt8}
    {R : Mem 64 → Prop}
    (h : m =⋆ Mm L f ov nb (Heap ⋆ QQ nb (TG G sg Lg pl pp po pc sb out O R))) :
    SgBounds sg Lg n G.graph.neighbors.size ∧ ∃ F, m =⋆ SgCells sg Lg G.graph ⋆ F := by
  have h1 : m =⋆ SgAt sg Lg G.graph ⋆ (Fr L.r f ⋆ (RetCell L.ra L.r ⋆ (Reserve L.K (L.r - 160) ⋆
      (Owned 8 (L.r - 160) ⋆ (SArgs L.r L.pc ⋆ (optR.At ov ⋆ (nausparseR.At nb ⋆ (Heap ⋆
        (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NsB nb ⋆
          SnTail G pl pp po pc sb out O R))))))))))))) :=
    sep_cast h (by unfold Mm Up Xs QQ TG; ac_rfl)
  obtain ⟨hb, h2⟩ := (sep_pure (φ := SgBounds sg Lg n G.graph.neighbors.size)
    (P := SgCells sg Lg G.graph)).1 h1
  exact ⟨hb, _, h2⟩

theorem sg_nv {n : Nat} {G : Hex.SparseGraph n} {m : Mem 64} {sg : BitVec 64} {Lg : SgLoc}
    {F : Mem 64 → Prop} (h : m =⋆ SgCells sg Lg G ⋆ F) : ∃ F, m =⋆ cell 4 (sg + 16) n ⋆ F := by
  have h' := h; unfold SgCells at h'; refine ⟨?F, ?h⟩; case h => ecancel

theorem sg_vp {n : Nat} {G : Hex.SparseGraph n} {m : Mem 64} {sg : BitVec 64} {Lg : SgLoc}
    {F : Mem 64 → Prop} (h : m =⋆ SgCells sg Lg G ⋆ F) :
    ∃ F, m =⋆ cell 8 (sg + 8) (ptr Lg.v) ⋆ F := by
  have h' := h; unfold SgCells at h'; refine ⟨?F, ?h⟩; case h => ecancel

theorem sg_dp {n : Nat} {G : Hex.SparseGraph n} {m : Mem 64} {sg : BitVec 64} {Lg : SgLoc}
    {F : Mem 64 → Prop} (h : m =⋆ SgCells sg Lg G ⋆ F) :
    ∃ F, m =⋆ cell 8 (sg + 24) (ptr Lg.d) ⋆ F := by
  have h' := h; unfold SgCells at h'; refine ⟨?F, ?h⟩; case h => ecancel

theorem sg_ep {n : Nat} {G : Hex.SparseGraph n} {m : Mem 64} {sg : BitVec 64} {Lg : SgLoc}
    {F : Mem 64 → Prop} (h : m =⋆ SgCells sg Lg G ⋆ F) :
    ∃ F, m =⋆ cell 8 (sg + 32) (ptr Lg.e) ⋆ F := by
  have h' := h; unfold SgCells at h'; refine ⟨?F, ?h⟩; case h => ecancel

theorem sn_deg_pairwise : ∀ (l : List Nat) (lo hi : Nat), l.Pairwise (· < ·) →
    (∀ x ∈ l, lo ≤ x ∧ x < hi) → l.length ≤ hi - lo
  | [], _, _, _, _ => Nat.zero_le _
  | a :: t, lo, hi, hp, hb => by
    rw [List.pairwise_cons] at hp
    have ha := hb a (List.mem_cons_self ..)
    have := sn_deg_pairwise t (a + 1) hi hp.2 fun x hx =>
      ⟨hp.1 x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩
    simp only [List.length_cons]
    omega

/-- A row has at most `n` entries. -/
theorem sn_deg_le {n : Nat} (G : Hex.SparseGraph n) {i : Nat} (hi : i < n) :
    (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i ≤ n := by
  have hd : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i = (G.nbrs ⟨i, hi⟩).size :=
    G.degree_eq_size ⟨i, hi⟩
  rw [hd]
  have hs := G.sorted ⟨i, hi⟩
  have hl := sn_deg_pairwise ((G.nbrs ⟨i, hi⟩).toList.map Fin.val) 0 n
    (List.pairwise_map.2 hs) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨Nat.zero_le _, y.isLt⟩)
  simpa using hl

theorem sg_hv {n : Nat} {G : Hex.SparseGraph n} {m : Mem 64} {sg : BitVec 64} {Lg : SgLoc}
    {F : Mem 64 → Prop} (h : m =⋆ SgCells sg Lg G ⋆ F) (i : Nat) (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (G.offsets[i]! : Int)).At (cellAddr 8 Lg.v i)) ⋆ F := by
  obtain ⟨F', hF'⟩ : ∃ F', m =⋆ CellsAt 8 Lg.v (fun i => (G.offsets[i]! : Int)) n ⋆ F' := by
    have h' := h; unfold SgCells at h'; refine ⟨?F, ?h⟩; case h => ecancel
  obtain ⟨F'', hF''⟩ := CellsAt.load hF' hi
  exact ⟨F'', hF''⟩

theorem sg_hd {n : Nat} {G : Hex.SparseGraph n} {m : Mem 64} {sg : BitVec 64} {Lg : SgLoc}
    {F : Mem 64 → Prop} (h : m =⋆ SgCells sg Lg G ⋆ F) (i : Nat) (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((G.offsets[i + 1]! - G.offsets[i]! : Nat) : Int)).At
      (cellAddr 4 Lg.d i)) ⋆ F := by
  obtain ⟨F', hF'⟩ : ∃ F', m =⋆ CellsAt 4 Lg.d
      (fun i => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)) n ⋆ F' := by
    have h' := h; unfold SgCells at h'; refine ⟨?F, ?h⟩; case h => ecancel
  have e : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i =
      G.offsets[i + 1]! - G.offsets[i]! := rfl
  obtain ⟨F'', hF''⟩ := CellsAt.load hF' hi
  rw [e] at hF''
  exact ⟨F'', hF''⟩

theorem sg_he {n : Nat} {G : Hex.SparseGraph n} {m : Mem 64} {sg : BitVec 64} {Lg : SgLoc}
    {F : Mem 64 → Prop} (h : m =⋆ SgCells sg Lg G ⋆ F) (j : Nat) (hj : j < G.neighbors.size) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int)).At
      (cellAddr 4 Lg.e j)) ⋆ F := by
  obtain ⟨F', hF'⟩ : ∃ F', m =⋆ CellsAt 4 Lg.e
      (fun j => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int))
      G.neighbors.size ⋆ F' := by
    have h' := h; unfold SgCells at h'; refine ⟨?F, ?h⟩; case h => ecancel
  obtain ⟨F'', hF''⟩ := CellsAt.load hF' hj
  exact ⟨F'', hF''⟩

theorem sg_deg {n : Nat} (G : Hex.SparseGraph n) (hn : n < 2 ^ 30) (i : Nat) (hi : i < n) :
    G.offsets[i + 1]! - G.offsets[i]! < 2 ^ 31 := by
  have h1 := sn_deg_le G hi
  have e : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i =
      G.offsets[i + 1]! - G.offsets[i]! := rfl
  rw [e] at h1
  omega

theorem sg_small {n : Nat} (G : Hex.SparseGraph n) (hn : n < 2 ^ 30) (j : Nat)
    (hj : j < G.neighbors.size) : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j < 2 ^ 31 := by
  rw [Hex.GraphIso.Nauty.Sparse.Graph.neighbor_ofGraph G j hj]
  have h1 := (G.neighbors[j]).isLt
  omega

/-- The scan's view of the graph. -/
theorem scan_g {n : Nat} {G : Hex.SparseGraph n} {m : Mem 64} {sg : BitVec 64} {Lg : SgLoc}
    {F : Mem 64 → Prop} (hb : SgBounds sg Lg n G.neighbors.size)
    (h : m =⋆ SgCells sg Lg G ⋆ F) :
    ScanG m Lg.v Lg.d Lg.e n G.neighbors.size (fun i => G.offsets[i]!)
      (fun j => (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) :=
  ⟨sg_hv h, sg_hd h, sg_he h, fun i hi => (sg_row G i hi).1, fun i hi => (sg_row G i hi).2.1,
    sg_deg G hb.nlt, sg_small G hb.nlt, fun i hi j h1 h2 => sg_noloop G i hi j h1 h2,
    by have := hb.eLt; omega, by have := hb.nlt; omega⟩

/-! ## At `nauty()` and back -/

theorem sep_intro3 {A A' B B' C C' X : Mem 64 → Prop} {m : Mem 64} (ha : ∀ m, A m → A' m)
    (hb : ∀ m, B m → B' m) (hc : ∀ m, C m → C' m) (h : m =⋆ A ⋆ (B ⋆ (C ⋆ X))) :
    m =⋆ A' ⋆ (B' ⋆ (C' ⋆ X)) :=
  sep_mono ha (fun _ h => sep_mono hb (fun _ h => sep_mono hc (fun _ h => h) h) h) h

/-- At the `nauty()` call: its contract's memory. -/
theorem npre_conv {n k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {m : Mem 64}
    {r sg : BitVec 64} {Lg : SgLoc} {pl pp po pc sb : BitVec 64} {outf : Int} {fr : OptF → Int}
    {out : List (Nat × List UInt8)} {O : List UInt8} {R NF : Mem 64 → Prop} {ra : Int64}
    {K M : Nat} {nb : NausparseF → Int} {p : Nat} (hp : p < 2 ^ 64)
    (h : m =⋆ RetCell ra (r - 160) ⋆ (NautyArgs (r - 160) sb (BitVec.ofNat 64 p) pc M n ⋆
      (Reserve K (r - 160) ⋆ (optR.At (optVals outf fr) ⋆
        (nausparseR.At (setF (setF nb .snworkSz ((1000 * M : Nat) : Int)) .snwork (p : Int)) ⋆
          ((Heap ⋆ (Zeros (8 * (1000 * M)) (BitVec.ofNat 64 p) ⋆
            QQ nb (TG G sg Lg pl pp po pc sb out O R))) ⋆ NF)))))) :
    m =⋆ RetCell ra (r - 160) ⋆ (Reserve K (r - 160) ⋆
      (NautyArgs (r - 160) sb (BitVec.ofNat 64 p) pc M n ⋆ (OptsAt outf ⋆ (DispAt ⋆
        (Owned 8 stdoutA ⋆ (NautyIn (1000 * M) (BitVec.ofNat 64 p) ⋆
          (Zeros (8 * (1000 * M)) (BitVec.ofNat 64 p) ⋆
            (SgAt sg Lg G.graph ⋆
              SnTail G pl pp po pc sb out O (Heap ⋆ (NF ⋆ R)))))))))) := by
  have hNS : ∀ m', (nausparseR.At (setF (setF nb .snworkSz ((1000 * M : Nat) : Int)) .snwork
      (p : Int)) ⋆ NsB nb) m' → NausparseAt ((1000 * M : Nat) : Int) (ptr (BitVec.ofNat 64 p)) m' := by
    intro m' hm'
    refine ⟨setF (setF nb .snworkSz ((1000 * M : Nat) : Int)) .snwork (p : Int), by simp [setF],
      by simp [setF, ptr, Nat.mod_eq_of_lt hp], sep_cast hm' ?_⟩
    simp only [NsB, setF, reduceCtorEq, ↓reduceIte]; ac_rfl
  have h1 := sep_cast h (Q := (nausparseR.At (setF (setF nb .snworkSz ((1000 * M : Nat) : Int))
      .snwork (p : Int)) ⋆ NsB nb) ⋆ (optR.At (optVals outf fr) ⋆ (emp ⋆
    (RetCell ra (r - 160) ⋆ (Reserve K (r - 160) ⋆ (NautyArgs (r - 160) sb (BitVec.ofNat 64 p) pc M n ⋆
      (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆
        (Zeros (8 * (1000 * M)) (BitVec.ofNat 64 p) ⋆ (SgAt sg Lg G.graph ⋆
          SnTail G pl pp po pc sb out O (Heap ⋆ (NF ⋆ R)))))))))))))) (by
    unfold QQ TG SnTail; rw [emp_sep]; ac_rfl)
  have h2 := sep_intro3 (A' := NausparseAt ((1000 * M : Nat) : Int) (ptr (BitVec.ofNat 64 p)))
    (B' := OptsAt outf) (C' := emp) hNS (fun _ h => ⟨fr, h⟩) (fun _ h => h) h1
  exact sep_cast h2 (by unfold NautyIn; rw [emp_sep]; ac_rfl)

/-- What `nauty()` leaves, with `sparsenauty`'s frame. -/
def WW {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (L : Loc) (sg : BitVec 64) (Lg : SgLoc)
    (pl po sb ws : BitVec 64) (M : Nat) (out : List (Nat × List UInt8)) (O : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 8 (L.r - 160) ⋆ (Reserve L.K (L.r - 160) ⋆ (NautyArgs (L.r - 160) sb ws L.pc M n ⋆
    (DispAt ⋆ (Owned 8 stdoutA ⋆ SnOut G sg Lg pl po sb L.pc out O (Heap ⋆ (Junk ⋆ R))))))

/-- Back from `nauty()`: the options block in front, for the `digraph` store. -/
theorem npost_conv {n k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {m : Mem 64} {L : Loc}
    {f : FV} {sg : BitVec 64} {Lg : SgLoc} {pl po sb ws : BitVec 64} {M : Nat} {outf : Int}
    {out : List (Nat × List UInt8)} {O : List UInt8} {R : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (L.r - 160) ⋆ (Reserve L.K (L.r - 160) ⋆
      (NautyArgs (L.r - 160) sb ws L.pc M n ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
        SnOut G sg Lg pl po sb L.pc out O (Heap ⋆ (Junk ⋆ (NFr L f ⋆ R))))))))) :
    ∃ fr, m =⋆ optR.At (optVals outf fr) ⋆ (NFr L f ⋆ WW G L sg Lg pl po sb ws M out O R) := by
  have h1 := sep_cast h (Q := OptsAt outf ⋆ (NFr L f ⋆ WW G L sg Lg pl po sb ws M out O R)) (by
    unfold WW SnOut; ac_rfl)
  unfold OptsAt at h1
  exact Track4.Sp.IO.sep_ex.1 h1

theorem optVals_dig0 (outf : Int) (fr : OptF → Int) :
    setF (optVals outf fr) .digraph 0 = optVals outf fr := by
  funext f; cases f <;> rfl

/-- At `sparsenauty`'s `ret`. -/
theorem fin_conv {n k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {m : Mem 64} {L : Loc}
    {f : FV} {sg : BitVec 64} {Lg : SgLoc} {pl po sb ws : BitVec 64} {M : Nat} {outf : Int}
    {fr : OptF → Int} {out : List (Nat × List UInt8)} {O : List UInt8} {R : Mem 64 → Prop}
    (hK : L.K < 2 ^ 60)
    (h : m =⋆ optR.At (setF (optVals outf fr) .digraph 0) ⋆
      (NFr L f ⋆ WW G L sg Lg pl po sb ws M out O R)) :
    m =⋆ Owned 8 L.r ⋆ (Reserve (160 + L.K) L.r ⋆ (SArgs L.r L.pc ⋆ (OptsAt outf ⋆
      (DispAt ⋆ (Owned 8 stdoutA ⋆ SnOut G sg Lg pl po sb L.pc out O (Heap ⋆ (Junk ⋆ R))))))) := by
  rw [optVals_dig0] at h
  have h1 : m =⋆ OptsAt outf ⋆ _ := sep_mono (fun _ h => ⟨fr, h⟩) (fun _ h => h) h
  refine fin_mem (f := f) (sb := sb) (ws := ws) (M := M) (n := n) hK (sep_cast h1 ?_)
  unfold NFr WW; ac_rfl

/-! ## Composition -/

section Compose
attribute [local instance] chunk069_layout

theorem run069 {P : Proc → Prop} {os : OS} {s : MachineData} {k : Nat} {Q : MachineState → Prop}
    (h : Eventually (step1 chunk069.toExecutable) Q ⟨s, chunk069.toExecutable.addrOf k⟩)
    (ht : TT s)
    (hQ : ∀ m, Q m → TT m.data → Eventually (Proc.step sparseImage) P ⟨m, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk069.toExecutable.addrOf k⟩, os, none⟩ :=
  lift_tt (by rw [sparseImage_exe]; exact chunk069_eventually' h) ht hQ

/-- `sparsenauty`'s locations. -/
def LL (t : MachineData) (ra : Int64) (n : Nat) (pc : BitVec 64) : Loc :=
  ⟨t.regs.rsp.toBitVec, nautyStack n, ra, pc⟩

/-- What `sparsenauty`'s run must reach. -/
def PP {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (Lg : SgLoc)
    (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (σ : Proc) : Prop :=
  σ.exit = none ∧ σ.m.pc = ra ∧ SnPost G sg Lg pl pp po sb pc outf O R ra os t σ.os σ.m.data

theorem sn_nautyStack_lt {n : Nat} (h : n ≤ 65536) : nautyStack n < 2 ^ 60 := by
  simp only [nautyStack, Track4.Sp.Search.nodeStack, Track4.Sp.Search.nodeK,
    Track4.Sp.Dispatch.dispatchDepth, Track4.SparseDispatch.refineSgD, Track4.SparseDispatch.sortD]
  omega

/-- The facts the composition carries from `sparsenauty`'s precondition. -/
structure Facts (sg pl pp po sb pc : BitVec 64) (n : Nat) (t : MachineData) : Prop where
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  rdi : t.regs.rdi.toBitVec = sg
  rsi : t.regs.rsi.toBitVec = pl
  rdx : t.regs.rdx.toBitVec = pp
  rcx : t.regs.rcx.toBitVec = po
  r8 : t.regs.r8.toBitVec = optA
  r9 : t.regs.r9.toBitVec = sb
  n0 : 0 < n
  n1 : n ≤ 65536
  pl4 : 4 ≤ pl.toNat
  plb : pl.toNat + 4 * n ≤ 2 ^ 47
  ppb : pp.toNat + 4 * n ≤ 2 ^ 47
  pob : po.toNat + 4 * n ≤ 2 ^ 47
  pc0 : pc ≠ 0
  pcb : pc.toNat + 80 ≤ 2 ^ 47
  rom : t.rom = sparseImage.romMem

set_option maxHeartbeats 4000000 in
/-- Back from `nauty()`: `sparsenauty` returns. -/
theorem after_nauty {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64)
    (Lg : SgLoc) (pl pp po sb pc ws : BitVec 64) (outf : Int) (O : List UInt8)
    (R : Mem 64 → Prop) (ra : Int64) (os : OS) (t : MachineData) (s : MachineData) (os2 : OS)
    (f : FV) (hn : n ≤ 65536) (hsav : SavedVc t f.vc) (hstdin : os2.stdin = os.stdin)
    (hrsp : s.regs.rsp.toBitVec = (LL t ra n pc).r - 152) (hdf : s.df = false)
    (hrbx : s.regs.rbx.toBitVec = optA) (hrbp : s.regs.rbp.toBitVec = 0) (htt : TT s)
    (hmem : s.dmem =⋆ Owned 8 ((LL t ra n pc).r - 160) ⋆
      (Reserve (LL t ra n pc).K ((LL t ra n pc).r - 160) ⋆
      (NautyArgs ((LL t ra n pc).r - 160) sb ws pc (setwords n) n ⋆ (OptsAt outf ⋆ (DispAt ⋆
        (Owned 8 stdoutA ⋆ SnOut G sg Lg pl po sb pc os2.out O (Heap ⋆ (Junk ⋆
          (NFr (LL t ra n pc) f ⋆ R))))))))) :
    Eventually (Proc.step sparseImage) (PP G sg Lg pl pp po sb pc outf O R ra os t)
      ⟨⟨s, chunk069.toExecutable.addrOf 88⟩, os2, none⟩ := by
  obtain ⟨fr', hm⟩ := npost_conv (L := LL t ra n pc) hmem
  refine run069 (ret_seg t (LL t ra n pc) (optVals outf fr') f _ s hrsp hdf hrbx hrbp hsav hm)
    htt (fun ⟨d, pc'⟩ ⟨hpc, hrsp', hdf', hsv, _, hm'⟩ htt' => ?_)
  simp only at hpc
  subst hpc
  exact .done _ ⟨rfl, rfl, hstdin, ⟨hrsp', hdf', hsv, fin_conv (sn_nautyStack_lt hn) hm'⟩, htt'⟩

set_option maxHeartbeats 4000000 in
/-- At `nauty()`'s entry: its contract, then `after_nauty`. -/
theorem at_nauty {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (Lg : SgLoc)
    (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (fr : OptF → Int) (nb : NausparseF → Int) (p : Nat)
    (d : MachineData)
    (hnauty : ∀ ws capD R' ra',
      nautyContract G sg Lg pl pp po sb pc ws capD (setwords n) outf O R' ra')
    (hN : NPre t (LL t ra n pc) (optVals outf fr) nb
      (Heap ⋆ (Zeros (8 * (1000 * setwords n)) (BitVec.ofNat 64 p) ⋆
        QQ nb (TG G sg Lg pl pp po pc sb os.out O R))) n p d) (htt : TT d)
    (hF : Facts sg pl pp po sb pc n t) (hp : p + 8 * (1000 * setwords n) ≤ 2 ^ 47) :
    Eventually (Proc.step sparseImage) (PP G sg Lg pl pp po sb pc outf O R ra os t)
      ⟨⟨d, sparseNauty⟩, os, none⟩ := by
  obtain ⟨f, hsav, hm⟩ := hN.mem
  rw [hF.r9] at hm
  have hm2 := npre_conv (G := G) (by omega) hm
  have hrsp := hN.rsp
  have hn1 := hF.n1
  have hpn : (BitVec.ofNat 64 p).toNat = p := by simp; omega
  refine ProcSpec.call (ProcSpec.tt (hnauty (BitVec.ofNat 64 p) (1000 * setwords n)
      (NFr (LL t ra n pc) f ⋆ R) (chunk069.toExecutable.addrOf 88)))
    ⟨⟨⟨?_, hN.df, ?_⟩, hN.rdi.trans hF.rdi, hN.rsi.trans hF.rsi, hN.rdx.trans hF.rdx, hN.rcx,
      hN.r8.trans hF.rcx, hN.r9.trans hF.r8, htt.1, htt.2.1, htt.2.2, hF.n0, by som, by som,
      by simp only [wsPairs]; omega, hF.pl4, hF.plb, hF.ppb, hF.pob, hF.pc0, hF.pcb,
      by rw [hpn]; omega⟩, htt⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    have := hF.al
    rw [hrsp]; simp only [LL]; bv_omega
  · rw [hrsp]; exact hm2
  · rintro os2 s2 ⟨⟨hstdin, ⟨hrsp2, hdf2, ⟨hbx, hbp, h12, h13, h14, h15⟩, hm2'⟩, -⟩, htt2⟩
    rw [hrsp] at hm2' hrsp2
    exact after_nauty G sg Lg pl pp po sb pc (BitVec.ofNat 64 p) outf O R ra os t s2 os2 f
      hn1 hsav hstdin (by rw [hrsp2]; simp only [LL]; bv_omega) hdf2
      (by rw [hbx, hN.rbx, hF.r8]) (by rw [hbp, hN.rbp]) htt2 hm2'

set_option maxHeartbeats 4000000 in
/-- Back from `nauty_zalloc`: `call_seg`, then `at_nauty`. -/
theorem after_zalloc {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64)
    (Lg : SgLoc) (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (fr : OptF → Int) (nb : NausparseF → Int) (p : Nat)
    (s : MachineData)
    (hnauty : ∀ ws capD R' ra',
      nautyContract G sg Lg pl pp po sb pc ws capD (setwords n) outf O R' ra')
    (hF : Facts sg pl pp po sb pc n t)
    (hA : APost t (LL t ra n pc) (optVals outf fr) nb
      (Heap ⋆ (Zeros (8 * (1000 * setwords n)) (BitVec.ofNat 64 p) ⋆
        QQ nb (TG G sg Lg pl pp po pc sb os.out O R))) n p s) (htt : TT s) :
    Eventually (Proc.step sparseImage) (PP G sg Lg pl pp po sb pc outf O R ra os t)
      ⟨⟨s, chunk069.toExecutable.addrOf 68⟩, os, none⟩ := by
  refine run069 (call_seg t _ _ _ _ n p s hA hF.n0 hF.n1
    (by have := hF.pcb; simp only [LL]; omega)) htt (fun ⟨d, pc'⟩ ⟨hpc, hN⟩ htt' => ?_)
  simp only at hpc
  subst hpc
  rw [nauty_target69]
  exact at_nauty G sg Lg pl pp po sb pc outf O R ra os t fr nb p d hnauty hN htt' hF hA.p47

set_option maxHeartbeats 4000000 in
/-- At `nauty_zalloc(8000 m)`: its contract, then `after_zalloc`. -/
theorem at_zalloc {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64)
    (Lg : SgLoc) (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (fr : OptF → Int) (nb : NausparseF → Int)
    (d : MachineData)
    (hnauty : ∀ ws capD R' ra',
      nautyContract G sg Lg pl pp po sb pc ws capD (setwords n) outf O R' ra')
    (hF : Facts sg pl pp po sb pc n t)
    (hz : ZPre t (LL t ra n pc) (optVals outf fr) nb
      (Heap ⋆ QQ nb (TG G sg Lg pl pp po pc sb os.out O R)) n d) (htt : TT d) :
    Eventually (Proc.step sparseImage) (PP G sg Lg pl pp po sb pc outf O R ra os t)
      ⟨⟨d, sparseNautyZalloc⟩, os, none⟩ := by
  obtain ⟨f, hsav, hsv, hv0, hc, hb, hm⟩ := hz.mem
  have hrsp := hz.rsp
  have hn1 := hF.n1
  have hM : setwords n ≤ 1024 := by som
  refine ProcSpec.call (ProcSpec.tt (sparse_nauty_zalloc_spec (8 * (1000 * setwords n))
      (ZF (LL t ra n pc) f (optVals outf fr)
        (setF nb .snworkSz ((1000 * setwords n : Nat) : Int))
        (QQ nb (TG G sg Lg pl pp po pc sb os.out O R)))
      (chunk069.toExecutable.addrOf 68)))
    ⟨⟨⟨?_, hz.df, ?_⟩, ?_, by omega⟩, htt⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    have := hF.al
    rw [hrsp]; simp only [LL]; bv_omega
  · rw [hrsp]; exact zpre_mem hm
  · show d.regs.rdi.toBitVec.toNat = _
    rw [hz.rdi]; simp only [BitVec.toNat_ofNat]; omega
  · rintro os' s' ⟨⟨rfl, p, hrax, -, hp0, hp, hrsp', hdf', ⟨hbx, hbp, h12, h13, h14, h15⟩, hm'⟩,
      htt'⟩
    rw [hrsp] at hm' hrsp'
    obtain ⟨vz', hm''⟩ := zpost_mem hm'
    refine after_zalloc G sg Lg pl pp po sb pc outf O R ra os' t fr nb p s' hnauty hF
      ⟨by rw [hrsp']; bv_omega, hdf', by rw [htt'.1.1.1, hF.rom], hrax, hp0, hp,
        ⟨{ f with vz := vz' }, hsav, hsv, hv0, hc, hb, hm''⟩, by rw [hbx]; exact hz.rbx,
        by rw [hbp]; exact hz.rbp, by rw [h12]; exact hz.r12, by rw [h13]; exact hz.r13,
        by rw [h14]; exact hz.r14, by rw [h15]; exact hz.r15⟩ htt'

/-! ### The run up to `nauty_zalloc` -/

set_option maxHeartbeats 4000000 in
/-- Directives 0..20: the frame, the dispatch check, `n`, `m`. -/
theorem front_a {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (Lg : SgLoc)
    (pl pp po pc sb : BitVec 64) (out : List (Nat × List UInt8)) (O : List UInt8)
    (R : Mem 64 → Prop) (L : Loc) (fr : OptF → Int) (outf : Int) (nb : NausparseF → Int)
    (t : MachineData)
    (hcall : SysV.Call (160 + L.K)
      (Xs L (optVals outf fr) nb (Heap ⋆ QQ nb (TG G sg Lg pl pp po pc sb out O R))) L.ra t)
    (hr : t.regs.rsp.toBitVec = L.r) (hK : L.K < 2 ^ 60) (hr8 : t.regs.r8.toBitVec = optA)
    (hg : t.regs.rdi.toBitVec = sg) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 20 ∧
        Mid0 t L (optVals outf fr) nb (Heap ⋆ QQ nb (TG G sg Lg pl pp po pc sb out O R)) n st.data ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 (setwords n))
      ⟨t, chunk069.toExecutable.addrOf 0⟩ := by
  refine eventually_trans _ _ _ _ (entry_seg1 t L _ _ _ hcall hr hK rfl hr8)
    fun ⟨d, pc'⟩ ⟨hpc, hb, hdi, hsi, hdx, hcx, h8⟩ => ?_
  simp only at hpc
  subst hpc
  obtain ⟨f, -, -, hmf⟩ := hb.mem
  obtain ⟨hbd, F, hF⟩ := sg_of_mm hmf
  have hn31 : n < 2 ^ 31 := by have := hbd.nlt; omega
  have hn0 := hbd.n0
  refine eventually_trans _ _ _ _ (entry_seg2 t L _ _ _ d hb sg n hdi hsi hdx hcx h8 hr8 hg rfl
    hn31 (sg_nv hF)) fun ⟨d1, pc1⟩ ⟨hpc1, hb1, hbx, hbp, h13, h14, h15, h10, h8', hdi'⟩ => ?_
  simp only at hpc1
  subst hpc1
  refine eventually_trans _ _ _ _ (lea17 d1 n h8' hn0 hn31) fun ⟨d2, pc2⟩ ⟨hpc2, v, hv, hd2⟩ => ?_
  simp only at hpc2
  subst hpc2 hd2
  refine eventually_trans _ _ _ _ (sar18 _ n hv hn0 hn31)
    fun ⟨d3, pc3⟩ ⟨hpc3, v', stc, hv', hd3⟩ => ?_
  simp only at hpc3
  subst hpc3 hd3
  exact .done _ ⟨rfl, ⟨⟨hb1.rsp, hb1.df, hb1.rom, hb1.mem⟩, hbx, hbp, h13, h14, h15, h10, h8', hdi'⟩,
    hv'⟩

set_option maxHeartbeats 4000000 in
/-- Directives 20..53: `digraph = 0`, `n > 0`, the self-loop scan finds nothing. -/
theorem front_b {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (Lg : SgLoc)
    (pl pp po pc sb : BitVec 64) (out : List (Nat × List UInt8)) (O : List UInt8)
    (R : Mem 64 → Prop) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (t : MachineData) (s : MachineData)
    (hm : Mid0 t L ov nb (Heap ⋆ QQ nb (TG G sg Lg pl pp po pc sb out O R)) n s)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (setwords n))
    (hg : t.regs.rdi.toBitVec = sg) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 53 ∧
        Mid t L ov nb (Heap ⋆ QQ nb (TG G sg Lg pl pp po pc sb out O R)) n st.data)
      ⟨s, chunk069.toExecutable.addrOf 20⟩ := by
  obtain ⟨f, -, -, hmf⟩ := hm.base.mem
  obtain ⟨hbd, F, hF⟩ := sg_of_mm hmf
  have hn31 : n < 2 ^ 31 := by have := hbd.nlt; omega
  have hn0 := hbd.n0
  refine eventually_trans _ _ _ _ (entry_seg4 t L _ _ _ n s hm hr12 hn0 hn31 sg Lg.v Lg.d Lg.e hg
    (sg_vp hF) (sg_dp hF) (sg_ep hF))
    fun ⟨d, pc'⟩ ⟨hpc, hmid, hdi, h9, hsi, hzf, hsf⟩ => ?_
  simp only at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (entry_seg5 t L _ _ _ n d hmid hn31 hzf hsf)
    fun ⟨d1, pc1⟩ ⟨hpc1, hmid1, hdi1, h91, hsi1, hdm1, hdx1, h111⟩ => ?_
  simp only at hpc1
  subst hpc1
  obtain ⟨f1, -, -, hmf1⟩ := hmid1.base.mem
  obtain ⟨hbd1, F1, hF1⟩ := sg_of_mm hmf1
  refine eventually_trans _ _ _ _ (scan d1 (scan_g hbd1 hF1) (n - 0) 0 d1 rfl hn0 (Kept.refl d1)
    hdx1 h111 (by rw [hdi1]; exact hdi) (by rw [h91]; exact h9) (by rw [hsi1]; exact hsi))
    fun ⟨d2, pc2⟩ ⟨hpc2, hk⟩ => ?_
  simp only at hpc2
  subst hpc2
  exact .done _ ⟨rfl, hmid1.kept hk⟩

set_option maxHeartbeats 4000000 in
/-- Directives 53..67: `snwork` is allocated. -/
theorem front_c (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n : Nat) (s : MachineData) (hm : Mid t L ov nb Z n s)
    (hnb : nb .snworkSz = 0) (hn0 : 0 < n) (hn : n ≤ 65536) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 68 + -46576 ∧ ZPre t L ov nb Z n st.data)
      ⟨s, chunk069.toExecutable.addrOf 53⟩ := by
  refine eventually_trans _ _ _ _ (alloc_a t L ov nb Z n s hm hnb hn0 hn)
    fun ⟨d, pc'⟩ ⟨hpc, hmid, hrax, hrdx⟩ => ?_
  simp only at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (lea62 d (1000 * setwords n) hrax (by som))
    fun ⟨d1, pc1⟩ ⟨hpc1, v, hv, hd1⟩ => ?_
  simp only at hpc1
  subst hpc1 hd1
  refine eventually_trans _ _ _ _ (alloc_b1 t L ov nb Z n _
    ⟨⟨hmid.base.rsp, hmid.base.df, hmid.base.rom, hmid.base.mem⟩, hmid.rbx, hmid.rbp, hmid.r12,
      hmid.r13, hmid.r14, hmid.r15, hmid.r10, hmid.r8⟩ hrax hrdx hv hn0 hn)
    fun ⟨d2, pc2⟩ ⟨hpc2, hb1⟩ => ?_
  simp only at hpc2
  subst hpc2
  exact alloc_b2 t L ov nb Z n d2 hb1 hn0 hn

set_option maxHeartbeats 4000000 in
/-- **`sparsenauty`** (chunk 69, `0x40d580`) meets its contract, given `nauty()`'s.
`dispatch` is `dispatch_sparse`, so the `fwrite`/`exit` at `L40d700` is not reached; `G` has no
loops, so `digraph` stays `FALSE`; `snwork_sz = 0`, so `snwork` is allocated fresh (neither
reused nor freed); `nauty_zalloc` returns a block, so `alloc_error` at `L40d725` is not
reached. -/
theorem sparse_sparsenauty_spec {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64)
    (L : SgLoc) (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64)
    (hnauty : ∀ ws capD R' ra',
      nautyContract G sg L pl pp po sb pc ws capD (setwords n) outf O R' ra') :
    SparsenautyC G sg L pl pp po sb pc outf O R ra := by
  rintro os t ⟨⟨hal, hdf, hmem⟩, hg, hpl, hpp, hpo, hr8, hr9, htt, hn0, hn, hpl4, hplb, hppb,
    hpob, hpc0, hpcb⟩
  obtain ⟨fr, nb, hs0, -, hm⟩ := pre_conv hmem
  have hF : Facts sg pl pp po sb pc n t := ⟨hal, hg, hpl, hpp, hpo, hr8, hr9, hn0, hn, hpl4, hplb,
    hppb, hpob, hpc0, hpcb, htt.1.1.1⟩
  have hK := sn_nautyStack_lt hn
  have hcall : SysV.Call (160 + (LL t ra n pc).K)
      (Xs (LL t ra n pc) (optVals outf fr) nb (Heap ⋆ QQ nb (TG G sg L pl pp po pc sb os.out O R)))
      (LL t ra n pc).ra t := ⟨hal, hdf, hm⟩
  have hE := eventually_trans _ _ _ _ (front_a G sg L pl pp po pc sb os.out O R (LL t ra n pc) fr
    outf nb t hcall rfl hK hr8 hg) fun ⟨d, pc'⟩ ⟨hpc, hm0, hr12⟩ => by
      simp only at hpc
      subst hpc
      exact eventually_trans _ _ _ _ (front_b G sg L pl pp po pc sb os.out O R _ _ nb t d hm0 hr12 hg)
        fun ⟨d', pc''⟩ ⟨hpc', hmid⟩ => by
          simp only at hpc'
          subst hpc'
          exact front_c t _ _ _ _ n d' hmid hs0 hn0 hn
  rw [← entry69]
  refine run069 hE htt (fun ⟨d2, pc2⟩ ⟨hpc2, hz⟩ htt2 => ?_)
  simp only at hpc2
  subst hpc2
  rw [zalloc_target69]
  exact at_zalloc G sg L pl pp po sb pc outf O R ra os t fr nb d2 hnauty hF hz htt2

end Compose

end Track4.Sp.Fn.Harness.SN
