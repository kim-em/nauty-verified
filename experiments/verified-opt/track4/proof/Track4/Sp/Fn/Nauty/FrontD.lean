import Track4.Sp.Fn.Nauty.FrontC2
import Track4.Sp.Fn.Nauty.FrontP

/-!
# `nauty()` at the `firstpathnode0` call: the search state

The pure half of the call: the locations `frontS` of the search's data, nauty.c's statics,
the `statsblk` and the arrays as `nauty()` leaves them are `NautyStatics (frontS …) (ctxOf G)
(rootSt G) true false []` (`fd_statics`).
-/

open Kraken.X64 Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse Track4.Sp.Search
open NautyVerified.Spec (SetRep)
open Track4.SparseDispatch (SgLoc SgAt CanonSgAt NausparseAt)

set_option maxRecDepth 100000

/-- A region's field may be rewritten to a value with the same bytes. -/
theorem fd_at_set {α : Type} [DecidableEq α] (R : Region α) (b : α → Int) (f : α) (v : Int)
    (h : Int.toBytes (R.width f) (b f) = Int.toBytes (R.width f) v) :
    R.At b = R.At (setF b f v) := by
  rw [R.focus b f, R.focus (setF b f v) f, setF_self, R.rest_update]
  unfold cell; rw [h]

/-- A pointer's signed and unsigned values have the same 8 bytes. -/
theorem fd_bytes_ptr (x : BitVec 64) : Int.toBytes 8 x.toInt = Int.toBytes 8 (ptr x) := by
  rw [← Int.toBytes_emod 8 x.toInt, ← Int.toBytes_emod 8 (ptr x)]
  congr 1
  simp only [Int.take]
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  unfold ptr
  split <;> omega

theorem fd_ptr_ofNat (p : Nat) (h : p < 2 ^ 64) : ptr (BitVec.ofNat 64 p) = p := by
  simp [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Where one `nauty()` call keeps its data. -/
def frontS (sg : BitVec 64) (L : SgLoc) (pl pp po sb pc : BitVec 64) (cl : SgLoc) (ws : BitVec 64)
    (capD M n : Nat) (p1 p2 p3 p4 p5 p6 p7 p8 : Nat) : SLoc where
  g := sg
  gl := L
  lab := pl
  ptn := pp
  orbits := po
  stats := sb
  canong := pc
  cl := cl
  ws := ws
  capD := capD
  pA := BitVec.ofNat 64 p2
  capA := M
  pF := BitVec.ofNat 64 p1
  capF := M
  pWP := BitVec.ofNat 64 p3
  capWP := n
  pFL := BitVec.ofNat 64 p4
  capFL := n
  pCL := BitVec.ofNat 64 p5
  capCL := n
  pFC := BitVec.ofNat 64 p6
  capFC := n + 2
  pCC := BitVec.ofNat 64 p7
  capCC := n + 2
  pTC := BitVec.ofNat 64 p8
  capTC := n + 2
  M := M

/-- nauty.c's statics at the `firstpathnode0` call. -/
abbrev fdB (M n p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (sb po : BitVec 64) (outv : Int)
    (g pc ws : BitVec 64) : NautyF → Int :=
  fcB (setF (setF (setF (setF (b403 M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv) .g g.toInt)
    .canong pc.toInt) .noncheaplevel 1) .eqlevCanon (-1)) ws
    (ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M)))

theorem fd_autos0 {n : Nat} (g : Hex.GraphIso.Nauty.Sparse.Graph n) (l : Array Nat) (e : List Nat) :
    (NautyVerified.Spec.SearchInf.sparseInitialC g l e).autos.size = 0 := rfl

/-- The root state, with HexGraphIso's dense partition of `G` (the harness's sparse one). -/
theorem fd_rootSt {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) :
    rootSt G = NautyVerified.Spec.SearchInf.sparseInitialC (.ofGraph G.graph)
      (Hex.GraphIso.Nauty.initialPartition G.toDense).1
      (Hex.GraphIso.Nauty.initialPartition G.toDense).2 := by
  unfold rootSt rootPart; rw [Hex.GraphIso.Nauty.Sparse.initialPartition_eq]

set_option maxHeartbeats 4000000 in
/-- **nauty.c's statics** at the call hold the root's state. -/
theorem fd_bss {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (L cl : SgLoc)
    (M p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (pl pp po sb pc ws g : BitVec 64) (capD : Nat)
    (outv : Int) (hg : g.toNat < 2 ^ 63) (hpo : po.toNat < 2 ^ 63) (hpc : pc.toNat < 2 ^ 63)
    (hws : ws.toNat + 8 * (2 * wsPairs * M) < 2 ^ 63)
    (hp1 : p1 < 2 ^ 64) (hp2 : p2 < 2 ^ 64) (hp3 : p3 < 2 ^ 64) (hp4 : p4 < 2 ^ 64)
    (hp5 : p5 < 2 ^ 64) (hp6 : p6 < 2 ^ 64) (hp7 : p7 < 2 ^ 64) (hp8 : p8 < 2 ^ 64) :
    nautyR.At (fdB M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv g pc ws) =
      nautyR.At (bssOf (frontS g L pl pp po sb pc cl ws capD M n p1 p2 p3 p4 p5 p6 p7 p8) n
        (rootSt G) false 0
        (setF (fdB M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv g pc ws) .stats (ptr sb))) := by
  rw [fd_at_set nautyR _ .stats (ptr sb) (by
    show Int.toBytes 8 _ = _
    simp only [setF, fcB, b403, e2bB, e2aB, reduceCtorEq, ↓reduceIte]
    exact fd_bytes_ptr sb)]
  have hwsN : (ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M))).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [fd_rootSt]
  apply nautyR.At_congr
  intro f
  cases f
  all_goals first
    | rfl
    | (simp only [bssOf, frontS, setF, fcB, b403, e2bB, e2aB, dynB, chkB, dispB, SLoc.refineFn,
        reduceCtorEq, ↓reduceIte, chainHead, fd_autos0, Nat.mul_zero, BitVec.add_zero]
       first
        | rfl
        | (rw [fd_ptr_ofNat _ (by assumption)])
        | (rw [nb_toInt_ptr _ (by assumption)])
        | (rw [nb_toInt_ptr _ (by omega)])
        | (rw [nb_toInt_ptr _ hwsN])
        | (split <;> rfl))

/-- A full block. -/
theorem fd_arrcap (k : Nat) (p : BitVec 64) (vs : Nat → Int) (n : Nat) :
    ArrCap k p vs n n = CellsAt k p vs n := by
  unfold ArrCap; rw [Nat.sub_self, Nat.mul_zero, Owned.zero, sep_emp]

/-- **The `statsblk`** at the call holds the root's counters. -/
theorem fd_stats {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sb : BitVec 64) (T : StatsF → Int)
    (v : Int) (m : Mem 64)
    (h : (statsR sb).At (setF (fbT (setF T .grpsize1 v) n) .errstatus 0) m) :
    StatsAt sb (rootSt G) true m := by
  rw [fd_rootSt]
  refine ⟨setF (fbT (setF T .grpsize1 v) n) .errstatus 0, ?_⟩
  rw [(statsR sb).At_congr (b' := setF (fbT (setF T .grpsize1 v) n) .errstatus 0)]
  · exact h
  · intro f; cases f <;> rfl

/-- The arrays as `nauty()` leaves them at the call (in `ArraysAt`'s order). -/
abbrev fdCA {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
    (pl pp po pc : BitVec 64) (cl : SgLoc) (ws : BitVec 64) (capD M p1 p2 p3 p4 p5 p6 p7 p8 : Nat)
    (aw : Nat → BitVec 64) : Mem 64 → Prop :=
  CellsAt 4 pl (arrInt (Hex.GraphIso.Nauty.initialPartition G.toDense).1) n ⋆
  CellsAt 4 pp (arrInt (aePtn n (Hex.GraphIso.Nauty.initialPartition G.toDense).2)) n ⋆
  CellsAt 4 po (fun i => (i : Int)) n ⋆
  CellsAt 8 (BitVec.ofNat 64 p2) (words aw) M ⋆
  CellsAt 8 (BitVec.ofNat 64 p1) (fun _ => 0) M ⋆
  CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
  CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
  CellsAt 4 (BitVec.ofNat 64 p5) (fun _ => 0) n ⋆
  CellsAt 2 (BitVec.ofNat 64 p6) (fun _ => 0) (n + 2) ⋆
  CellsAt 2 (BitVec.ofNat 64 p7) (fun _ => 0) (n + 2) ⋆
  CellsAt 4 (BitVec.ofNat 64 p8) (fun _ => 0) (n + 2) ⋆
  CanonSgAt pc cl (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G.graph)) 0 ⋆
  Zeros (8 * capD) ws ⋆
  SgAt sg L G.graph

theorem fd_orbits (po : BitVec 64) (n : Nat) :
    CellsAt 4 po (fun i => (i : Int)) n =
      CellsAt 4 po (arrInt (Array.ofFn (n := n) fun i => i.val)) n :=
  CellsAt.congr fun i hi => by simp [arrInt, hi]

theorem fd_rep0 (k : Nat) (p : BitVec 64) (n c : Nat) :
    CellsAt k p (fun _ => 0) n = CellsAt k p (arrInt (Array.replicate c 0)) n :=
  CellsAt.congr fun i _ => by by_cases h : i < c <;> simp [arrInt, h]

theorem fd_repZ (k : Nat) (p : BitVec 64) (n c : Nat) :
    CellsAt k p (fun _ => 0) n = CellsAt k p (intsZ (Array.replicate c 0)) n :=
  CellsAt.congr fun i _ => by by_cases h : i < c <;> simp [intsZ, h]

/-- The workspace is zero: no automorphism stored. -/
theorem fd_autos {n : Nat} (ws : BitVec 64) (M capD : Nat) (hc : 2 * 500 * M ≤ capD)
    (hb : 8 * capD ≤ 2 ^ 64) (m : Mem 64) (h : Zeros (8 * capD) ws m) :
    AutosAt (n := n) ws M capD #[] m := by
  refine ⟨fun _ => 0#64, by simp, fun i hi => absurd hi (by simp), ?_⟩
  unfold ArrCap
  rw [show 8 * capD = 8 * (2 * 500 * M) + 8 * (capD - 2 * 500 * M) by omega,
    zeros_split _ _ _ (by omega), CellsAt.zeros 8 _ _ (by omega), words_zero] at h
  exact sep_mono (fun _ h => h) (fun _ h => ⟨_, List.length_replicate .., h⟩) h

theorem fd_mono {P P' Q Q' : Mem 64 → Prop} (hP : ∀ m, P m → P' m) (hQ : ∀ m, Q m → Q' m) :
    ∀ m, (P ⋆ Q) m → (P' ⋆ Q') m := fun _ h => sep_mono hP hQ h

set_option maxHeartbeats 4000000 in
/-- **The arrays** at the call hold the root's. -/
theorem fd_arrays {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (g : BitVec 64)
    (L : SgLoc) (pl pp po sb pc : BitVec 64) (cl : SgLoc) (ws : BitVec 64)
    (capD M p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (aw : Nat → BitVec 64)
    (haw : SetRep aw M (Hex.GraphIso.Nauty.initActive n
      (Hex.GraphIso.Nauty.initialPartition G.toDense).2))
    (hnM : n ≤ 64 * M) (hc : 2 * 500 * M ≤ capD) (hb : 8 * capD ≤ 2 ^ 64) (m : Mem 64)
    (h : fdCA G g L pl pp po pc cl ws capD M p1 p2 p3 p4 p5 p6 p7 p8 aw m) :
    ArraysAt (frontS g L pl pp po sb pc cl ws capD M n p1 p2 p3 p4 p5 p6 p7 p8) (ctxOf G)
      (rootSt G) m := by
  rw [fd_rootSt]
  unfold ArraysAt
  refine fd_mono (fd_mono (fd_mono (fd_mono (fd_mono (fd_mono (fd_mono (fd_mono
    (fd_mono (fd_mono (fd_mono (fd_mono (fd_mono (fun _ h => h) (fun _ h => h)) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) (fun _ h => h) m h
  · intro m h; rw [fd_orbits] at h; exact h
  · intro m h
    refine ⟨aw, haw, ?_⟩
    show ArrCap 8 (BitVec.ofNat 64 p2) (words aw) M M m
    rw [fd_arrcap]; exact h
  · intro m h
    refine ⟨fun _ => 0#64, NautyVerified.Spec.setRep_empty hnM, ?_⟩
    show ArrCap 8 (BitVec.ofNat 64 p1) (words fun _ => 0#64) M M m
    rw [fd_arrcap, ← words_zero]; exact h
  · intro m h; refine ⟨fun _ => 0, ?_⟩
    show ArrCap 4 (BitVec.ofNat 64 p3) (fun _ => 0) n n m
    rw [fd_arrcap]; exact h
  · intro m h
    show ArrCap 4 (BitVec.ofNat 64 p4) (arrInt (Array.replicate n 0)) n n m
    rw [fd_arrcap, ← fd_rep0]; exact h
  · intro m h
    show ArrCap 4 (BitVec.ofNat 64 p5) (arrInt (Array.replicate n 0)) n n m
    rw [fd_arrcap, ← fd_rep0]; exact h
  · intro m h
    show ArrCap 2 (BitVec.ofNat 64 p6) (arrInt (Array.replicate (n + 2) 0)) (n + 2) (n + 2) m
    rw [fd_arrcap, ← fd_rep0]; exact h
  · intro m h
    show ArrCap 2 (BitVec.ofNat 64 p7) (arrInt (Array.replicate (n + 2) 0)) (n + 2) (n + 2) m
    rw [fd_arrcap, ← fd_rep0]; exact h
  · intro m h
    show ArrCap 4 (BitVec.ofNat 64 p8) (intsZ (Array.replicate (n + 2) 0)) (n + 2) (n + 2) m
    rw [fd_arrcap, ← fd_repZ]; exact h
  · intro m h
    refine ⟨?_, h⟩
    show (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G.graph)).neighbors.size =
      G.graph.neighbors.size
    simp [Hex.GraphIso.Nauty.Sparse.Graph.blank, Hex.GraphIso.Nauty.Sparse.Graph.ofGraph]
  · exact fd_autos ws M capD hc hb

/-- **The size facts** of `frontS`. -/
theorem fd_ok (g : BitVec 64) (L : SgLoc) (pl pp po sb pc : BitVec 64) (cl : SgLoc) (ws : BitVec 64)
    (capD M n p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (hn0 : 0 < n) (hnM : n ≤ 64 * M) (hM : M ≤ 1024)
    (hc : 2 * wsPairs * M ≤ capD) (hp2 : p2 + 8 * M ≤ 2 ^ 47) (hws : ws.toNat + 8 * capD ≤ 2 ^ 47)
    (hpl : 4 ≤ pl.toNat ∧ pl.toNat + 4 * n ≤ 2 ^ 47) :
    (frontS g L pl pp po sb pc cl ws capD M n p1 p2 p3 p4 p5 p6 p7 p8).Ok n where
  n0 := hn0
  nlt := by omega
  nM := hnM
  M1 := by show 0 < M; omega
  Mlt := by show M < 33554432; omega
  capA := Nat.le_refl _
  capF := Nat.le_refl _
  capWP := Nat.le_refl _
  capFL := Nat.le_refl _
  capCL := Nat.le_refl _
  capFC := Nat.le_refl _
  capCC := Nat.le_refl _
  capTC := Nat.le_refl _
  capWs := hc
  pAlt := by
    show (BitVec.ofNat 64 p2).toNat + 8 * M ≤ 2 ^ 47
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hp2
  wsLt := hws
  labB := hpl

set_option maxHeartbeats 4000000 in
/-- **The search state at the call**: nauty.c's statics, the `statsblk`, the arrays and the
work arrays hold the root's state. -/
theorem fd_statics {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (g : BitVec 64)
    (L : SgLoc) (pl pp po sb pc : BitVec 64) (cl : SgLoc) (ws : BitVec 64)
    (capD M p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat)
    (outv : Int) (T : StatsF → Int) (v : Int) (aw : Nat → BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64)
    (h : m =⋆ nautyR.At (fdB M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv g pc ws) ⋆
      ((statsR sb).At (setF (fbT (setF T .grpsize1 v) n) .errstatus 0) ⋆
      (fdCA G g L pl pp po pc cl ws capD M p1 p2 p3 p4 p5 p6 p7 p8 aw ⋆
      (NausparseAt capD (ptr ws) ⋆ (NautilAt ⋆ R)))))
    (haw : SetRep aw M (Hex.GraphIso.Nauty.initActive n
      (Hex.GraphIso.Nauty.initialPartition G.toDense).2))
    (hok : DynOk M n p0 p1 p2 p3 p4 p5 p6 p7 p8)
    (hn0 : 0 < n) (hnM : n ≤ 64 * M) (hM : M ≤ 1024) (hc : 2 * wsPairs * M ≤ capD)
    (hg : g.toNat + 80 ≤ 2 ^ 47) (hpo : po.toNat + 4 * n ≤ 2 ^ 47)
    (hpc : pc.toNat + 80 ≤ 2 ^ 47) (hws : ws.toNat + 8 * capD ≤ 2 ^ 47)
    (hpl : 4 ≤ pl.toNat ∧ pl.toNat + 4 * n ≤ 2 ^ 47) :
    m =⋆ NautyStatics (frontS g L pl pp po sb pc cl ws capD M n p1 p2 p3 p4 p5 p6 p7 p8) (ctxOf G)
      (rootSt G) true false [] ⋆ R := by
  obtain ⟨_, _, _, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _, h7, _, h8⟩ := hok
  rw [fd_bss G L cl M p0 p1 p2 p3 p4 p5 p6 p7 p8 pl pp po sb pc ws g capD outv (by omega) (by omega)
    (by omega) (by simp only [wsPairs] at hc ⊢; omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)] at h
  refine NautyStatics.close
    (fr := setF (fdB M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv g pc ws) .stats (ptr sb))
    (Track4.Sp.Fn.NautyFront.fp_sinv_root G hn0 (by omega))
    (fd_ok g L pl pp po sb pc cl ws capD M n p1 p2 p3 p4 p5 p6 p7 p8 hn0 hnM hM hc h2 hws hpl) ?_
  simp only [NautyRest, TcChainAt, sep_emp, WorkAt]
  have h' := nb_sep_ac (Q := nautyR.At _ ⋆ (((statsR sb).At (setF (fbT (setF T .grpsize1 v) n)
    .errstatus 0) ⋆ (fdCA G g L pl pp po pc cl ws capD M p1 p2 p3 p4 p5 p6 p7 p8 aw ⋆
    (NausparseAt capD (ptr ws) ⋆ NautilAt))) ⋆ R)) (by ac_rfl) h
  exact sep_mono (fun _ h => h) (fd_mono (fd_mono (fd_stats G sb T v)
    (fd_mono (fd_arrays G g L pl pp po sb pc cl ws capD M p1 p2 p3 p4 p5 p6 p7 p8 aw haw hnM
      (by simp only [wsPairs] at hc; omega) (by omega)) (fun _ h => h))) (fun _ h => h)) h'

end Track4.Sp.Fn.NautyBody
