import Track4.Sp.Fn.TargetcellSg.JoinSetup

/-!
# `targetcell_sg`: the joins' memory accesses and states (chunk 52 indices 190–259)

Loads and stores of `HITS` (`work3`), `COUNT` (`work4`), `START`/`SIZE` (`work1`) and
`nntcell` (`work2`) inside the frame (`SJ`), loads of the graph's `v`/`d`/`e`, and the states
of the joins: the cell head (index 190), the hit pass (202), the count pass (213), the cell
tail (231) and the exit (236).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (TArgsS SgAt SgLoc SgBounds NausparseAt HeapS targetcellSgD NausparseF
  nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)

section
variable {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
  {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {lab ptn : BitVec 64}
  {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat} {F : Mem 64 → Prop}
  {b : NausparseF → Int} {k : Nat} {W1 W2 H C : Nat → Int}

theorem sj_C (b : NausparseF → Int) (n k : Nat) (W1 W2 H C : Nat → Int) :
    SJ b n k W1 W2 H C = CellsAt 4 (BitVec.ofInt 64 (b .work4)) C k ⋆
      (CellsAt 4 (BitVec.ofInt 64 (b .work3)) H k ⋆ SJ0 b n k W1 W2) := by
  unfold SJ; ac_rfl

theorem sj_1 (b : NausparseF → Int) (n k : Nat) (W1 W2 H C : Nat → Int) :
    SJ b n k W1 W2 H C = CellsAt 4 (BitVec.ofInt 64 (b .work1)) W1 n ⋆
      (CellsAt 4 (BitVec.ofInt 64 (b .work3)) H k ⋆ (CellsAt 4 (BitVec.ofInt 64 (b .work4)) C k ⋆
        (CellsAt 4 (BitVec.ofInt 64 (b .work2)) W2 n ⋆ SJR b n k))) := by
  unfold SJ SJ0; ac_rfl

theorem sj_2 (b : NausparseF → Int) (n k : Nat) (W1 W2 H C : Nat → Int) :
    SJ b n k W1 W2 H C = CellsAt 4 (BitVec.ofInt 64 (b .work2)) W2 n ⋆
      (CellsAt 4 (BitVec.ofInt 64 (b .work3)) H k ⋆ (CellsAt 4 (BitVec.ofInt 64 (b .work4)) C k ⋆
        (CellsAt 4 (BitVec.ofInt 64 (b .work1)) W1 n ⋆ SJR b n k))) := by
  unfold SJ SJ0; ac_rfl

theorem jH_ld (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (SJ b n k W1 W2 H C) F)) {x : Nat} (hx : x < k) :
    ∃ F', m =⋆ Eq ((Int.toBytes 4 (H x)).At (cellAddr 4 (BitVec.ofInt 64 (b .work3)) x)) ⋆ F' := by
  unfold SJ at h; rw [frame_gen] at h; exact CellsAt.load h hx

theorem jH_st (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (SJ b n k W1 W2 H C) F)) {x : Nat} (hx : x < k) {a : BitVec 64}
    (ha : a = cellAddr 4 (BitVec.ofInt 64 (b .work3)) x) {v v' : Int} (hv : v = v') :
    m.storeInt a 4 v =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (SJ b n k W1 W2 (upd H x v') C) F) := by
  subst ha hv; unfold SJ at h ⊢; rw [frame_gen] at h ⊢; exact CellsAt.store h hx _

theorem jC_ld (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (SJ b n k W1 W2 H C) F)) {x : Nat} (hx : x < k) :
    ∃ F', m =⋆ Eq ((Int.toBytes 4 (C x)).At (cellAddr 4 (BitVec.ofInt 64 (b .work4)) x)) ⋆ F' := by
  rw [sj_C] at h; rw [frame_gen] at h; exact CellsAt.load h hx

theorem jC_st (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (SJ b n k W1 W2 H C) F)) {x : Nat} (hx : x < k) {a : BitVec 64}
    (ha : a = cellAddr 4 (BitVec.ofInt 64 (b .work4)) x) {v v' : Int} (hv : v = v') :
    m.storeInt a 4 v =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (SJ b n k W1 W2 H (upd C x v')) F) := by
  subst ha hv; rw [sj_C] at h ⊢; rw [frame_gen] at h ⊢; exact CellsAt.store h hx _

theorem j1_ld (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (SJ b n k W1 W2 H C) F)) {x : Nat} (hx : x < n) :
    ∃ F', m =⋆ Eq ((Int.toBytes 4 (W1 x)).At (cellAddr 4 (BitVec.ofInt 64 (b .work1)) x)) ⋆ F' := by
  rw [sj_1] at h; rw [frame_gen] at h; exact CellsAt.load h hx

theorem j2_ld (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (SJ b n k W1 W2 H C) F)) {x : Nat} (hx : x < n) :
    ∃ F', m =⋆ Eq ((Int.toBytes 4 (W2 x)).At (cellAddr 4 (BitVec.ofInt 64 (b .work2)) x)) ⋆ F' := by
  rw [sj_2] at h; rw [frame_gen] at h; exact CellsAt.load h hx

private theorem sgP_v (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) :
    SgP sg L G = CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆
      (CellsAt 4 L.d (fun i => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)) n ⋆
      (CellsAt 4 L.e (fun j => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int))
        G.neighbors.size ⋆
      (cell 8 sg (G.neighbors.size : Int) ⋆ (cell 4 (sg + 16) n ⋆ (Owned 4 (sg + 20) ⋆
        (cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48))))))) := by
  unfold SgP; ac_rfl

private theorem pickV {A1 A2 A3 V D E Y X : Mem 64 → Prop}
    (h : m =⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (V ⋆ (D ⋆ (E ⋆ Y)))))) ⋆ X) :
    m =⋆ V ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (D ⋆ (E ⋆ Y))))) ⋆ X) := sep_acS (by ac_rfl) h

private theorem pickD {A1 A2 A3 V D E Y X : Mem 64 → Prop}
    (h : m =⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (V ⋆ (D ⋆ (E ⋆ Y)))))) ⋆ X) :
    m =⋆ D ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (V ⋆ (E ⋆ Y))))) ⋆ X) := sep_acS (by ac_rfl) h

private theorem pickE {A1 A2 A3 V D E Y X : Mem 64 → Prop}
    (h : m =⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (V ⋆ (D ⋆ (E ⋆ Y)))))) ⋆ X) :
    m =⋆ E ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (V ⋆ (D ⋆ Y))))) ⋆ X) := sep_acS (by ac_rfl) h

/-- The graph's bounds and its three arrays. -/
theorem jsg {Gs : Mem 64 → Prop}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs F)) :
    SgBounds sg L n G.neighbors.size ∧
      (∃ F', m =⋆ CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆ F') ∧
      (∃ F', m =⋆ CellsAt 4 L.d
        (fun i => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)) n ⋆ F') ∧
      (∃ F', m =⋆ CellsAt 4 L.e
        (fun j => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int))
          G.neighbors.size ⋆ F') := by
  have e : TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs F) =
      SgAt sg L G ⋆ TFr r bs vs ra (ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆
        (ArgInt (r + 24) n ⋆ (PartAt lab ptn n level labv ptnv ⋆ (Gs ⋆ F))))) := by
    unfold TFr XArgsS; ac_rfl
  rw [e] at h
  obtain ⟨hb, h⟩ := sgAt_openX h
  rw [sgC_ptrs, sgP_v] at h
  exact ⟨hb, ⟨_, pickV h⟩, ⟨_, pickD h⟩, ⟨_, pickE h⟩⟩

end

open NautyVerified.Proofs.Sparse.Bestcell (cells countAt hitStep countStep joins)

section
variable {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
  (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
  (k : Nat) (W1 W2 : Nat → Int)

/-- The joins' fixed facts (`S190`'s that no step changes). -/
structure JF : Prop where
  hal : t.regs.rsp.toBitVec.toNat % 16 = 8
  bsLen : bs.length = 72
  saved : NautyState.SavedOk t vs
  w40 : window bs 40 8 = Int.toBytes 8 (BitVec.ofInt 64 (b .work4)).toInt
  w8 : window bs 8 8 = Int.toBytes 8 (BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * k)).toInt
  w16 : window bs 16 4 = Int.toBytes 4 (BitVec.ofNat 32 k).toInt
  w24 : window bs 24 8 = Int.toBytes 8 (BitVec.ofInt 64 (b .work1)).toInt
  wb : WB b n
  w34 : WB34 b n
  k0 : 0 < k
  mi : MI n labv ptnv level n k W1 W2 (cells n labv ptnv level)
  nnt : ∀ v < n, W2 v = (cells n labv ptnv level).nntcell[v]!

/-- The joins' fixed registers. -/
structure JR (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  df : s.df = false
  r13 : s.regs.r13.toBitVec = lab
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  rbp : s.regs.rbp.toBitVec = BitVec.ofInt 64 (b .work2)
  r15 : s.regs.r15.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * (n / 2))
  r12 : s.regs.r12.toBitVec = BitVec.ofInt 64 (b .work3)
  r9 : s.regs.r9.toBitVec = L.v
  r14 : s.regs.r14.toBitVec = L.d
  r8 : s.regs.r8.toBitVec = L.e

/-- The joins' memory with `HITS = H`, `COUNT = C`. -/
def JM (H C : Nat → Int) (s : MachineData) : Prop :=
  s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv
    ptnv level hint M (SJ b n k W1 W2 H C) (HeapS ⋆ R))

/-- Cell `i`'s first vertex. -/
abbrev vJ (i : Nat) : Nat := labv[(cells n labv ptnv level).starts[i]!]!

/-- Its row's first edge. -/
abbrev oJ (i : Nat) : Nat := G.offsets[vJ labv ptnv level (n := n) i]!

/-- Its degree. -/
abbrev dJ (i : Nat) : Nat :=
  (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree (vJ labv ptnv level (n := n) i)

/-- The hits after the first pass of cell `i`. -/
abbrev hfJ (i : Nat) : Array Nat :=
  (List.range' (oJ G labv ptnv level i) (dJ G labv ptnv level i)).foldl
    (hitStep (.ofGraph G) (cells n labv ptnv level).nntcell)
    (JP.hitsAt (.ofGraph G) labv (cells n labv ptnv level) i)

/-- `COUNT` before cell `i`. -/
abbrev CpJ (i : Nat) (C : Nat → Int) : Prop :=
  ∀ j < k, C j = if j < i then
    (countAt (.ofGraph G) labv (cells n labv ptnv level) j : Int) else 0

/-- `L4098b0` (index 190): cell `i`. -/
def Hd (i : Nat) (st : MachineState) : Prop :=
  st.pc = A 190 ∧ i < k ∧ JR (n := n) t L lab b st.data ∧
    st.data.regs.r11.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * i) ∧
    st.data.regs.r10.toBitVec = BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * i) ∧
    ∃ H C, (∀ x < k, H x = 0) ∧ CpJ G labv ptnv level k i C ∧
      JM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 H C st.data

/-- `L4098d8` (index 202): cell `i`'s hit pass, edge `p`. -/
def Hit (i p : Nat) (st : MachineState) : Prop :=
  st.pc = A 202 ∧ i < k ∧ p < dJ G labv ptnv level i ∧ JR (n := n) t L lab b st.data ∧
    st.data.regs.r11.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * i) ∧
    st.data.regs.r10.toBitVec = BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * i) ∧
    st.data.regs.rdx.toBitVec = L.e + BitVec.ofNat 64 (4 * oJ G labv ptnv level i) ∧
    st.data.regs.rcx.toBitVec =
      L.e + BitVec.ofNat 64 (4 * (oJ G labv ptnv level i + dJ G labv ptnv level i)) ∧
    st.data.regs.rsi.toBitVec = L.e + BitVec.ofNat 64 (4 * (oJ G labv ptnv level i + p)) ∧
    ∃ H C, (∀ x < k, H x = (((List.range' (oJ G labv ptnv level i) p).foldl
        (hitStep (.ofGraph G) (cells n labv ptnv level).nntcell)
        (JP.hitsAt (.ofGraph G) labv (cells n labv ptnv level) i))[x]! : Int)) ∧
      CpJ G labv ptnv level k i C ∧
      JM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 H C st.data

/-- `L4098f8` (index 213): cell `i`'s count pass, edge `p`. -/
def Cnt (i p : Nat) (st : MachineState) : Prop :=
  st.pc = A 213 ∧ i < k ∧ p < dJ G labv ptnv level i ∧ JR (n := n) t L lab b st.data ∧
    st.data.regs.r11.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * i) ∧
    st.data.regs.r10.toBitVec = BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * i) ∧
    st.data.regs.rdx.toBitVec = L.e + BitVec.ofNat 64 (4 * (oJ G labv ptnv level i + p)) ∧
    st.data.regs.rcx.toBitVec =
      L.e + BitVec.ofNat 64 (4 * (oJ G labv ptnv level i + dJ G labv ptnv level i)) ∧
    ∃ H C, (∀ x < k, H x = (((List.range' (oJ G labv ptnv level i) p).foldl
        (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
        (hfJ G labv ptnv level i, 0)).1[x]! : Int)) ∧
      C i = (((List.range' (oJ G labv ptnv level i) p).foldl
        (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
        (hfJ G labv ptnv level i, 0)).2 : Int) ∧
      (∀ j < k, j ≠ i → C j = if j < i then
        (countAt (.ofGraph G) labv (cells n labv ptnv level) j : Int) else 0) ∧
      JM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 H C st.data

/-- `L409927` (index 231): cell `i` done. -/
def Tl (i : Nat) (st : MachineState) : Prop :=
  st.pc = A 231 ∧ i < k ∧ JR (n := n) t L lab b st.data ∧
    st.data.regs.r11.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * i) ∧
    st.data.regs.r10.toBitVec = BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * i) ∧
    ∃ H C, (∀ x < k, H x = 0) ∧ CpJ G labv ptnv level k (i + 1) C ∧
      JM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 H C st.data

/-- Index 236: all cells done. -/
def Ex (st : MachineState) : Prop :=
  st.pc = A 236 ∧ JR (n := n) t L lab b st.data ∧
    ∃ H C, (∀ x < k, H x = 0) ∧ CpJ G labv ptnv level k k C ∧
      JM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 H C st.data

end

end Track4.Sp.Fn.TargetcellSg
