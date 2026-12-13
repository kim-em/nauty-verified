import Track4.Sp.Fn.DistvalsStmt
import Track4.Sparse.All
import Track4.Fn.KStep
import Track4.Sp.Lib.IO
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `distvals`: the frame, the memory, the prologue and the exit

`distvals(g, v0, dist, n)` (nausparse.c, chunk 59 of the sparse ELF, `0x40a870`). Six pushes and
`sub $0x18, %rsp`: the saved `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15` in the six 8-byte cells from
`r - 48` (`r` the entry `rsp`); the 24 bytes below and the 32 bytes of the (unreached) callees are
never written on the reached paths (`Owned 56 (r - 104)`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

/-! ## The frame -/

/-- The six saved-register cells below the entry `rsp` `r`, the return address, the rest `X`. -/
def Fr (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (X : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 (r - 48) vs 6 ⋆ (RetCell ra r ⋆ X)

/-- The body's memory: 56 unused bytes and the frame. -/
def BodyMem (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (X : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 56 (r - 104) ⋆ Fr r vs ra X

theorem reserve104 (r : BitVec 64) :
    Reserve 104 r = Owned 56 (r - 104) ⋆ Owned 48 (r - 48) := by
  rw [Reserve, show (104 : Nat) = 56 + 48 from rfl, Owned.split 56 _ _ (by omega),
    show r - BitVec.ofNat 64 (56 + 48) = r - 104 from rfl,
    show r - 104 + 56#64 = r - 48 by bv_omega]

theorem sep_conv {X Y : Mem 64 → Prop} {m : Mem 64} (e : X = Y) (h : X m) : Y m := e ▸ h

/-- The caller's view at the entry, as the body's memory with unknown frame contents. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 104 r ⋆ X)) : ∃ vs, m =⋆ BodyMem r vs ra X := by
  rw [reserve104] at h
  have e : (RetCell ra r ⋆ ((Owned 56 (r - 104) ⋆ Owned 48 (r - 48)) ⋆ X)) =
      (Owned 48 (r - 48) ⋆ (Owned 56 (r - 104) ⋆ (RetCell ra r ⋆ X))) := by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 48) 6 m1 (by omega) h1
  refine ⟨vs, ?_⟩
  have e' : BodyMem r vs ra X = (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 56 (r - 104) ⋆
      (RetCell ra r ⋆ X))) := by unfold BodyMem Fr; ac_rfl
  rw [e']
  exact ⟨m1, m2, hu, hd, hvs, h2⟩

/-- Back to the caller's view. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) : m =⋆ Owned 8 r ⋆ (Reserve 104 r ⋆ X) := by
  rw [reserve104]
  unfold BodyMem Fr at h
  have h' : m =⋆ Owned 56 (r - 104) ⋆ (Owned 48 (r - 48) ⋆ (Owned 8 r ⋆ X)) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun m' h => CellsAt.owned 8 _ vs 6 m' (by omega) h)
      (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h
  have e : (Owned 8 r ⋆ ((Owned 56 (r - 104) ⋆ Owned 48 (r - 48)) ⋆ X)) =
      (Owned 56 (r - 104) ⋆ (Owned 48 (r - 48) ⋆ (Owned 8 r ⋆ X))) := by
    ac_rfl
  rw [e]; exact h'

theorem sep_at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-- Slot `i` of the frame. -/
theorem slot_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 6) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 48) i)) ⋆ F := by
  unfold BodyMem Fr at h
  have h' : m =⋆ CellsAt 8 (r - 48) vs 6 ⋆ (Owned 56 (r - 104) ⋆ (RetCell ra r ⋆ X)) := by
    ecancel
  exact CellsAt.load h' hi

/-- A store into slot `i`. -/
theorem slot_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 6) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 48) i) (v : Int) :
    m.storeInt a 8 v =⋆ BodyMem r (upd vs i v) ra X := by
  subst ha
  unfold BodyMem Fr at h ⊢
  have h' : m =⋆ CellsAt 8 (r - 48) vs 6 ⋆ (Owned 56 (r - 104) ⋆ (RetCell ra r ⋆ X)) := by
    ecancel
  exact sep_conv (by ac_rfl) (CellsAt.store h' hi v)

/-- The return address above the frame. -/
theorem ret_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) : ∃ F, m =⋆ RetCell ra r ⋆ F :=
  ⟨_, by unfold BodyMem Fr at h; ecancel⟩

/-- Something in the rest. -/
theorem rest_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {P Q : Mem 64 → Prop} (h : m =⋆ BodyMem r vs ra (P ⋆ Q)) :
    m =⋆ P ⋆ (Owned 56 (r - 104) ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (RetCell ra r ⋆ Q))) := by
  unfold BodyMem Fr at h; exact sep_conv (by ac_rfl) h

theorem rest_store {m m' : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {P P' Q : Mem 64 → Prop} (h : m =⋆ BodyMem r vs ra (P ⋆ Q))
    (hs : ∀ G, (m =⋆ P ⋆ G) → m' =⋆ P' ⋆ G) : m' =⋆ BodyMem r vs ra (P' ⋆ Q) := by
  unfold BodyMem Fr
  exact sep_conv (by ac_rfl) (hs _ (rest_load h))

/-- The saved registers in the frame's slots. -/
def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 0 = t.regs.rbx.toBitVec.toInt ∧ vs 1 = t.regs.rbp.toBitVec.toInt ∧
  vs 2 = t.regs.r12.toBitVec.toInt ∧ vs 3 = t.regs.r13.toBitVec.toInt ∧
  vs 4 = t.regs.r14.toBitVec.toInt ∧ vs 5 = t.regs.r15.toBitVec.toInt

theorem ofInt_toInt_bytes (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 0)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 1)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 2)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 3)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 4)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 5)))) = t.regs.r15 := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := h
  rw [h4, h5, h6, h7, h8, h9]
  exact ⟨ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _,
    ofInt_toInt_bytes _, ofInt_toInt_bytes _⟩

/-! ## The memory -/

/-- The struct cells of `SgAt`. -/
def SgS {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  cell 8 sg (G.neighbors.size : Int) ⋆ (cell 8 (sg + 8) (ptr L.v) ⋆ (cell 4 (sg + 16) n ⋆
    (Owned 4 (sg + 20) ⋆ (cell 8 (sg + 24) (ptr L.d) ⋆ (cell 8 (sg + 32) (ptr L.e) ⋆
    (cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48)))))))

/-- `v`, `d`, `e`. -/
def VC {n : Nat} (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n
def DC {n : Nat} (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  CellsAt 4 L.d (fun i => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)) n
def EC {n : Nat} (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  CellsAt 4 L.e (fun j => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int))
    G.neighbors.size

/-- `SgAt` is its bounds and its cells. -/
theorem sgAt_eq {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) (m : Mem 64) :
    SgAt sg L G m ↔ SgBounds sg L n G.neighbors.size ∧
      (SgS sg L G ⋆ (VC L G ⋆ (DC L G ⋆ EC L G))) m := by
  unfold SgAt
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨h1, sep_conv (by simp only [SgS, VC, DC, EC]; ac_rfl) h2⟩

/-- `work4_sz` and `work4`. -/
abbrev w4szA : BitVec 64 := nausparseR.addr .work4Sz
abbrev w4A : BitVec 64 := nausparseR.addr .work4

/-- The body's memory: the graph, `dist` (values `Dm`), `work4_sz`, `work4`, the queue (values
`Qm`), the rest `R`. -/
def DX {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (pd : BitVec 64)
    (Dm : Nat → Int) (dcap : Nat) (qSz q : Int) (Qm : Nat → Int) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 4 pd Dm dcap ⋆ (CellsAt 4 (BitVec.ofInt 64 q) Qm qSz.toNat ⋆ (VC L G ⋆ (DC L G ⋆
    (EC L G ⋆ (SgS sg L G ⋆ (cell 8 w4szA qSz ⋆ (cell 8 w4A q ⋆ R)))))))

/-- The caller's memory as the body's. -/
theorem dx_of_mem {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {pd : BitVec 64}
    {D : Nat → Int} {dcap : Nat} {qSz q : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (h : DistvalsMem G sg L pd D dcap qSz q R m) :
    SgBounds sg L n G.neighbors.size ∧ 0 ≤ qSz ∧ (qSz.toNat = 0 ∨ (0 ≤ q ∧ q + 4 * qSz.toNat ≤ 2 ^ 47)) ∧
      ∃ Qm, DX G sg L pd D dcap qSz q Qm R m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨hb, h1⟩ := (sgAt_eq sg L G m1).1 h1
  have h2' : (DynBlock 4 qSz q ⋆ (CellsAt 4 pd D dcap ⋆ (cell 8 w4szA qSz ⋆
      (cell 8 w4A q ⋆ R)))) m2 := sep_conv (by ac_rfl) h2
  obtain ⟨m3, m4, hu', hd', ⟨hq0, hqb, hown⟩, h4⟩ := h2'
  obtain ⟨Qm, hQ⟩ := CellsAt.of_owned 4 _ qSz.toNat m3 (by
    rcases hqb with h | h
    · rw [h]; omega
    · omega) hown
  refine ⟨hb, hq0, hqb, Qm, ?_⟩
  have : ((SgS sg L G ⋆ (VC L G ⋆ (DC L G ⋆ EC L G))) ⋆ (CellsAt 4 (BitVec.ofInt 64 q) Qm qSz.toNat ⋆
      (CellsAt 4 pd D dcap ⋆ (cell 8 w4szA qSz ⋆ (cell 8 w4A q ⋆ R))))) m :=
    ⟨m1, m2, hu, hd, h1, m3, m4, hu', hd', hQ, h4⟩
  exact sep_conv (by unfold DX; ac_rfl) this

/-- The body's memory as the caller's. -/
theorem mem_of_dx {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {pd : BitVec 64}
    {D : Nat → Int} {dcap : Nat} {qSz q : Int} {Qm : Nat → Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : SgBounds sg L n G.neighbors.size) (hq0 : 0 ≤ qSz)
    (hqb : qSz.toNat = 0 ∨ (0 ≤ q ∧ q + 4 * qSz.toNat ≤ 2 ^ 47))
    (h : DX G sg L pd D dcap qSz q Qm R m) : DistvalsMem G sg L pd D dcap qSz q R m := by
  have h' : ((SgS sg L G ⋆ (VC L G ⋆ (DC L G ⋆ EC L G))) ⋆ (CellsAt 4 (BitVec.ofInt 64 q) Qm qSz.toNat ⋆
      (CellsAt 4 pd D dcap ⋆ (cell 8 w4szA qSz ⋆ (cell 8 w4A q ⋆ R))))) m :=
    sep_conv (by unfold DX; ac_rfl) h
  obtain ⟨m1, m2, hu, hd, h1, m3, m4, hu', hd', hQ, h4⟩ := h'
  have hown := CellsAt.owned 4 _ Qm qSz.toNat m3 (by
    rcases hqb with h | h
    · rw [h]; omega
    · omega) hQ
  have h2 : (DynBlock 4 qSz q ⋆ (CellsAt 4 pd D dcap ⋆ (cell 8 w4szA qSz ⋆
      (cell 8 w4A q ⋆ R)))) m2 := ⟨m3, m4, hu', hd', ⟨hq0, hqb, hown⟩, h4⟩
  refine ⟨m1, m2, hu, hd, (sgAt_eq sg L G m1).2 ⟨hb, h1⟩, ?_⟩
  exact sep_conv (by ac_rfl) h2

section Loads
variable {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {n : Nat}
  {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {pd : BitVec 64} {Dm : Nat → Int}
  {dcap : Nat} {qSz q : Int} {Qm : Nat → Int} {R : Mem 64 → Prop}

theorem body_pick {X : Mem 64 → Prop} (A Y : Mem 64 → Prop) (h : m =⋆ BodyMem r vs ra X)
    (e : X = A ⋆ Y) : ∃ F, m =⋆ A ⋆ F := ⟨_, rest_load (e ▸ h)⟩

theorem v_load (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (G.offsets[i]! : Int)).At (cellAddr 8 L.v i)) ⋆ F := by
  have e : DX G sg L pd Dm dcap qSz q Qm R = VC L G ⋆ (CellsAt 4 pd Dm dcap ⋆ (CellsAt 4 (BitVec.ofInt 64 q) Qm
    qSz.toNat ⋆ (DC L G ⋆ (EC L G ⋆ (SgS sg L G ⋆ (cell 8 w4szA qSz ⋆ (cell 8 w4A q ⋆ R))))))) := by
    unfold DX; ac_rfl
  rw [e] at h
  have hF := rest_load h
  have h2 := CellsAt.load hF hi
  exact h2

theorem d_load (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)).At
      (cellAddr 4 L.d i)) ⋆ F := by
  have e : DX G sg L pd Dm dcap qSz q Qm R = DC L G ⋆ (CellsAt 4 pd Dm dcap ⋆ (CellsAt 4 (BitVec.ofInt 64 q) Qm
    qSz.toNat ⋆ (VC L G ⋆ (EC L G ⋆ (SgS sg L G ⋆ (cell 8 w4szA qSz ⋆ (cell 8 w4A q ⋆ R))))))) := by
    unfold DX; ac_rfl
  rw [e] at h
  have hF := rest_load h
  have h2 := CellsAt.load hF hi
  exact h2

theorem e_load (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) {j : Nat}
    (hj : j < G.neighbors.size) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int)).At
      (cellAddr 4 L.e j)) ⋆ F := by
  have e : DX G sg L pd Dm dcap qSz q Qm R = EC L G ⋆ (CellsAt 4 pd Dm dcap ⋆ (CellsAt 4 (BitVec.ofInt 64 q) Qm
    qSz.toNat ⋆ (VC L G ⋆ (DC L G ⋆ (SgS sg L G ⋆ (cell 8 w4szA qSz ⋆ (cell 8 w4A q ⋆ R))))))) := by
    unfold DX; ac_rfl
  rw [e] at h
  have hF := rest_load h
  have h2 := CellsAt.load hF hj
  exact h2

theorem dist_load (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) {i : Nat}
    (hi : i < dcap) : ∃ F, m =⋆ Eq ((Int.toBytes 4 (Dm i)).At (cellAddr 4 pd i)) ⋆ F := by
  obtain ⟨F, hF⟩ := body_pick (CellsAt 4 pd Dm dcap) _ h rfl
  exact CellsAt.load hF hi

theorem q_load (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) {i : Nat}
    (hi : i < qSz.toNat) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (Qm i)).At (cellAddr 4 (BitVec.ofInt 64 q) i)) ⋆ F := by
  obtain ⟨F, hF⟩ := body_pick (CellsAt 4 (BitVec.ofInt 64 q) Qm qSz.toNat) (CellsAt 4 pd Dm dcap ⋆
    (VC L G ⋆ (DC L G ⋆ (EC L G ⋆ (SgS sg L G ⋆ (cell 8 w4szA qSz ⋆ (cell 8 w4A q ⋆ R))))))) h
    (by unfold DX; ac_rfl)
  exact CellsAt.load hF hi

theorem w4sz_load (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 qSz).At w4szA) ⋆ F :=
  body_pick (cell 8 w4szA qSz) (CellsAt 4 pd Dm dcap ⋆ (CellsAt 4 (BitVec.ofInt 64 q) Qm
    qSz.toNat ⋆ (VC L G ⋆ (DC L G ⋆ (EC L G ⋆ (SgS sg L G ⋆ (cell 8 w4A q ⋆ R))))))) h
    (by unfold DX; ac_rfl)

theorem w4_load (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 q).At w4A) ⋆ F :=
  body_pick (cell 8 w4A q) (CellsAt 4 pd Dm dcap ⋆ (CellsAt 4 (BitVec.ofInt 64 q) Qm
    qSz.toNat ⋆ (VC L G ⋆ (DC L G ⋆ (EC L G ⋆ (SgS sg L G ⋆ (cell 8 w4szA qSz ⋆ R))))))) h
    (by unfold DX; ac_rfl)

theorem sg_pick (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) :
    ∃ F, m =⋆ SgS sg L G ⋆ F :=
  body_pick (SgS sg L G) (CellsAt 4 pd Dm dcap ⋆ (CellsAt 4 (BitVec.ofInt 64 q) Qm
    qSz.toNat ⋆ (VC L G ⋆ (DC L G ⋆ (EC L G ⋆ (cell 8 w4szA qSz ⋆ (cell 8 w4A q ⋆ R))))))) h
    (by unfold DX; ac_rfl)

theorem sgv_load (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.v)).At (sg + 8)) ⋆ F := by
  obtain ⟨F, hF⟩ := sg_pick h
  unfold SgS at hF
  simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 8) (ptr L.v)) _] at hF
  exact ⟨_, hF⟩

theorem sgd_load (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.d)).At (sg + 24)) ⋆ F := by
  obtain ⟨F, hF⟩ := sg_pick h
  unfold SgS at hF
  simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 24) (ptr L.d)) _] at hF
  exact ⟨_, hF⟩

theorem sge_load (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.e)).At (sg + 32)) ⋆ F := by
  obtain ⟨F, hF⟩ := sg_pick h
  unfold SgS at hF
  simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 32) (ptr L.e)) _] at hF
  exact ⟨_, hF⟩

/-- A store into `dist`. -/
theorem dist_store (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) {i : Nat}
    (hi : i < dcap) {a : BitVec 64} (ha : a = cellAddr 4 pd i) (v : Int) :
    m.storeInt a 4 v =⋆ BodyMem r vs ra (DX G sg L pd (upd Dm i v) dcap qSz q Qm R) := by
  subst ha
  unfold DX at h ⊢
  exact rest_store h fun _ hg => CellsAt.store hg hi v

/-- A store into the queue. -/
theorem q_store (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) {i : Nat}
    (hi : i < qSz.toNat) {a : BitVec 64} (ha : a = cellAddr 4 (BitVec.ofInt 64 q) i) (v : Int) :
    m.storeInt a 4 v =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q (upd Qm i v) R) := by
  subst ha
  have e : ∀ Qm, DX G sg L pd Dm dcap qSz q Qm R = CellsAt 4 (BitVec.ofInt 64 q) Qm qSz.toNat ⋆
      (CellsAt 4 pd Dm dcap ⋆ (VC L G ⋆ (DC L G ⋆ (EC L G ⋆ (SgS sg L G ⋆ (cell 8 w4szA qSz ⋆
      (cell 8 w4A q ⋆ R))))))) := by
    intro Qm; unfold DX; ac_rfl
  rw [e] at h ⊢
  exact rest_store h fun _ hg => CellsAt.store hg hi v

end Loads

end Track4.Sp.Fn.Distvals
