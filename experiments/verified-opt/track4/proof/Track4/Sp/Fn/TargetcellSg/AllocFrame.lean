import Track4.Sp.Fn.TargetcellSg.Hint
import Track4.Sp.Fn.Free

/-!
# `targetcell_sg`: the frame and statics for `bestcell_sg`'s allocations

From `L4096a0` (index 53) the body spills `g->v`, `g->d`, `g->e` to the locals at offsets
`0x10`, `0x18`, `0x20`, keeps `n` in `ebx`/`rbp`, `lab` in `r13`, `ptn` in `r12`, `level` in
`edx` (spilled to offset 8 across each call), and runs four `DYNALLOC1`s on nausparse.c's
`work1`..`work4`. Here: nausparse.c's statics opened (`SnOpen`), the locals (`loc_load`,
`loc_store`), the state in the body (`XS`) and at a call (`CallSt`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (DynBlock16 TArgsS SgAt SgLoc NausparseAt HeapS targetcellSgD NausparseF
  nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)
open Track4.Targetcell (sep_at_eq' setW setW_length window_setW_self window_setW_ne)

/-! ## nausparse.c's statics, open -/

/-- The statics `b` with the two mark arrays and the four work arrays. -/
def SnOpen (b : NausparseF → Int) : Mem 64 → Prop :=
  nausparseR.At b ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
    (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ (DynBlock 4 (b .work1Sz) (b .work1) ⋆
      (DynBlock 4 (b .work2Sz) (b .work2) ⋆ (HitsAt (b .work3Sz) (b .work3) ⋆
        DynBlock16 4 (b .work4Sz) (b .work4))))))

theorem sn_body (b : NausparseF → Int) :
    (nausparseR.At b ⋆ MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆
      DynBlock 4 (b .work2Sz) (b .work2) ⋆ HitsAt (b .work3Sz) (b .work3) ⋆
      DynBlock16 4 (b .work4Sz) (b .work4)) = SnOpen b := by
  unfold SnOpen; ac_rfl

/-- `TArgsS` with nausparse.c's part `Gs` and the rest `F`. -/
def XArgsS {n : Nat} (r : BitVec 64) (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat)
    (Gs F : Mem 64 → Prop) : Mem 64 → Prop :=
  ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆ (ArgInt (r + 24) n ⋆
    (SgAt sg L G ⋆ (PartAt lab ptn n level labv ptnv ⋆ (Gs ⋆ F)))))

theorem xargs_pullS {n : Nat} (r : BitVec 64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (Gs F : Mem 64 → Prop) :
    XArgsS r G sg L lab ptn labv ptnv level hint M Gs F =
      Gs ⋆ XArgsS r G sg L lab ptn labv ptnv level hint M emp F := by
  unfold XArgsS; rw [emp_sep]; ac_rfl

theorem targs_sn {n : Nat} (r : BitVec 64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) :
    TArgsS r G sg L lab ptn labv ptnv level hint M snSz sn R =
      NausparseAt snSz sn ⋆ XArgsS r G sg L lab ptn labv ptnv level hint M emp (HeapS ⋆ R) := by
  unfold TArgsS XArgsS; rw [emp_sep]; ac_rfl

/-- Open nausparse.c's statics. -/
theorem open_sn {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {snSz sn : Int} {R : Mem 64 → Prop}
    (h : m =⋆ TFr r bs vs ra (TArgsS r G sg L lab ptn labv ptnv level hint M snSz sn R)) :
    ∃ b : NausparseF → Int, b .snworkSz = snSz ∧ b .snwork = sn ∧
      m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SnOpen b)
        (HeapS ⋆ R)) := by
  rw [TFr.pull (targs_sn ..)] at h
  obtain ⟨m1, m2, hu, hd, ⟨b, h1, h2, hb⟩, hr⟩ := h
  refine ⟨b, h1, h2, ?_⟩
  rw [TFr.pull (xargs_pullS ..)]
  rw [sn_body] at hb
  exact ⟨m1, m2, hu, hd, hb, hr⟩

/-- Close nausparse.c's statics. -/
theorem close_sn {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {snSz sn : Int} {R : Mem 64 → Prop} {b : NausparseF → Int} (h1 : b .snworkSz = snSz)
    (h2 : b .snwork = sn)
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SnOpen b)
        (HeapS ⋆ R))) :
    m =⋆ TFr r bs vs ra (TArgsS r G sg L lab ptn labv ptnv level hint M snSz sn R) := by
  rw [TFr.pull (xargs_pullS ..)] at h
  obtain ⟨m1, m2, hu, hd, hb, hr⟩ := h
  rw [TFr.pull (targs_sn ..)]
  rw [← sn_body] at hb
  exact ⟨m1, m2, hu, hd, ⟨b, h1, h2, hb⟩, hr⟩

/-- The heap, the statics part `Gs`, the frame. -/
theorem frame_heapS {n : Nat} (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64)
    (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat) (Gs R : Mem 64 → Prop) :
    TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs (HeapS ⋆ R)) =
      HeapS ⋆ (Gs ⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M emp R)) := by
  unfold TFr XArgsS; rw [emp_sep]; ac_rfl

/-- A part `P` of the statics' part goes to the heap (`free`d or forgotten). -/
theorem absorb_s {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {P Gs R : Mem 64 → Prop}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (P ⋆ Gs)
      (HeapS ⋆ R))) :
    m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs (HeapS ⋆ R)) := by
  rw [frame_heapS] at h ⊢
  generalize TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M emp R) = T at h ⊢
  rw [sep_assoc, ← sep_assoc HeapS] at h
  exact Track4.Sp.Heap.absorb h

/-- nausparse.c's fields to the front. -/
theorem frame_sn {n : Nat} (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64)
    (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat) (b : NausparseF → Int)
    (Gs F : Mem 64 → Prop) :
    TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (nausparseR.At b ⋆ Gs) F) =
      nausparseR.At b ⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs F) := by
  rw [TFr.pull (xargs_pullS ..), TFr.pull (xargs_pullS r G sg L lab ptn labv ptnv level hint M Gs F),
    sep_assoc]

/-- The facts of a block in the statics. -/
theorem dyn_factsS {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {Gs F : Mem 64 → Prop} {k : Nat} {cap p : Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (DynBlock k cap p ⋆ Gs) F)) (hk : 0 < k) :
    0 ≤ cap ∧ cap ≤ 2 ^ 47 := by
  rw [TFr.pull (xargs_pullS ..), sep_assoc] at h
  obtain ⟨m1, m2, -, -, hb, -⟩ := h
  refine ⟨hb.cap_nonneg, ?_⟩
  rcases hb.2.1 with h0 | ⟨hp, hb'⟩
  · have := hb.cap_nonneg; omega
  · have h1 : cap.toNat ≤ k * cap.toNat := Nat.le_mul_of_pos_left _ hk
    have : ((cap.toNat : Nat) : Int) ≤ (k : Int) * (cap.toNat : Int) := by exact_mod_cast h1
    have := Int.toNat_of_nonneg hb.cap_nonneg
    omega

/-- The facts of `work4`'s block (`DynBlock16`) in the statics. -/
theorem dyn16_factsS {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {Gs F : Mem 64 → Prop} {k : Nat} {cap p : Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (DynBlock16 k cap p ⋆ Gs) F)) (hk : 0 < k) :
    0 ≤ cap ∧ cap ≤ 2 ^ 47 := by
  rw [TFr.pull (xargs_pullS ..), sep_assoc] at h
  obtain ⟨m1, m2, -, -, ⟨-, hb⟩, -⟩ := h
  refine ⟨hb.cap_nonneg, ?_⟩
  rcases hb.2.1 with h0 | ⟨hp, hb'⟩
  · have := hb.cap_nonneg; omega
  · have h1 : cap.toNat ≤ k * cap.toNat := Nat.le_mul_of_pos_left _ hk
    have : ((cap.toNat : Nat) : Int) ≤ (k : Int) * (cap.toNat : Int) := by exact_mod_cast h1
    have := Int.toNat_of_nonneg hb.cap_nonneg
    omega

/-- `HITS`' facts. -/
theorem hits_facts {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {Gs F : Mem 64 → Prop} {cap p : Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (HitsAt cap p ⋆ Gs) F)) :
    0 ≤ cap ∧ cap ≤ 2 ^ 47 := by
  rw [TFr.pull (xargs_pullS ..), sep_assoc] at h
  obtain ⟨m1, m2, -, -, ⟨T, -, hc, hb, -⟩, -⟩ := h
  refine ⟨hc, ?_⟩
  rcases hb with h0 | ⟨hp, hb'⟩
  · omega
  · have := Int.toNat_of_nonneg hc; omega

/-- The zero cells `nauty_zalloc` gave, as a work-array block of `c` cells. -/
theorem dyn_of_cellsS {k c p : Nat} {m : Mem 64}
    (h : CellsAt k (BitVec.ofNat 64 p) (fun _ => 0) c m)
    (hp : p + k * c ≤ 2 ^ 47) : DynBlock k (c : Int) (p : Int) m :=
  DynBlock.intro (by omega) (.inr ⟨by omega, by rw [Int.toNat_natCast]; exact_mod_cast hp⟩)
    (by rw [Int.toNat_natCast, BitVec.ofInt_natCast]; exact CellsAt.owned k _ _ c m (by omega) h)

/-- The zero cells `nauty_zalloc` gave, as `HITS`. -/
theorem hits_of_cells {c p : Nat} {m : Mem 64}
    (h : CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) c m)
    (hp : p + 4 * c ≤ 2 ^ 47) : HitsAt (c : Int) (p : Int) m :=
  ⟨fun _ => 0, fun _ _ => ⟨Int.le_refl 0, by show (0 : Int) < 2 ^ 31; decide⟩, by omega,
    .inr ⟨by omega, by rw [Int.toNat_natCast]; exact_mod_cast hp⟩,
    by rw [Int.toNat_natCast, BitVec.ofInt_natCast]; exact h⟩

/-! ## The locals -/

theorem loc_load {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (h : m =⋆ TFr r bs vs ra A) (hbl : bs.length = 72) {o k : Nat}
    (hok : o + k ≤ 72) :
    ∃ F, m =⋆ Eq ((window bs o k).At (r - 120 + BitVec.ofNat 64 o)) ⋆ F := by
  unfold TFr Loc at h
  rw [sep_comm_l, eqAt_window bs (r - 120) o k (by omega) (by omega), sep_assoc] at h
  exact ⟨_, h⟩

theorem loc_store {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (h : m =⋆ TFr r bs vs ra A) (hbl : bs.length = 72) {o k : Nat}
    (hok : o + k ≤ 72) {a : BitVec 64} (ha : a = r - 120 + BitVec.ofNat 64 o) (v : Int) :
    m.storeInt a k v =⋆ TFr r (setW bs o (Int.toBytes k v)) vs ra A := by
  subst ha
  unfold TFr Loc at h ⊢
  rw [sep_comm_l, eqAt_window bs (r - 120) o k (by omega) (by omega), sep_assoc] at h
  have hs := Mem.storeInt_sep _ k _ _ m ⟨h, by simp; omega⟩ v
  rw [sep_comm_l]
  have hl : (Int.toBytes k v).length = k := Int.toBytes_length _ _
  have e : setW bs o (Int.toBytes k v) = bs.take o ++ (Int.toBytes k v ++ bs.drop (o + k)) := by
    rw [setW, hl]
  rw [e, eqAt_append _ _ _ (by simp; omega), eqAt_append _ _ _ (by simp; omega),
    show (bs.take o).length = o by simp; omega, hl, ofNat_add_add]
  rw [show (Eq ((bs.take o).At (r - 120)) ⋆ (Eq ((Int.toBytes k v).At (r - 120 + BitVec.ofNat 64 o)) ⋆
    Eq ((bs.drop (o + k)).At (r - 120 + BitVec.ofNat 64 (o + k))))) =
    (Eq ((Int.toBytes k v).At (r - 120 + BitVec.ofNat 64 o)) ⋆ (Eq ((bs.take o).At (r - 120)) ⋆
    Eq ((bs.drop (o + k)).At (r - 120 + BitVec.ofNat 64 (o + k))))) by ac_rfl]
  rw [sep_assoc]
  exact hs

/-- The spilled `g->v`, `g->d`, `g->e` at offsets `0x10`, `0x18`, `0x20`. -/
def LocOk (bs : List UInt8) (L : SgLoc) : Prop :=
  window bs 16 8 = Int.toBytes 8 L.v.toInt ∧ window bs 24 8 = Int.toBytes 8 L.d.toInt ∧
    window bs 32 8 = Int.toBytes 8 L.e.toInt

/-- A 4-byte store at offset 8 keeps the spills. -/
theorem LocOk.set8 {bs : List UInt8} {L : SgLoc} (h : LocOk bs L) (hbl : bs.length = 72)
    (v : Int) : LocOk (setW bs 8 (Int.toBytes 4 v)) L := by
  have hl : 8 + (Int.toBytes 4 v).length ≤ bs.length := by rw [Int.toBytes_length]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [window_setW_ne hl (by rw [Int.toBytes_length]; omega)]; exact h.1
  · rw [window_setW_ne hl (by rw [Int.toBytes_length]; omega)]; exact h.2.1
  · rw [window_setW_ne hl (by rw [Int.toBytes_length]; omega)]; exact h.2.2

/-! ## The states -/

/-- In the allocations, with entry state `t`: frame and arguments with the statics' part `Gs`
and the rest `HeapS ⋆ R`; `lab` (`r13`), `ptn` (`r12`), `level` (`edx`), `n` (`ebx`, and
sign-extended in `rbp`); the spills. -/
structure XS {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (Gs R : Mem 64 → Prop) (bs : List UInt8) (vs : Nat → Int) (s : MachineData) :
    Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  df : s.df = false
  bsLen : bs.length = 72
  saved : NautyState.SavedOk t vs
  mem : s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra
    (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M Gs (HeapS ⋆ R))
  loc : LocOk bs L
  r13 : s.regs.r13.toBitVec = lab
  r12 : s.regs.r12.toBitVec = ptn
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n

/-- The locals, saved registers, return address and arguments: the frame without the 32 bytes
below. -/
def Rest (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64) (A : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Loc r bs ⋆ (Saved r vs ⋆ (RetCell ra r ⋆ A))

/-- The frame at a `call`: the return-address slot, the callee's 24 bytes, the rest. -/
theorem tfr_call (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64)
    (A : Mem 64 → Prop) :
    TFr r bs vs ra A = Owned 8 (r - 128) ⋆ (Reserve 24 (r - 128) ⋆ Rest r bs vs ra A) := by
  unfold TFr Rest Reserve
  rw [show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show r - 128 - BitVec.ofNat 64 24 = r - 152 by bv_omega,
    show r - 152 + BitVec.ofNat 64 24 = r - 128 by bv_omega]
  ac_rfl

/-- At the entry of `free` or `nauty_zalloc` called from the allocations, returning to `ret`;
`level` spilled at offset 8. -/
structure CallSt {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n)
    (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (Gs R : Mem 64 → Prop) (bs : List UInt8) (vs : Nat → Int)
    (ret : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 128
  df : s.df = false
  bsLen : bs.length = 72
  saved : NautyState.SavedOk t vs
  mem : s.dmem =⋆ RetCell ret (t.regs.rsp.toBitVec - 128) ⋆ (Reserve 24 (t.regs.rsp.toBitVec - 128) ⋆
    Rest t.regs.rsp.toBitVec bs vs ra
      (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M Gs (HeapS ⋆ R)))
  loc : LocOk bs L
  lev : window bs 8 4 = Int.toBytes 4 (level : Int)
  r13 : s.regs.r13.toBitVec = lab
  r12 : s.regs.r12.toBitVec = ptn
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n

theorem rest_heapS {n : Nat} (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64)
    (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat) (Gs R : Mem 64 → Prop) :
    Rest r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs (HeapS ⋆ R)) =
      HeapS ⋆ Rest r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs R) := by
  unfold Rest XArgsS; ac_rfl

/-- Back from a call that kept memory. -/
theorem ret_sameS {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra ret : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {Gs R : Mem 64 → Prop}
    (h : m =⋆ RetCell ret (r - 128) ⋆ (Reserve 24 (r - 128) ⋆
      Rest r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs (HeapS ⋆ R)))) :
    m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs (HeapS ⋆ R)) := by
  rw [tfr_call]
  exact sep_mono (fun _ h => (⟨_, Int.toBytes_length _ _, h⟩ : Owned 8 _ _)) (fun _ h => h) h

/-- Back from `nauty_zalloc` with the new zero cells `Z`. -/
theorem ret_zallocS {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {Gs R Z : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (r - 128) ⋆ (Reserve 24 (r - 128) ⋆ (HeapS ⋆ (Z ⋆
      Rest r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs R))))) :
    m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (Z ⋆ Gs)
      (HeapS ⋆ R)) := by
  rw [tfr_call]
  have e : (HeapS ⋆ (Z ⋆ Rest r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs R))) =
      Rest r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (Z ⋆ Gs) (HeapS ⋆ R)) := by
    unfold Rest XArgsS; ac_rfl
  rwa [e] at h

/-! ## The calls, at the process level -/

/-- `free(p)` from a `call` in the allocations: back at `ret` with memory unchanged. -/
theorem call_free {n : Nat} {t : MachineData} {ra : Int64} {G : Hex.SparseGraph n}
    {sg : BitVec 64} {L : SgLoc} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat}
    {hint : Int} {M : Nat} {Gs R : Mem 64 → Prop} {bs : List UInt8} {vs : Nat → Int}
    {ret : Int64} {P : Proc → Prop} (os : OS) (d : MachineData)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hc : CallSt t ra G sg L lab ptn labv ptnv level hint M Gs R bs vs ret d)
    (hk : ∀ s', s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120 → s'.df = false →
      (s'.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra
        (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M Gs (HeapS ⋆ R))) →
      s'.regs.r13 = d.regs.r13 → s'.regs.r12 = d.regs.r12 →
      s'.regs.rbx = d.regs.rbx → s'.regs.rbp = d.regs.rbp →
      Eventually (Proc.step sparseImage) P ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨d, sparseFree⟩, os, none⟩ := by
  have hcall : SysV.Call 0 (Reserve 24 (t.regs.rsp.toBitVec - 128) ⋆
      Rest t.regs.rsp.toBitVec bs vs ra
        (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M Gs (HeapS ⋆ R))) ret d := by
    refine ⟨?_, hc.df, ?_⟩
    · show d.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hc.rsp]; bv_omega
    · rw [hc.rsp]
      have e : Reserve 0 (t.regs.rsp.toBitVec - 128) = emp := by simp [Reserve]
      rw [e, emp_sep]; exact hc.mem
  refine ProcSpec.call (sparse_free_spec _ ret) hcall fun os' s' hpost => ?_
  obtain ⟨hos, hret, -, -⟩ := hpost
  subst hos
  obtain ⟨hrsp, hdf, hsv, hm⟩ := hret
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv
  have e0 : Reserve 0 (d.regs.rsp.toBitVec) = emp := by simp [Reserve]
  rw [e0, emp_sep, hc.rsp] at hm
  refine hk s' ?_ hdf (by rw [tfr_call]; exact hm) e4 e3 e1 e2
  rw [hrsp, hc.rsp]; bv_omega

/-- `nauty_zalloc(k * c)` from a `call` in the allocations: back at `ret` with `c` zero cells of
`k` bytes at `p > 0` in front of the statics' part. -/
theorem call_zallocS {n : Nat} {t : MachineData} {ra : Int64} {G : Hex.SparseGraph n}
    {sg : BitVec 64} {L : SgLoc} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat}
    {hint : Int} {M : Nat} {Gs R : Mem 64 → Prop} {bs : List UInt8} {vs : Nat → Int}
    {ret : Int64} {P : Proc → Prop} (os : OS) (d : MachineData)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (k c : Nat)
    (hc : CallSt t ra G sg L lab ptn labv ptnv level hint M Gs R bs vs ret d)
    (hrdi : d.regs.rdi.toNat = k * c) (hkc : k * c ≤ 2 ^ 40)
    (hk : ∀ s' (p : Nat), s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120 → s'.df = false →
      (s'.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra
        (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M
          (CellsAt k (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ Gs) (HeapS ⋆ R))) →
      s'.regs.r13 = d.regs.r13 → s'.regs.r12 = d.regs.r12 →
      s'.regs.rbx = d.regs.rbx → s'.regs.rbp = d.regs.rbp →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 p → 0 < p → p + k * c ≤ 2 ^ 47 → p % 16 = 0 →
      Eventually (Proc.step sparseImage) P ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨d, sparseNautyZalloc⟩, os, none⟩ := by
  have hcall : SysV.Call 24 (Track4.Sp.Heap ⋆ Rest t.regs.rsp.toBitVec bs vs ra
      (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M Gs R)) ret d := by
    refine ⟨?_, hc.df, ?_⟩
    · show d.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hc.rsp]; bv_omega
    · rw [hc.rsp]; exact (rest_heapS .. ▸ hc.mem :)
  refine ProcSpec.call (sparse_nauty_zalloc_cells k c _ ret) ⟨hcall, hrdi, hkc⟩
    fun os' s' hpost => ?_
  obtain ⟨hos, p, hp, hp16, hp0, hpk, hret⟩ := hpost
  subst hos
  obtain ⟨hrsp, hdf, hsv, hm⟩ := hret
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv
  rw [hc.rsp] at hm
  refine hk s' p ?_ hdf (ret_zallocS hm) e4 e3 e1 e2 hp hp0 hpk hp16
  rw [hrsp, hc.rsp]; bv_omega

