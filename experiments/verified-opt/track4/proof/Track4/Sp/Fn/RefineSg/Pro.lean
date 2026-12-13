import Track4.Sp.Fn.RefineSg.Pro6

/-!
# `refine_sg`'s prologue: the assembly (`segPrologue : SegPrologue`)

`pa_entry` cuts `RPre`'s memory (the graph's three array pointers, the stack `int`s, the
statics, the heap and the six work blocks `paBlk` in front of the rest `paZ`); `pa_head` runs
directives 0-19 (`pro_push`, `pro_args`) and gives the prologue state `PB` at 20; `pa_w1` ..
`pa_m2` are the six `DYNALLOC1` block lemmas (`st_w1` .. `st_m2`) on the fixed block list
`paBlk b W`, the labels 34/49/64/115 bridged by `sA` equalities; `pa_body` turns the memory at
116 into the body's `Body`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (Graph)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## Labels: a zero-size label has the next directive's address -/

theorem pa_l34 : sA 34 = sA 35 := by
  rw [sA, sA, ← chunk060_addrOf 34 (by omega), ← chunk060_addrOf 35 (by omega)]
  show sgA 34 = sgA 35; sgaval

theorem pa_l49 : sA 49 = sA 50 := by
  rw [sA, sA, ← chunk060_addrOf 49 (by omega), ← chunk060_addrOf 50 (by omega)]
  show sgA 49 = sgA 50; sgaval

theorem pa_l64 : sA 64 = sA 65 := by
  rw [sA, sA, ← chunk060_addrOf 64 (by omega), ← chunk060_addrOf 65 (by omega)]
  show sgA 64 = sgA 65; sgaval

theorem pa_l115 : sA 115 = sA 116 := by
  rw [sA, sA, ← chunk060_addrOf 115 (by omega), ← chunk060_addrOf 116 (by omega)]
  show sgA 115 = sgA 116; sgaval

/-! ## Memory shapes -/

/-- The six work blocks of the statics `b`, then `W`. -/
def paBlk (b : NausparseF → Int) (W : Mem 64 → Prop) : Mem 64 → Prop :=
  DynBlock 4 (b .work1Sz) (b .work1) ⋆ (DynBlock 4 (b .work2Sz) (b .work2) ⋆
    (HitsAt (b .work3Sz) (b .work3) ⋆ (DynBlock16 4 (b .work4Sz) (b .work4) ⋆
    (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
    (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ W)))))

/-- The graph's struct and arrays but the three array pointers `v`, `d`, `e`. -/
def paSgR {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  cell 8 sg (G.neighbors.size : Int) ⋆ (cell 4 (sg + 16) n ⋆ (Owned 4 (sg + 20) ⋆
    (cell 8 (sg + 40) 0 ⋆ (Owned 32 (sg + 48) ⋆
    (CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆
    (CellsAt 4 L.d (fun i => ((Graph.ofGraph G).degree i : Int)) n ⋆
    CellsAt 4 L.e (fun j => ((Graph.ofGraph G).neighbor j : Int)) G.neighbors.size))))))

theorem pa_sgAt {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) :
    SgAt sg L G = fun m => SgBounds sg L n G.neighbors.size ∧
      (cell 8 (sg + 8) (ptr L.v) ⋆ (cell 8 (sg + 24) (ptr L.d) ⋆ (cell 8 (sg + 32) (ptr L.e) ⋆
        paSgR sg L G))) m := by
  funext m
  simp only [SgAt, paSgR]
  apply propext; apply and_congr_right; intro _
  apply iff_of_eq; apply congrFun
  ac_rfl

/-- What the prologue leaves alone (besides the frame's neighbours). -/
def paZ {n : Nat} (r pact pcode : BitVec 64) (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (pl pp pnc pcnt : BitVec 64) (lab ptn : Array Nat) (numcells M : Nat) (aw : Nat → BitVec 64)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell 8 (r + 8) (ptr pact) ⋆ (cell 8 (r + 16) (ptr pcode) ⋆ (paSgR sg L G ⋆
    (CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆ (cell 4 pnc numcells ⋆
    (Owned (4 * n) pcnt ⋆ (CellsAt 8 pact (words aw) M ⋆ (Owned 4 pcode ⋆ R))))))))

theorem pa_foc {C F : Mem 64 → Prop} {m : Mem 64} {G : Prop} (h : m =⋆ C ⋆ F)
    (k : (m =⋆ C ⋆ F) → G) : G := k h

/-- **The entry's memory**, cut for the prologue. -/
theorem pa_entry {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (M : Nat)
    (pl pp pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n)
    (numcells : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64) (r : BitVec 64)
    (m : Mem 64)
    (h : m =⋆ RetCell ra r ⋆ (Reserve refineSgD r ⋆ (StackArgs r pact pcode M n ⋆
      (RefineMemS G sg L M pl pp pnc pcnt pact lab ptn active numcells snSz sn ⋆
        Owned 4 pcode ⋆ HeapS ⋆ R)))) :
    SgBounds sg L n G.neighbors.size ∧ ∃ (b : NausparseF → Int) (aw : Nat → BitVec 64),
      b .snworkSz = snSz ∧ b .snwork = sn ∧ SetRep aw M active ∧
      m =⋆ RetCell ra r ⋆ (Reserve refineSgD r ⋆ (cell 8 (sg + 8) (ptr L.v) ⋆
        (cell 8 (sg + 24) (ptr L.d) ⋆ (cell 8 (sg + 32) (ptr L.e) ⋆
        (StackInt (r + 32) n ⋆ (StackInt (r + 24) M ⋆ (nausparseR.At b ⋆
        (Track4.Sp.Heap ⋆ paBlk b (paZ r pact pcode G sg L pl pp pnc pcnt lab ptn numcells M aw
          R))))))))) := by
  rw [← Track4.Sp.Dispatch.Heap_eq] at h
  simp only [RefineMemS, StackArgs, sep_assoc] at h
  refine pa_foc (C := NausparseAt snSz sn) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨b, hb1, hb2, h3⟩, h4⟩ := h1
  have h : m =⋆ (nausparseR.At b ⋆ MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆
      DynBlock 4 (b .work2Sz) (b .work2) ⋆ HitsAt (b .work3Sz) (b .work3) ⋆
      DynBlock16 4 (b .work4Sz) (b .work4)) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pa_foc (C := SgAt sg L G) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, h3, h4⟩ := h1
  rw [pa_sgAt] at h3
  obtain ⟨hsb, h3⟩ := h3
  have h : m =⋆ (cell 8 (sg + 8) (ptr L.v) ⋆ (cell 8 (sg + 24) (ptr L.d) ⋆
      (cell 8 (sg + 32) (ptr L.e) ⋆ paSgR sg L G))) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine ⟨hsb, ?_⟩
  refine pa_foc (C := SetAt pact M active) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨aw, haw, h3⟩, h4⟩ := h1
  have h : m =⋆ CellsAt 8 pact (words aw) M ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine ⟨b, aw, hb1, hb2, haw, ?_⟩
  simp only [paBlk, paZ]
  ecancel

/-! ## Directives 0-19 -/

/-- **Directives 0-19** (`pro_push`, `pro_args`) in the process: the prologue state at 20. -/
theorem pa_head {t : MachineData} {L : SgLoc} {n M : Nat} {sg : BitVec 64} {b : NausparseF → Int}
    {Z : Mem 64 → Prop} {ra : Int64} {os : OS} {Q : Proc → Prop}
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve refineSgD t.regs.rsp.toBitVec ⋆
      (cell 8 (sg + 8) (ptr L.v) ⋆ (cell 8 (sg + 24) (ptr L.d) ⋆ (cell 8 (sg + 32) (ptr L.e) ⋆
      (StackInt (t.regs.rsp.toBitVec + 32) n ⋆ (StackInt (t.regs.rsp.toBitVec + 24) M ⋆
      (nausparseR.At b ⋆ (Track4.Sp.Heap ⋆ paBlk b Z)))))))))
    (hrdi : t.regs.rdi.toBitVec = sg) (hdf : t.df = false)
    (hrom : RomInv sparseImage.romMem sparseBit 512 t) (hn : n < 2 ^ 31) (hM : M < 2 ^ 31)
    (hk : ∀ s fr, PB t n M L fr b (paBlk b (Owned 696 (t.regs.rsp.toBitVec - 912#64) ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (cell 8 (sg + 8) (ptr L.v) ⋆
        (cell 8 (sg + 24) (ptr L.d) ⋆ (cell 8 (sg + 32) (ptr L.e) ⋆
        (StackInt (t.regs.rsp.toBitVec + 32) n ⋆ (StackInt (t.regs.rsp.toBitVec + 24) M ⋆
          Z)))))))) s →
      s.regs.r11 = t.regs.rsi → s.regs.rsi = t.regs.rsi →
      RomInv sparseImage.romMem sparseBit 512 s →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 20⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨t, sA 0⟩, os, none⟩ := by
  obtain ⟨fr0, hm0⟩ := pro_frame_intro (Y := cell 8 (sg + 8) (ptr L.v) ⋆
      (cell 8 (sg + 24) (ptr L.d) ⋆ (cell 8 (sg + 32) (ptr L.e) ⋆
      (StackInt (t.regs.rsp.toBitVec + 32) n ⋆ (StackInt (t.regs.rsp.toBitVec + 24) M ⋆
      (nausparseR.At b ⋆ (Track4.Sp.Heap ⋆ paBlk b Z))))))) hm
  refine pro_lift (xfer (fun A m => m.pc = A 20 ∧ ProArgs t L n M
      (Owned 728 (t.regs.rsp.toBitVec - 912#64) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        (cell 8 (sg + 8) (ptr L.v) ⋆ (cell 8 (sg + 24) (ptr L.d) ⋆ (cell 8 (sg + 32) (ptr L.e) ⋆
        (StackInt (t.regs.rsp.toBitVec + 32) n ⋆ (StackInt (t.regs.rsp.toBitVec + 24) M ⋆
        (nausparseR.At b ⋆ (Track4.Sp.Heap ⋆ paBlk b Z))))))))) m.data) 0 (by omega) t
      fun {_} _ => ?_) hrom ?_
  · refine eventually_trans _ _ _ _ (pro_push t _ fr0 hm0 hdf hrom) ?_
    rintro ⟨s, pc⟩ ⟨hpc, hP⟩
    obtain rfl : pc = _ := hpc
    exact pro_args t _ s L n M 0 0 _ _ _ _ _ hP (by rw [hrdi]; ecancel) (by rw [hrdi]; ecancel)
      (by rw [hrdi]; ecancel) (by ecancel) (by ecancel) hn hM
  rintro ⟨s, pc⟩ ⟨hpc, hA⟩ hrom'
  obtain rfl : pc = _ := hpc
  obtain ⟨fr, hsv, hv, hd, h60, he, hmem⟩ := hA.fr
  refine hk s fr ⟨hA.rsp, hA.df, ?_, ⟨hsv, hv, hd, h60, he⟩,
    ⟨hA.r12, hA.r14, hA.r15, hA.rbp, hA.rbx⟩⟩ hA.r11 hA.rsi hrom'
  rw [show (728 : Nat) = 696 + 32 from rfl, Owned.split 696 32 _ (by omega),
    show t.regs.rsp.toBitVec - 912#64 + BitVec.ofNat 64 696 = t.regs.rsp.toBitVec - 216#64 by
      bv_omega] at hmem
  simp only [PM, paBlk] at hmem ⊢
  ecancel

/-! ## The six blocks -/

/-- A `DYNALLSTAT` block's pure facts. -/
def BF (k : Nat) (cap p : Int) : Prop :=
  0 ≤ cap ∧ (cap.toNat = 0 ∨ (0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47))

theorem bf_cap {k : Nat} {cap p : Int} (hk : 0 < k) (h : BF k cap p) : 0 ≤ cap ∧ cap < 2 ^ 62 := by
  obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := h
  · exact ⟨h1, by omega⟩
  · refine ⟨h1, ?_⟩
    have : cap.toNat ≤ k * cap.toNat := Nat.le_mul_of_pos_left _ hk
    omega

theorem pa_bf {r : BitVec 64} {fr : RSF → Int} {b : NausparseF → Int} {W : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ PM r fr b (paBlk b W)) :
    BF 4 (b .work1Sz) (b .work1) ∧ BF 4 (b .work2Sz) (b .work2) ∧ BF 4 (b .work3Sz) (b .work3) ∧
      BF 4 (b .work4Sz) (b .work4) ∧ BF 2 (b .vmark1Sz) (b .vmark1) ∧
      BF 2 (b .vmark2Sz) (b .vmark2) := by
  simp only [PM, paBlk] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine pa_foc (C := DynBlock 4 (b .work1Sz) (b .work1)) (by ecancel) fun h1 => ?_
    obtain ⟨m1, m2, -, -, hb, -⟩ := h1
    exact ⟨hb.1, hb.2.1⟩
  · refine pa_foc (C := DynBlock 4 (b .work2Sz) (b .work2)) (by ecancel) fun h1 => ?_
    obtain ⟨m1, m2, -, -, hb, -⟩ := h1
    exact ⟨hb.1, hb.2.1⟩
  · refine pa_foc (C := HitsAt (b .work3Sz) (b .work3)) (by ecancel) fun h1 => ?_
    obtain ⟨m1, m2, -, -, ⟨_, _, hb0, hb1, _⟩, -⟩ := h1
    exact ⟨hb0, hb1⟩
  · refine pa_foc (C := DynBlock16 4 (b .work4Sz) (b .work4)) (by ecancel) fun h1 => ?_
    obtain ⟨m1, m2, -, -, hb, -⟩ := h1
    exact ⟨hb.2.1, hb.2.2.1⟩
  · refine pa_foc (C := MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1)) (by ecancel) fun h1 => ?_
    obtain ⟨m1, m2, -, -, ⟨_, _, _, _, _, hb0, hb1, _⟩, -⟩ := h1
    exact ⟨hb0, hb1⟩
  · refine pa_foc (C := MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2)) (by ecancel) fun h1 => ?_
    obtain ⟨m1, m2, -, -, ⟨_, _, _, _, _, hb0, hb1, _⟩, -⟩ := h1
    exact ⟨hb0, hb1⟩

/-- `work4`'s pointer, when the block is nonempty, is at least 16 (`DynBlock16`). -/
theorem pa_w4lo {r : BitVec 64} {fr : RSF → Int} {b : NausparseF → Int} {W : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ PM r fr b (paBlk b W)) :
    (b .work4Sz).toNat = 0 ∨ 16 ≤ b .work4 := by
  simp only [PM, paBlk] at h
  refine pa_foc (C := DynBlock16 4 (b .work4Sz) (b .work4)) (by ecancel) fun h1 => ?_
  obtain ⟨m1, m2, -, -, hb, -⟩ := h1
  exact hb.1

section Blocks
variable {t : MachineData} {n M : Nat} {L : SgLoc} {b : NausparseF → Int} {W : Mem 64 → Prop}
  {fr : RSF → Int} {s : MachineData} {os : OS} {Q : Proc → Prop}

theorem pa_w1 (hn : n < 2 ^ 30) (hn0 : 0 < n) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hB : PB t n M L fr b (paBlk b W) s) (hr11 : s.regs.r11 = t.regs.rsi)
    (hrsi : s.regs.rsi = t.regs.rsi) (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s' fr' b', PB t n M L fr' b' (paBlk b' W) s' →
      s'.regs.r11 = t.regs.rsi → RomInv sparseImage.romMem sparseBit 512 s' →
      (n : Int) ≤ b' .work1Sz → (∀ f, f ≠ .work1Sz → f ≠ .work1 → b' f = b f) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 35⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 20⟩, os, none⟩ := by
  have hc := bf_cap (by decide) (pa_bf hB.mem).1
  refine st_w1 hn hn0 hal hB hr11 hrsi hrom hc.1 hc.2 fun s' fr' b' hB' hr hrom' hle hf => ?_
  rw [pa_l34]
  refine hk s' fr' b' (pb_mem hB' fun m h => ?_) hr hrom' hle hf
  simp only [paBlk]
  rw [hf .work2Sz (by decide) (by decide), hf .work2 (by decide) (by decide),
    hf .work3Sz (by decide) (by decide), hf .work3 (by decide) (by decide),
    hf .work4Sz (by decide) (by decide), hf .work4 (by decide) (by decide),
    hf .vmark1Sz (by decide) (by decide), hf .vmark1 (by decide) (by decide),
    hf .vmark2Sz (by decide) (by decide), hf .vmark2 (by decide) (by decide)]
  exact h

theorem pa_w2 (hn : n < 2 ^ 30) (hn0 : 0 < n) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hB : PB t n M L fr b (paBlk b W) s) (hr11 : s.regs.r11 = t.regs.rsi)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s' fr' b', PB t n M L fr' b' (paBlk b' W) s' →
      s'.regs.r11 = t.regs.rsi → RomInv sparseImage.romMem sparseBit 512 s' →
      (n : Int) ≤ b' .work2Sz → (∀ f, f ≠ .work2Sz → f ≠ .work2 → b' f = b f) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 50⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 35⟩, os, none⟩ := by
  have hc := bf_cap (by decide) (pa_bf hB.mem).2.1
  have hB0 : PB t n M L fr b (DynBlock 4 (b .work2Sz) (b .work2) ⋆
      (DynBlock 4 (b .work1Sz) (b .work1) ⋆ (HitsAt (b .work3Sz) (b .work3) ⋆
      (DynBlock16 4 (b .work4Sz) (b .work4) ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ W)))))) s :=
    pb_mem hB fun m h => by simp only [paBlk] at h; ecancel
  refine st_w2 hn hn0 hal hB0 hr11 hrom hc.1 hc.2 fun s' fr' b' hB' hr hrom' hle hf => ?_
  rw [pa_l49]
  refine hk s' fr' b' (pb_mem hB' fun m h => ?_) hr hrom' hle hf
  simp only [paBlk]
  rw [hf .work1Sz (by decide) (by decide), hf .work1 (by decide) (by decide),
    hf .work3Sz (by decide) (by decide), hf .work3 (by decide) (by decide),
    hf .work4Sz (by decide) (by decide), hf .work4 (by decide) (by decide),
    hf .vmark1Sz (by decide) (by decide), hf .vmark1 (by decide) (by decide),
    hf .vmark2Sz (by decide) (by decide), hf .vmark2 (by decide) (by decide)]
  ecancel

theorem pa_w3 (hn : n < 2 ^ 30) (hn0 : 0 < n) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hB : PB t n M L fr b (paBlk b W) s) (hr11 : s.regs.r11 = t.regs.rsi)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s' fr' b', PB t n M L fr' b' (paBlk b' W) s' →
      s'.regs.r11 = t.regs.rsi → RomInv sparseImage.romMem sparseBit 512 s' →
      (n : Int) ≤ b' .work3Sz → (∀ f, f ≠ .work3Sz → f ≠ .work3 → b' f = b f) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 65⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 50⟩, os, none⟩ := by
  have hc := bf_cap (by decide) (pa_bf hB.mem).2.2.1
  have hB0 : PB t n M L fr b (HitsAt (b .work3Sz) (b .work3) ⋆
      (DynBlock 4 (b .work1Sz) (b .work1) ⋆ (DynBlock 4 (b .work2Sz) (b .work2) ⋆
      (DynBlock16 4 (b .work4Sz) (b .work4) ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ W)))))) s :=
    pb_mem hB fun m h => by simp only [paBlk] at h; ecancel
  refine st_w3 hn hn0 hal hB0 hr11 hrom hc.1 hc.2 fun s' fr' b' hB' hr hrom' hle hf => ?_
  rw [pa_l64]
  refine hk s' fr' b' (pb_mem hB' fun m h => ?_) hr hrom' hle hf
  simp only [paBlk]
  rw [hf .work1Sz (by decide) (by decide), hf .work1 (by decide) (by decide),
    hf .work2Sz (by decide) (by decide), hf .work2 (by decide) (by decide),
    hf .work4Sz (by decide) (by decide), hf .work4 (by decide) (by decide),
    hf .vmark1Sz (by decide) (by decide), hf .vmark1 (by decide) (by decide),
    hf .vmark2Sz (by decide) (by decide), hf .vmark2 (by decide) (by decide)]
  ecancel

theorem pa_w4 (hn : n < 2 ^ 30) (hn0 : 0 < n) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hB : PB t n M L fr b (paBlk b W) s) (hr11 : s.regs.r11 = t.regs.rsi)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s' fr' b', PB t n M L fr' b' (paBlk b' W) s' →
      s'.regs.r11 = t.regs.rsi → RomInv sparseImage.romMem sparseBit 512 s' →
      (n : Int) ≤ b' .work4Sz → (∀ f, f ≠ .work4Sz → f ≠ .work4 → b' f = b f) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 79⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 65⟩, os, none⟩ := by
  have hc := bf_cap (by decide) (pa_bf hB.mem).2.2.2.1
  have hB0 : PB t n M L fr b (DynBlock16 4 (b .work4Sz) (b .work4) ⋆
      (DynBlock 4 (b .work1Sz) (b .work1) ⋆ (DynBlock 4 (b .work2Sz) (b .work2) ⋆
      (HitsAt (b .work3Sz) (b .work3) ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ W)))))) s :=
    pb_mem hB fun m h => by simp only [paBlk] at h; ecancel
  refine st_w4 hn hn0 hal hB0 hr11 hrom hc.1 hc.2 fun s' fr' b' hB' hr hrom' hle hf => ?_
  refine hk s' fr' b' (pb_mem hB' fun m h => ?_) hr hrom' hle hf
  simp only [paBlk]
  rw [hf .work1Sz (by decide) (by decide), hf .work1 (by decide) (by decide),
    hf .work2Sz (by decide) (by decide), hf .work2 (by decide) (by decide),
    hf .work3Sz (by decide) (by decide), hf .work3 (by decide) (by decide),
    hf .vmark1Sz (by decide) (by decide), hf .vmark1 (by decide) (by decide),
    hf .vmark2Sz (by decide) (by decide), hf .vmark2 (by decide) (by decide)]
  ecancel

theorem pa_m1 (hn : n < 2 ^ 30) (hn0 : 0 < n) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hB : PB t n M L fr b (paBlk b W) s) (hr11 : s.regs.r11 = t.regs.rsi)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s' fr' b', PB t n M L fr' b' (paBlk b' W) s' →
      s'.regs.r11 = t.regs.rsi → RomInv sparseImage.romMem sparseBit 512 s' →
      (n : Int) ≤ b' .vmark1Sz → (∀ f, f ≠ .vmark1Sz → f ≠ .vmark1 → b' f = b f) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 97⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 79⟩, os, none⟩ := by
  have hc := bf_cap (by decide) (pa_bf hB.mem).2.2.2.2.1
  have hB0 : PB t n M L fr b (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      (DynBlock 4 (b .work1Sz) (b .work1) ⋆ (DynBlock 4 (b .work2Sz) (b .work2) ⋆
      (HitsAt (b .work3Sz) (b .work3) ⋆ (DynBlock16 4 (b .work4Sz) (b .work4) ⋆
      (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ W)))))) s :=
    pb_mem hB fun m h => by simp only [paBlk] at h; ecancel
  refine st_m1 hn hn0 hal hB0 hr11 hrom hc.1 hc.2 fun s' fr' b' hB' hr hrom' hle hf => ?_
  refine hk s' fr' b' (pb_mem hB' fun m h => ?_) hr hrom' hle hf
  simp only [paBlk]
  rw [hf .work1Sz (by decide) (by decide), hf .work1 (by decide) (by decide),
    hf .work2Sz (by decide) (by decide), hf .work2 (by decide) (by decide),
    hf .work3Sz (by decide) (by decide), hf .work3 (by decide) (by decide),
    hf .work4Sz (by decide) (by decide), hf .work4 (by decide) (by decide),
    hf .vmark2Sz (by decide) (by decide), hf .vmark2 (by decide) (by decide)]
  ecancel

theorem pa_m2 (hn : n < 2 ^ 30) (hn0 : 0 < n) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hB : PB t n M L fr b (paBlk b W) s) (hr11 : s.regs.r11 = t.regs.rsi)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s' fr' b', PB t n M L fr' b' (paBlk b' W) s' →
      s'.regs.r11 = t.regs.rsi → RomInv sparseImage.romMem sparseBit 512 s' →
      (n : Int) ≤ b' .vmark2Sz → (∀ f, f ≠ .vmark2Sz → f ≠ .vmark2 → b' f = b f) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 116⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 97⟩, os, none⟩ := by
  have hc := bf_cap (by decide) (pa_bf hB.mem).2.2.2.2.2
  have hB0 : PB t n M L fr b (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
      (DynBlock 4 (b .work1Sz) (b .work1) ⋆ (DynBlock 4 (b .work2Sz) (b .work2) ⋆
      (HitsAt (b .work3Sz) (b .work3) ⋆ (DynBlock16 4 (b .work4Sz) (b .work4) ⋆
      (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆ W)))))) s :=
    pb_mem hB fun m h => by simp only [paBlk] at h; ecancel
  refine st_m2 hn hn0 hal hB0 hr11 hrom hc.1 hc.2 fun s' fr' b' hB' hr hrom' hle hf => ?_
  rw [pa_l115]
  refine hk s' fr' b' (pb_mem hB' fun m h => ?_) hr hrom' hle hf
  simp only [paBlk]
  rw [hf .work1Sz (by decide) (by decide), hf .work1 (by decide) (by decide),
    hf .work2Sz (by decide) (by decide), hf .work2 (by decide) (by decide),
    hf .work3Sz (by decide) (by decide), hf .work3 (by decide) (by decide),
    hf .work4Sz (by decide) (by decide), hf .work4 (by decide) (by decide),
    hf .vmark1Sz (by decide) (by decide), hf .vmark1 (by decide) (by decide)]
  ecancel

end Blocks

/-! ## The memory at 116 -/

theorem bf_le {k : Nat} {cap p : Int} (h : BF k cap p) : k * cap.toNat ≤ 2 ^ 64 := by
  obtain ⟨_, h2 | ⟨h2, h3⟩⟩ := h
  · rw [h2]; omega
  · omega

theorem bf_bound {k n : Nat} {cap p : Int} (h : BF k cap p) (hc : (n : Int) ≤ cap) (hn : 0 < n) :
    0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47 := by
  obtain ⟨_, h2 | h2⟩ := h
  · omega
  · exact h2

theorem pa_own728 (r : BitVec 64) :
    Owned 728 (r - 912#64) = Owned 696 (r - 912#64) ⋆ Owned 32 (r - 216#64) := by
  rw [show (728 : Nat) = 696 + 32 from rfl, Owned.split 696 32 _ (by omega),
    show r - 912#64 + BitVec.ofNat 64 696 = r - 216#64 by bv_omega]

/-- **The memory at 116** is the body's. -/
theorem pa_body {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (M : Nat)
    (pl pp : BitVec 64) (level : Nat) (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat)
    (numcells : Nat) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) (aw : Nat → BitVec 64)
    (fr : RSF → Int) (b : NausparseF → Int) (m : Mem 64)
    (hsb : SgBounds sg L n G.neighbors.size)
    (h : m =⋆ PM t.regs.rsp.toBitVec fr b (paBlk b (Owned 696 (t.regs.rsp.toBitVec - 912#64) ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (cell 8 (sg + 8) (ptr L.v) ⋆
        (cell 8 (sg + 24) (ptr L.d) ⋆ (cell 8 (sg + 32) (ptr L.e) ⋆
        (StackInt (t.regs.rsp.toBitVec + 32) n ⋆ (StackInt (t.regs.rsp.toBitVec + 24) M ⋆
          paZ t.regs.rsp.toBitVec pact pcode G sg L pl pp pnc pcnt lab ptn numcells M aw
            R))))))))) :
    ∃ (w1 w2 w3 w4 mk1 mk2 : Nat → Int) (st1 st2 : Int),
      MarksOk (mkP G sg L M pl pp level pnc pcnt pact pcode R ra t b)
        ⟨fr, arrInt lab, arrInt ptn, numcells, aw, w1, w2, w3, w4, mk1, mk2, st1, st2⟩ ∧
      m =⋆ Body (mkP G sg L M pl pp level pnc pcnt pact pcode R ra t b)
        ⟨fr, arrInt lab, arrInt ptn, numcells, aw, w1, w2, w3, w4, mk1, mk2, st1, st2⟩ := by
  have hbf := pa_bf h
  simp only [PM, paBlk, paZ] at h
  refine pa_foc (C := DynBlock 4 (b .work1Sz) (b .work1)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨-, -, h3⟩, h4⟩ := h1
  obtain ⟨w1, h3⟩ := (owned_iff_cells 4 _ _ (bf_le hbf.1) m1).1 h3
  have h : m =⋆ CellsAt 4 (BitVec.ofInt 64 (b .work1)) w1 (b .work1Sz).toNat ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pa_foc (C := DynBlock 4 (b .work2Sz) (b .work2)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨-, -, h3⟩, h4⟩ := h1
  obtain ⟨w2, h3⟩ := (owned_iff_cells 4 _ _ (bf_le hbf.2.1) m1).1 h3
  have h : m =⋆ CellsAt 4 (BitVec.ofInt 64 (b .work2)) w2 (b .work2Sz).toNat ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pa_foc (C := DynBlock16 4 (b .work4Sz) (b .work4)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨-, -, -, h3⟩, h4⟩ := h1
  obtain ⟨w4, h3⟩ := (owned_iff_cells 4 _ _ (bf_le hbf.2.2.2.1) m1).1 h3
  have h : m =⋆ CellsAt 4 (BitVec.ofInt 64 (b .work4)) w4 (b .work4Sz).toNat ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pa_foc (C := HitsAt (b .work3Sz) (b .work3)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨w3, hw3, -, -, h3⟩, h4⟩ := h1
  have h : m =⋆ CellsAt 4 (BitVec.ofInt 64 (b .work3)) w3 (b .work3Sz).toNat ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pa_foc (C := MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨st1, mk1, hs1a, hs1b, hmk1, -, -, h3⟩, h4⟩ := h1
  have h : m =⋆ (cell 2 vmark1ValA st1 ⋆
      CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk1 (b .vmark1Sz).toNat) ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pa_foc (C := MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨st2, mk2, hs2a, hs2b, hmk2, -, -, h3⟩, h4⟩ := h1
  have h : m =⋆ (cell 2 vmark2ValA st2 ⋆
      CellsAt 2 (BitVec.ofInt 64 (b .vmark2)) mk2 (b .vmark2Sz).toNat) ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pa_foc (C := Owned 696 (t.regs.rsp.toBitVec - 912#64) ⋆
    Owned 32 (t.regs.rsp.toBitVec - 216#64)) (by ecancel) fun h1 => ?_
  clear h
  rw [← pa_own728] at h1
  have h := h1
  clear h1
  refine pa_foc (C := cell 8 (sg + 8) (ptr L.v) ⋆ (cell 8 (sg + 24) (ptr L.d) ⋆
    (cell 8 (sg + 32) (ptr L.e) ⋆ paSgR sg L G))) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, h3, h4⟩ := h1
  have h : m =⋆ SgAt sg L G ⋆ _ := ⟨m1, m2, hu, hdj, by rw [pa_sgAt]; exact ⟨hsb, h3⟩, h4⟩
  clear h3 h4 hu hdj
  refine ⟨w1, w2, w3, w4, mk1, mk2, st1, st2, ⟨⟨hs1a, hs1b⟩, ⟨hs2a, hs2b⟩, hmk1, hmk2, hw3⟩, ?_⟩
  simp only [Body, items, sepList, mkP, sep_emp, StackArgs, RP.p1, RP.p2, RP.p3, RP.p4, RP.pm1,
    RP.pm2, RP.c1, RP.c2, RP.c3, RP.c4, RP.mc1, RP.mc2]
  rw [← Track4.Sp.Dispatch.Heap_eq]
  ecancel

/-! ## The prologue -/

/-- **The prologue** (directives 0-115, the free blocks 311-316 and 1239-1266). -/
theorem segPrologue : SegPrologue := by
  intro n G sg L M pl pp level pnc pcnt pact pcode lab ptn active numcells snSz sn R ra os t Q
    hpre hk
  obtain ⟨⟨hal, hdf, hmem⟩, hrdi, hrsi, hrdx, hrcx, hr8, -, hrom, hRP, -, hlab⟩ := hpre
  obtain ⟨hsb, b, aw, hb1, hb2, haw, hm⟩ := pa_entry G sg L M pl pp pnc pcnt pact pcode lab ptn
    active numcells snSz sn R ra _ _ hmem
  have hn : n < 2 ^ 30 := hRP.nlt
  have hn0 := hRP.n0
  refine pa_head hm hrdi hdf hrom (by omega) (by have := hRP.Mlt; omega)
    fun s0 fr0 hB0 hr0 hrsi0 hrom0 => ?_
  refine pa_w1 hn hn0 hal hB0 hr0 hrsi0 hrom0 fun s1 fr1 b1 hB1 hr1 hrom1 hle1 hf1 => ?_
  refine pa_w2 hn hn0 hal hB1 hr1 hrom1 fun s2 fr2 b2 hB2 hr2 hrom2 hle2 hf2 => ?_
  refine pa_w3 hn hn0 hal hB2 hr2 hrom2 fun s3 fr3 b3 hB3 hr3 hrom3 hle3 hf3 => ?_
  refine pa_w4 hn hn0 hal hB3 hr3 hrom3 fun s4 fr4 b4 hB4 hr4 hrom4 hle4 hf4 => ?_
  refine pa_m1 hn hn0 hal hB4 hr4 hrom4 fun s5 fr5 b5 hB5 hr5 hrom5 hle5 hf5 => ?_
  refine pa_m2 hn hn0 hal hB5 hr5 hrom5 fun s6 fr6 b6 hB6 hr6 hrom6 hle6 hf6 => ?_
  have c1 : (n : Int) ≤ b6 .work1Sz := by
    rw [hf6 _ (by decide) (by decide), hf5 _ (by decide) (by decide),
      hf4 _ (by decide) (by decide), hf3 _ (by decide) (by decide),
      hf2 _ (by decide) (by decide)]; exact hle1
  have c2 : (n : Int) ≤ b6 .work2Sz := by
    rw [hf6 _ (by decide) (by decide), hf5 _ (by decide) (by decide),
      hf4 _ (by decide) (by decide), hf3 _ (by decide) (by decide)]; exact hle2
  have c3 : (n : Int) ≤ b6 .work3Sz := by
    rw [hf6 _ (by decide) (by decide), hf5 _ (by decide) (by decide),
      hf4 _ (by decide) (by decide)]; exact hle3
  have c4 : (n : Int) ≤ b6 .work4Sz := by
    rw [hf6 _ (by decide) (by decide), hf5 _ (by decide) (by decide)]; exact hle4
  have c5 : (n : Int) ≤ b6 .vmark1Sz := by
    rw [hf6 _ (by decide) (by decide)]; exact hle5
  have hs1 : b6 .snworkSz = snSz := by
    rw [hf6 _ (by decide) (by decide), hf5 _ (by decide) (by decide),
      hf4 _ (by decide) (by decide), hf3 _ (by decide) (by decide),
      hf2 _ (by decide) (by decide), hf1 _ (by decide) (by decide)]; exact hb1
  have hs2 : b6 .snwork = sn := by
    rw [hf6 _ (by decide) (by decide), hf5 _ (by decide) (by decide),
      hf4 _ (by decide) (by decide), hf3 _ (by decide) (by decide),
      hf2 _ (by decide) (by decide), hf1 _ (by decide) (by decide)]; exact hb2
  have hbf := pa_bf hB6.mem
  have e1 := bf_bound hbf.1 c1 hn0
  have e2 := bf_bound hbf.2.1 c2 hn0
  have e3 := bf_bound hbf.2.2.1 c3 hn0
  have e4 := bf_bound hbf.2.2.2.1 c4 hn0
  have e5 := bf_bound hbf.2.2.2.2.1 c5 hn0
  have e6 := bf_bound hbf.2.2.2.2.2 hle6 hn0
  have e7 : 16 ≤ b6 .work4 := (pa_w4lo hB6.mem).resolve_left (by omega)
  obtain ⟨w1, w2, w3, w4, mk1, mk2, st1, st2, hmk, hbody⟩ := pa_body G sg L M pl pp level pnc
    pcnt pact pcode lab ptn numcells R ra t aw fr6 b6 s6.dmem hsb hB6.mem
  obtain ⟨hsv, hv, hd, h60, he⟩ := hB6.fc
  obtain ⟨g12, g14, g15, gbp, gbx⟩ := hB6.regs
  refine hk b6 ⟨fr6, arrInt lab, arrInt ptn, numcells, aw, w1, w2, w3, w4, mk1, mk2, st1, st2⟩
    s6 hs1 hs2 ⟨rfl, ⟨hRP.n0, hRP.nlt, hRP.nM, hRP.M0, hRP.Mlt⟩, hRP.levlt, hal,
      by show n ≤ (b6 .work1Sz).toNat; omega, by show n ≤ (b6 .work2Sz).toNat; omega,
      by show n ≤ (b6 .work3Sz).toNat; omega, by show n ≤ (b6 .work4Sz).toNat; omega,
      by show n ≤ (b6 .vmark1Sz).toNat; omega, by show n ≤ (b6 .vmark2Sz).toNat; omega,
      e1, e2, e3, e4, e5, e6, ?_, e7, hlab⟩
    ⟨⟨⟨hB6.rsp, hB6.df, hrom6⟩, ⟨hsv, hv, hd, by rw [h60, hr8]; rfl, he⟩, hbody⟩,
      ⟨by rw [g12]; exact hrdi, by rw [hr6]; exact hrsi, by rw [g14]; exact hrdx,
        g15.trans hrcx, gbp, gbx⟩,
      fun _ _ => rfl, fun _ _ => rfl, rfl, haw, hmk⟩
  intro f h1 h2
  show b6 f < 2 ^ 62 ∧ 0 ≤ b6 f
  have k1 := bf_cap (by decide) hbf.1
  have k2 := bf_cap (by decide) hbf.2.1
  have k3 := bf_cap (by decide) hbf.2.2.1
  have k4 := bf_cap (by decide) hbf.2.2.2.1
  have k5 := bf_cap (by decide) hbf.2.2.2.2.1
  have k6 := bf_cap (by decide) hbf.2.2.2.2.2
  cases f <;> first | exact absurd rfl h1 | exact absurd rfl h2 | (constructor <;> omega)

end Track4.Sp.Fn.RefineSg
