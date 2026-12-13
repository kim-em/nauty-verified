import Track4.Sp.Fn.TargetcellSg.AllocFrame

/-!
# `targetcell_sg`: the spills and `work1`'s size test (chunk 52 indices 53–65)

`L4096a0`: `rax = g->v` (0x10), `rbp = n` (sign-extended `ebx`), `g->d` (0x18), `g->e` (0x20);
`work1_sz` vs `n`: large enough (`jbe L4096ff`, index 75), empty (fall through to `L4096d3`,
index 66), or nonempty (`jne L409a0d`, index 305, the `free` path).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (DynBlock16 TArgsS SgAt SgLoc SgBounds NausparseAt HeapS targetcellSgD NausparseF
  nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)
open Track4.Targetcell (sep_at_eq' setW setW_length window_setW_self window_setW_ne)

/-- `SnOpen` without `work1`'s block. -/
def Sn1 (b : NausparseF → Int) : Mem 64 → Prop :=
  nausparseR.At b ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
    (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
      (DynBlock 4 (b .work2Sz) (b .work2) ⋆ (HitsAt (b .work3Sz) (b .work3) ⋆
        DynBlock16 4 (b .work4Sz) (b .work4)))))

theorem sn_1 (b : NausparseF → Int) : SnOpen b = DynBlock 4 (b .work1Sz) (b .work1) ⋆ Sn1 b := by
  unfold SnOpen Sn1; ac_rfl

/-- The graph's struct and arrays without the three pointers `v`, `d`, `e`. -/
def SgP {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  cell 8 sg (G.neighbors.size : Int) ⋆ (cell 4 (sg + 16) n ⋆ (Owned 4 (sg + 20) ⋆
    (cell 8 (sg + 40) 0 ⋆ (Owned 32 (sg + 48) ⋆
      (CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆
      (CellsAt 4 L.d (fun i => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)) n ⋆
      CellsAt 4 L.e (fun j => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int))
        G.neighbors.size))))))

/-- `SgAt`'s memory part. -/
def SgCx {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  let g := Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G
  cell 8 sg (G.neighbors.size : Int) ⋆ cell 8 (sg + 8) (ptr L.v) ⋆ cell 4 (sg + 16) n ⋆
      Owned 4 (sg + 20) ⋆ cell 8 (sg + 24) (ptr L.d) ⋆ cell 8 (sg + 32) (ptr L.e) ⋆
      cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48) ⋆
      CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆
      CellsAt 4 L.d (fun i => (g.degree i : Int)) n ⋆
      CellsAt 4 L.e (fun j => (g.neighbor j : Int)) G.neighbors.size

theorem sgAt_openX {n : Nat} {sg : BitVec 64} {L : SgLoc} {G : Hex.SparseGraph n}
    {X : Mem 64 → Prop} {m : Mem 64} (h : (SgAt sg L G ⋆ X) m) :
    SgBounds sg L n G.neighbors.size ∧ (SgCx sg L G ⋆ X) m := by
  obtain ⟨a, b, hu, hd, ⟨hb, ha⟩, hx⟩ := h
  exact ⟨hb, a, b, hu, hd, ha, hx⟩

theorem sgC_ptrs {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) :
    SgCx sg L G = cell 8 (sg + 8) (ptr L.v) ⋆ (cell 8 (sg + 24) (ptr L.d) ⋆
      (cell 8 (sg + 32) (ptr L.e) ⋆ SgP sg L G)) := by
  unfold SgCx SgP; ac_rfl

theorem sgC_ptrs2 {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) :
    SgCx sg L G = cell 8 (sg + 24) (ptr L.d) ⋆ (cell 8 (sg + 8) (ptr L.v) ⋆
      (cell 8 (sg + 32) (ptr L.e) ⋆ SgP sg L G)) := by
  unfold SgCx SgP; ac_rfl

theorem sgC_ptrs3 {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) :
    SgCx sg L G = cell 8 (sg + 32) (ptr L.e) ⋆ (cell 8 (sg + 8) (ptr L.v) ⋆
      (cell 8 (sg + 24) (ptr L.d) ⋆ SgP sg L G)) := by
  unfold SgCx SgP; ac_rfl

theorem head_of {m : Mem 64} {A B X : Mem 64 → Prop} (h : m =⋆ (A ⋆ B) ⋆ X) :
    m =⋆ A ⋆ (B ⋆ X) := by rwa [sep_assoc] at h

/-- The graph's three pointers, for the spills. -/
theorem sg_ptrs {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {Gs F : Mem 64 → Prop}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs F)) :
    (∃ F', m =⋆ cell 8 (sg + 8) (ptr L.v) ⋆ F') ∧ (∃ F', m =⋆ cell 8 (sg + 24) (ptr L.d) ⋆ F') ∧
      (∃ F', m =⋆ cell 8 (sg + 32) (ptr L.e) ⋆ F') := by
  have e : TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs F) =
      SgAt sg L G ⋆ TFr r bs vs ra (ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆
        (ArgInt (r + 24) n ⋆ (PartAt lab ptn n level labv ptnv ⋆ (Gs ⋆ F))))) := by
    unfold TFr XArgsS; ac_rfl
  rw [e] at h
  obtain ⟨-, h⟩ := sgAt_openX h
  refine ⟨?_, ?_, ?_⟩
  · rw [sgC_ptrs] at h; exact ⟨_, head_of h⟩
  · rw [sgC_ptrs2] at h; exact ⟨_, head_of h⟩
  · rw [sgC_ptrs3] at h; exact ⟨_, head_of h⟩

theorem tc_ripS (A d : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 A.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 d.toInt) =
      (A + d).toBitVec := by
  simp

theorem sext_nS {x : UInt64} {n : Nat} (h : x.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 x.toNat) = BitVec.ofNat 64 n := by
  rw [ofNat32_toNat', h, Track4.Fn.signExtend_ofNat32 hn]

theorem loc_st {m m' : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} {x : BitVec 64} {k : Nat} {v : Int} (hd : m.storeInt x k v = m')
    (h : m =⋆ TFr r bs vs ra A) (hbl : bs.length = 72) {o : Nat} (hok : o + k ≤ 72)
    (hx : x = r - 120 + BitVec.ofNat 64 o) :
    m' =⋆ TFr r (setW bs o (Int.toBytes k v)) vs ra A := by
  subst hd; exact loc_store h hbl hok hx v

theorem ofBytes_ptr (p : BitVec 64) : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr p))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem locOk_spill {bs : List UInt8} (hbl : bs.length = 72) (L : SgLoc) :
    LocOk (setW (setW (setW bs 16 (Int.toBytes 8 L.v.toInt)) 24 (Int.toBytes 8 L.d.toInt)) 32
      (Int.toBytes 8 L.e.toInt)) L := by
  have l8 : ∀ x : Int, (Int.toBytes 8 x).length = 8 := fun x => Int.toBytes_length _ _
  have h1 : (setW bs 16 (Int.toBytes 8 L.v.toInt)).length = 72 := by
    rw [setW_length (by rw [l8]; omega)]; exact hbl
  have h2 : (setW (setW bs 16 (Int.toBytes 8 L.v.toInt)) 24 (Int.toBytes 8 L.d.toInt)).length = 72 := by
    rw [setW_length (by rw [l8, h1]; omega)]; exact h1
  refine ⟨?_, ?_, ?_⟩
  · rw [window_setW_ne (by rw [l8, h2]; omega) (by rw [l8]; omega),
      window_setW_ne (by rw [l8, h1]; omega) (by rw [l8]; omega)]
    have := window_setW_self (bs := bs) (o := 16) (xs := Int.toBytes 8 L.v.toInt) (by rw [l8]; omega)
    rwa [l8] at this
  · rw [window_setW_ne (by rw [l8, h2]; omega) (by rw [l8]; omega)]
    have := window_setW_self (bs := setW bs 16 (Int.toBytes 8 L.v.toInt)) (o := 24)
      (xs := Int.toBytes 8 L.d.toInt) (by rw [l8, h1]; omega)
    rwa [l8] at this
  · have := window_setW_self (bs := setW (setW bs 16 (Int.toBytes 8 L.v.toInt)) 24
      (Int.toBytes 8 L.d.toInt)) (o := 32) (xs := Int.toBytes 8 L.e.toInt) (by rw [l8, h2]; omega)
    rwa [l8] at this

section
attribute [local instance] chunk052_layout

/-- The outcomes of `work1`'s size test. -/
def QW1 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int) (st : MachineState) :
    Prop :=
  ∃ bs : List UInt8,
  (st.pc = A 75 ∧ XS t ra G sg L lab ptn labv ptnv level hint M (SnOpen b) R bs vs st.data ∧
    (n : Int) ≤ b .work1Sz) ∨
  (st.pc = A 66 ∧ XS t ra G sg L lab ptn labv ptnv level hint M (Sn1 b) R bs vs st.data) ∨
  (st.pc = A 305 ∧ XS t ra G sg L lab ptn labv ptnv level hint M (Sn1 b) R bs vs st.data)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem p53 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120)
    (hdf : s.df = false) (hbl : bs.length = 72) (hsl : NautyState.SavedOk t vs)
    (hmem : s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra
      (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M (SnOpen b) (HeapS ⋆ R)))
    (hrdi : s.regs.rdi.toBitVec = sg) (hr13 : s.regs.r13.toBitVec = lab)
    (hr12 : s.regs.r12.toBitVec = ptn)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hn : n < 2 ^ 30) :
    Eventually (step1 chunk052.toExecutable)
      (QW1 t ra G sg L lab ptn labv ptnv level hint M R b vs) ⟨s, A 53⟩ := by
  obtain ⟨⟨Fv, hv⟩, ⟨Fd, hd⟩, ⟨Fe, he⟩⟩ := sg_ptrs hmem
  unfold cell at hv hd he
  obtain ⟨F16, h16⟩ := loc_load hmem hbl (o := 16) (k := 8) (by omega)
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hv ?_
    kaddr; rw [hrdi, show (8 : Int64).toInt = 8 by decide]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h16 ?_
    kaddr; rw [hrsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
  case h_len => tactic => simp [window, hbl]
  kstep 0
  tactic =>
  simp only [ofBytes_ptr]
  generalize hd1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := loc_st hd1 hmem hbl (o := 16) (by omega)
    (by kaddr; rw [hrsp, show (16 : Int64).toInt = 16 by decide]; bv_omega)
  clear hd1
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm1
  have hbl1 : (setW bs 16 (Int.toBytes 8 L.v.toInt)).length = 72 := by
    rw [setW_length (by rw [Int.toBytes_length]; omega)]; exact hbl
  obtain ⟨F24, h24⟩ := loc_load hm1 hbl1 (o := 24) (k := 8) (by omega)
  obtain ⟨-, ⟨Fd', hd'⟩, -⟩ := sg_ptrs hm1
  unfold cell at hd'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hd' ?_
    kaddr; rw [hrdi, show (24 : Int64).toInt = 24 by decide]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h24 ?_
    kaddr; rw [hrsp, show (24 : Int64).toInt = 24 by decide]; bv_omega
  case h_len => tactic => simp [window, hbl1]
  kstep 0
  tactic =>
  simp only [ofBytes_ptr]
  generalize hd2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := loc_st hd2 hm1 hbl1 (o := 24) (by omega)
    (by kaddr; rw [hrsp, show (24 : Int64).toInt = 24 by decide]; bv_omega)
  clear hd2
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm2
  have hbl2 : (setW (setW bs 16 (Int.toBytes 8 L.v.toInt)) 24 (Int.toBytes 8 L.d.toInt)).length
      = 72 := by
    rw [setW_length (by rw [Int.toBytes_length, hbl1]; omega)]; exact hbl1
  obtain ⟨F32, h32⟩ := loc_load hm2 hbl2 (o := 32) (k := 8) (by omega)
  obtain ⟨-, -, ⟨Fe', he'⟩⟩ := sg_ptrs hm2
  unfold cell at he'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' he' ?_
    kaddr; rw [hrdi, show (32 : Int64).toInt = 32 by decide]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h32 ?_
    kaddr; rw [hrsp, show (32 : Int64).toInt = 32 by decide]; bv_omega
  case h_len => tactic => simp [window, hbl2]
  kstep 0
  tactic =>
  simp only [ofBytes_ptr]
  generalize hd3 : Mem.storeInt dm2 _ 8 _ = dm3
  have hm3 := loc_st hd3 hm2 hbl2 (o := 32) (by omega)
    (by kaddr; rw [hrsp, show (32 : Int64).toInt = 32 by decide]; bv_omega)
  clear hd3
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm3
  have hlo := locOk_spill hbl L
  have hbl3 := (show (setW (setW (setW bs 16 (Int.toBytes 8 L.v.toInt)) 24
      (Int.toBytes 8 L.d.toInt)) 32 (Int.toBytes 8 L.e.toInt)).length = 72 by
    rw [setW_length (by rw [Int.toBytes_length, hbl2]; omega)]; exact hbl2)
  generalize setW (setW (setW bs 16 (Int.toBytes 8 L.v.toInt)) 24
      (Int.toBytes 8 L.d.toInt)) 32 (Int.toBytes 8 L.e.toInt) = bs3 at hm3 hlo hbl3
  rw [sext_nS hrbx (by omega)]
  have hmS := hm3
  rw [sn_1] at hmS
  obtain ⟨hc0, hc1⟩ := dyn_factsS hmS (by omega)
  have hmF := hm3
  unfold SnOpen at hmF
  rw [frame_sn] at hmF
  have hl := nausparseR.load hmF .work1Sz
  rw [show nausparseR.width .work1Sz = 8 from rfl] at hl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_ripS]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl]
  have hcap : BitVec.ofInt 64 (b .work1Sz) = BitVec.ofNat 64 (b .work1Sz).toNat := by
    rw [← Int.toNat_of_nonneg hc0, BitVec.ofInt_natCast, Int.toNat_natCast]
  rw [hcap]
  generalize hcw : (b .work1Sz).toNat = cw at hcap
  have hcw' : (cw : Int) = b .work1Sz := by rw [← hcw, Int.toNat_of_nonneg hc0]
  have hcwl : cw ≤ 2 ^ 47 := by omega
  sym => kstep 1; tactic =>
  rename_i vs1 _
  have hv : vs1 = BitVec.ofNat 64 n - BitVec.ofNat 64 cw := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  clear_value vs1; subst hv
  sym => kstep 1; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [jbe_cond _ cw (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hX : ∀ Gs, (dm3 =⋆ TFr t.regs.rsp.toBitVec bs3 vs ra (XArgsS t.regs.rsp.toBitVec G sg L
      lab ptn labv ptnv level hint M Gs (HeapS ⋆ R))) → ∀ st : MachineData,
      st.regs.rsp = s.regs.rsp → st.df = s.df → st.dmem = dm3 → st.regs.r13 = s.regs.r13 →
      st.regs.r12 = s.regs.r12 → st.regs.rdx = s.regs.rdx → st.regs.rbx = s.regs.rbx →
      st.regs.rbp.toBitVec = BitVec.ofNat 64 n →
      XS t ra G sg L lab ptn labv ptnv level hint M Gs R bs3 vs st :=
    fun Gs hG st e1 e2 e3 e4 e5 e6 e7 e8 =>
      ⟨e1 ▸ hrsp, e2 ▸ hdf, hbl3, hsl, e3 ▸ hG, hlo, e4 ▸ hr13, e5 ▸ hr12, e6 ▸ hrdx, e7 ▸ hrbx, e8⟩
  by_cases hle : n ≤ cw
  · simp only [hle, decide_true, ite_True'']
    sym => kstep 0; tactic =>
    exact .done _ ⟨bs3, .inl ⟨rfl, hX _ hm3 _ rfl rfl rfl rfl rfl rfl rfl rfl, by omega⟩⟩
  · simp only [hle, decide_false, Bool.false_eq_true, ite_False'']
    sym => kstep 0; tactic =>
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 64 cw := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.and_self]
    clear_value vt; subst hvt
    have hz : (BitVec.ofNat 64 cw == BitVec.zero 64) = decide (cw = 0) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, BitVec.zero_eq]
      constructor <;> intro e <;> bv_omega
    simp only [hz]
    by_cases hc : cw = 0
    · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_False'']
      sym => kstep 0; tactic =>
      exact .done _ ⟨bs3, .inr (.inl ⟨rfl, hX _ (absorb_s hmS) _ rfl rfl rfl rfl rfl rfl rfl rfl⟩)⟩
    · simp only [hc, decide_false, Bool.not_false, ite_True'']
      sym => kstep 0; tactic =>
      exact .done _ ⟨bs3, .inr (.inr ⟨rfl, hX _ (absorb_s hmS) _ rfl rfl rfl rfl rfl rfl rfl rfl⟩)⟩

end

end Track4.Sp.Fn.TargetcellSg
