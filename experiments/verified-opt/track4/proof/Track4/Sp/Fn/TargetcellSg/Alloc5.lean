import Track4.Sp.Fn.TargetcellSg.Alloc2

/-!
# `targetcell_sg`: `work4`'s allocation (chunk 52 indices 105–108, 280–304)

`DYNALLOC1` on `work4`, out of line: the size test (index 105, `ja L4099b0`), `test`/`jne` at
index 280, the `free` path (index 299, back to index 283) and the `nauty_zalloc(4 n)` path
(index 283, back at index 288; `p > 0`, so `jne L409791` at index 291 is taken and the
`alloc_error` call at index 292 is not reached).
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

/-- `SnOpen` without `work4`'s block and the fields. -/
def Sn4T (b : NausparseF → Int) : Mem 64 → Prop :=
  MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
    (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
      (DynBlock 4 (b .work1Sz) (b .work1) ⋆ (DynBlock 4 (b .work2Sz) (b .work2) ⋆
        HitsAt (b .work3Sz) (b .work3))))

theorem sn_4 (b : NausparseF → Int) :
    SnOpen b = DynBlock16 4 (b .work4Sz) (b .work4) ⋆ (nausparseR.At b ⋆ Sn4T b) := by
  unfold SnOpen Sn4T; ac_rfl

theorem sn4t_set (b : NausparseF → Int) (f : NausparseF) (v : Int)
    (hf : f = .work4Sz ∨ f = .work4) : Sn4T (setF b f v) = Sn4T b := by
  rcases hf with rfl | rfl <;> rfl

/-- `work4`'s new block in the statics. -/
theorem w4_mem {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {F : Mem 64 → Prop} {b : NausparseF → Int} {p c : Nat}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) c ⋆
        (nausparseR.At (setF (setF b .work4Sz c) .work4 p) ⋆ Sn4T b)) F))
    (hp : p + 4 * c ≤ 2 ^ 47) (hp16 : 16 ≤ p) :
    m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (SnOpen (setF (setF b .work4Sz c) .work4 p)) F) := by
  rw [sn_4, sn4t_set _ _ _ (.inr rfl), sn4t_set _ _ _ (.inl rfl), setF_self,
    setF_ne _ _ (by decide : NausparseF.work4Sz ≠ .work4), setF_self]
  exact xs_mono (fun m0 ⟨m1, m2, hu, hd, h1, h2⟩ => ⟨m1, m2, hu, hd,
    DynBlock16.intro (.inr (by omega)) (dyn_of_cellsS h1 hp), h2⟩) h

theorem ja_cond4 (x : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) :
    (!(x - BitVec.ofNat 64 k).unsigned != x.unsigned - (BitVec.ofNat 64 k).unsigned &&
      !x - BitVec.ofNat 64 k == BitVec.zero 64) = decide (k < x.toNat) := by
  rw [← Bool.not_or, jbe_cond x k hk]
  by_cases h : x.toNat ≤ k <;> simp [h] <;> omega

section
attribute [local instance] chunk052_layout

theorem tgt302 : A 303 + (-31639 : Int64) = sparseFree := by rw [free_eqS]; decide
theorem tgt287 : A 288 + (-31069 : Int64) = sparseNautyZalloc := by rw [zalloc_eqS]; decide

/-- The outcomes of `work4`'s size test. -/
def QW4 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
    (st : MachineState) : Prop :=
  (st.pc = A 109 ∧ XS t ra G sg L lab ptn labv ptnv level hint M (SnOpen b) R bs vs st.data ∧
    (n : Int) ≤ b .work4Sz) ∨
  (st.pc = A 283 ∧ XS t ra G sg L lab ptn labv ptnv level hint M (nausparseR.At b ⋆ Sn4T b) R bs vs
    st.data) ∨
  (st.pc = A 299 ∧ XS t ra G sg L lab ptn labv ptnv level hint M (nausparseR.At b ⋆ Sn4T b) R bs vs
    st.data)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 105: `work4_sz` vs `n` (`ja L4099b0`), then index 280: `test`, `jne L4099f7`. -/
theorem p105 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (hx : XS t ra G sg L lab ptn labv ptnv level hint M (SnOpen b) R bs vs s)
    (hn : n < 2 ^ 30) :
    Eventually (step1 chunk052.toExecutable)
      (QW4 t ra G sg L lab ptn labv ptnv level hint M R b bs vs) ⟨s, A 105⟩ := by
  have hmS := hx.mem
  rw [sn_4] at hmS
  obtain ⟨hc0, hc1⟩ := dyn16_factsS hmS (by omega)
  have hmF := hx.mem
  unfold SnOpen at hmF
  rw [frame_sn] at hmF
  have hl := nausparseR.load hmF .work4Sz
  rw [show nausparseR.width .work4Sz = 8 from rfl] at hl
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_ripS]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl]
  have hcap : BitVec.ofInt 64 (b .work4Sz) = BitVec.ofNat 64 (b .work4Sz).toNat := by
    rw [← Int.toNat_of_nonneg hc0, BitVec.ofInt_natCast, Int.toNat_natCast]
  rw [hcap]
  generalize hcw : (b .work4Sz).toNat = cw at hcap
  have hcw' : (cw : Int) = b .work4Sz := by rw [← hcw, Int.toNat_of_nonneg hc0]
  have hcwl : cw ≤ 2 ^ 47 := by omega
  sym => kstep 1; tactic =>
  rename_i vs1 _
  have hv : vs1 = BitVec.ofNat 64 n - BitVec.ofNat 64 cw := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hx.rbp]
  clear_value vs1; subst hv
  sym => kstep 1; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hx.rbp]
  rw [ja_cond4 _ cw (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hX : ∀ Gs, (s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra (XArgsS t.regs.rsp.toBitVec G sg L
      lab ptn labv ptnv level hint M Gs (HeapS ⋆ R))) → ∀ st : MachineData,
      st.regs.rsp = s.regs.rsp → st.df = s.df → st.dmem = s.dmem → st.regs.r13 = s.regs.r13 →
      st.regs.r12 = s.regs.r12 → st.regs.rdx = s.regs.rdx → st.regs.rbx = s.regs.rbx →
      st.regs.rbp = s.regs.rbp →
      XS t ra G sg L lab ptn labv ptnv level hint M Gs R bs vs st :=
    fun Gs hG st e1 e2 e3 e4 e5 e6 e7 e8 =>
      ⟨e1 ▸ hx.rsp, e2 ▸ hx.df, hx.bsLen, hx.saved, e3 ▸ hG, hx.loc, e4 ▸ hx.r13, e5 ▸ hx.r12,
        e6 ▸ hx.rdx, e7 ▸ hx.rbx, e8 ▸ hx.rbp⟩
  by_cases hle : n ≤ cw
  · simp only [show ¬ cw < n by omega, decide_false, Bool.false_eq_true, ite_False'']
    sym => kstep 0; tactic =>
    exact .done _ (.inl ⟨rfl, hX _ hx.mem _ rfl rfl rfl rfl rfl rfl rfl rfl, by omega⟩)
  · simp only [show cw < n by omega, decide_true, ite_True'']
    sym => kstep 0; tactic =>
    sym => kstep 1; tactic =>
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
      exact .done _ (.inr (.inl ⟨rfl, hX _ (absorb_s hmS) _ rfl rfl rfl rfl rfl rfl rfl rfl⟩))
    · simp only [hc, decide_false, Bool.not_false, ite_True'']
      sym => kstep 0; tactic =>
      exact .done _ (.inr (.inr ⟨rfl, hX _ (absorb_s hmS) _ rfl rfl rfl rfl rfl rfl rfl rfl⟩))

theorem p299 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (hx : XS t ra G sg L lab ptn labv ptnv level hint M (nausparseR.At b ⋆ Sn4T b) R bs vs s)
    (hlv : level < 2 ^ 31) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = sparseFree ∧
      CallSt t ra G sg L lab ptn labv ptnv level hint M (nausparseR.At b ⋆ Sn4T b) R
        (setW bs 8 (Int.toBytes 4 (level : Int))) vs (A 303) st.data)
      ⟨s, A 299⟩ := by
  have hmF := hx.mem
  rw [frame_sn] at hmF
  have hl := nausparseR.load hmF .work4
  rw [show nausparseR.width .work4 = 8 from rfl] at hl
  obtain ⟨F8, h8⟩ := loc_load hx.mem hx.bsLen (o := 8) (k := 4) (by omega)
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_ripS]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h8 ?_
    kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => tactic => simp [window, hx.bsLen]
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 := loc_st hd1 hx.mem hx.bsLen (o := 8) (by omega)
    (by kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega)
  clear hd1
  rw [lev_bytes hx.rdx hlv] at hm1
  rw [tfr_call] at hm1
  obtain ⟨b8, hb8, hm5⟩ := Owned.elim hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hm5 ?_
    simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
  case h_len => exact hb8
  kstep 0
  tactic =>
  rename_i rsp'
  have hrsp' : rsp' = t.regs.rsp.toBitVec - 128 := by
    simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
  clear_value rsp'; subst hrsp'
  have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩ (A 303).toBitVec.toInt
  refine .done _ ⟨tgt302, ⟨rfl, hx.df, setW8_len hx.bsLen _, hx.saved, hm6,
    hx.loc.set8 hx.bsLen _, lev_window hx.bsLen level, hx.r13, hx.r12, hx.rbx, hx.rbp⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `free(work4)` (index 303): `edx` from offset 8, `jmp` to index 283. -/
theorem p303 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (Gs R : Mem 64 → Prop) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (hy : YS t ra G sg L lab ptn labv ptnv level hint M Gs R bs vs s)
    (hlv : level < 2 ^ 31) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = A 283 ∧
      XS t ra G sg L lab ptn labv ptnv level hint M Gs R bs vs st.data)
      ⟨s, A 303⟩ := by
  obtain ⟨F8, h8⟩ := loc_load hy.mem hy.bsLen (o := 8) (k := 4) (by omega)
  rw [hy.lev] at h8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h8 ?_
    kaddr; rw [hy.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ⟨hy.rsp, hy.df, hy.bsLen, hy.saved, hy.mem, hy.loc, hy.r13, hy.r12,
    lev_rdx hlv, hy.rbx, hy.rbp⟩⟩

theorem p283 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (hx : XS t ra G sg L lab ptn labv ptnv level hint M (nausparseR.At b ⋆ Sn4T b) R bs vs s)
    (hlv : level < 2 ^ 31) (hn : n < 2 ^ 30) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      CallSt t ra G sg L lab ptn labv ptnv level hint M (nausparseR.At (setF b .work4Sz n) ⋆ Sn4T b) R
        (setW bs 8 (Int.toBytes 4 (level : Int))) vs (A 288) st.data ∧
      st.data.regs.rdi.toNat = 4 * n)
      ⟨s, A 283⟩ := by
  obtain ⟨F8, h8⟩ := loc_load hx.mem hx.bsLen (o := 8) (k := 4) (by omega)
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq' h8 ?_
    kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => tactic => simp [window, hx.bsLen]
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 := loc_st hd1 hx.mem hx.bsLen (o := 8) (by omega)
    (by kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega)
  clear hd1
  rw [lev_bytes hx.rdx hlv] at hm1
  have hmF := hm1
  rw [frame_sn] at hmF
  have hl := nausparseR.load hmF .work4Sz
  rw [show nausparseR.width .work4Sz = 8 from rfl] at hl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_ripS]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := sn_store .work4Sz hd2 hm1 (by simp only [address_size, tc_ripS]; decide)
  clear hd2
  rw [hx.rbp, toInt64N (by omega)] at hm2
  rw [tfr_call] at hm2
  obtain ⟨b8, hb8, hm5⟩ := Owned.elim hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hm5 ?_
    simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
  case h_len => exact hb8
  kstep 0
  tactic =>
  rename_i rsp'
  have hrsp' : rsp' = t.regs.rsp.toBitVec - 128 := by
    simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
  clear_value rsp'; subst hrsp'
  have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩ (A 288).toBitVec.toInt
  refine .done _ ⟨tgt287, ⟨rfl, hx.df, setW8_len hx.bsLen _, hx.saved, hm6,
    hx.loc.set8 hx.bsLen _, lev_window hx.bsLen level, hx.r13, hx.r12, hx.rbx, hx.rbp⟩, ?_⟩
  have hr : s.regs.rbp.toNat = n := by
    rw [show s.regs.rbp.toNat = s.regs.rbp.toBitVec.toNat from rfl, hx.rbp, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  simp only [address_size, hr, toInt64N (show n < 2 ^ 63 by omega)]
  rw [show ((n : Int) * ((4 : Nat) : Int)) = ((4 * n : Nat) : Int) by push_cast; omega]
  simp only [BitVec.ofInt_natCast]
  show (BitVec.setWidth 64 (BitVec.ofInt 64 0 + BitVec.ofNat 64 (4 * n) +
    BitVec.ofInt 64 (Int64.toInt 0))).toNat = 4 * n
  rw [show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl]
  simp only [BitVec.setWidth_eq, BitVec.add_zero, BitVec.zero_add, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `nauty_zalloc` (index 71): `edx` restored, `work1 = p`; `p > 0`, so
`je L4099e1` (`alloc_error`, index 74) is not taken. -/
theorem p288 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (p : Nat)
    (hy : YS t ra G sg L lab ptn labv ptnv level hint M
      (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ (nausparseR.At (setF b .work4Sz n) ⋆ Sn4T b)) R bs vs s)
    (hlv : level < 2 ^ 31) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p + 4 * n ≤ 2 ^ 47) (hp16 : p % 16 = 0) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = A 109 ∧
      XS t ra G sg L lab ptn labv ptnv level hint M
        (SnOpen (setF (setF b .work4Sz n) .work4 p)) R bs vs st.data)
      ⟨s, A 288⟩ := by
  obtain ⟨F8, h8⟩ := loc_load hy.mem hy.bsLen (o := 8) (k := 4) (by omega)
  rw [hy.lev] at h8
  have hm := hy.mem
  have hmF := hm
  rw [show ∀ b', (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ (nausparseR.At b' ⋆ Sn4T b)) = (nausparseR.At b' ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆
        Sn4T b)) from fun _ => by ac_rfl, frame_sn] at hmF
  have hl := nausparseR.load hmF .work4
  rw [show nausparseR.width .work4 = 8 from rfl] at hl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h8 ?_
    kaddr; rw [hy.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_ripS]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, hrax]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    simp only [BitVec.zero_eq, beq_eq_false_iff_ne, ne_eq]; bv_omega
  simp only [hz]
  generalize hd : Mem.storeInt s.dmem _ 8 _ = dm
  have hm2 := sn_storeC .work4 hd hm (by simp only [address_size, tc_ripS]; decide)
  clear hd
  rw [hrax, toInt64N (by omega)] at hm2
  have hm3 := w4_mem hm2 hp (by omega)
  sym => kstep 1; tactic =>
  simp only [Bool.not_false, Bool.false_eq_true, ite_True'', ite_False'']
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, ⟨hy.rsp, hy.df, hy.bsLen, hy.saved, hm3, hy.loc, hy.r13, hy.r12,
    lev_rdx hlv, hy.rbx, hy.rbp⟩⟩

end

end Track4.Sp.Fn.TargetcellSg
