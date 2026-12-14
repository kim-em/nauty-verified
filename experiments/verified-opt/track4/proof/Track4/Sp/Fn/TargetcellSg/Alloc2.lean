import Track4.Sp.Fn.TargetcellSg.Alloc1

/-!
# `targetcell_sg`: `work1`'s allocation (chunk 52 indices 66–74, 305–310)

The `free` path (`L409a0d`, index 305: `free(work1)`, `edx` back from offset 8, `jmp L4096d3`)
and the `nauty_zalloc(4 n)` path (`L4096d3`, index 66: `work1_sz = n`, back at index 71:
`edx` restored, `work1 = p`; `p > 0`, so `je L4099e1` (`alloc_error`) at index 74 is not taken).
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

/-- Back from a call: `XS` without `edx`, `level` spilled at offset 8. -/
structure YS {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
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
  lev : window bs 8 4 = Int.toBytes 4 (level : Int)
  r13 : s.regs.r13.toBitVec = lab
  r12 : s.regs.r12.toBitVec = ptn
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n

theorem lev_bytes {x : UInt64} {level : Nat} (h : x.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hl : level < 2 ^ 31) :
    Int.toBytes 4 (BitVec.ofNat 32 x.toNat).toInt = Int.toBytes 4 (level : Int) := by
  rw [Track4.toBytes_toInt (n := 4) (BitVec.ofNat 32 x.toNat)]
  rw [show (BitVec.ofNat (8 * 4) x.toNat) = BitVec.ofNat 32 level from (ofNat32_toNat' x).trans h,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem lev_window {bs : List UInt8} (hbl : bs.length = 72) (level : Nat) :
    window (setW bs 8 (Int.toBytes 4 (level : Int))) 8 4 = Int.toBytes 4 (level : Int) := by
  have := window_setW_self (bs := bs) (o := 8) (xs := Int.toBytes 4 (level : Int))
    (by rw [Int.toBytes_length, hbl]; omega)
  rwa [Int.toBytes_length] at this

theorem setW8_len {bs : List UInt8} (hbl : bs.length = 72) (v : Int) :
    (setW bs 8 (Int.toBytes 4 v)).length = 72 := by
  rw [setW_length (by rw [Int.toBytes_length, hbl]; omega)]; exact hbl

theorem toInt64N {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = n := by
  unfold BitVec.toInt; simp only [BitVec.toNat_ofNat]; split <;> omega

theorem toInt32N {n : Nat} (h : n < 2 ^ 31) : (BitVec.ofNat 32 n).toInt = n := by
  unfold BitVec.toInt; simp only [BitVec.toNat_ofNat]; split <;> omega

theorem lev_rdx {level : Nat} (hl : level < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      (level : Int))))) = BitVec.ofNat 32 level := by
  rw [show ((level : Nat) : Int) = (BitVec.ofNat 32 level).toInt from (toInt32N hl).symm,
    ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toNat_eq; simp

/-- `SnOpen` without `work1`'s block and the fields. -/
def Sn1T (b : NausparseF → Int) : Mem 64 → Prop :=
  MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
    (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
      (DynBlock 4 (b .work2Sz) (b .work2) ⋆ (HitsAt (b .work3Sz) (b .work3) ⋆
        DynBlock16 4 (b .work4Sz) (b .work4))))

theorem sn1_T (b : NausparseF → Int) : Sn1 b = nausparseR.At b ⋆ Sn1T b := rfl

theorem sn1T_set (b : NausparseF → Int) (f : NausparseF) (v : Int)
    (hf : f = .work1Sz ∨ f = .work1) : Sn1T (setF b f v) = Sn1T b := by
  rcases hf with rfl | rfl <;> rfl

/-- A store into nausparse.c's fields, with the statics' part `At b ⋆ T`. -/
theorem sn_store {n : Nat} {m m' : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {T F : Mem 64 → Prop} {b : NausparseF → Int} {x : BitVec 64} {v : Int} (f : NausparseF)
    (hd : m.storeInt x 8 v = m')
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (nausparseR.At b ⋆ T) F))
    (hx : x = nausparseR.addr f) :
    m' =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (nausparseR.At (setF b f v) ⋆ T) F) := by
  subst hd hx
  rw [frame_sn] at h ⊢
  exact nausparseR.store h f v

/-- The same, with new cells `C` in front. -/
theorem sn_storeC {n : Nat} {m m' : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {C T F : Mem 64 → Prop} {b : NausparseF → Int} {x : BitVec 64} {v : Int} (f : NausparseF)
    (hd : m.storeInt x 8 v = m')
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (C ⋆ (nausparseR.At b ⋆ T)) F))
    (hx : x = nausparseR.addr f) :
    m' =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (C ⋆ (nausparseR.At (setF b f v) ⋆ T)) F) := by
  have e : ∀ b', (C ⋆ (nausparseR.At b' ⋆ T)) = (nausparseR.At b' ⋆ (C ⋆ T)) := fun _ => by ac_rfl
  rw [e] at h ⊢
  exact sn_store f hd h hx

/-- Replace the statics' part by an implied one. -/
theorem xs_mono {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {Gs Gs' F : Mem 64 → Prop} (hg : ∀ m, Gs m → Gs' m)
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs F)) :
    m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs' F) := by
  rw [TFr.pull (xargs_pullS ..)] at h ⊢
  exact sep_mono hg (fun _ h => h) h

theorem free_eqS : sparseFree = (letI := chunk008_layout; chunk008.toExecutable.addrOf 0) := by
  rw [sparseFree, ← chunk008_addrOf' 0 (by decide)]

section
attribute [local instance] chunk052_layout

theorem tgt308 : A 309 + (-31661 : Int64) = sparseFree := by rw [free_eqS]; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409a0d`: `free(work1)`, `level` spilled at offset 8. -/
theorem p305 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (hx : XS t ra G sg L lab ptn labv ptnv level hint M (Sn1 b) R bs vs s)
    (hlv : level < 2 ^ 31) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = sparseFree ∧
      CallSt t ra G sg L lab ptn labv ptnv level hint M (Sn1 b) R
        (setW bs 8 (Int.toBytes 4 (level : Int))) vs (A 309) st.data)
      ⟨s, A 305⟩ := by
  have hmF := hx.mem
  unfold Sn1 at hmF
  rw [frame_sn] at hmF
  have hl := nausparseR.load hmF .work1
  rw [show nausparseR.width .work1 = 8 from rfl] at hl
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
  have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩ (A 309).toBitVec.toInt
  refine .done _ ⟨tgt308, ⟨rfl, hx.df, setW8_len hx.bsLen _, hx.saved, hm6,
    hx.loc.set8 hx.bsLen _, lev_window hx.bsLen level, hx.r13, hx.r12, hx.rbx, hx.rbp⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `free(work1)` (index 309): `edx` from offset 8, `jmp L4096d3`. -/
theorem p309 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (Gs R : Mem 64 → Prop) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (hy : YS t ra G sg L lab ptn labv ptnv level hint M Gs R bs vs s)
    (hlv : level < 2 ^ 31) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = A 66 ∧
      XS t ra G sg L lab ptn labv ptnv level hint M Gs R bs vs st.data)
      ⟨s, A 309⟩ := by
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

theorem zalloc_eqS :
    sparseNautyZalloc = (letI := chunk017_layout; chunk017.toExecutable.addrOf 0) := by
  unfold sparseNautyZalloc; rw [chunk017_addrOf' 0 (by decide)]

theorem tgt70 : A 71 + (-30331 : Int64) = sparseNautyZalloc := by rw [zalloc_eqS]; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4096d3` (index 66): `work1_sz = n`, `nauty_zalloc(4 n)`, `level` spilled at offset 8. -/
theorem p66 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (hx : XS t ra G sg L lab ptn labv ptnv level hint M (Sn1 b) R bs vs s)
    (hlv : level < 2 ^ 31) (hn : n < 2 ^ 30) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      CallSt t ra G sg L lab ptn labv ptnv level hint M (Sn1 (setF b .work1Sz n)) R
        (setW bs 8 (Int.toBytes 4 (level : Int))) vs (A 71) st.data ∧
      st.data.regs.rdi.toNat = 4 * n)
      ⟨s, A 66⟩ := by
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
  rw [sn1_T] at hm1
  have hmF := hm1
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
  generalize hd2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := sn_store .work1Sz hd2 hm1 (by simp only [address_size, tc_ripS]; decide)
  clear hd2
  rw [hx.rbp, toInt64N (by omega), ← sn1T_set b .work1Sz _ (.inl rfl), ← sn1_T] at hm2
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
  have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩ (A 71).toBitVec.toInt
  refine .done _ ⟨tgt70, ⟨rfl, hx.df, setW8_len hx.bsLen _, hx.saved, hm6,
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

/-- `work1`'s new block in the statics. -/
theorem w1_mem {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {F : Mem 64 → Prop} {b : NausparseF → Int} {p c : Nat}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) c ⋆
        (nausparseR.At (setF (setF b .work1Sz c) .work1 p) ⋆ Sn1T b)) F))
    (hp : p + 4 * c ≤ 2 ^ 47) :
    m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (SnOpen (setF (setF b .work1Sz c) .work1 p)) F) := by
  rw [sn_1, sn1_T, sn1T_set _ _ _ (.inr rfl), sn1T_set _ _ _ (.inl rfl), setF_self,
    setF_ne _ _ (by decide : NausparseF.work1Sz ≠ .work1), setF_self]
  exact xs_mono (fun m0 ⟨m1, m2, hu, hd, h1, h2⟩ => ⟨m1, m2, hu, hd, dyn_of_cellsS h1 hp, h2⟩) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `nauty_zalloc` (index 71): `edx` restored, `work1 = p`; `p > 0`, so
`je L4099e1` (`alloc_error`, index 74) is not taken. -/
theorem p71 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (p : Nat)
    (hy : YS t ra G sg L lab ptn labv ptnv level hint M
      (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ Sn1 (setF b .work1Sz n)) R bs vs s)
    (hlv : level < 2 ^ 31) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p + 4 * n ≤ 2 ^ 47) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = A 75 ∧
      XS t ra G sg L lab ptn labv ptnv level hint M
        (SnOpen (setF (setF b .work1Sz n) .work1 p)) R bs vs st.data)
      ⟨s, A 71⟩ := by
  obtain ⟨F8, h8⟩ := loc_load hy.mem hy.bsLen (o := 8) (k := 4) (by omega)
  rw [hy.lev] at h8
  have hm := hy.mem
  rw [sn1_T] at hm
  have hmF := hm
  rw [show ∀ b', (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ (nausparseR.At b' ⋆ Sn1T
      (setF b .work1Sz n))) = (nausparseR.At b' ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆
        Sn1T (setF b .work1Sz n))) from fun _ => by ac_rfl, frame_sn] at hmF
  have hl := nausparseR.load hmF .work1
  rw [show nausparseR.width .work1 = 8 from rfl] at hl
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
  have hm2 := sn_storeC .work1 hd hm (by simp only [address_size, tc_ripS]; decide)
  clear hd
  rw [hrax, toInt64N (by omega), sn1T_set _ _ _ (.inl rfl)] at hm2
  have hm3 := w1_mem hm2 hp
  sym => kstep 1; tactic =>
  simp only [Bool.false_eq_true, ite_False'']
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, ⟨hy.rsp, hy.df, hy.bsLen, hy.saved, hm3, hy.loc, hy.r13, hy.r12,
    lev_rdx hlv, hy.rbx, hy.rbp⟩⟩

end

end Track4.Sp.Fn.TargetcellSg
