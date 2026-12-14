import Track4.Sp.Fn.TargetcellSg.Clear
import Track4.Sp.Fn.TargetcellSg.JoinsPure

/-!
# `targetcell_sg`: into the joins (chunk 52 indices 175–189)

Reload `work4` (`0x8`), `k - 1` (`0x30`), `work1` (`0x38`); `rax = work1 + 4 k` (the end of
`START`), spilled at `0x8`; `work4` spilled at `0x28`; `r11 = work1`, `r10 = work4`; then
`r9 = g->v` (`0x10`), `k` spilled (32-bit) at `0x10`, `r14 = g->d` (`0x18`), `work1` spilled at
`0x18`, `r8 = g->e` (`0x20`): the head of the joins at `L4098b0` (index 190).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (TArgsS SgAt SgLoc SgBounds NausparseAt HeapS targetcellSgD NausparseF
  nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)
open Track4.Targetcell (sep_at_eq' setW setW_length window_setW_self window_setW_ne)

theorem setW4L {bs : List UInt8} (hbl : bs.length = 72) {o : Nat} (ho : o + 4 ≤ 72) (v : Int) :
    (setW bs o (Int.toBytes 4 v)).length = 72 := by
  rw [setW_length (by rw [Int.toBytes_length, hbl]; omega)]; exact hbl

theorem win4_self {bs : List UInt8} (hbl : bs.length = 72) {o : Nat} (ho : o + 4 ≤ 72) (v : Int) :
    window (setW bs o (Int.toBytes 4 v)) o 4 = Int.toBytes 4 v := by
  have := window_setW_self (bs := bs) (o := o) (xs := Int.toBytes 4 v)
    (by rw [Int.toBytes_length, hbl]; omega)
  rwa [Int.toBytes_length] at this

theorem win4_ne {bs : List UInt8} (hbl : bs.length = 72) {o o' k : Nat} (ho : o + 4 ≤ 72)
    (hd : o' + k ≤ o ∨ o + 4 ≤ o') (v : Int) :
    window (setW bs o (Int.toBytes 4 v)) o' k = window bs o' k :=
  window_setW_ne (by rw [Int.toBytes_length, hbl]; omega) (by rw [Int.toBytes_length]; exact hd)

theorem ld8 (x : BitVec 64) : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toInt)) = x := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]

section
attribute [local instance] chunk052_layout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- Indices 175–189. -/
theorem p175 {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64} {Ab : Mem 64 → Prop}
    {L : SgLoc} (s : MachineData) (w1 w4 km1 : BitVec 64) (hrsp : s.regs.rsp.toBitVec = r - 120)
    (hbl : bs.length = 72) (hloc : LocOk bs L)
    (h8 : window bs 8 8 = Int.toBytes 8 w4.toInt) (h48 : window bs 48 8 = Int.toBytes 8 km1.toInt)
    (h56 : window bs 56 8 = Int.toBytes 8 w1.toInt)
    (hm : s.dmem =⋆ TFr r bs vs ra Ab) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = A 190 ∧
      st.data.regs.rsp.toBitVec = r - 120 ∧ st.data.df = s.df ∧
      (∃ bs', bs'.length = 72 ∧ window bs' 40 8 = Int.toBytes 8 w4.toInt ∧
        window bs' 8 8 = Int.toBytes 8 (w1 + 4 * km1 + 4).toInt ∧
        window bs' 16 4 = Int.toBytes 4 (s.regs.r14.toBitVec.setWidth 32).toInt ∧
        window bs' 24 8 = Int.toBytes 8 w1.toInt ∧
        (st.data.dmem =⋆ TFr r bs' vs ra Ab)) ∧
      st.data.regs.r9.toBitVec = L.v ∧ st.data.regs.r14.toBitVec = L.d ∧
      st.data.regs.r8.toBitVec = L.e ∧ st.data.regs.r11.toBitVec = w1 ∧
      st.data.regs.r10.toBitVec = w4 ∧ st.data.regs.rbx = s.regs.rbx ∧
      st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r12 = s.regs.r12 ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r15 = s.regs.r15) ⟨s, A 175⟩ := by
  obtain ⟨F1, g1⟩ := loc_load hm hbl (o := 8) (k := 8) (by omega)
  obtain ⟨F2, g2⟩ := loc_load hm hbl (o := 48) (k := 8) (by omega)
  obtain ⟨F3, g3⟩ := loc_load hm hbl (o := 56) (k := 8) (by omega)
  rw [h8] at g1; rw [h48] at g2; rw [h56] at g3
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g1 ?_
    kaddr; rw [hrsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g2 ?_
    kaddr; rw [hrsp, show (48 : Int64).toInt = 48 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g3 ?_
    kaddr; rw [hrsp, show (56 : Int64).toInt = 56 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  tactic =>
  clear g1 g2 g3 F1 F2 F3
  obtain ⟨F4, g4⟩ := loc_load hm hbl (o := 40) (k := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g4 ?_
    kaddr; rw [hrsp, show (40 : Int64).toInt = 40 by decide]; bv_omega
  case h_len => tactic => simp [window, hbl]
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := loc_st hd1 hm hbl (o := 40) (by omega)
    (by kaddr; rw [hrsp, show (40 : Int64).toInt = 40 by decide]; bv_omega)
  clear hd1 g4 F4
  generalize hb1 : setW bs 40 _ = bs1 at hm1
  have hl1 : bs1.length = 72 := by rw [← hb1]; exact setW8L hbl (by omega) _
  obtain ⟨F5, g5⟩ := loc_load hm1 hl1 (o := 8) (k := 8) (by omega)
  sym =>
  kstep 1
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g5 ?_
    kaddr; rw [hrsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => tactic => simp [window, hl1]
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := loc_st hd2 hm1 hl1 (o := 8) (by omega)
    (by kaddr; rw [hrsp, show (8 : Int64).toInt = 8 by decide]; bv_omega)
  clear hd2 g5 F5
  generalize hb2 : setW bs1 8 _ = bs2 at hm2
  have hl2 : bs2.length = 72 := by rw [← hb2]; exact setW8L hl1 (by omega) _
  have hw16 : window bs2 16 8 = Int.toBytes 8 L.v.toInt := by
    rw [← hb2, win8_ne hl1 (by omega) (by omega), ← hb1, win8_ne hbl (by omega) (by omega)]
    exact hloc.1
  obtain ⟨F6, g6⟩ := loc_load hm2 hl2 (o := 16) (k := 8) (by omega)
  rw [hw16] at g6
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g6 ?_
    kaddr; rw [hrsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear g6 F6
  obtain ⟨F7, g7⟩ := loc_load hm2 hl2 (o := 16) (k := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g7 ?_
    kaddr; rw [hrsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
  case h_len => tactic => simp [window, hl2]
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ 4 _ = dm3
  have hm3 := loc_st hd3 hm2 hl2 (o := 16) (by omega)
    (by kaddr; rw [hrsp, show (16 : Int64).toInt = 16 by decide]; bv_omega)
  clear hd3 g7 F7
  generalize hb3 : setW bs2 16 _ = bs3 at hm3
  have hl3 : bs3.length = 72 := by rw [← hb3]; exact setW4L hl2 (by omega) _
  have hw24 : window bs3 24 8 = Int.toBytes 8 L.d.toInt := by
    rw [← hb3, win4_ne hl2 (by omega) (by omega), ← hb2, win8_ne hl1 (by omega) (by omega), ← hb1,
      win8_ne hbl (by omega) (by omega)]
    exact hloc.2.1
  obtain ⟨F8, g8⟩ := loc_load hm3 hl3 (o := 24) (k := 8) (by omega)
  rw [hw24] at g8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g8 ?_
    kaddr; rw [hrsp, show (24 : Int64).toInt = 24 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear g8 F8
  obtain ⟨F9, g9⟩ := loc_load hm3 hl3 (o := 24) (k := 8) (by omega)
  rw [hw24] at g9
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g9 ?_
    kaddr; rw [hrsp, show (24 : Int64).toInt = 24 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd4 : Mem.storeInt dm3 _ 8 _ = dm4
  have hm4 := loc_st hd4 hm3 hl3 (o := 24) (by omega)
    (by kaddr; rw [hrsp, show (24 : Int64).toInt = 24 by decide]; bv_omega)
  clear hd4 g9 F9
  generalize hb4 : setW bs3 24 _ = bs4 at hm4
  have hl4 : bs4.length = 72 := by rw [← hb4]; exact setW8L hl3 (by omega) _
  have hw32 : window bs4 32 8 = Int.toBytes 8 L.e.toInt := by
    rw [← hb4, win8_ne hl3 (by omega) (by omega), ← hb3, win4_ne hl2 (by omega) (by omega), ← hb2,
      win8_ne hl1 (by omega) (by omega), ← hb1, win8_ne hbl (by omega) (by omega)]
    exact hloc.2.2
  obtain ⟨F10, g10⟩ := loc_load hm4 hl4 (o := 32) (k := 8) (by omega)
  rw [hw32] at g10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g10 ?_
    kaddr; rw [hrsp, show (32 : Int64).toInt = 32 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, hrsp, rfl, ⟨bs4, hl4, ?_, ?_, ?_, ?_, hm4⟩, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl,
    rfl, rfl⟩
  · rw [← hb4, win8_ne hl3 (by omega) (by omega), ← hb3, win4_ne hl2 (by omega) (by omega), ← hb2,
      win8_ne hl1 (by omega) (by omega), ← hb1, win8_self hbl (by omega)]
    simp only [ld8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [← hb4, win8_ne hl3 (by omega) (by omega), ← hb3, win4_ne hl2 (by omega) (by omega), ← hb2,
      win8_self hl1 (by omega)]
    congr 2
    simp (config := { zetaDelta := true }) only [ld8, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      address_size, BitVec.ofInt_toInt]
    rw [show (Int64.toInt 4) = 4 by decide]
    have e1 : BitVec.ofInt 64 (km1.toInt * ((4 : Nat) : Int)) = 4 * km1 := by
      rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.mul_comm]; rfl
    rw [e1]; rfl
  · rw [← hb4, win8_ne hl3 (by omega) (by omega), ← hb3, win4_self hl2 (by omega), ofNat32_toNat']
  · rw [← hb4, win8_self hl3 (by omega)]
    simp only [ld8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  all_goals simp (config := { zetaDelta := true }) [ld8]

end

section
variable {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
  (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)

/-- `L4098b0` (index 190), the joins' head at cell `i < k`: `HITS` all zero (the model's
`JP.hitsAt i` is all zero, `JP.hitsZ`), `COUNT[j] = countAt j` for `j < i` and `0` after;
`r11 = START + 4 i`, `r10 = COUNT + 4 i`; `r9`/`r14`/`r8` = `g->v`/`g->d`/`g->e`; the spills
of `work4` (`0x28`), the end of `START` (`0x8`), `k` (32-bit, `0x10`), `work1` (`0x18`). -/
structure S190 (k i : Nat) (W1 W2 C : Nat → Int) (s : MachineData) : Prop where
  hal : t.regs.rsp.toBitVec.toNat % 16 = 8
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  df : s.df = false
  bsLen : bs.length = 72
  saved : NautyState.SavedOk t vs
  w40 : window bs 40 8 = Int.toBytes 8 (BitVec.ofInt 64 (b .work4)).toInt
  w8 : window bs 8 8 = Int.toBytes 8 (BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * k)).toInt
  w16 : window bs 16 4 = Int.toBytes 4 (BitVec.ofNat 32 k).toInt
  w24 : window bs 24 8 = Int.toBytes 8 (BitVec.ofInt 64 (b .work1)).toInt
  mem : s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv
    ptnv level hint M (SJ b n k W1 W2 (fun _ => 0) C) (HeapS ⋆ R))
  wb : WB b n
  w34 : WB34 b n
  k0 : 0 < k
  ik : i < k
  mi : MI n labv ptnv level n k W1 W2 (NautyVerified.Proofs.Sparse.Bestcell.cells n labv ptnv level)
  nnt : ∀ v < n, W2 v = (NautyVerified.Proofs.Sparse.Bestcell.cells n labv ptnv level).nntcell[v]!
  cnt : ∀ j < k, C j = if j < i then
    (NautyVerified.Proofs.Sparse.Bestcell.countAt (.ofGraph G) labv
      (NautyVerified.Proofs.Sparse.Bestcell.cells n labv ptnv level) j : Int) else 0
  r13 : s.regs.r13.toBitVec = lab
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  rbp : s.regs.rbp.toBitVec = BitVec.ofInt 64 (b .work2)
  r15 : s.regs.r15.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * (n / 2))
  r12 : s.regs.r12.toBitVec = BitVec.ofInt 64 (b .work3)
  r9 : s.regs.r9.toBitVec = L.v
  r14 : s.regs.r14.toBitVec = L.d
  r8 : s.regs.r8.toBitVec = L.e
  r11 : s.regs.r11.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * i)
  r10 : s.regs.r10.toBitVec = BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * i)

/-- What follows index 190 (from cell 0). -/
def K190 (snSz sn : Int) (os : OS) (P : Proc → Prop) : Prop :=
  ∀ b bs k W1 W2 C s, S190 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k 0 W1 W2 C s →
    b .snworkSz = snSz → b .snwork = sn →
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 190⟩, os, none⟩

end

/-- **`K175`** from what follows index 190. -/
theorem k175_of {n : Nat} {t : MachineData} {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64}
    {L : SgLoc} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int}
    {M : Nat} {R : Mem 64 → Prop} {vs : Nat → Int} {snSz sn : Int} {os : OS} {P : Proc → Prop}
    (hK : K190 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P) :
    K175 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P := by
  intro b bs k W1 W2 s hs hs1 hs2
  have hkn : k ≤ n := by
    have := hs.mi.good.half; rw [hs.mi.size, hs.mi.first] at this; omega
  have hn47 : 4 * n ≤ 2 ^ 47 := by
    have := hs.wb.e1; have := hs.wb.c1; have := hs.wb.p1; omega
  have hk0 := hs.k0
  refine seg52 (p175 s (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .work4))
    (BitVec.ofNat 64 (k - 1)) hs.rsp hs.bsLen hs.loc hs.w8 hs.w48 hs.w56 hs.mem) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrsp, hdf, ⟨bs', hl, h40, h8, h16, h24, hm⟩, e9, e14, e8, e11, e10, ebx, ebp,
    e12, e13, e15⟩
  simp only at hpc hrsp hdf hm e9 e14 e8 e11 e10 ebx ebp e12 e13 e15
  subst hpc
  refine hK b bs' k W1 W2 (fun _ => 0) d ⟨hs.hal, hrsp, by rw [hdf]; exact hs.df, hl, hs.saved, h40,
    ?_, by rw [h16, hs.r14], h24, hm, hs.wb, hs.w34, hk0, hk0, hs.mi, hs.nnt,
    fun j _ => by simp, by rw [e13]; exact hs.r13, by rw [ebx]; exact hs.rbx,
    by rw [ebp]; exact hs.rbp, by rw [e15]; exact hs.r15, by rw [e12]; exact hs.r12, e9, e14, e8,
    by rw [e11]; simp, by rw [e10]; simp⟩ hs1 hs2
  rw [h8]
  congr 2
  have e : BitVec.ofNat 64 (4 * k) = 4 * BitVec.ofNat 64 (k - 1) + 4 := by
    rw [show 4 * k = 4 * (k - 1) + 4 by omega, BitVec.ofNat_add, BitVec.ofNat_mul]; rfl
  rw [e, BitVec.add_assoc]

/-- **The contract from `K190`**: all that remains is the joins and the final loop from
index 190 (cell 0) to the exit at index 260. -/
theorem targetcell_sg_of_k190 {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
    (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (hK : ∀ os t vs, TBounds n M level tcLevel hint → t.regs.rsp.toBitVec.toNat % 16 = 8 →
      Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint =
        Hex.GraphIso.Nauty.Sparse.bestcell (.ofGraph G) labv ptnv level →
      K190 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os
        (TGoalS G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra os t)) :
    Track4.SparseDispatch.TargetcellSgC (Int64.ofInt Track4.SparseDispatch.oldTargetcellSgA) G sg L lab ptn labv ptnv level
      tcLevel hint M snSz sn R ra :=
  targetcell_sg_of_k109 G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra
    fun os t vs hb hal heq => k109_of hb hal heq (k163_of (k175_of (hK os t vs hb hal heq)))

end Track4.Sp.Fn.TargetcellSg
