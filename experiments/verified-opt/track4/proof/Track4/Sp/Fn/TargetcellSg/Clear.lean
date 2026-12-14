import Track4.Sp.Fn.TargetcellSg.Memsets

/-!
# `targetcell_sg`: the two `memset`s (chunk 52 indices 163–175), process level

`K163` from what follows index 175 (`K175`): open the first `k` cells of `HITS`/`COUNT`
(`sm_sj`), clear `COUNT` (`work4`) by the first `memset`, reload `rdx` (index 171, `p171`),
clear `HITS` (`work3`) by the second, and close the zero bytes back to cells.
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

theorem rest_pullC (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64)
    (A B : Mem 64 → Prop) : Rest r bs vs ra (A ⋆ B) = A ⋆ Rest r bs vs ra B := by
  unfold Rest; ac_rfl

theorem tfr_monoC {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A A' : Mem 64 → Prop} (hA : ∀ m, A m → A' m) (h : m =⋆ TFr r bs vs ra A) :
    m =⋆ TFr r bs vs ra A' := by
  rw [TFr.pull (X := A) (B := emp) (sep_emp A).symm] at h
  rw [TFr.pull (X := A') (B := emp) (sep_emp A').symm]
  exact sep_mono hA (fun _ h => h) h

theorem win8_self {bs : List UInt8} (hbl : bs.length = 72) {o : Nat} (ho : o + 8 ≤ 72) (v : Int) :
    window (setW bs o (Int.toBytes 8 v)) o 8 = Int.toBytes 8 v := by
  have := window_setW_self (bs := bs) (o := o) (xs := Int.toBytes 8 v)
    (by rw [Int.toBytes_length, hbl]; omega)
  rwa [Int.toBytes_length] at this

theorem win8_ne {bs : List UInt8} (hbl : bs.length = 72) {o o' k : Nat} (ho : o + 8 ≤ 72)
    (hd : o' + k ≤ o ∨ o + 8 ≤ o') (v : Int) :
    window (setW bs o (Int.toBytes 8 v)) o' k = window bs o' k :=
  window_setW_ne (by rw [Int.toBytes_length, hbl]; omega) (by rw [Int.toBytes_length]; exact hd)

theorem locOk_set8w {bs : List UInt8} {L : SgLoc} (h : LocOk bs L) (hbl : bs.length = 72)
    {o : Nat} (ho : o + 8 ≤ 72) (hd : o + 8 ≤ 16 ∨ 40 ≤ o) (v : Int) :
    LocOk (setW bs o (Int.toBytes 8 v)) L :=
  ⟨by rw [win8_ne hbl ho (by omega)]; exact h.1, by rw [win8_ne hbl ho (by omega)]; exact h.2.1,
    by rw [win8_ne hbl ho (by omega)]; exact h.2.2⟩

/-- The spills' facts. -/
theorem spill4_facts {bs : List UInt8} {L : SgLoc} (h : LocOk bs L) (hbl : bs.length = 72)
    (r8 rcx r9 rdx : BitVec 64) :
    (spill4 bs r8 rcx r9 rdx).length = 72 ∧ LocOk (spill4 bs r8 rcx r9 rdx) L ∧
    window (spill4 bs r8 rcx r9 rdx) 56 8 = Int.toBytes 8 r8.toInt ∧
    window (spill4 bs r8 rcx r9 rdx) 48 8 = Int.toBytes 8 rcx.toInt ∧
    window (spill4 bs r8 rcx r9 rdx) 8 8 = Int.toBytes 8 r9.toInt ∧
    window (spill4 bs r8 rcx r9 rdx) 40 8 = Int.toBytes 8 rdx.toInt := by
  have l1 := setW8L hbl (o := 56) (by omega) r8.toInt
  have l2 := setW8L l1 (o := 48) (by omega) rcx.toInt
  have l3 := setW8L l2 (o := 8) (by omega) r9.toInt
  have l4 := setW8L l3 (o := 40) (by omega) rdx.toInt
  refine ⟨l4, locOk_set8w (locOk_set8w (locOk_set8w (locOk_set8w h hbl (by omega) (by omega) _)
    l1 (by omega) (by omega) _) l2 (by omega) (by omega) _) l3 (by omega) (by omega) _, ?_, ?_, ?_, ?_⟩
  · unfold spill4
    rw [win8_ne l3 (by omega) (by omega), win8_ne l2 (by omega) (by omega),
      win8_ne l1 (by omega) (by omega), win8_self hbl (by omega)]
  · unfold spill4
    rw [win8_ne l3 (by omega) (by omega), win8_ne l2 (by omega) (by omega), win8_self l1 (by omega)]
  · unfold spill4
    rw [win8_ne l3 (by omega) (by omega), win8_self l2 (by omega)]
  · unfold spill4
    rw [win8_self l3 (by omega)]

section
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 171–174: reload `rdx`, `esi = 0`, `rdi = r12`, `call memset`. -/
theorem p171 {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64} {Ab : Mem 64 → Prop}
    (s : MachineData) (v : Int) (hrsp : s.regs.rsp.toBitVec = r - 120) (hbl : bs.length = 72)
    (hw : window bs 40 8 = Int.toBytes 8 v)
    (hm : s.dmem =⋆ TFr r bs vs ra Ab) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = sparseMemset ∧
      st.data.regs.rsp.toBitVec = r - 128 ∧ st.data.df = s.df ∧
      (st.data.dmem =⋆ RetCell (A 175) (r - 128) ⋆ (Reserve 24 (r - 128) ⋆ Rest r bs vs ra Ab)) ∧
      st.data.regs.rdi = s.regs.r12 ∧ st.data.regs.rsi.toBitVec.setWidth 8 = 0#8 ∧
      st.data.regs.rdx.toBitVec = BitVec.ofInt 64 v ∧ st.data.regs.rbx = s.regs.rbx ∧
      st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r12 = s.regs.r12 ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
      st.data.regs.r15 = s.regs.r15) ⟨s, A 171⟩ := by
  obtain ⟨F1, h1⟩ := loc_load hm hbl (o := 40) (k := 8) (by omega)
  rw [hw] at h1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h1 ?_
    kaddr; rw [hrsp, show (40 : Int64).toInt = 40 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  tactic =>
  rw [tfr_call] at hm
  obtain ⟨b8, hb8, hm5⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hm5 ?_
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  case h_len => exact hb8
  kstep 0
  tactic =>
  rename_i rsp'
  have hrsp' : rsp' = r - 128 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value rsp'; subst hrsp'
  have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩ (A 175).toBitVec.toInt
  refine .done _ ⟨tgt174, rfl, rfl, hm6, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true }) [ofInt_ofBytes_toBytes]

end

section
variable {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
  {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {lab ptn : BitVec 64}
  {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat} {F : Mem 64 → Prop}
  {b : NausparseF → Int}

theorem xs_sj (k : Nat) (W1 W2 H C : Nat → Int) :
    XArgsS r G sg L lab ptn labv ptnv level hint M (SJ b n k W1 W2 H C) F =
      CellsAt 4 (BitVec.ofInt 64 (b .work3)) H k ⋆ (CellsAt 4 (BitVec.ofInt 64 (b .work4)) C k ⋆
        XArgsS r G sg L lab ptn labv ptnv level hint M (SJ0 b n k W1 W2) F) := by
  unfold SJ XArgsS; ac_rfl

theorem sm_sjF {k : Nat} {W1 W2 : Nat → Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) F))
    (h3 : (n : Int) ≤ b .work3Sz) (h4 : (n : Int) ≤ b .work4Sz) (hk0 : 0 < k) (hkn : k ≤ n) :
    WB34 b n ∧ ∃ H C, (∀ i < k, 0 ≤ H i ∧ H i < 2 ^ 31) ∧
      m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SJ b n k W1 W2 H C) F) := by
  rw [TFr.pull (xargs_pullS ..)] at h
  obtain ⟨x, y, hu, hd, hx, hy⟩ := h
  obtain ⟨w, H, C, hH, hx'⟩ := sm_sj hx h3 h4 hk0 hkn
  refine ⟨w, H, C, hH, ?_⟩
  rw [TFr.pull (xargs_pullS ..)]
  exact ⟨x, y, hu, hd, hx', hy⟩

end

section
variable {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
  (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)

/-- `0x409870` (index 175): `COUNT` and `HITS` cleared (`k` zero cells each), the spills of
`work1` (offset `0x38`), `k - 1` (`0x30`) and `work4` (`0x8`). -/
structure S175 (k : Nat) (W1 W2 : Nat → Int) (s : MachineData) : Prop where
  hal : t.regs.rsp.toBitVec.toNat % 16 = 8
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  df : s.df = false
  bsLen : bs.length = 72
  saved : NautyState.SavedOk t vs
  loc : LocOk bs L
  w56 : window bs 56 8 = Int.toBytes 8 (BitVec.ofInt 64 (b .work1)).toInt
  w48 : window bs 48 8 = Int.toBytes 8 (BitVec.ofNat 64 (k - 1)).toInt
  w8 : window bs 8 8 = Int.toBytes 8 (BitVec.ofInt 64 (b .work4)).toInt
  mem : s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv
    ptnv level hint M (SJ b n k W1 W2 (fun _ => 0) (fun _ => 0)) (HeapS ⋆ R))
  wb : WB b n
  w34 : WB34 b n
  k0 : 0 < k
  mi : MI n labv ptnv level n k W1 W2 (NautyVerified.Proofs.Sparse.Bestcell.cells n labv ptnv level)
  nnt : ∀ v < n, W2 v = (NautyVerified.Proofs.Sparse.Bestcell.cells n labv ptnv level).nntcell[v]!
  r13 : s.regs.r13.toBitVec = lab
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  rbp : s.regs.rbp.toBitVec = BitVec.ofInt 64 (b .work2)
  r15 : s.regs.r15.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * (n / 2))
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 k
  r12 : s.regs.r12.toBitVec = BitVec.ofInt 64 (b .work3)

/-- What follows index 175. -/
def K175 (snSz sn : Int) (os : OS) (P : Proc → Prop) : Prop :=
  ∀ b bs k W1 W2 s, S175 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 s →
    b .snworkSz = snSz → b .snwork = sn →
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 175⟩, os, none⟩

end

section
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
/-- **`K163`** from what follows index 175: the two `memset`s. -/
theorem k163_of {n : Nat} {t : MachineData} {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64}
    {L : SgLoc} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int}
    {M : Nat} {R : Mem 64 → Prop} {vs : Nat → Int} {snSz sn : Int} {os : OS} {P : Proc → Prop}
    (hK : K175 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P) :
    K163 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P := by
  intro b bs k W1 W2 s hs hs1 hs2
  have hkn : k ≤ n := by
    have := hs.mi.good.half; rw [hs.mi.size, hs.mi.first] at this; omega
  have hn47 : 4 * n ≤ 2 ^ 47 := by
    have := hs.wb.e1; have := hs.wb.c1; have := hs.wb.p1; omega
  obtain ⟨w34, H, C, hH, hm⟩ := sm_sjF hs.mem hs.c3 hs.c4 hs.k0 hkn
  rw [xs_sj] at hm
  generalize hB : XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M
    (SJ0 b n k W1 W2) (HeapS ⋆ R) = B at hm
  have hm1 := tfr_monoC (A' := Owned (4 * k) (BitVec.ofInt 64 (b .work4)) ⋆
      (CellsAt 4 (BitVec.ofInt 64 (b .work3)) H k ⋆ B))
    (fun m' h' => by
      rw [sep_comm_l] at h'
      exact sep_mono (fun m'' h'' => CellsAt.owned 4 _ _ k m'' (by omega) h'') (fun _ h => h) h') hm
  obtain ⟨hl1, hloc1, hw56, hw48, hw8, hw40⟩ := spill4_facts hs.loc hs.bsLen s.regs.r8.toBitVec
    s.regs.rcx.toBitVec s.regs.r9.toBitVec s.regs.rdx.toBitVec
  refine seg52 (p163 s hs.rsp hs.bsLen hm1) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrsp, hdf, hdm, hdi, hsi, hdx, hbx, hbp, h12, h13, h14, h15⟩
  simp only at hpc hrsp hdf hdm hdi hsi hdx hbx hbp h12 h13 h14 h15
  subst hpc
  generalize spill4 bs s.regs.r8.toBitVec s.regs.rcx.toBitVec s.regs.r9.toBitVec
    s.regs.rdx.toBitVec = bs1 at hl1 hloc1 hw56 hw48 hw8 hw40 hdm
  rw [rest_pullC] at hdm
  refine call_memset os d (A 171) (BitVec.ofInt 64 (b .work4)) (4 * k)
    (Reserve 24 (t.regs.rsp.toBitVec - 128) ⋆ Rest t.regs.rsp.toBitVec bs1 vs ra
      (CellsAt 4 (BitVec.ofInt 64 (b .work3)) H k ⋆ B))
    (by rw [hrsp]; have := hs.hal; bv_omega) (by rw [hdf]; exact hs.df)
    (by rw [hrsp]; exact sep_acS (by ac_rfl) hdm) (by rw [hdi]; exact hs.r9) hsi
    (by rw [hdx, hs.rdx, BitVec.toNat_ofNat]; omega) ?_
  intro s1 hrsp1 hdf1 hsv1 hm1'
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hsv1
  have hmA : s1.dmem =⋆ TFr t.regs.rsp.toBitVec bs1 vs ra
      (CellsAt 4 (BitVec.ofInt 64 (b .work4)) (fun _ => 0) k ⋆
        (CellsAt 4 (BitVec.ofInt 64 (b .work3)) H k ⋆ B)) := by
    rw [tfr_call, rest_pullC, ← Track4.Sp.CellsAt.zeros 4 k _ (by omega)]
    unfold Zeros; rw [hrsp] at hm1'; exact sep_acS (by ac_rfl) hm1'
  refine seg52 (p171 s1 s.regs.rdx.toBitVec.toInt (by rw [hrsp1, hrsp]; bv_omega) hl1 hw40 hmA) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hdm2, hdi2, hsi2, hdx2, g1, g2, g3, g4, g5, g6⟩
  simp only at hpc2 hrsp2 hdf2 hdm2 hdi2 hsi2 hdx2 g1 g2 g3 g4 g5 g6
  subst hpc2
  rw [rest_pullC, rest_pullC] at hdm2
  have hdm2' : d2.dmem =⋆ RetCell (A 175) (t.regs.rsp.toBitVec - 128) ⋆
      (CellsAt 4 (BitVec.ofInt 64 (b .work3)) H k ⋆ (Reserve 24 (t.regs.rsp.toBitVec - 128) ⋆
        Rest t.regs.rsp.toBitVec bs1 vs ra (CellsAt 4 (BitVec.ofInt 64 (b .work4)) (fun _ => 0) k ⋆ B))) := by
    rw [rest_pullC]; exact sep_acS (by ac_rfl) hdm2
  refine call_memset os d2 (A 175) (BitVec.ofInt 64 (b .work3)) (4 * k)
    (Reserve 24 (t.regs.rsp.toBitVec - 128) ⋆ Rest t.regs.rsp.toBitVec bs1 vs ra
      (CellsAt 4 (BitVec.ofInt 64 (b .work4)) (fun _ => 0) k ⋆ B))
    (by rw [hrsp2]; have := hs.hal; bv_omega) (by rw [hdf2, hdf1])
    (by
      rw [hrsp2]
      exact sep_mono (fun _ h => h)
        (fun _ h => sep_mono (fun m'' h'' => CellsAt.owned 4 _ _ k m'' (by omega) h'')
          (fun _ h => h) h) hdm2')
    (by rw [hdi2, f3, h12]; exact hs.r12) hsi2
    (by rw [hdx2, BitVec.ofInt_toInt, hs.rdx, BitVec.toNat_ofNat]; omega) ?_
  intro s2 hrsp3 hdf3 hsv2 hm2'
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv2
  subst hB
  refine hK b bs1 k W1 W2 s2 ⟨hs.hal, by rw [hrsp3, hrsp2]; bv_omega, hdf3, hl1, hs.saved, hloc1,
    by rw [hw56, hs.r8], by rw [hw48, hs.rcx], by rw [hw8, hs.r9], ?_, hs.wb, w34, hs.k0, hs.mi,
    hs.nnt, by rw [e4, g4, f4, h13]; exact hs.r13, by rw [e1, g1, f1, hbx]; exact hs.rbx,
    by rw [e2, g2, f2, hbp]; exact hs.rbp, by rw [e6, g6, f6, h15]; exact hs.r15,
    by rw [e5, g5, f5, h14]; exact hs.r14, by rw [e3, g3, f3, h12]; exact hs.r12⟩ hs1 hs2
  rw [xs_sj, tfr_call, rest_pullC, rest_pullC,
    ← Track4.Sp.CellsAt.zeros 4 k (BitVec.ofInt 64 (b .work3)) (by omega)]
  unfold Zeros; rw [hrsp2, rest_pullC] at hm2'; exact sep_acS (by ac_rfl) hm2'

end

end Track4.Sp.Fn.TargetcellSg
