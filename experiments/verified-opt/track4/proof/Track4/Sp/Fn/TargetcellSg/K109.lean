import Track4.Sp.Fn.TargetcellSg.Scan

/-!
# `targetcell_sg`: from the allocations to the joins (chunk 52 indices 109–163, 296–298)

`p109` and `scan_run` give the cell scan; at `L409807` (index 149) `nnt = 0` leaves through
`L4099f0` (296–298) to the exit at index 35 with `eax = n`; otherwise indices 152–162 load
`work3`/`work4` and test their overlap: `w34_apart` makes `jae L409843` taken or `jb L409a58`
not taken, so the scalar zeroing loop at `L409a58` (indices 323–332) is not reached.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (DynBlock16 TArgsS SgAt SgLoc SgBounds NausparseAt HeapS targetcellSgD NausparseF
  nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)
open Track4.Targetcell (sep_at_eq')

section
attribute [local instance] chunk052_layout

variable {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
  {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {lab ptn : BitVec 64}
  {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat} {F : Mem 64 → Prop}
  {b : NausparseF → Int}

/-- The statics' record in front of the scan's memory. -/
theorem sm_rec (W1 W2 : Nat → Int)
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) F)) :
    m =⋆ nausparseR.At b ⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M
      (CellsAt 4 (BitVec.ofInt 64 (b .work1)) W1 n ⋆
        (CellsAt 4 (BitVec.ofInt 64 (b .work2)) W2 n ⋆
        (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
        (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
        (Owned (4 * ((b .work1Sz).toNat - n)) (BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * n)) ⋆
        (Owned (4 * ((b .work2Sz).toNat - n)) (BitVec.ofInt 64 (b .work2) + BitVec.ofNat 64 (4 * n)) ⋆
        (HitsAt (b .work3Sz) (b .work3) ⋆ DynBlock16 4 (b .work4Sz) (b .work4)))))))) F) := by
  rw [← frame_gen]
  refine sep_acS ?_ h
  unfold SM SnR
  congr 1
  ac_rfl

private theorem u64nK (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem shr0K {k : Nat} (x : BitVec k) : BitVec.ofNat k (x.toNat >>> 0) = x := by
  rw [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem unsK (x : BitVec 64) : x.unsigned = (x.toNat : Int) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 149–162 (and 296–298). -/
theorem x149 (k : Nat) (s : MachineData) (W1 W2 : Nat → Int) (hk : k ≤ n) (hn : n < 2 ^ 30)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hm : s.dmem =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) F))
    (h3 : (BitVec.ofInt 64 (b .work3)).toNat ≤ 2 ^ 47)
    (h4 : (BitVec.ofInt 64 (b .work4)).toNat ≤ 2 ^ 47)
    (hap : 0 < k → (BitVec.ofInt 64 (b .work3)).toNat + 4 * k ≤ (BitVec.ofInt 64 (b .work4)).toNat ∨
      (BitVec.ofInt 64 (b .work4)).toNat + 4 * k ≤ (BitVec.ofInt 64 (b .work3)).toNat) :
    Eventually (step1 chunk052.toExecutable) (fun st =>
      st.data.dmem = s.dmem ∧ st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
      ((k = 0 ∧ st.pc = A 35 ∧ st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 n) ∨
       (0 < k ∧ st.pc = A 163 ∧ st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r15 = s.regs.r15 ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r12.toBitVec = BitVec.ofInt 64 (b .work3) ∧
        st.data.regs.r9.toBitVec = BitVec.ofInt 64 (b .work4) ∧
        st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * k) ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (k - 1))))
      ⟨s, A 149⟩ := by
  have hmR := sm_rec W1 W2 hm
  have hl3 := nausparseR.load hmR .work3
  have hl4 := nausparseR.load hmR .work4
  rw [show nausparseR.width .work3 = 8 from rfl] at hl3
  rw [show nausparseR.width .work4 = 8 from rfl] at hl4
  sym =>
  kstep 1
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 k := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, hr14]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 32 k == BitVec.zero 32) = decide (k = 0) := by
    by_cases h0 : k = 0
    · subst h0; rfl
    · simp only [h0, decide_false, BitVec.zero_eq, beq_eq_false_iff_ne, ne_eq]; bv_omega
  simp only [hz]
  sym =>
  kstep 1
  tactic =>
  by_cases h0 : k = 0
  · simp only [h0, decide_true, ↓reduceIte]
    sym =>
    kstep 3
    tactic =>
    refine .done _ ⟨rfl, rfl, rfl, .inl ⟨trivial, rfl, ?_⟩⟩
    simp only [setWidth_setWidth32, ofNat32_toNat', hrbx]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq' hl3 ?_
      simp only [tc_ripS]
      decide
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq' hl4 ?_
      simp only [tc_ripS]
      decide
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    tactic =>
    simp only [address_size, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      show BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 from by decide,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have ecx : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 s.regs.r14.toNat + -1#64)) =
        BitVec.ofNat 64 (k - 1) := by
      rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have : k < 2 ^ 32 := by omega
      bv_omega
    have esi : BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r14.toNat) = BitVec.ofNat 64 k := by
      rw [ofNat32_toNat', hr14]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    simp only [ecx, esi, ofInt_ofBytes_toBytes 64 8 rfl]
    sym =>
    kstep 2
    tactic =>
    simp only [address_size, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.zero_add]
    have e4k : BitVec.ofInt 64 ((BitVec.ofNat 64 k).toInt * ((4 : Nat) : Int)) +
        BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (4 * k) := by
      rw [toInt64N (show k < 2 ^ 63 by omega), show Int64.toInt 0 = 0 from rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        show (k : Int) * ((4 : Nat) : Int) = ((4 * k : Nat) : Int) by push_cast; omega,
        BitVec.ofInt_natCast]
    have e4kA : BitVec.ofInt 64 ((BitVec.ofNat 64 k).toInt * ((4 : Nat) : Int)) =
        BitVec.ofNat 64 (4 * k) := by
      rw [toInt64N (show k < 2 ^ 63 by omega),
        show (k : Int) * ((4 : Nat) : Int) = ((4 * k : Nat) : Int) by push_cast; omega,
        BitVec.ofInt_natCast]
    have e4k1 : BitVec.ofInt 64 ((BitVec.ofNat 64 (4 * k)).toInt * ((1 : Nat) : Int)) =
        BitVec.ofNat 64 (4 * k) := by
      rw [toInt64N (show 4 * k < 2 ^ 63 by omega),
        show ((4 * k : Nat) : Int) * ((1 : Nat) : Int) = ((4 * k : Nat) : Int) by push_cast; omega,
        BitVec.ofInt_natCast]
    simp only [e4k, e4k1, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    have hw3 : (BitVec.ofInt 64 (b .work3) + BitVec.ofNat 64 (4 * k)).toNat =
        (BitVec.ofInt 64 (b .work3)).toNat + 4 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hw4 : (BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * k)).toNat =
        (BitVec.ofInt 64 (b .work4)).toNat + 4 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hap' := hap (by omega)
    sym =>
    kstep 1
    tactic =>
    rename_i vc st
    have hcnd : st.cf = decide ((BitVec.ofInt 64 (b .work4)).toNat <
        (BitVec.ofInt 64 (b .work3)).toNat + 4 * k) := by
      simp (config := { zetaDelta := true }) only [st, vc, shr0K, e4kA, e4k1, unsK]
      rw [cond_b64, hw3]
    clear_value st vc
    sym => kstep 1; tactic =>
    simp only [hcnd]
    by_cases hc : (BitVec.ofInt 64 (b .work4)).toNat < (BitVec.ofInt 64 (b .work3)).toNat + 4 * k
    · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 2
      tactic =>
      rename_i vc2 st2
      have hcnd2 : st2.cf = false := by
        simp (config := { zetaDelta := true }) only [st2, vc2, shr0K, e4kA, e4k1, unsK,
          address_size, BitVec.ofInt_toInt, ofNat32_toNat', BitVec.ofNat_toNat, BitVec.setWidth_eq,
          show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
        rw [cond_b64, hw4]
        simp only [decide_eq_false_iff_not]; omega
      clear_value st2 vc2
      sym => kstep 1; tactic =>
      simp only [hcnd2, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact .done _ ⟨rfl, rfl, rfl, .inr ⟨by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        e4kA, rfl⟩⟩
    · simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact .done _ ⟨rfl, rfl, rfl, .inr ⟨by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        e4kA, rfl⟩⟩

end

/-- `work3` and `work4` lie below `2^47`. -/
theorem w34_small {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {F : Mem 64 → Prop} {b : NausparseF → Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SnOpen b) F))
    (h3 : (n : Int) ≤ b .work3Sz) (h4 : (n : Int) ≤ b .work4Sz) (hn0 : 0 < n) :
    (BitVec.ofInt 64 (b .work3)).toNat ≤ 2 ^ 47 ∧ (BitVec.ofInt 64 (b .work4)).toNat ≤ 2 ^ 47 := by
  rw [TFr.pull (xargs_pullS ..)] at h
  obtain ⟨m1, -, -, -, hS, -⟩ := h
  unfold SnOpen at hS
  obtain ⟨_, hS⟩ := sep_r hS
  obtain ⟨_, hS⟩ := sep_r hS
  obtain ⟨_, hS⟩ := sep_r hS
  obtain ⟨_, hS⟩ := sep_r hS
  obtain ⟨_, hS⟩ := sep_r hS
  obtain ⟨x, y, -, -, ⟨T, -, hc0, hb3, -⟩, ⟨-, hc4, hb4, -⟩⟩ := hS
  obtain ⟨hp3, hp3'⟩ := hb3.resolve_left (by omega)
  obtain ⟨hp4, hp4'⟩ := hb4.resolve_left (by omega)
  have e3 : (BitVec.ofInt 64 (b .work3)).toNat = (b .work3).toNat := by
    rw [← Int.toNat_of_nonneg hp3, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Int.toNat_natCast,
      Nat.mod_eq_of_lt (by omega)]
  have e4 : (BitVec.ofInt 64 (b .work4)).toNat = (b .work4).toNat := by
    rw [← Int.toNat_of_nonneg hp4, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Int.toNat_natCast,
      Nat.mod_eq_of_lt (by omega)]
  omega

section
variable {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
  (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)

/-- `L409843` (index 163): `nnt = k > 0` nontrivial cells found, `work3`/`work4` apart; about
to `memset` `COUNT` (`work4`) and `HITS` (`work3`). -/
structure S163 (k : Nat) (W1 W2 : Nat → Int) (s : MachineData) : Prop where
  hal : t.regs.rsp.toBitVec.toNat % 16 = 8
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  df : s.df = false
  bsLen : bs.length = 72
  saved : NautyState.SavedOk t vs
  loc : LocOk bs L
  mem : SMem t ra G sg L lab ptn labv ptnv level hint M R b bs vs W1 W2 s
  wb : WB b n
  c3 : (n : Int) ≤ b .work3Sz
  c4 : (n : Int) ≤ b .work4Sz
  k0 : 0 < k
  mi : MI n labv ptnv level n k W1 W2 (NautyVerified.Proofs.Sparse.Bestcell.cells n labv ptnv level)
  nnt : ∀ v < n, W2 v = (NautyVerified.Proofs.Sparse.Bestcell.cells n labv ptnv level).nntcell[v]!
  apart : (BitVec.ofInt 64 (b .work3)).toNat + 4 * k ≤ (BitVec.ofInt 64 (b .work4)).toNat ∨
      (BitVec.ofInt 64 (b .work4)).toNat + 4 * k ≤ (BitVec.ofInt 64 (b .work3)).toNat
  r13 : s.regs.r13.toBitVec = lab
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  r8 : s.regs.r8.toBitVec = BitVec.ofInt 64 (b .work1)
  rbp : s.regs.rbp.toBitVec = BitVec.ofInt 64 (b .work2)
  r15 : s.regs.r15.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * (n / 2))
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 k
  r12 : s.regs.r12.toBitVec = BitVec.ofInt 64 (b .work3)
  r9 : s.regs.r9.toBitVec = BitVec.ofInt 64 (b .work4)
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * k)
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (k - 1)

/-- What follows index 163. -/
def K163 (snSz sn : Int) (os : OS) (P : Proc → Prop) : Prop :=
  ∀ b bs k W1 W2 s, S163 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 s →
    b .snworkSz = snSz → b .snwork = sn →
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 163⟩, os, none⟩

end

/-- `bestcell` with no nontrivial cell is `n`. -/
theorem bestcell_empty {n : Nat} (G : Hex.SparseGraph n) (labv ptnv : Array Nat) (level : Nat)
    (h : (NautyVerified.Proofs.Sparse.Bestcell.cells n labv ptnv level).starts.size = 0) :
    Hex.GraphIso.Nauty.Sparse.bestcell (.ofGraph G) labv ptnv level = n := by
  rw [NautyVerified.Proofs.Sparse.Bestcell.bestcell_eq]; simp [Array.isEmpty, h]

/-- **`K109`** from what follows index 163. -/
theorem k109_of {n : Nat} {t : MachineData} {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64}
    {L : SgLoc} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level tcLevel : Nat} {hint : Int}
    {M : Nat} {R : Mem 64 → Prop} {vs : Nat → Int} {snSz sn : Int} {os : OS}
    (hb : TBounds n M level tcLevel hint) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (heq : Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint =
      Hex.GraphIso.Nauty.Sparse.bestcell (.ofGraph G) labv ptnv level)
    (hK : K163 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os
      (TGoalS G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra os t)) :
    K109 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os
      (TGoalS G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra os t) := by
  intro b bs s hx h1 h2 h3 h4 hs1 hs2
  have hn0 := hb.n0
  have hn : n < 2 ^ 30 := hb.nlt
  have hlv : level < 2 ^ 31 := hb.levlt
  have hok := xpart_ok hx.mem
  have hap := fun k hk0 hkn => w34_apart hx.mem h3 h4 k hk0 hkn
  obtain ⟨hw3, hw4⟩ := w34_small hx.mem h3 h4 hn0
  obtain ⟨wb, W1, W2, hm⟩ := open_sm hx.mem h1 h2 hn0
  refine seg52 (p109 t ra G sg L lab ptn labv ptnv level hint M R b bs vs s hx hn0 hn) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hdm, hrsp, hdf, h13, h12, hdx, hbx, h8, hbp, h14, hsi, h15⟩
  simp only at hpc; subst hpc
  refine seg52 (scan_run t ra G sg L lab ptn labv ptnv level hint M R b bs vs hn hlv (n - 0) 0 0
    ⟨d, A 130⟩ rfl ⟨rfl, hn0, ⟨by rw [hrsp]; exact hx.rsp, by rw [hdf]; exact hx.df,
      by rw [h13]; exact hx.r13, by rw [h12]; exact hx.r12, by rw [hdx]; exact hx.rdx,
      by rw [hbx]; exact hx.rbx, h8, hbp, h15, h14⟩, hsi, W1, W2, _, mi_start hok W1 W2,
      by unfold SMem; rw [hdm]; exact hm⟩) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, k, hr, W1', W2', c, hmi, hm2⟩
  simp only at hpc2; subst hpc2
  have hc : c = NautyVerified.Proofs.Sparse.Bestcell.cells n labv ptnv level := by
    have := hmi.run; rw [Nat.sub_self] at this; exact this
  subst hc
  have hkn : k ≤ n := by
    have := hmi.good.half; rw [hmi.size, hmi.first] at this; omega
  refine seg52 (x149 k d2 W1' W2' hkn hn hr.r14 hr.rbx hm2 hw3 hw4 fun hk0 => hap k hk0 hkn) ?_
  rintro ⟨d3, pc3⟩ ⟨hdm3, hrsp3, hdf3, ⟨hk0, hpc3, hrax⟩ | ⟨hk0, hpc3, e3bx, e313, e38, e3bp, e315,
    e314, e312, e39, e3dx, e3cx⟩⟩
  · simp only at hpc3; subst hpc3 hk0
    refine done35 heq b bs d3 (by rw [hrsp3]; exact hr.rsp) (by rw [hdf3]; exact hr.df) hx.bsLen
      hx.saved (close_sm wb (by rw [hdm3]; exact hm2)) hs1 hs2 ?_
    rw [bestcell_empty G labv ptnv level hmi.size]; exact hrax
  · simp only at hpc3; subst hpc3
    refine hK b bs k W1' W2' d3 ⟨hal, by rw [hrsp3]; exact hr.rsp, by rw [hdf3]; exact hr.df, hx.bsLen,
      hx.saved, hx.loc, by unfold SMem; rw [hdm3]; exact hm2, wb, h3, h4, hk0, hmi, ?_,
      hap k hk0 hkn, by rw [e313]; exact hr.r13, by rw [e3bx]; exact hr.rbx, by rw [e38]; exact hr.r8,
      by rw [e3bp]; exact hr.rbp, by rw [e315]; exact hr.r15, by rw [e314]; exact hr.r14, e312, e39,
      e3dx, e3cx⟩ hs1 hs2
    intro v hv
    obtain ⟨j, hj, rfl⟩ := hok.labSurj v hv
    exact hmi.nnt j hj

end Track4.Sp.Fn.TargetcellSg
