import Track4.Sp.Fn.IsautomSgRow

/-!
# `isautom_sg`: marking row `c`'s image and checking row `perm[c]`

From index 64 (stamp `stn`, every mark below it) to the end of the row (index 105) or a
failed check (index 90).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.IsautomSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

attribute [local instance] chunk053_layout

section Mark
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)

/-- The marks after `j` entries of row `c`: bounded by `stn`, equal to it exactly on the
images of those entries. -/
def MarkInv (c j stn : Nat) (mk : Nat → Int) : Prop :=
  ∀ x < (b .vmark1Sz).toNat, 0 ≤ mk x ∧ mk x ≤ stn ∧
    (mk x = stn ↔ ∃ j' < j, perm[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[c]! + j')]! = x)

/-- The registers through the two loops. -/
structure MR (c stn : Nat) (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  rbp : s.regs.rbp.toBitVec = pp
  r10 : s.regs.r10.toBitVec = L.d
  rcx : s.regs.rcx.toBitVec = L.e
  r9 : s.regs.r9.toBitVec = L.v
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 n
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 c
  r15 : s.regs.r15.toBitVec.setWidth 8 = 0#8
  r13 : s.regs.r13.toBitVec.setWidth 8 = 1#8
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)
  rdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1)
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 stn

/-- `L409b90` (index 71): entry `j` of row `c` to mark. -/
def MarkL (c j : Nat) (st : MachineState) : Prop :=
  st.pc = chunk053.toExecutable.addrOf 71 ∧ ∃ (vs : Nat → Int) (stn val0 : Nat) (mk : Nat → Int),
    LOk t G sg L perm b vs ∧ MR t G L pp b c stn st.data ∧ RowF G perm c ∧
    st.data.regs.rax.toBitVec = cellAddr 4 L.e (G.offsets[c]! + j) ∧
    st.data.regs.r14.toBitVec = cellAddr 4 L.e (G.offsets[c]! +
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) ∧
    st.data.regs.r8.toBitVec = BitVec.ofNat 64 G.offsets[perm[c]!]! ∧
    j < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c ∧ 1 ≤ stn ∧ stn ≤ 32000 ∧
    MarkInv G perm b c j stn mk ∧ 1 ≤ val0 ∧ val0 ≤ 32000 ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)

/-- `L409bb9` (index 86): entry `j` of row `perm[c]` to check. -/
def ChkL (c j : Nat) (st : MachineState) : Prop :=
  st.pc = chunk053.toExecutable.addrOf 86 ∧ ∃ (vs : Nat → Int) (stn val0 : Nat) (mk : Nat → Int),
    LOk t G sg L perm b vs ∧ MR t G L pp b c stn st.data ∧ RowF G perm c ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 j ∧
    st.data.regs.r8.toBitVec = cellAddr 4 L.e G.offsets[perm[c]!]! ∧
    j < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c ∧ 1 ≤ stn ∧ stn ≤ 32000 ∧
    MarkInv G perm b c ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) stn mk ∧
    (∀ j' < j, mk ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[perm[c]!]! + j')) = stn) ∧ 1 ≤ val0 ∧ val0 ≤ 32000 ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409be0`: `mov %r13d, %esi` (the stamp moved), on to the row's end. -/
theorem e103_spec (Q : MachineState → Prop) (c stn val0 : Nat) (mk : Nat → Int) (vs : Nat → Int)
    (s : MachineData)
    (Kn : ∀ st, Nxt t ra G sg L pp perm Z b c st → Eventually (step1 chunk053.toExecutable) Q st)
    (hL : LOk t G sg L perm b vs) (hR : MR t G L pp b c stn s) (hcn : c < n)
    (hM : MOk (b .vmark1Sz).toNat stn mk) (hok : RowsOk G perm (c + 1)) (hv1 : 1 ≤ val0)
    (hv2 : val0 ≤ 32000)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)) :
    Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 103⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine Kn _ ⟨rfl, vs, stn, val0, mk, hL, ⟨hR.df, hR.rsp, hR.rbp, hR.r10, hR.rcx, hR.r9, hR.rdi,
    hR.rdx, hR.r11, hR.r12, hR.r15, fun h => ?_⟩, hM, hv1, hv2, hcn, hok, hmem⟩
  exfalso
  have h' : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r13.toNat)) = 0#8 := h
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat,
    BitVec.setWidth_setWidth_of_le _ (by omega), hR.r13] at h'
  exact absurd h' (by decide)

open Hex.GraphIso.Nauty.Sparse (RowOk Image isautom_rows) in
theorem rows_succ {c : Nat} (hok : RowsOk G perm c) (h : RowOk (.ofGraph G) perm c) :
    RowsOk G perm (c + 1) := fun v hv hne => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
  · exact hok v hv hne
  · subst hv; exact h

/-- `offsets[c] + degree c = offsets[c + 1]`. -/
theorem off_deg {c : Nat} (hc : c < n) :
    G.offsets[c]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c = G.offsets[c + 1]! := by
  have := G.offset_mono (show c ≤ c + 1 by omega) (by omega : c + 1 ≤ n)
  show G.offsets[c]! + (G.offsets[c + 1]! - G.offsets[c]!) = _
  omega

open Hex.GraphIso.Nauty.Sparse (RowOk Image isautom_rows) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409b7a`: an empty row passes; otherwise set up the marking loop. -/
theorem m64_spec (Q : MachineState → Prop) (c : Nat) (s : MachineData)
    (Kn : ∀ st, Nxt t ra G sg L pp perm Z b c st → Eventually (step1 chunk053.toExecutable) Q st)
    (KM : ∀ st, MarkL t ra G sg L pp perm Z b c 0 st → Eventually (step1 chunk053.toExecutable) Q st)
    (h : At64 t ra G sg L pp perm Z b c ⟨s, chunk053.toExecutable.addrOf 64⟩) :
    Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 64⟩ := by
  obtain ⟨-, vs, stn, val0, mk, hL, hR, hF, hrdi, hrdx, hs1, hs2, hmk, hv1, hv2, hmem⟩ := h
  have hnl := hL.nlt
  have hdc := deg_le G hF.cn
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hz : (vt == BitVec.zero 64) =
      decide ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c = 0) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.and_self]
    rw [hR.rbx]; exact beq_zero_ofNat (by omega)
  clear_value vt
  simp (config := { zetaDelta := true }) only [hz]
  have hMR : MR t G L pp b c stn s := ⟨hR.df, hR.rsp, hR.rbp, hR.r10, hR.rcx, hR.r9, hR.r11, hR.r12,
    hR.r15, hR.r13, hR.rbx, hrdi, hrdx⟩
  by_cases hd0 : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c = 0
  · simp only [hd0, decide_true]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    have hpc := hL.perm c hF.cn
    have hod := off_deg G hpc
    rw [hF.deg, hd0] at hod
    exact e103_spec t ra G sg L pp perm Z b Q c stn val0 mk vs _ Kn hL ⟨hMR.df, hMR.rsp, hMR.rbp,
      hMR.r10, hMR.rcx, hMR.r9, hMR.r11, hMR.r12, hMR.r15, hMR.r13, hMR.rbx, hMR.rdi, hMR.rdx⟩ hF.cn
      ⟨hs1, hs2, fun x hx => ⟨(hmk x hx).1, Int.le_of_lt (hmk x hx).2⟩⟩
      (rows_succ G perm hF.ok ⟨hF.deg, fun e h1 h2 => by
        exfalso
        have h1' : G.offsets[perm[c]!]! ≤ e := h1
        have h2' : e < G.offsets[perm[c]! + 1]! := h2
        omega⟩) hv1 hv2 hmem
  · simp only [hd0, decide_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    kstep 4
    tactic =>
    refine KM _ ⟨rfl, vs, stn, val0, mk, hL, ⟨hMR.df, hMR.rsp, hMR.rbp,
      hMR.r10, hMR.rcx, hMR.r9, hMR.r11, hMR.r12, hMR.r15, hMR.r13, hMR.rbx, hMR.rdi, hMR.rdx⟩,
      hF, ?_, ?_, hR.r8, by omega, hs1, hs2,
      fun x hx => ⟨(hmk x hx).1, Int.le_of_lt (hmk x hx).2,
        ⟨fun h => absurd h (Int.ne_of_lt (hmk x hx).2),
          fun ⟨j', hj', _⟩ => absurd hj' (Nat.not_lt_zero _)⟩⟩, hv1, hv2, hmem⟩
    · saddr
      rw [hR.rcx, hR.r14, mulc, Nat.add_zero]
    · saddr
      simp only [Nat.shiftRight_zero, ofNat_toNat_bv]
      rw [hR.rcx, hR.rbx, hR.r14, ← BitVec.ofNat_add, mulc, Nat.add_comm _ G.offsets[c]!]

theorem mk_store_gen {m m' : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ST : Mem 64 → Prop}
    {p : BitVec 64} {mk : Nat → Int} {cap i : Nat}
    (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b (CellsAt 2 p mk cap) ST Z)) (hi : i < cap)
    {a : BitVec 64} {w w' : Int} (hm : m.storeInt a 2 w = m') (ha : a = cellAddr 2 p i) (hw : w = w') :
    m' =⋆ BodyMem r vs ra (IsoX G sg L pp perm b (CellsAt 2 p (upd mk i w') cap) ST Z) := by
  subst ha hw hm; exact mk_store h hi _

theorem mark_inv_step {c j stn : Nat} {mk : Nat → Int} (h : MarkInv G perm b c j stn mk)
    (hp : perm[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (G.offsets[c]! + j)]! <
      (b .vmark1Sz).toNat) :
    MarkInv G perm b c (j + 1) stn
      (upd mk perm[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (G.offsets[c]! + j)]! stn) := by
  intro x hx
  simp only [upd]
  split
  · rename_i hxe
    exact ⟨Int.natCast_nonneg _, Int.le_refl _, ⟨fun _ => ⟨j, Nat.lt_succ_self j, hxe.symm⟩,
      fun _ => rfl⟩⟩
  · rename_i hxe
    obtain ⟨h1, h2, h3⟩ := h x hx
    refine ⟨h1, h2, h3.trans ⟨fun ⟨j', hj', e⟩ => ⟨j', by omega, e⟩, fun ⟨j', hj', e⟩ => ⟨j', ?_, e⟩⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | hj'
    · exact hj'
    · subst hj'; exact absurd e.symm hxe

theorem nbr_lt {k : Nat} (hk : k < G.neighbors.size) :
    (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor k < n := by
  rw [Hex.GraphIso.Nauty.Sparse.Graph.neighbor_ofGraph G k hk]; exact (G.neighbors[k]).isLt

theorem cell_sub_beq (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (a + BitVec.ofNat 64 x - (a + BitVec.ofNat 64 y) == BitVec.zero 64) = decide (x = y) := by
  rw [show a + BitVec.ofNat 64 x - (a + BitVec.ofNat 64 y) = BitVec.ofNat 64 x - BitVec.ofNat 64 y
    by bv_omega]
  exact sub64_beq_zero hx hy

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409b90`: mark the image of entry `j` of row `c`. -/
theorem mark_step (Q : MachineState → Prop) (c j : Nat) (s : MachineData)
    (KM : j + 1 < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c →
      ∀ st, MarkL t ra G sg L pp perm Z b c (j + 1) st → Eventually (step1 chunk053.toExecutable) Q st)
    (KC : ∀ st, ChkL t ra G sg L pp perm Z b c 0 st → Eventually (step1 chunk053.toExecutable) Q st)
    (h : MarkL t ra G sg L pp perm Z b c j ⟨s, chunk053.toExecutable.addrOf 71⟩) :
    Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 71⟩ := by
  obtain ⟨-, vs, stn, val0, mk, hL, hR, hF, hrax, hr14, hr8, hj, hs1, hs2, hmk, hv1, hv2, hmem⟩ := h
  have hnl := hL.nlt
  have hdc := deg_le G hF.cn
  have hod := off_deg G hF.cn
  have hle := G.offset_le (show c + 1 ≤ n by have := hF.cn; omega)
  have hnde := hL.bnd.ndeLt
  have hk : G.offsets[c]! + j < G.neighbors.size := by omega
  have hw := nbr_lt G hk
  have hp := hL.perm _ hw
  have hcap := hL.ncap
  obtain ⟨F1, h1⟩ := e_load hmem hk
  obtain ⟨F2, h2⟩ := p_load hmem hw
  obtain ⟨F3, h3⟩ := mk_load hmem (i := perm[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[c]! + j)]!) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq h1 (by saddr; rw [hrax]; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4 (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (G.offsets[c]! + j) < 2 ^ 31
    by omega)]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h2 (by saddr; rw [hR.rbp, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sx4 (show perm[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[c]! + j)]! < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h3 (by saddr; rw [hR.rdi, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hV : Mem.storeInt _ _ _ _ = dm
  have hm := mk_store_gen ra G sg L pp perm Z b hmem (i := perm[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[c]! + j)]!) (by omega) hV (by saddr; rw [hR.rdi, mulc]) (w' := stn)
    (by rw [← UInt64.toNat_toBitVec, hR.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      toInt16 (by omega)])
  clear hV h1 F1 h2 F2 h3 F3 hmem
  sym =>
  kstep 1
  tactic =>
  rename_i va _ vc _
  have hva : va = cellAddr 4 L.e (G.offsets[c]! + j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [hrax]; simp only [cellAddr]; bv_omega
  clear_value va
  subst hva
  have hz : (vc == BitVec.zero 64) = decide (4 * (G.offsets[c]! + j + 1) =
      4 * (G.offsets[c]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [hr14]; simp only [cellAddr]; exact cell_sub_beq _ (by omega) (by omega)
  clear_value vc
  simp (config := { zetaDelta := true }) only [hz]
  have hinv := mark_inv_step G perm b hmk (stn := stn) (by omega)
  by_cases hj1 : j + 1 = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c
  · have hd : decide (4 * (G.offsets[c]! + j + 1) =
        4 * (G.offsets[c]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)) = true := by
      simp only [decide_eq_true_eq]; omega
    simp only [hd, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    kstep 3
    tactic =>
    refine KC _ ⟨rfl, vs, stn, val0, upd mk _ stn, hL, ⟨hR.df, hR.rsp, hR.rbp, hR.r10, hR.rcx,
      hR.r9, hR.r11, hR.r12, hR.r15, hR.r13, hR.rbx, hR.rdi, hR.rdx⟩, hF, ?_, ?_, by omega, hs1,
      hs2, hj1 ▸ hinv, fun j' hj' => absurd hj' (Nat.not_lt_zero _), hv1, hv2, hm⟩
    · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl
    · saddr
      rw [hR.rcx, hr8, mulc]
  · have hd : decide (4 * (G.offsets[c]! + j + 1) =
        4 * (G.offsets[c]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp only [hd, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    exact KM (by omega) _ ⟨rfl, vs, stn, val0, upd mk _ stn, hL, ⟨hR.df, hR.rsp, hR.rbp, hR.r10,
      hR.rcx, hR.r9, hR.r11, hR.r12, hR.r15, hR.r13, hR.rbx, hR.rdi, hR.rdx⟩, hF, rfl, hr14, hr8,
      by omega, hs1, hs2, hinv, hv1, hv2, hm⟩

theorem cmp16_beq {x : Int} {st : Nat} (h0 : 0 ≤ x) (h1 : x ≤ st) (h2 : st < 2 ^ 15) :
    (BitVec.ofNat 16 st - BitVec.ofInt 16 x == BitVec.zero 16) = decide (x = st) := by
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [BitVec.ofInt_natCast]
  have hy : y ≤ st := by omega
  by_cases h : y = st
  · subst h; simp
  · have hne : (BitVec.ofNat 16 st - BitVec.ofNat 16 y == BitVec.zero 16) = false := by
      rw [beq_eq_false_iff_ne]; intro he; apply h
      have := congrArg BitVec.toNat he
      simp [BitVec.toNat_sub] at this; omega
    rw [hne, eq_comm, decide_eq_false_iff_not]; omega

open Hex.GraphIso.Nauty.Sparse (RowOk Image isautom_rows) in
/-- All of row `perm[c]` checked: row `c` passes. -/
theorem rowok_of_chk {c stn : Nat} {mk : Nat → Int} (hF : RowF G perm c) (hpc : perm[c]! < n)
    (hcap : n ≤ (b .vmark1Sz).toNat)
    (hinv : MarkInv G perm b c ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) stn mk)
    (hchk : ∀ j' < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c,
      mk ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (G.offsets[perm[c]!]! + j')) = stn) :
    RowOk (.ofGraph G) perm c := by
  refine ⟨hF.deg, fun e h1 h2 => ?_⟩
  have h1' : G.offsets[perm[c]!]! ≤ e := h1
  have h2' : e < G.offsets[perm[c]! + 1]! := h2
  have hop := off_deg G hpc
  have hoc := off_deg G hF.cn
  have hdeg := hF.deg
  have hle := G.offset_le (show perm[c]! + 1 ≤ n by omega)
  have hm := hchk (e - G.offsets[perm[c]!]!) (by omega)
  rw [show G.offsets[perm[c]!]! + (e - G.offsets[perm[c]!]!) = e by omega] at hm
  have hw := nbr_lt G (show e < G.neighbors.size by omega)
  obtain ⟨j'', hj'', he⟩ := ((hinv _ (by omega)).2.2).mp hm
  exact ⟨G.offsets[c]! + j'', Nat.le_add_right _ _, by
    show G.offsets[c]! + j'' < G.offsets[c + 1]!; omega, he⟩

open Hex.GraphIso.Nauty.Sparse (RowOk Image isautom_rows) in
/-- An entry of row `perm[c]` unmarked: row `c` fails. -/
theorem not_rowok {c j stn : Nat} {mk : Nat → Int} (hF : RowF G perm c) (hpc : perm[c]! < n)
    (hcap : n ≤ (b .vmark1Sz).toNat) (hj : j < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)
    (hinv : MarkInv G perm b c ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) stn mk)
    (hne : mk ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (G.offsets[perm[c]!]! + j)) ≠ stn) :
    ¬ RowOk (.ofGraph G) perm c := by
  rintro ⟨-, hr⟩
  have hop := off_deg G hpc
  have hoc := off_deg G hF.cn
  have hdeg := hF.deg
  have hle := G.offset_le (show perm[c]! + 1 ≤ n by omega)
  obtain ⟨e', h1, h2, he⟩ := hr (G.offsets[perm[c]!]! + j) (Nat.le_add_right _ _) (by
    show G.offsets[perm[c]!]! + j < G.offsets[perm[c]! + 1]!; omega)
  have h1' : G.offsets[c]! ≤ e' := h1
  have h2' : e' < G.offsets[c + 1]! := h2
  have hw := nbr_lt G (show G.offsets[perm[c]!]! + j < G.neighbors.size by omega)
  refine hne (((hinv _ (by omega)).2.2).mpr ⟨e' - G.offsets[c]!, by omega, ?_⟩)
  rw [show G.offsets[c]! + (e' - G.offsets[c]!) = e' by omega]; exact he

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409bb9`: check entry `j` of row `perm[c]`. -/
theorem chk_step (Q : MachineState → Prop) (c j : Nat) (s : MachineData)
    (hQ : ∀ st, Fin0 t ra G sg L pp perm Z b st → Q st)
    (Kn : ∀ st, Nxt t ra G sg L pp perm Z b c st → Eventually (step1 chunk053.toExecutable) Q st)
    (KC : j + 1 < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c →
      ∀ st, ChkL t ra G sg L pp perm Z b c (j + 1) st → Eventually (step1 chunk053.toExecutable) Q st)
    (h : ChkL t ra G sg L pp perm Z b c j ⟨s, chunk053.toExecutable.addrOf 86⟩) :
    Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 86⟩ := by
  obtain ⟨-, vs, stn, val0, mk, hL, hR, hF, hrax, hr8, hj, hs1, hs2, hinv, hchk, hv1, hv2, hmem⟩ := h
  have hnl := hL.nlt
  have hpc := hL.perm c hF.cn
  have hdc := deg_le G hF.cn
  have hop := off_deg G hpc
  have hdeg := hF.deg
  have hle := G.offset_le (show perm[c]! + 1 ≤ n by omega)
  have hnde := hL.bnd.ndeLt
  have hk : G.offsets[perm[c]!]! + j < G.neighbors.size := by omega
  have hw := nbr_lt G hk
  have hcap := hL.ncap
  obtain ⟨F1, h1⟩ := e_load hmem hk
  obtain ⟨F3, h3⟩ := mk_load hmem (i := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[perm[c]!]! + j)) (by omega)
  have hb := hinv _ (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[perm[c]!]! + j) < (b .vmark1Sz).toNat by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq h1 (by saddr; rw [hr8, hrax, mulc]; simp only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4 (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[perm[c]!]! + j) < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h3 (by saddr; rw [hR.rdi, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt _
  have hz : (vt == BitVec.zero 16) = decide (mk ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[perm[c]!]! + j)) = stn) := by
    have hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 stn := hR.rdx
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofInt_ofBytes_toBytes 16 2 rfl]
    rw [← UInt64.toNat_toBitVec, hrdx, ofNatW_of64 16 (by omega)]
    exact cmp16_beq hb.1 hb.2.1 (by omega)
  clear_value vt
  simp (config := { zetaDelta := true }) only [hz]
  by_cases hmw : mk ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[perm[c]!]! + j)) = stn
  · simp only [hmw, decide_true]
    have hchk' : ∀ j' < j + 1, mk ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
        (G.offsets[perm[c]!]! + j')) = stn := fun j' hj' => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | hj'
      · exact hchk j' hj'
      · subst hj'; exact hmw
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    kstep 3
    tactic =>
    rename_i va _ vc _
    have hva : va = BitVec.ofNat 64 (j + 1) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
      rw [hrax, BitVec.ofNat_add, BitVec.add_comm]
    clear_value va
    subst hva
    have hz2 : (vc == BitVec.zero 64) =
        decide (j + 1 = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
      rw [hR.rbx]; exact sub64_beq_zero (by omega) (by omega)
    clear_value vc
    simp (config := { zetaDelta := true }) only [hz2]
    by_cases hj1 : j + 1 = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c
    · simp only [hj1, decide_true]
      sym =>
      kstep 1
      tactic =>
      simp only [ite_true]
      sym =>
      kstep 0
      tactic =>
      exact e103_spec t ra G sg L pp perm Z b Q c stn val0 mk vs _ Kn hL ⟨hR.df, hR.rsp, hR.rbp,
        hR.r10, hR.rcx, hR.r9, hR.r11, hR.r12, hR.r15, hR.r13, hR.rbx, hR.rdi, hR.rdx⟩ hF.cn
        ⟨hs1, hs2, fun x hx => ⟨(hinv x hx).1, (hinv x hx).2.1⟩⟩
        (rows_succ G perm hF.ok (rowok_of_chk G perm b hF hpc hcap hinv (hj1 ▸ hchk'))) hv1 hv2 hmem
    · simp only [hj1, decide_false]
      sym =>
      kstep 1
      tactic =>
      simp only [Bool.false_eq_true, ite_false]
      sym =>
      kstep 0
      tactic =>
      exact KC (by omega) _ ⟨rfl, vs, stn, val0, mk, hL, ⟨hR.df, hR.rsp, hR.rbp,
        hR.r10, hR.rcx, hR.r9, hR.r11, hR.r12, hR.r15, hR.r13, hR.rbx, hR.rdi, hR.rdx⟩, hF, rfl, hr8,
        by omega, hs1, hs2, hinv, hchk', hv1, hv2, hmem⟩
  · simp only [hmw, decide_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    tactic =>
    exact st90_spec t ra G sg L pp perm Z b Q hQ
      (res_false G perm hF.cn hF.ne (not_rowok G perm b hF hpc hcap hj hinv hmw) hL.perm) vs hL.sv _
      hR.rsp hR.df stn val0 mk ⟨hs1, hs2, fun x hx => ⟨(hinv x hx).1, (hinv x hx).2.1⟩⟩ hR.rdx hmem

/-- The checking loop. -/
theorem chk_loop (Q : MachineState → Prop) (c : Nat)
    (hQ : ∀ st, Fin0 t ra G sg L pp perm Z b st → Q st)
    (Kn : ∀ st, Nxt t ra G sg L pp perm Z b c st → Eventually (step1 chunk053.toExecutable) Q st) :
    ∀ k j st, (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c - j = k →
      ChkL t ra G sg L pp perm Z b c j st → Eventually (step1 chunk053.toExecutable) Q st := by
  intro k
  induction k with
  | zero => intro j st hk h; have := h.2.choose_spec.choose_spec.choose_spec.choose_spec; omega
  | succ k ih =>
    intro j ⟨d, pc⟩ hk h
    have hpc := h.1
    simp only at hpc
    subst hpc
    exact chk_step t ra G sg L pp perm Z b Q c j d hQ Kn
      (fun _ st h' => ih (j + 1) st (by omega) h') h

/-- The marking loop. -/
theorem mark_loop (Q : MachineState → Prop) (c : Nat)
    (KC : ∀ st, ChkL t ra G sg L pp perm Z b c 0 st → Eventually (step1 chunk053.toExecutable) Q st) :
    ∀ k j st, (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c - j = k →
      MarkL t ra G sg L pp perm Z b c j st → Eventually (step1 chunk053.toExecutable) Q st := by
  intro k
  induction k with
  | zero => intro j st hk h; have := h.2.choose_spec.choose_spec.choose_spec.choose_spec; omega
  | succ k ih =>
    intro j ⟨d, pc⟩ hk h
    have hpc := h.1
    simp only at hpc
    subst hpc
    exact mark_step t ra G sg L pp perm Z b Q c j d
      (fun _ st h' => ih (j + 1) st (by omega) h') KC h

/-- Row `c` from index 64: on to its end, or return 0. -/
theorem tail_spec (Q : MachineState → Prop) (c : Nat)
    (hQ : ∀ st, Fin0 t ra G sg L pp perm Z b st → Q st)
    (Kn : ∀ st, Nxt t ra G sg L pp perm Z b c st → Eventually (step1 chunk053.toExecutable) Q st)
    (st : MachineState) (h : At64 t ra G sg L pp perm Z b c st) :
    Eventually (step1 chunk053.toExecutable) Q st := by
  obtain ⟨d, pc⟩ := st
  have hpc := h.1
  simp only at hpc
  subst hpc
  exact m64_spec t ra G sg L pp perm Z b Q c d Kn
    (fun st h' => mark_loop t ra G sg L pp perm Z b Q c
      (fun st' h'' => chk_loop t ra G sg L pp perm Z b Q c hQ Kn _ 0 st' rfl h'') _ 0 st rfl h') h

end Mark
end Track4.Sp.Fn.IsautomSg