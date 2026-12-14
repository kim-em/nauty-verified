import Track4.Sp.Fn.Harness.SparsenautyLoop

/-!
# `sparsenauty`'s entry (chunk 69, directives 0..30)

The six pushes and `sub $0x38`, the `stats` spill, the dispatch check (`options->dispatch ==
&dispatch_sparse`, so the `fwrite`/`exit` at `L40d700` is not reached), `m = SETWORDSNEEDED(n)`,
`digraph = 0` (so the scan is entered), `n > 0` (so the scan's first row is read).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.SN
open Track4.Sparse Track4.Sp.NautyState Track4.Sp.Fn Track4.Sp.NautyTop
open Track4.SparseDispatch (NausparseF nausparseR SgLoc SgAt)

theorem fr_vc_store {m : Mem 64} {r : BitVec 64} {f : FV} {W : Mem 64 → Prop}
    (h : m =⋆ Fr r f ⋆ W) {i : Nat} (hi : i < 9) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 72) i) (v : Int) :
    m.storeInt a 8 v =⋆ Fr r { f with vc := upd f.vc i v } ⋆ W := by
  subst ha
  unfold Fr at h ⊢
  rw [sep_assoc] at h ⊢
  exact CellsAt.store h hi v

theorem dsp0 : BitVec.ofInt 64 (Int64.toInt 0) = 0#64 := by decide
theorem dsp4 : BitVec.ofInt 64 (Int64.toInt 4) = 4#64 := by decide
theorem dsp8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide
theorem dsp16 : BitVec.ofInt 64 (Int64.toInt 16) = 16#64 := by decide
theorem dsp20 : BitVec.ofInt 64 (Int64.toInt 20) = 20#64 := by decide
theorem dsp24 : BitVec.ofInt 64 (Int64.toInt 24) = 24#64 := by decide
theorem dsp32 : BitVec.ofInt 64 (Int64.toInt 32) = 32#64 := by decide
theorem dsp48 : BitVec.ofInt 64 (Int64.toInt 48) = 48#64 := by decide
theorem dsp104 : BitVec.ofInt 64 (Int64.toInt 104) = 104#64 := by decide
theorem dsp112 : BitVec.ofInt 64 (Int64.toInt 112) = 112#64 := by decide
theorem ofInt0 : BitVec.ofInt 64 0 = 0#64 := rfl

/-- Normalise a stack address and close it. -/
syntax "snaddr" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| snaddr [$ts,*]) => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat_u64,
      ofInt0, BitVec.add_zero, dsp0, dsp4, dsp8, dsp16, dsp20, dsp24, dsp32, dsp48, dsp104, $ts,*]; bv_omega))

/-- Focus a piece of `Mm`. -/
syntax "snfocus" term : tactic
macro_rules
  | `(tactic| snfocus $h) =>
    `(tactic| (have h' := $h; unfold Mm Fr Up Xs SArgs at h'; (try dsimp only at h'); refine ⟨?F, ?h⟩; case h => ecancel))

/-- The frame is set up: `rsp = r - 104`, the memory, the saved registers and `stats` in their
slots. -/
structure Base (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = L.r - 104
  df : s.df = false
  rom : s.rom = t.rom
  mem : ∃ f : FV, SavedVc t f.vc ∧ f.sv = t.regs.r9.toBitVec.toInt ∧ s.dmem =⋆ Mm L f ov nb Z

section Entry
attribute [local instance] chunk069_layout

set_option maxHeartbeats 4000000 in
theorem entry_seg1 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop)
    (hcall : SysV.Call (160 + L.K) (Xs L ov nb Z) L.ra t) (hr : t.regs.rsp.toBitVec = L.r)
    (hK : L.K < 2 ^ 60) (hov_disp : ov .dispatch = ptr dispA)
    (hr8 : t.regs.r8.toBitVec = optA) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 10 ∧ Base t L ov nb Z st.data ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rsi = t.regs.rsi ∧
        st.data.regs.rdx = t.regs.rdx ∧ st.data.regs.rcx = t.regs.rcx ∧
        st.data.regs.r8 = t.regs.r8)
      ⟨t, chunk069.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  rw [hr] at hmem
  obtain ⟨⟨va, vz, vc0, b, c, sv⟩, hm0⟩ := entry_mem L hK hmem
  obtain ⟨F8, hF8⟩ := vc_load hm0 (i := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF8 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a8
  have ha8 : a8 = cellAddr 8 (L.r - 72) 8 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a8; subst ha8
  have hm1 := fr_vc_store hm0 (i := 8) (by omega) rfl t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  obtain ⟨F7, hF7⟩ := vc_load hm1 (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF7 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a7
  have ha7 : a7 = cellAddr 8 (L.r - 72) 7 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a7; subst ha7
  have hm2 := fr_vc_store hm1 (i := 7) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  obtain ⟨F6, hF6⟩ := vc_load hm2 (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF6 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a6
  have ha6 : a6 = cellAddr 8 (L.r - 72) 6 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a6; subst ha6
  have hm3 := fr_vc_store hm2 (i := 6) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  obtain ⟨F5, hF5⟩ := vc_load hm3 (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (L.r - 72) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a5; subst ha5
  have hm4 := fr_vc_store hm3 (i := 5) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  obtain ⟨F4, hF4⟩ := vc_load hm4 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (L.r - 72) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a4; subst ha4
  have hm5 := fr_vc_store hm4 (i := 4) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  obtain ⟨F3, hF3⟩ := vc_load hm5 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF3 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (L.r - 72) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a3; subst ha3
  have hm6 := fr_vc_store hm5 (i := 3) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  have hmA : dm6 =⋆ Mm L ⟨va, vz, upd (upd (upd (upd (upd (upd vc0 8 t.regs.r15.toBitVec.toInt) 7
      t.regs.r14.toBitVec.toInt) 6 t.regs.r13.toBitVec.toInt) 5 t.regs.r12.toBitVec.toInt) 4
      t.regs.rbp.toBitVec.toInt) 3 t.regs.rbx.toBitVec.toInt, b, c, sv⟩ ov nb Z := hm6
  have hsav : SavedVc t (upd (upd (upd (upd (upd (upd vc0 8 t.regs.r15.toBitVec.toInt) 7
      t.regs.r14.toBitVec.toInt) 6 t.regs.r13.toBitVec.toInt) 5 t.regs.r12.toBitVec.toInt) 4
      t.regs.rbp.toBitVec.toInt) 3 t.regs.rbx.toBitVec.toInt) := by
    simp [SavedVc, upd]
  generalize upd (upd (upd (upd (upd (upd vc0 8 t.regs.r15.toBitVec.toInt) 7
      t.regs.r14.toBitVec.toInt) 6 t.regs.r13.toBitVec.toInt) 5 t.regs.r12.toBitVec.toInt) 4
      t.regs.rbp.toBitVec.toInt) 3 t.regs.rbx.toBitVec.toInt = vc at hsav hmA
  clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hF3 hF4 hF5 hF6 hF7 hF8
  obtain ⟨Fs, hFs⟩ : ∃ F, dm6 =⋆ cell 8 (L.r - 96) sv ⋆ F := by snfocus hmA
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hFs (by snaddr [hr])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vsp _
  have hvsp : vsp = L.r - 104 := by snaddr [hr]
  clear_value vsp; subst hvsp
  generalize hA7 : Mem.storeInt dm6 _ 8 _ = dm7
  have hm7 := hA7 ▸ mm_sv_store hmA (by snaddr []) _
  clear hA7
  obtain ⟨Fo, hFo⟩ : ∃ F, dm7 =⋆ optR.At ov ⋆ F := by snfocus hm7
  have hdsp := optR.load hFo .dispatch
  rw [hov_disp] at hdsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hdsp (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, hr8, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero]
      rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i stc
  have hz : stc.zf = true := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl]
    decide
  clear_value stc
  sym =>
  kstep 1
  tactic =>
  simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ⟨rfl, hdf, rfl, ⟨_, hsav, ?_, hm7⟩⟩, rfl, rfl, rfl, rfl, rfl⟩
  simp only [ofNat_u64, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- What the scan and the allocation keep: the frame, `digraph = 0` in `ebp`, `m` in `r12`,
`n` in `r8`, the arguments in their homes. -/
structure Mid (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n : Nat) (s : MachineData) : Prop where
  base : Base t L ov nb Z s
  rbx : s.regs.rbx = t.regs.r8
  rbp : s.regs.rbp.toBitVec = 0
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (setwords n)
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.rsi
  r15 : s.regs.r15 = t.regs.rdx
  r10 : s.regs.r10 = t.regs.rcx
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n

theorem Mid.kept {t : MachineData} {L : Loc} {ov : OptF → Int} {nb : NausparseF → Int}
    {Z : Mem 64 → Prop} {n : Nat} {s d : MachineData} (h : Mid t L ov nb Z n s) (hk : Kept s d) :
    Mid t L ov nb Z n d := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, -, -, -, -⟩ := hk
  obtain ⟨⟨b1, b2, b3, b4⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨⟨by rw [e4]; exact b1, by rw [e3]; exact b2, by rw [e2]; exact b3, by rw [e1]; exact b4⟩,
    by rw [e5]; exact h1, by rw [e6]; exact h2, by rw [e7]; exact h3, by rw [e8]; exact h4,
    by rw [e9]; exact h5, by rw [e10]; exact h6, by rw [e12]; exact h7, by rw [e11]; exact h8⟩

theorem dig0 : BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (0 : Int)))) = 0#64 := by
  decide

theorem nv_val {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (n : Int)))) =
      BitVec.ofNat 64 n := by
  rw [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 4000000 in
/-- `rbx = options`, `r8d = g->nv`, the argument moves, `ebp = digraph = 0`. -/
theorem entry_seg2 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (s : MachineData) (hb : Base t L ov nb Z s) (sg : BitVec 64) (n : Nat)
    (hdi : s.regs.rdi = t.regs.rdi) (hsi : s.regs.rsi = t.regs.rsi) (hdx : s.regs.rdx = t.regs.rdx)
    (hcx : s.regs.rcx = t.regs.rcx) (h8 : s.regs.r8 = t.regs.r8)
    (hr8 : t.regs.r8.toBitVec = optA) (hsg : t.regs.rdi.toBitVec = sg)
    (hov_dig : ov .digraph = 0) (hn : n < 2 ^ 31)
    (hnv : ∃ F, s.dmem =⋆ cell 4 (sg + 16) n ⋆ F) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 17 ∧ Base t L ov nb Z st.data ∧
        st.data.regs.rbx = t.regs.r8 ∧ st.data.regs.rbp.toBitVec = 0 ∧
        st.data.regs.r13 = t.regs.rdi ∧ st.data.regs.r14 = t.regs.rsi ∧
        st.data.regs.r15 = t.regs.rdx ∧ st.data.regs.r10 = t.regs.rcx ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 n ∧ st.data.regs.rdi = t.regs.rdi)
      ⟨s, chunk069.toExecutable.addrOf 10⟩ := by
  obtain ⟨f, hsav, hsv, hmA⟩ := hb.mem
  obtain ⟨Fn, hFn⟩ := hnv
  obtain ⟨Fo, hFo⟩ : ∃ F, s.dmem =⋆ optR.At ov ⋆ F := by snfocus hmA
  have hdg := optR.load hFo .digraph
  rw [hov_dig] at hdg
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hFn (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, hdi, hsg, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero, dsp16]; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [nv_val hn]
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq hdg (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, h8, hr8, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero, dsp4]
      rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [show optR.width OptF.digraph = 4 from rfl, dig0]
  sym =>
  kstep 2
  tactic =>
  exact .done _ ⟨rfl, ⟨hb.rsp, hb.df, hb.rom, ⟨f, hsav, hsv, hmA⟩⟩, h8, rfl, hdi, hsi, hdx, hcx,
    rfl, hdi⟩

/-- After `entry_seg2`. -/
structure Mid0 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n : Nat) (s : MachineData) : Prop where
  base : Base t L ov nb Z s
  rbx : s.regs.rbx = t.regs.r8
  rbp : s.regs.rbp.toBitVec = 0
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.rsi
  r15 : s.regs.r15 = t.regs.rdx
  r10 : s.regs.r10 = t.regs.rcx
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n
  rdi : s.regs.rdi = t.regs.rdi

set_option maxHeartbeats 4000000 in
/-- `lea -1(%r8), %r12d`. -/
theorem lea17 (s : MachineData) (n : Nat) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n)
    (hn0 : 0 < n) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 18 ∧ ∃ v : UInt64,
        v.toBitVec = BitVec.ofNat 64 (n - 1) ∧ st.data = { s with regs := { s.regs with r12 := v } })
      ⟨s, chunk069.toExecutable.addrOf 17⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, _, ?_, rfl⟩
  simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, hr8, Nat.shiftRight_zero,
    BitVec.ofInt_toInt, BitVec.setWidth_eq, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero]
  rw [show BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 from rfl, ofInt0, BitVec.add_zero,
    show n = (n - 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 1 + -1#64 = 0#64 from rfl, BitVec.add_zero, show n - 1 + 1 - 1 = n - 1 by omega]
  apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 4000000 in
/-- `sar $6, %r12d; add $1, %r12d`. -/
theorem sar18 (s : MachineData) (n : Nat) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (n - 1))
    (hn0 : 0 < n) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 20 ∧ ∃ (v : UInt64) (stc : StatusFlags),
        v.toBitVec = BitVec.ofNat 64 (setwords n) ∧
          st.data = { s with regs := { s.regs with r12 := v }, status := stc })
      ⟨s, chunk069.toExecutable.addrOf 18⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, _, _, ?_, rfl⟩
  have hr12n : s.regs.r12.toNat = n - 1 := by
    rw [← UInt64.toNat_toBitVec, hr12, BitVec.toNat_ofNat]; omega
  simp (config := { zetaDelta := true }) only [hr12n, sar6 (show n - 1 < 2 ^ 31 by omega),
    Nat.shiftRight_zero, ofNat_toNat_bv, low32_64]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sw_ofNat {k : Nat} (hk : k < 2 ^ 31) :
    (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofInt 32 (k : Int) := by
  rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp <;> omega

theorem ofInt_ptr (p : BitVec 64) : BitVec.ofInt 64 (ptr p) = p := by
  rw [ptr, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxHeartbeats 4000000 in
/-- `test %ebp; jne` (not taken: `digraph = 0`), `v`, `d`, `e` of `g`, `test %r8d; jle` (not
taken: `n > 0`), `r11 = n`, `rdx = 0`. -/
theorem entry_seg4 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n : Nat) (s : MachineData) (hm : Mid0 t L ov nb Z n s)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (setwords n)) (hn0 : 0 < n) (hn : n < 2 ^ 31)
    (sg V D E : BitVec 64) (hsg : t.regs.rdi.toBitVec = sg)
    (hv : ∃ F, s.dmem =⋆ cell 8 (sg + 8) (ptr V) ⋆ F)
    (hd : ∃ F, s.dmem =⋆ cell 8 (sg + 24) (ptr D) ⋆ F)
    (he : ∃ F, s.dmem =⋆ cell 8 (sg + 32) (ptr E) ⋆ F) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 26 ∧ Mid t L ov nb Z n st.data ∧
        st.data.regs.rdi.toBitVec = V ∧
        st.data.regs.r9.toBitVec = D ∧ st.data.regs.rsi.toBitVec = E ∧
        st.data.status.zf = false ∧ st.data.status.sf = st.data.status.of)
      ⟨s, chunk069.toExecutable.addrOf 20⟩ := by
  obtain ⟨Fv, hFv⟩ := hv
  obtain ⟨Fd, hFd⟩ := hd
  obtain ⟨Fe, hFe⟩ := he
  have hrbp := hm.rbp
  have hr8 := hm.r8
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#32 := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.shiftRight_zero, hrbp]
    rfl
  clear_value vt; subst hvt
  simp only [show (!(0#32 == BitVec.zero 32)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFv (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, hm.rdi, hsg, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero, dsp8]; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFd (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, hm.r13, hsg, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero, dsp24]; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFe (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, hm.r13, hsg, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero, dsp32]; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, ofInt_ptr]
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, ⟨⟨hm.base.rsp, hm.base.df, hm.base.rom, hm.base.mem⟩, hm.rbx, hm.rbp, hr12, hm.r13, hm.r14, hm.r15, hm.r10, hr8⟩,
    rfl, rfl, rfl, ?_, ?_⟩
  · simp (config := { zetaDelta := true }) only [ofNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.shiftRight_zero,
      BitVec.and_self, hr8]
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n by
      apply BitVec.eq_of_toNat_eq; simp <;> omega]
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · simp (config := { zetaDelta := true }) only [ofNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.shiftRight_zero,
      BitVec.and_self, hr8]
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n by
      apply BitVec.eq_of_toNat_eq; simp <;> omega]
    rw [BitVec.msb_eq_decide]; simp; omega

set_option maxHeartbeats 4000000 in
/-- `jle` (not taken: `n > 0`), `r11 = n`, `rdx = 0`. -/
theorem entry_seg5 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n : Nat) (s : MachineData) (hm : Mid t L ov nb Z n s) (hn : n < 2 ^ 31)
    (hzf : s.status.zf = false) (hsf : s.status.sf = s.status.of) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 30 ∧ Mid t L ov nb Z n st.data ∧
        st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rsi = s.regs.rsi ∧
        st.data.dmem = s.dmem ∧
        st.data.regs.rdx.toBitVec = BitVec.ofNat 64 0 ∧
        st.data.regs.r11.toBitVec = BitVec.ofNat 64 n)
      ⟨s, chunk069.toExecutable.addrOf 26⟩ := by
  have hr8 := hm.r8
  sym =>
  kstep 1
  tactic =>
  simp only [hzf, hsf, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, ⟨⟨hm.base.rsp, hm.base.df, hm.base.rom, hm.base.mem⟩, hm.rbx, hm.rbp, hm.r12,
    hm.r13, hm.r14, hm.r15, hm.r10, hm.r8⟩, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl
  · have hr8n : s.regs.r8.toNat = n := by
      rw [← UInt64.toNat_toBitVec, hr8, BitVec.toNat_ofNat]; omega
    simp (config := { zetaDelta := true }) only [hr8n]
    exact sext_small hn

end Entry

end Track4.Sp.Fn.Harness.SN
