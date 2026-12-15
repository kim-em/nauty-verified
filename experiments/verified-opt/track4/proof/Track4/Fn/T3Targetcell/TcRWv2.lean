import Track4.Fn.T3Targetcell.TcRWv

/-!
# `TSegWv` (part 2): the pair-build loop, the frame loads, the per-`v1` scans.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track3.Refine (at_eq store_eq idx_addrK cond_g32 cond_l64 cond_le64 toInt_ofNat64
  toInt_ofNat32 ofInt_ofBytes_toBytes jb_cond setWidth32_ofNat)

set_option linter.unusedSimpArgs false

theorem wvPairs_step (P : TP) (st j : Nat) (ws : Nat → BitVec 64) (hsj : st ≤ j)
    (h : WvPairs P st ws (j - st)) : WvPairs P st (wvW P st j ws) (j + 1 - st) := by
  intro i hi
  unfold wvW upd
  by_cases hij : i = j - st
  · subst hij
    simp only [show 2 * (j - st) ≠ 2 * (j - st) + 1 by omega, ↓reduceIte, if_true,
      show st + (j - st) = j by omega]
    exact ⟨trivial, trivial⟩
  · have := h i (by omega)
    simp only [show 2 * i ≠ 2 * (j - st) + 1 by omega, show 2 * i ≠ 2 * (j - st) by omega,
      show 2 * i + 1 ≠ 2 * (j - st) + 1 by omega, show 2 * i + 1 ≠ 2 * (j - st) by omega,
      ↓reduceIte]
    exact this

section
variable [WellFormedLayout t3tcRProg]

theorem wvb_loop (t : MachineData) (P : TP) (s0 : St) (fr : SF → Int)
    (hF : Fx P) (st v2 e : Nat) (hen : e < P.n) (hM : 2 * (e + 1 - st) ≤ P.M) :
    ∀ (k j : Nat) (ws : Nat → BitVec 64) (d : MachineData),
      At t P { s0 with ws := ws } fr d → MapWvb P st v2 e j d → st ≤ j → j ≤ e → e + 1 - j ≤ k →
      WvPairs P st ws (j - st) →
      Eventually (step1 t3tcRProg.toExecutable)
        (fun q => q.pc = rA 90 ∧ ∃ w, WvPairs P st w (e + 1 - st) ∧
          At t P { s0 with ws := w } fr q.data ∧ MapWvb P st v2 e (e + 1) q.data)
        ⟨d, rA rWvb⟩ := by
  intro k
  induction k with
  | zero => intro j ws d _ _ h1 h2 h3; omega
  | succ k ih =>
    intro j ws d ha hm hsj hje hk hp
    refine eventually_trans _ _ _ _
      (wvb_iter t P { s0 with ws := ws } fr d hF st v2 e j ha hm (by omega) hsj hje hen (by omega)) ?_
    rintro ⟨qd, qpc⟩ (⟨hc, hpc, hA, hM'⟩ | ⟨hc, hpc, hA, hM'⟩)
    · simp only at hpc
      subst hpc
      exact ih (j + 1) _ qd hA hM' (by omega) (by omega) (by omega) (wvPairs_step P st j ws hsj hp)
    · simp only at hpc
      subst hc
      exact .done _ ⟨hpc, _, wvPairs_step P st j ws hsj hp, hA, hM'⟩

set_option maxHeartbeats 1000000 in
theorem wv_head (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (st v2 e lo hi : Nat) (ha : At t P s fr d) (hm : MapW1 P st v2 e lo hi d) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rA rWvb ∧ At t P s fr q.data ∧ MapWvb P st v2 e st q.data)
      ⟨d, rA rWv⟩ := by
  have h1 := fr_load ha.mem .ws
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .ws rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  have hp : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fr SF.ws))) = P.pS := by
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.ws, ptrI, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨hm.c.rax, hm.rsi, ?_, ?_, ?_, hm.c.r12, hm.c.rdx, hm.c.rbx, hm.c.r15⟩⟩
  · simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero]
    exact hm.c.rax
  · simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero]
    exact hp
  · simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero,
      Nat.sub_self, Nat.mul_zero]
    rw [hp]; exact (BitVec.add_zero _).symm

/-- `.Ltr_Wv4`: `rcx` v1, `rdx` c2, `r12` g, `r11` wpc, `rbp` m, `r13` workset + 16 (pair 1),
`r14` workset + 16 k (the end of the pairs), `rbx` v2, `r15` bucket. -/
structure MapWv4 (P : TP) (nnt st e v2 v1 : Nat) (c2 : Int) (d : MachineData) : Prop where
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 v1
  rdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 c2
  r12 : d.regs.r12.toBitVec = P.g
  r11 : d.regs.r11.toBitVec = P.pW + BitVec.ofNat 64 (4 * nnt)
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 P.M
  r13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 16
  r14 : d.regs.r14.toBitVec = P.pS + BitVec.ofNat 64 (16 * (e + 1 - st))
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB

set_option maxHeartbeats 1000000 in
theorem wv_mid (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt st v2 e : Nat) (ha : At t P s fr d) (hN : FrNnt P fr nnt)
    (hm : MapWvb P st v2 e (e + 1) d) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rA rWv4 ∧ At t P s fr q.data ∧ MapWv4 P nnt st e v2 0 0 q.data)
      ⟨d, rA 90⟩ := by
  have hg := fr_load ha.mem SF.g
  have hw := fr_load ha.mem SF.wpc
  have hmm := fr_load ha.mem SF.m
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg ?_
    tsimp
    exact slot_eq0 ha.rsp
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw ?_
    tsimp; exact slot_eq ha.rsp .wpc rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hmm ?_
    tsimp; exact slot_eq ha.rsp .m rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, hN.wpc,
    ha.fix.m, ha.fix.g, BitVec.ofInt_toInt, BitVec.ofInt_natCast, Track4.Fn.ofNat_toNat_u64,
    Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, BitVec.setWidth_eq]
  rename_i v13 _ x _
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
  have h13 : v13 = P.pS + BitVec.ofNat 64 16 := by
    simp (config := {zetaDelta := true}) only [v13, Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero,
      hm.r13]
    first | rfl | exact BitVec.add_comm _ _
  clear_value x v13; subst hx h13
  refine .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨rfl, ?_, rfl, rfl, rfl, rfl, ?_, hm.rbx, hm.r15⟩⟩
  · rw [hm.rdx]; rfl
  · exact hm.r14

/-- The scans' registers: `MapWv4`, `rax` the row `gp = g + 8 m r`, `rsi` the pair `i`. -/
structure MapWs (P : TP) (nnt st e v2 v1 : Nat) (c2 : Int) (r i : Nat) (d : MachineData) : Prop where
  m : MapWv4 P nnt st e v2 v1 c2 d
  rax : d.regs.rax.toBitVec = P.g + BitVec.ofNat 64 (8 * (r * P.M))
  rsi : d.regs.rsi.toBitVec = P.pS + BitVec.ofNat 64 (16 * i)

theorem rb_m16 (y : BitVec 64) : y + BitVec.ofNat 64 16 + BitVec.ofInt 64 (Int64.toInt (-16)) =
    cellAddr 8 y 0 := by
  have e : Int64.toInt (-16) = -16 := by decide
  rw [e, cellAddr]; bv_omega

theorem rb_m8 (y : BitVec 64) : y + BitVec.ofNat 64 16 + BitVec.ofInt 64 (Int64.toInt (-8)) =
    cellAddr 8 y 1 := by
  have e : Int64.toInt (-8) = -8 := by decide
  rw [e, cellAddr]; bv_omega

theorem rb_gw (g : BitVec 64) (M r q : Nat) (h : r * M < 2 ^ 60) (hq : q < 2 ^ 60) :
    g + BitVec.ofNat 64 (8 * (r * M)) + BitVec.ofInt 64 ((BitVec.ofNat 64 q).toInt * ((8 : Nat) : Int)) =
      cellAddr 8 g (M * r + q) := by
  rw [idx_addrK 8 q (by omega), BitVec.add_assoc, rb_add, cellAddr, Nat.mul_comm r M, Nat.mul_add]

set_option maxHeartbeats 1000000 in
theorem wv4_a (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt st e v2 v1 : Nat) (c2 : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapWv4 P nnt st e v2 v1 c2 d)
    (hp : WvPairs P st s.ws (e + 1 - st)) (hse : st < e) (hen : e < P.n)
    (hM : 2 * (e + 1 - st) ≤ P.M)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n)
    (hw : 0 ≤ s.workperm (nnt + v1) ∧ s.workperm (nnt + v1) < P.n) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (adj P.par (s.workperm (nnt + v1)).toNat (P.lab st).toNat = true ∧ q.pc = rA rWvin ∧
          At t P s fr q.data ∧ MapWs P nnt st e v2 v1 c2 (s.workperm (nnt + v1)).toNat 1 q.data) ∨
        (adj P.par (s.workperm (nnt + v1)).toNat (P.lab st).toNat = false ∧ q.pc = rA rWvout ∧
          At t P s fr q.data ∧ MapWs P nnt st e v2 v1 c2 (s.workperm (nnt + v1)).toNat 1 q.data))
      ⟨d, rA rWv4⟩ := by
  have hnl := hF.nlt
  have hMl := hF.Mlt
  have hnI : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
  have hw2 : s.workperm (nnt + v1) < 2147483648 := by omega
  have hrn : (s.workperm (nnt + v1)).toNat < P.n := (Int.toNat_lt hw.1).mpr hw.2
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  have hrow : P.M * (s.workperm (nnt + v1)).toNat + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hrn
  have hst := hF.lab st (by omega)
  have hlt : (P.lab st).toNat < P.n := (Int.toNat_lt hst.1).mpr hst.2
  have hlw : (P.lab st).toNat / 64 < P.M := by
    have := hF.nM; omega
  have hp0 := (hp 0 (by omega)).1
  have hp1 := (hp 0 (by omega)).2
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at hp0 hp1
  obtain ⟨F, h1⟩ := wp_load ha.mem (i := nnt + v1) (by omega)
  obtain ⟨F0, h0⟩ := ws_load ha.mem (i := 0) (by omega)
  obtain ⟨F1, h1'⟩ := ws_load ha.mem (i := 1) (by omega)
  obtain ⟨F2, hg⟩ := g_load ha.mem (i := P.M * (s.workperm (nnt + v1)).toNat + (P.lab st).toNat / 64)
    (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; rw [hm.r11, hm.rcx]; exact (rb_addrS _ _ v1 (by omega)).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    rb_sxN _ hw.1 hw2]
  sym =>
  kstep 1
  tactic =>
  rename_i pv cfv _ _ _ _
  have hpv : pv = BitVec.ofNat 64 ((s.workperm (nnt + v1)).toNat * P.M) := by
    simp only [pv, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    rw [hm.rbp, rb_mul]
  clear_value cfv pv; subst hpv
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq h0 ?_
    tsimp; rw [hm.r13]; exact (rb_m16 _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1' ?_
    tsimp; rw [hm.r13]; exact (rb_m8 _).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, wd,
    BitVec.ofInt_toInt, hp0, hp1]
  simp only [BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_u64, Track4.Fn.ofNat_toNat_bv,
    idx_addrK 8 _ (show (s.workperm (nnt + v1)).toNat * P.M < 2 ^ 63 by
      have := Nat.mul_le_mul_left P.M (Nat.le_of_lt hrn); rw [Nat.mul_comm]; omega),
    Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hm.r12]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg ?_
    tsimp
    exact (rb_gw _ _ _ _ (by
      have := Nat.mul_le_mul_left P.M (Nat.le_of_lt hrn); rw [Nat.mul_comm]; omega) (by omega)).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, wd,
    BitVec.ofInt_toInt]
  sym =>
  kstep 1
  tactic =>
  have hz : (!(P.gw (P.M * (s.workperm (nnt + v1)).toNat + (P.lab st).toNat / 64) &&&
      bit (P.lab st).toNat == BitVec.zero 64)) =
      adj P.par (s.workperm (nnt + v1)).toNat (P.lab st).toNat := rfl
  by_cases h : adj P.par (s.workperm (nnt + v1)).toNat (P.lab st).toNat = true
  · simp only [hz, h, ↓reduceIte, Kraken.Effects.All]
    exact .done _ (Or.inl ⟨trivial, rfl, ha.kbCongr rfl rfl rfl rfl,
      ⟨⟨hm.rcx, hm.rdx, hm.r12, hm.r11, hm.rbp, hm.r13, hm.r14, hm.rbx, hm.r15⟩, rfl, by rw [hm.r13]⟩⟩)
  · have h' := Bool.eq_false_iff.mpr h
    simp only [hz, h', Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    exact .done _ (Or.inr ⟨trivial, rfl, ha.kbCongr rfl rfl rfl rfl,
      ⟨⟨hm.rcx, hm.rdx, hm.r12, hm.r11, hm.rbp, hm.r13, hm.r14, hm.rbx, hm.r15⟩, rfl, by rw [hm.r13]⟩⟩)

theorem rb_ptr_lt (p : BitVec 64) (a b : Nat) (ha : p.toNat + a < 2 ^ 64) (hb : p.toNat + b < 2 ^ 64) :
    (p + BitVec.ofNat 64 a).toNat < (p + BitVec.ofNat 64 b).toNat ↔ a < b := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  omega

set_option maxHeartbeats 1000000 in
theorem wvout_iter (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt st e v2 v1 : Nat) (c2 : Int) (r i : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapWs P nnt st e v2 v1 c2 r i d)
    (hp : WvPairs P st s.ws (e + 1 - st)) (hen : e < P.n) (hM : 2 * (e + 1 - st) ≤ P.M)
    (hrn : r < P.n) (hi : i < e + 1 - st) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (adj P.par r (P.lab (st + i)).toNat = true ∧ q.pc = rA rWvd ∧
          At t P s fr q.data ∧ MapWv4 P nnt st e v2 v1 c2 q.data) ∨
        (adj P.par r (P.lab (st + i)).toNat = false ∧ i + 1 < e + 1 - st ∧ q.pc = rA rWvout ∧
          At t P s fr q.data ∧ MapWs P nnt st e v2 v1 c2 r (i + 1) q.data) ∨
        (adj P.par r (P.lab (st + i)).toNat = false ∧ i + 1 = e + 1 - st ∧ q.pc = rA rWvn ∧
          At t P s fr q.data ∧ MapWv4 P nnt st e v2 v1 c2 q.data))
      ⟨d, rA rWvout⟩ := by
  have hnl := hF.nlt
  have hMl := hF.Mlt
  have hbS := hF.bS
  have hb1 : P.pS.toNat + 16 * (i + 1) < 2 ^ 64 := by omega
  have hb2 : P.pS.toNat + 16 * (e + 1 - st) < 2 ^ 64 := by omega
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  have hrow : P.M * r + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hrn
  have hrM : r * P.M < 2 ^ 60 := by
    have := Nat.mul_le_mul_left P.M (Nat.le_of_lt hrn); rw [Nat.mul_comm]; omega
  have hst := hF.lab (st + i) (by omega)
  have hlt : (P.lab (st + i)).toNat < P.n := (Int.toNat_lt hst.1).mpr hst.2
  have hlw : (P.lab (st + i)).toNat / 64 < P.M := by
    have := hF.nM; omega
  have hp0 := (hp i hi).1
  have hp1 := (hp i hi).2
  obtain ⟨F0, h0⟩ := ws_load ha.mem (i := 2 * i) (by omega)
  obtain ⟨F1, h1'⟩ := ws_load ha.mem (i := 2 * i + 1) (by omega)
  obtain ⟨F2, hg⟩ := g_load ha.mem (i := P.M * r + (P.lab (st + i)).toNat / 64) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h0 ?_
    tsimp; rw [hm.rsi, cellAddr, show 8 * (2 * i) = 16 * i by omega]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1' ?_
    tsimp
    rw [hm.rsi, cellAddr, show 8 * (2 * i + 1) = 16 * i + 8 by omega, ← rb_add, BitVec.add_assoc]
    rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, wd,
    BitVec.ofInt_toInt, hp0, hp1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg ?_
    tsimp
    rw [hm.rax]
    exact (rb_gw _ _ _ _ hrM (by omega)).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, wd,
    BitVec.ofInt_toInt]
  sym =>
  kstep 1
  tactic =>
  have hz : (!(P.gw (P.M * r + (P.lab (st + i)).toNat / 64) &&&
      bit (P.lab (st + i)).toNat == BitVec.zero 64)) = adj P.par r (P.lab (st + i)).toNat := rfl
  by_cases h : adj P.par r (P.lab (st + i)).toNat = true
  · simp only [hz, h, ↓reduceIte, Kraken.Effects.All]
    exact .done _ (Or.inl ⟨trivial, rfl, ha.kbCongr rfl rfl rfl rfl,
      ⟨hm.m.rcx, hm.m.rdx, hm.m.r12, hm.m.r11, hm.m.rbp, hm.m.r13, hm.m.r14, hm.m.rbx, hm.m.r15⟩⟩)
  have h' := Bool.eq_false_iff.mpr h
  simp only [hz, h', Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  rename_i vs _ vc sf
  have hvs : vs = P.pS + BitVec.ofNat 64 (16 * (i + 1)) := by
    simp (config := {zetaDelta := true}) only [vs, hm.rsi, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    first
      | (rw [BitVec.add_comm, BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          rb_add, show 16 * i + 16 = 16 * (i + 1) by omega])
      | (rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          rb_add, show 16 * i + 16 = 16 * (i + 1) by omega])
  have hcf : sf.cf = decide (i + 1 < e + 1 - st) := by
    simp (config := {zetaDelta := true}) only [sf, vc, hvs, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, hm.m.r14, jb_cond]
    exact decide_eq_decide.mpr ((rb_ptr_lt _ _ _ hb1 hb2).trans (by omega))
  clear_value sf vc vs
  subst hvs
  sym =>
  kstep 1
  tactic =>
  by_cases hc : i + 1 < e + 1 - st
  · simp only [hcf, decide_eq_true hc, ↓reduceIte, Kraken.Effects.All]
    exact .done _ (Or.inr (Or.inl ⟨trivial, by first | trivial | exact hc, rfl,
      ha.kbCongr rfl rfl rfl rfl, ⟨⟨hm.m.rcx, hm.m.rdx, hm.m.r12, hm.m.r11, hm.m.rbp, hm.m.r13, hm.m.r14, hm.m.rbx, hm.m.r15⟩, hm.rax, rfl⟩⟩))
  · simp only [hcf, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inr (Or.inr ⟨trivial, by omega, rfl,
      ha.kbCongr rfl rfl rfl rfl,
      ⟨hm.m.rcx, hm.m.rdx, hm.m.r12, hm.m.r11, hm.m.rbp, hm.m.r13, hm.m.r14, hm.m.rbx, hm.m.r15⟩⟩))

end

end Track3.Targetcell
