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

set_option maxHeartbeats 1000000 in
theorem wvin_iter (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt st e v2 v1 : Nat) (c2 : Int) (r i : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapWs P nnt st e v2 v1 c2 r i d)
    (hp : WvPairs P st s.ws (e + 1 - st)) (hen : e < P.n) (hM : 2 * (e + 1 - st) ≤ P.M)
    (hrn : r < P.n) (hi : i < e + 1 - st) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (adj P.par r (P.lab (st + i)).toNat = false ∧ q.pc = rA rWvd ∧
          At t P s fr q.data ∧ MapWv4 P nnt st e v2 v1 c2 q.data) ∨
        (adj P.par r (P.lab (st + i)).toNat = true ∧ i + 1 < e + 1 - st ∧ q.pc = rA rWvin ∧
          At t P s fr q.data ∧ MapWs P nnt st e v2 v1 c2 r (i + 1) q.data) ∨
        (adj P.par r (P.lab (st + i)).toNat = true ∧ i + 1 = e + 1 - st ∧ q.pc = rA rWvn ∧
          At t P s fr q.data ∧ MapWv4 P nnt st e v2 v1 c2 q.data))
      ⟨d, rA rWvin⟩ := by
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
  have hB : (P.gw (P.M * r + (P.lab (st + i)).toNat / 64) &&&
      bit (P.lab (st + i)).toNat == BitVec.zero 64) = !adj P.par r (P.lab (st + i)).toNat := by
    rw [← hz, Bool.not_not]
  by_cases h : adj P.par r (P.lab (st + i)).toNat = false
  · simp only [hB, h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
    exact .done _ (Or.inl ⟨trivial, rfl, ha.kbCongr rfl rfl rfl rfl,
      ⟨hm.m.rcx, hm.m.rdx, hm.m.r12, hm.m.r11, hm.m.rbp, hm.m.r13, hm.m.r14, hm.m.rbx, hm.m.r15⟩⟩)
  have h' : adj P.par r (P.lab (st + i)).toNat = true := by
    simpa only [Bool.not_eq_false] using h
  simp only [hB, h', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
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

/-- A do-while early-exit scan over `i = 1 .. K - 1` (generic: `iter` is one pass). -/
theorem scan_loop (K : Nat) (f : Nat → Bool) (b : Bool) (pcL pcD pcN : Int64)
    (Inv : Nat → MachineData → Prop) (Post : MachineData → Prop)
    (iter : ∀ i d, Inv i d → 1 ≤ i → i < K →
      Eventually (step1 t3tcRProg.toExecutable)
        (fun q => (f i ≠ b ∧ q.pc = pcD ∧ Post q.data) ∨
          (f i = b ∧ i + 1 < K ∧ q.pc = pcL ∧ Inv (i + 1) q.data) ∨
          (f i = b ∧ i + 1 = K ∧ q.pc = pcN ∧ Post q.data)) ⟨d, pcL⟩) :
    ∀ (k i : Nat) (d : MachineData), Inv i d → 1 ≤ i → i < K → K - i ≤ k →
      (∀ j, 1 ≤ j → j < i → f j = b) →
      Eventually (step1 t3tcRProg.toExecutable)
        (fun q => ((q.pc = pcD ∧ ∃ j, 1 ≤ j ∧ j < K ∧ f j ≠ b) ∨
          (q.pc = pcN ∧ ∀ j, 1 ≤ j → j < K → f j = b)) ∧ Post q.data) ⟨d, pcL⟩ := by
  intro k
  induction k with
  | zero => intro i d _ h1 h2 h3; omega
  | succ k ih =>
    intro i d hI h1 h2 h3 hb
    refine eventually_trans _ _ _ _ (iter i d hI h1 h2) ?_
    rintro ⟨qd, qpc⟩ (⟨hf, hpc, hP⟩ | ⟨hf, hc, hpc, hI'⟩ | ⟨hf, hc, hpc, hP⟩)
    · exact .done _ ⟨Or.inl ⟨hpc, i, h1, h2, hf⟩, hP⟩
    · simp only at hpc
      subst hpc
      refine ih (i + 1) qd hI' (by omega) hc (by omega) ?_
      intro j hj1 hj2
      rcases Nat.lt_or_ge j i with h | h
      · exact hb j hj1 h
      · rw [show j = i by omega]; exact hf
    · refine .done _ ⟨Or.inr ⟨hpc, ?_⟩, hP⟩
      intro j hj1 hj2
      rcases Nat.lt_or_ge j i with h | h
      · exact hb j hj1 h
      · rw [show j = i by omega]; exact hf

/-- Some cell vertex's `adj` differs from `lab[st]`'s. -/
def WvD (P : TP) (st e r : Nat) : Prop :=
  ∃ i, st ≤ i ∧ i ≤ e ∧ adj P.par r (P.lab i).toNat ≠ adj P.par r (P.lab st).toNat

theorem wvD_of (P : TP) (st e r : Nat) (b : Bool) (hb : adj P.par r (P.lab st).toNat = b)
    (h : ∃ j, 1 ≤ j ∧ j < e + 1 - st ∧ adj P.par r (P.lab (st + j)).toNat ≠ b) : WvD P st e r := by
  obtain ⟨j, h1, h2, h3⟩ := h
  exact ⟨st + j, by omega, by omega, hb ▸ h3⟩

theorem not_wvD_of (P : TP) (st e r : Nat) (b : Bool) (hb : adj P.par r (P.lab st).toNat = b)
    (h : ∀ j, 1 ≤ j → j < e + 1 - st → adj P.par r (P.lab (st + j)).toNat = b) : ¬ WvD P st e r := by
  rintro ⟨i, h1, h2, h3⟩
  rcases Nat.eq_or_lt_of_le h1 with h4 | h4
  · subst h4; exact h3 rfl
  · have := h (i - st) (by omega) (by omega)
    rw [show st + (i - st) = i by omega] at this
    exact h3 (this.trans hb.symm)

theorem wv4_body (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt st e v2 v1 : Nat) (c2 : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapWv4 P nnt st e v2 v1 c2 d)
    (hp : WvPairs P st s.ws (e + 1 - st)) (hse : st < e) (hen : e < P.n)
    (hM : 2 * (e + 1 - st) ≤ P.M)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n)
    (hw : 0 ≤ s.workperm (nnt + v1) ∧ s.workperm (nnt + v1) < P.n) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => ((q.pc = rA rWvd ∧ WvD P st e (s.workperm (nnt + v1)).toNat) ∨
          (q.pc = rA rWvn ∧ ¬ WvD P st e (s.workperm (nnt + v1)).toNat)) ∧
        At t P s fr q.data ∧ MapWv4 P nnt st e v2 v1 c2 q.data)
      ⟨d, rA rWv4⟩ := by
  have hrn : (s.workperm (nnt + v1)).toNat < P.n := (Int.toNat_lt hw.1).mpr hw.2
  refine eventually_trans _ _ _ _
    (wv4_a t P s fr d nnt st e v2 v1 c2 hF ha hm hp hse hen hM hv1 hv2 hnn hw) ?_
  rintro ⟨qd, qpc⟩ (⟨hb, hpc, hA, hM'⟩ | ⟨hb, hpc, hA, hM'⟩)
  · simp only at hpc
    subst hpc
    have h := scan_loop (e + 1 - st) (fun j => adj P.par (s.workperm (nnt + v1)).toNat (P.lab (st + j)).toNat)
      true (rA rWvin) (rA rWvd) (rA rWvn)
      (fun i q => At t P s fr q ∧ MapWs P nnt st e v2 v1 c2 (s.workperm (nnt + v1)).toNat i q)
      (fun q => At t P s fr q ∧ MapWv4 P nnt st e v2 v1 c2 q)
      (fun i q hI _ hi => by
        refine eventually_weaken _ _ _ _ ?_
          (wvin_iter t P s fr q nnt st e v2 v1 c2 _ i hF hI.1 hI.2 hp hen hM hrn hi)
        rintro q' (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
        · exact Or.inl ⟨by simp [h1], h2, h3, h4⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h5⟩))
      (e + 1 - st) 1 qd ⟨hA, hM'⟩ (Nat.le_refl _) (by omega) (by omega) (fun j h1 h2 => by omega)
    refine eventually_weaken _ _ _ _ ?_ h
    rintro q ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), h3, h4⟩
    · exact ⟨Or.inl ⟨h1, wvD_of P st e _ true hb h2⟩, h3, h4⟩
    · exact ⟨Or.inr ⟨h1, not_wvD_of P st e _ true hb h2⟩, h3, h4⟩
  · simp only at hpc
    subst hpc
    have h := scan_loop (e + 1 - st) (fun j => adj P.par (s.workperm (nnt + v1)).toNat (P.lab (st + j)).toNat)
      false (rA rWvout) (rA rWvd) (rA rWvn)
      (fun i q => At t P s fr q ∧ MapWs P nnt st e v2 v1 c2 (s.workperm (nnt + v1)).toNat i q)
      (fun q => At t P s fr q ∧ MapWv4 P nnt st e v2 v1 c2 q)
      (fun i q hI _ hi => by
        refine eventually_weaken _ _ _ _ ?_
          (wvout_iter t P s fr q nnt st e v2 v1 c2 _ i hF hI.1 hI.2 hp hen hM hrn hi)
        rintro q' (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
        · exact Or.inl ⟨by simp [h1], h2, h3, h4⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h5⟩))
      (e + 1 - st) 1 qd ⟨hA, hM'⟩ (Nat.le_refl _) (by omega) (by omega) (fun j h1 h2 => by omega)
    refine eventually_weaken _ _ _ _ ?_ h
    rintro q ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), h3, h4⟩
    · exact ⟨Or.inl ⟨h1, wvD_of P st e _ false hb h2⟩, h3, h4⟩
    · exact ⟨Or.inr ⟨h1, not_wvD_of P st e _ false hb h2⟩, h3, h4⟩

set_option maxHeartbeats 1000000 in
theorem rb_inc32 (x : Int) (h0 : 0 ≤ x) (h1 : x < 1073741824) :
    (1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))).toInt = x + 1 := by
  have := rb_add32 x 1 h0 h1 (Nat.le_refl _)
  rw [show BitVec.setWidth 32 (BitVec.ofNat 64 1) = 1#32 by decide] at this
  omega

set_option maxHeartbeats 1000000 in
theorem wvd_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt st e v2 v1 : Nat) (c2 : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapWv4 P nnt st e v2 v1 c2 d)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n)
    (hbk : 0 ≤ s.bucket v1 ∧ s.bucket v1 ≤ v2) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rA rWvn ∧ At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + 1) } fr q.data ∧
        MapWv4 P nnt st e v2 v1 (c2 + 1) q.data)
      ⟨d, rA rWvd⟩ := by
  have hnl := hF.nlt
  have hb : v1 < P.n + 2 := by omega
  have hbk2 : s.bucket v1 < 1073741824 := by
    have : ((v2 : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr (by omega)
    omega
  obtain ⟨F, h1⟩ := bucket_load ha.mem hb
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; rw [hm.r15, hm.rcx, idx_addrK 4 v1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; rw [hm.r15, hm.rcx, idx_addrK 4 v1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hm.r15, hm.rcx, idx_addrK 4 v1 (by omega), ← cellAddr, rb_inc32 _ hbk.1 hbk2]
  have hm1 := bucket_store ha.mem hb (s.bucket v1 + 1)
  sym =>
  kstep 1
  tactic =>
  rename_i vdx _
  have hvdx : vdx = BitVec.ofInt 64 (c2 + 1) := by
    simp (config := {zetaDelta := true}) only [vdx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      hm.rdx, BitVec.ofInt_add]
    first | rfl | bv_omega
  clear_value vdx; subst hvdx
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩,
    ⟨hm.rcx, rfl, hm.r12, hm.r11, hm.rbp, hm.r13, hm.r14, hm.rbx, hm.r15⟩⟩

set_option maxHeartbeats 1000000 in
theorem wvn_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt st e v2 v1 : Nat) (c2 : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapWv4 P nnt st e v2 v1 c2 d)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (v1 + 1 < v2 ∧ q.pc = rA rWv4 ∧ At t P s fr q.data ∧
          MapWv4 P nnt st e v2 (v1 + 1) c2 q.data) ∨
        (v2 = v1 + 1 ∧ q.pc = rXWv ∧ At t P s fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2))
      ⟨d, rA rWvn⟩ := by
  have hnl := hF.nlt
  sym =>
  kstep 2
  tactic =>
  rename_i vcx _ vc st
  have hvcx : vcx = BitVec.ofNat 64 (v1 + 1) := by
    simp only [vcx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hm.rcx]; exact rb_succ v1
  clear_value vcx; subst hvcx
  have hl : (st.sf != st.of) = decide (v1 + 1 < v2) := by
    have := Track3.Refine.cond_l64 (BitVec.ofNat 64 (v1 + 1)) (BitVec.ofNat 64 v2)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [show decide (v1 + 1 < v2) = decide (((v1 + 1 : Nat) : Int) < ((v2 : Nat) : Int)) from
      decide_eq_decide.mpr Int.ofNat_lt.symm, ← this]
    simp (config := {zetaDelta := true}) only [st, vc, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      hm.rbx, toInt_ofNat64 (show v1 + 1 < 2^63 by omega), toInt_ofNat64 (show v2 < 2^63 by omega)]
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hc : v1 + 1 < v2
  · simp only [hl, decide_eq_true hc, ↓reduceIte]
    exact .done _ (Or.inl ⟨hc, rfl, ha.kbCongr rfl rfl rfl rfl,
      ⟨rfl, hm.rdx, hm.r12, hm.r11, hm.rbp, hm.r13, hm.r14, hm.rbx, hm.r15⟩⟩)
  · simp only [hl, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inr ⟨by omega, rfl, ha.kbCongr rfl rfl rfl rfl, ⟨hm.rbx, hm.r15⟩, hm.rdx⟩)

theorem upd_add_zero (f : Nat → Int) (i : Nat) : upd f i (f i + 0) = f := by
  funext j; unfold upd; split
  · rename_i h; subst h; exact Int.add_zero _
  · rfl

theorem wv4_iter (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt st e v2 v1 : Nat) (c2 dd : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapWv4 P nnt st e v2 v1 c2 d)
    (hp : WvPairs P st s.ws (e + 1 - st)) (hse : st < e) (hen : e < P.n)
    (hM : 2 * (e + 1 - st) ≤ P.M)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n)
    (hw : 0 ≤ s.workperm (nnt + v1) ∧ s.workperm (nnt + v1) < P.n)
    (hbk : 0 ≤ s.bucket v1 ∧ s.bucket v1 ≤ v2)
    (hd1 : WvD P st e (s.workperm (nnt + v1)).toNat → dd = 1)
    (hd0 : ¬ WvD P st e (s.workperm (nnt + v1)).toNat → dd = 0) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (v1 + 1 < v2 ∧ q.pc = rA rWv4 ∧
          At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + dd) } fr q.data ∧
          MapWv4 P nnt st e v2 (v1 + 1) (c2 + dd) q.data) ∨
        (v2 = v1 + 1 ∧ q.pc = rXWv ∧
          At t P { s with bucket := upd s.bucket v1 (s.bucket v1 + dd) } fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec = BitVec.ofInt 64 (c2 + dd)))
      ⟨d, rA rWv4⟩ := by
  refine eventually_trans _ _ _ _
    (wv4_body t P s fr d nnt st e v2 v1 c2 hF ha hm hp hse hen hM hv1 hv2 hnn hw) ?_
  rintro ⟨qd, qpc⟩ ⟨(⟨hpc, hD⟩ | ⟨hpc, hD⟩), hA, hM'⟩
  · simp only at hpc
    subst hpc
    rw [hd1 hD]
    refine eventually_trans _ _ _ _
      (wvd_step t P s fr qd nnt st e v2 v1 c2 hF hA hM' hv1 hv2 hnn hbk) ?_
    rintro ⟨qd2, qpc2⟩ ⟨hpc2, hA2, hM2⟩
    simp only at hpc2
    subst hpc2
    exact wvn_step t P _ fr qd2 nnt st e v2 v1 (c2 + 1) hF hA2 hM2 hv1 hv2 hnn
  · simp only at hpc
    subst hpc
    rw [hd0 hD, upd_add_zero, Int.add_zero]
    exact wvn_step t P s fr qd nnt st e v2 v1 c2 hF hA hM' hv1 hv2 hnn

theorem wv4_loop (t : MachineData) (P : TP) (fr : SF → Int) (nnt st e lo hi v2 : Nat)
    (ws' : Nat → BitVec 64)
    (hF : Fx P) (hse : st < e) (hen : e < P.n) (hM : 2 * (e + 1 - st) ≤ P.M)
    (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) :
    ∀ (k v1 : Nat) (s : St) (c2 : Int) (d : MachineData),
      At t P s fr d → MapWv4 P nnt st e v2 v1 c2 d → v1 < v2 → v2 - v1 ≤ k →
      WvPairs P st s.ws (e + 1 - st) →
      (∀ v, v1 ≤ v → v < v2 → 0 ≤ s.bucket v ∧ s.bucket v ≤ v2) →
      (∀ v < v2, 0 ≤ s.workperm (nnt + v) ∧ s.workperm (nnt + v) < P.n) →
      (∀ v < v2, ((winWords P.par ws' (s.workperm (nnt + v)).toNat hi (hi + 1 - lo) lo 0 0).1 ≠ 0 ∧
          (winWords P.par ws' (s.workperm (nnt + v)).toNat hi (hi + 1 - lo) lo 0 0).2 ≠ 0) ↔
        WvD P st e (s.workperm (nnt + v)).toNat) →
      Eventually (step1 t3tcRProg.toExecutable)
        (fun q => q.pc = rXWv ∧
          At t P { s with bucket := (winRow P.par s.workperm ws' nnt lo hi v2 k v1 s.bucket c2).1 } fr
            q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec =
            BitVec.ofInt 64 (winRow P.par s.workperm ws' nnt lo hi v2 k v1 s.bucket c2).2)
        ⟨d, rA rWv4⟩ := by
  intro k
  induction k with
  | zero => intro v1 s c2 d _ _ h1 h2; omega
  | succ k ih =>
    intro v1 s c2 d ha hm hv1 hk hp hbk hw hmod
    have e1 : winRow P.par s.workperm ws' nnt lo hi v2 (k + 1) v1 s.bucket c2 =
        winRow P.par s.workperm ws' nnt lo hi v2 k (v1 + 1)
          (upd s.bucket v1 (s.bucket v1 +
            (if (winWords P.par ws' (s.workperm (nnt + v1)).toNat hi (hi + 1 - lo) lo 0 0).1 ≠ 0 ∧
              (winWords P.par ws' (s.workperm (nnt + v1)).toNat hi (hi + 1 - lo) lo 0 0).2 ≠ 0
              then 1 else 0)))
          (c2 + (if (winWords P.par ws' (s.workperm (nnt + v1)).toNat hi (hi + 1 - lo) lo 0 0).1 ≠ 0 ∧
              (winWords P.par ws' (s.workperm (nnt + v1)).toNat hi (hi + 1 - lo) lo 0 0).2 ≠ 0
              then 1 else 0)) := by
      simp only [winRow, hv1, ↓reduceIte]
    rw [e1]
    refine eventually_trans _ _ _ _ (wv4_iter t P s fr d nnt st e v2 v1 c2
      (if (winWords P.par ws' (s.workperm (nnt + v1)).toNat hi (hi + 1 - lo) lo 0 0).1 ≠ 0 ∧
        (winWords P.par ws' (s.workperm (nnt + v1)).toNat hi (hi + 1 - lo) lo 0 0).2 ≠ 0
        then (1 : Int) else 0) hF ha hm hp hse hen hM
      hv1 hv2 hnn (hw v1 hv1) (hbk v1 (Nat.le_refl _) hv1)
      (fun hD => if_pos ((hmod v1 hv1).mpr hD))
      (fun hD => if_neg (fun h => hD ((hmod v1 hv1).mp h)))) ?_
    rintro ⟨qd, qpc⟩ (⟨hc, hpc, hA, hM'⟩ | ⟨hc, hpc, hA, hR, hdx⟩)
    · simp only at hpc
      subst hpc
      exact ih (v1 + 1) _ _ qd hA hM' hc (by omega) hp
        (fun v h1 h2 => by
          simp only [upd, if_neg (show v ≠ v1 by omega)]; exact hbk v (by omega) h2)
        hw hmod
    · rw [kb_winRow_stop _ _ _ _ _ _ _ k (v1 + 1) _ _ (by omega)]
      exact .done _ ⟨hpc, hA, hR, hdx⟩

/-- **Wv** (`TSegWv`). -/
theorem tsegWv_ok : TSegWv := by
  intro t P s fr d nnt v2 st e lo hi ws' hF ha hN hm hI hv2 hlo hhi hk hW
  have hse := hW.wend.1
  have hen := hW.wend.2.1
  have hM : 2 * (e + 1 - st) ≤ P.M := by omega
  have hpst : P.ptn st > P.level := by
    have := (hI.wpS v2 hv2).2.2; rw [hW.hst]; exact this
  refine eventually_trans _ _ _ _ (wv_head t P s fr d st v2 e lo hi ha hm) ?_
  rintro ⟨qd, qpc⟩ ⟨hpc, hA, hM1⟩
  simp only at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (wvb_loop t P s fr hF st v2 e hen hM (e + 1 - st) st s.ws qd hA hM1
    (Nat.le_refl _) (Nat.le_of_lt hse) (by omega) (fun i h => by omega)) ?_
  rintro ⟨qd, qpc⟩ ⟨hpc, w, hp, hA, hM1⟩
  simp only at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (wv_mid t P _ fr qd nnt st v2 e hA hN hM1) ?_
  rintro ⟨qd, qpc⟩ ⟨hpc, hA, hM2⟩
  simp only at hpc
  subst hpc
  have h := wv4_loop t P fr nnt st e lo hi v2 ws' hF hse hen hM hv2 hI.nnt2 v2 0 _ 0 qd hA hM2
    (by have := hI.v21; omega) (by omega) hp (fun v _ h2 => hI.bk v (by omega))
    (fun v hv => kb_rinv_wp2 hF hI v (by omega))
    (fun v _ => wv_model P s hF hW hpst _)
  refine eventually_weaken _ _ _ _ ?_ h
  rintro q ⟨h1, h2, h3, h4⟩
  exact ⟨h1, w, h2, h3, h4⟩

end

end Track3.Targetcell
