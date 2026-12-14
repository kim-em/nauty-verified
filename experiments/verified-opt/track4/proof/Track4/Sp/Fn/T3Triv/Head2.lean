import Track4.Sp.Fn.T3Triv.Head

/-!
# TPMC: the scan's set-up, part 2 (directives 41-61)

`th_b`: from `TH41`, the scan's registers (`r9 = HITCELL`, `r14 = vmark2`, `rbp = CELLSTART`,
`rdi = vmark1`, `rax = &e[vi]`, `rsi = &e[vi + di]`, `r8d = n`, `rcx = 0`), and by the parity of
`di` the first half `.Ltp_s` (62, `TSA 0`) or, with `rax -= 4`, the second `.Ltp_s2` (70, `TSB 0`).
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitSingleton)
open Track4.Sp.Fn.RefineSg

/-- No mark is the stamp yet: the NT relation on the empty scan. -/
theorem mkRelNT_init {mc n : Nat} {mk : Nat → Int} {stv : Int} (cs : Array Nat)
    (h : ∀ i < mc, mk i < stv) : MkRelNT mc n mk stv (Array.replicate n 0) cs := fun i hi => by
  rw [getElem!_replicate0]
  have := h i hi
  exact ⟨fun e => by omega, fun _ _ e => by cases e⟩

/-- `lea (a, y, 4)` as `kstep` leaves it, `y = x`. -/
theorem tp_lea4 (a y : BitVec 64) (x : Nat) (hy : y = BitVec.ofNat 64 x) (hx : 4 * x < 2 ^ 62) :
    BitVec.ofNat 64 a.toNat + BitVec.ofInt 64 (y.toInt * (NatCast.natCast 4 : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = a + BitVec.ofNat 64 (4 * x) := by
  subst hy
  rw [show (NatCast.natCast 4 : Int) = 4 from rfl]
  have h1 : (BitVec.ofNat 64 x).toInt = (x : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
  rw [h1, BitVec.ofNat_toNat, BitVec.setWidth_eq, show Int64.toInt 0 = 0 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

/-- The same in the form after `ofNat_toNat_bv` on the base. -/
theorem tp_lea4u (a : BitVec 64) (r : UInt64) (x : Nat) (hy : r.toBitVec = BitVec.ofNat 64 x)
    (hx : 4 * x < 2 ^ 62) :
    BitVec.setWidth 64 (BitVec.ofInt 64 a.toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 r.toNat).toInt * (NatCast.natCast 4 : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a + BitVec.ofNat 64 (4 * x) := by
  have e : BitVec.ofNat 64 r.toNat = r.toBitVec := by
    show BitVec.ofNat 64 r.toBitVec.toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e, BitVec.setWidth_eq, ← tp_lea4 a r.toBitVec x hy hx, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem tp_lea4c (a : BitVec 64) (x : Nat) (hx : 4 * x < 2 ^ 62) :
    BitVec.setWidth 64 (BitVec.ofInt 64 a.toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 x).toInt * (NatCast.natCast 4 : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a + BitVec.ofNat 64 (4 * x) := by
  rw [BitVec.setWidth_eq, ← tp_lea4 a (BitVec.ofNat 64 x) x rfl hx, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem tp_lea4b (a y : BitVec 64) (x : Nat) (hy : y = BitVec.ofNat 64 x) (hx : 4 * x < 2 ^ 62) :
    BitVec.setWidth 64 (BitVec.ofInt 64 a.toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 y.toNat).toInt * (NatCast.natCast 4 : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a + BitVec.ofNat 64 (4 * x) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hy]; exact tp_lea4c a x hx

set_option maxRecDepth 100000

/-- `4 d` has bit 2 set exactly for odd `d`. -/
theorem tp_and4 (d : Nat) : (4 * d) &&& 4 = 4 * (d % 2) := by
  have h1 : 4 * d = d <<< 2 := by rw [Nat.shiftLeft_eq]; omega
  rw [h1, show (4 : Nat) = 1 <<< 2 from rfl, ← Nat.shiftLeft_and_distrib, Nat.and_one_is_mod,
    Nat.shiftLeft_eq]
  omega

theorem tp_par32 (d : Nat) (hd : 4 * d < 2 ^ 32) :
    BitVec.ofNat 32 (4 * d) &&& 4#32 = BitVec.ofNat 32 (4 * (d % 2)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 4 * (d % 2) < 2 ^ 32 by omega), Nat.mod_eq_of_lt hd,
    show (4 : Nat) % 2 ^ 32 = 4 from rfl, tp_and4]

theorem tp_par0 (d : Nat) :
    (BitVec.ofNat 32 (4 * (d % 2)) == BitVec.zero 32) = decide (d % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one d with h | h <;> rw [h] <;> decide

/-- Everything of `s` but `rax`, `rdx` and the flags. -/
structure Keep (s' s : MachineData) : Prop where
  rbx : s'.regs.rbx = s.regs.rbx
  rcx : s'.regs.rcx = s.regs.rcx
  rsi : s'.regs.rsi = s.regs.rsi
  rdi : s'.regs.rdi = s.regs.rdi
  rsp : s'.regs.rsp = s.regs.rsp
  rbp : s'.regs.rbp = s.regs.rbp
  r8 : s'.regs.r8 = s.regs.r8
  r9 : s'.regs.r9 = s.regs.r9
  r11 : s'.regs.r11 = s.regs.r11
  r12 : s'.regs.r12 = s.regs.r12
  r13 : s'.regs.r13 = s.regs.r13
  r14 : s'.regs.r14 = s.regs.r14
  r15 : s'.regs.r15 = s.regs.r15
  dmem : s'.dmem = s.dmem
  df : s'.df = s.df
  rom : s'.rom = s.rom

set_option maxHeartbeats 4000000 in
/-- 51-61: `rdx = (rsi - rax) & 4`, by the parity of `d` to 62 or (`rax -= 4`) to 70. -/
theorem th_par [WellFormedLayout tpProg] (s : MachineData) (a : BitVec 64) (d : Nat)
    (hrax : s.regs.rax.toBitVec = a) (hrsi : s.regs.rsi.toBitVec = a + BitVec.ofNat 64 (4 * d))
    (hd : 4 * d < 2 ^ 32) {Q : MachineState → Prop}
    (hE : d % 2 = 0 → ∀ s' : MachineData, Keep s' s → s'.regs.rax = s.regs.rax → Q ⟨s', tA 62⟩)
    (hO : d % 2 = 1 → ∀ s' : MachineData, Keep s' s → s'.regs.rax.toBitVec + 4#64 = a →
      Q ⟨s', tA 70⟩) :
    Eventually (step1 tpProg.toExecutable) Q ⟨s, tA 51⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (4 * (d % 2)) := by
    simp (config := { zetaDelta := true }) only [va, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax, hrsi]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have e : BitVec.setWidth 32 (BitVec.ofNat 64 (4 * d)) = BitVec.ofNat 32 (4 * d) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [e, tp_par32 d hd]
  clear_value va
  subst hva
  rw [tp_par0]
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · rw [decide_eq_true h]
    sym =>
    kstep 1
    tactic =>
    simp only [↓reduceIte]
    sym =>
    kstep 4
    tactic =>
    exact .done _ (hE h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩ rfl)
  · rw [decide_eq_false (by omega)]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    exact .done _ (hO h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩ (by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrax]
      bv_omega))

set_option maxHeartbeats 8000000 in
theorem th_b [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (V : BV) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level)
    (hB : TH41 t P st split V s) (h40 : BitVec.ofInt 64 (V.fr .s40) = P.p2) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 62 ∧ TSA t P st split V 0 m.data) ∨
      (m.pc = tA 70 ∧ TSB t P st split V 0 m.data))
      ⟨s, tA 41⟩ := by
  have hC := hB.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  obtain ⟨F4, hF4⟩ := b_load hm .work4
  obtain ⟨Fm2, hFm2⟩ := b_load hm .vmark2
  obtain ⟨F1, hF1⟩ := b_load hm .work1
  obtain ⟨Fm1, hFm1⟩ := b_load hm .vmark1
  obtain ⟨F68, h68⟩ := fr_load hm .s68
  obtain ⟨vn, hvn, Fn, hFn⟩ := sa_n_load hm
  have e68 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s68.width (V.fr .s68))) = P.L.e := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s68))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.at_.fr.e]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hF4 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h68 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 104) = 104#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    exact at_eq hFm2 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact at_eq hF1 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact at_eq hFm1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e68, nausparse_width,
    ofInt_ofBytes_toBytes 64 8 rfl]
  rename_i vd fl
  have hsb := sg_bounds hm
  have hnd := hsb.ndeLt
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hC.lt
  have hvd : vd = BitVec.ofNat 64 (P.G.offsets[st.lab[split]!]! + P.g.degree st.lab[split]!) := by
    simp (config := { zetaDelta := true }) only [vd, Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, hB.rcx, hB.rdx, tvi, tdi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  clear_value vd fl
  subst hvd
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nausparse_width,
    ofInt_ofBytes_toBytes 64 8 rfl]
  rename_i vx _
  have hvx : vx = 0#32 := by
    simp (config := { zetaDelta := true }) only [vx, BitVec.xor_self]
  clear_value vx
  subst hvx
  have hrax := tb_lea4 P.L.e s.regs.rcx.toBitVec _ hB.rcx (by simp only [tvi]; omega)
  have hrsi := tb_lea4 P.L.e _
    (P.G.offsets[st.lab[split]!]! + (Graph.ofGraph P.G).degree st.lab[split]!) rfl (by omega)
  simp only [hrsi, ofNat_toNat_bv]
  simp only [tp_lea4u P.L.e s.regs.rcx _ hB.rcx (by simp only [tvi]; omega)]
  simp only [tp_lea4c P.L.e (P.G.offsets[st.lab[split]!]! +
    (Graph.ofGraph P.G).degree st.lab[split]!) (by omega), tp_lea4b P.L.e _ (P.G.offsets[st.lab[split]!]! +
    (Graph.ofGraph P.G).degree st.lab[split]!) rfl (by omega)]
  have hn32 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)) = BitVec.ofNat 32 P.n := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, Track4.ofInt32_toInt, hvn, BitVec.ofInt_natCast]
  have hn1 := hF.nm.nlt
  have hdl := tb_degree_le P.G hl
  have hregs := hC.regs
  have hdg : P.g.degree st.lab[split]! ≤ P.n := hdl
  have hrow' : P.G.offsets[st.lab[split]!]! + P.g.degree st.lab[split]! ≤ P.G.neighbors.size := hrow
  have hr8 : (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)))).setWidth 32 =
      BitVec.ofNat 32 P.n := by
    rw [hn32]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  refine th_par _ (P.L.e + BitVec.ofNat 64 (4 * tvi P st split)) (tdi P st split) rfl ?_ (by simp only [tdi]; omega)
    ?_ ?_
  · show P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! +
      (Graph.ofGraph P.G).degree st.lab[split]!)) = _
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, tvi, tdi]
    have hgg : P.g.degree st.lab[split]! = (Graph.ofGraph P.G).degree st.lab[split]! := rfl
    omega
  · intro h s' hK hax
    refine Or.inl ⟨rfl, ⟨⟨⟨⟨⟨by rw [hK.rsp]; exact hrsp, by rw [hK.df]; exact hC.at_.mach.df,
        ⟨by rw [hK.rom]; exact hC.at_.mach.rom.1, by rw [hK.dmem]; exact hC.at_.mach.rom.2⟩⟩, hC.at_.fr, by rw [hK.dmem]; exact hm⟩,
      hC.rep, ⟨by rw [hK.r15]; exact hregs.lab, by rw [hK.r12]; exact hregs.ptn,
        by rw [hK.r11]; exact hregs.level⟩, hC.lc, hC.code, h40, by rw [hK.rbx]; exact hB.rbx,
      by rw [hK.r13]; exact hB.r13, by rw [hK.rsi], by rw [hK.r9], by rw [hK.r14],
      by rw [hK.rbp], by rw [hK.rdi], by rw [hK.r8]; exact hr8⟩,
      scanP_zero, mkRel_init hB.fresh1, mkRelNT_init _ hB.fresh2, w4Rel_init _,
      by rw [hK.rcx]; rfl, Nat.zero_le _⟩,
      by rw [hax, Nat.add_zero], by rw [Nat.sub_zero]; exact h, hB.d0⟩⟩
  · intro h s' hK hax
    refine Or.inr ⟨rfl, ⟨⟨⟨⟨⟨by rw [hK.rsp]; exact hrsp, by rw [hK.df]; exact hC.at_.mach.df,
        ⟨by rw [hK.rom]; exact hC.at_.mach.rom.1, by rw [hK.dmem]; exact hC.at_.mach.rom.2⟩⟩, hC.at_.fr, by rw [hK.dmem]; exact hm⟩,
      hC.rep, ⟨by rw [hK.r15]; exact hregs.lab, by rw [hK.r12]; exact hregs.ptn,
        by rw [hK.r11]; exact hregs.level⟩, hC.lc, hC.code, h40, by rw [hK.rbx]; exact hB.rbx,
      by rw [hK.r13]; exact hB.r13, by rw [hK.rsi], by rw [hK.r9], by rw [hK.r14],
      by rw [hK.rbp], by rw [hK.rdi], by rw [hK.r8]; exact hr8⟩,
      scanP_zero, mkRel_init hB.fresh1, mkRelNT_init _ hB.fresh2, w4Rel_init _,
      by rw [hK.rcx]; rfl, Nat.zero_le _⟩,
      by rw [hax, Nat.add_zero], by rw [Nat.sub_zero]; exact h⟩⟩

/-- **The scan's set-up** (32-61). -/
theorem seg_scan_head : SegScanHead := by
  intro _ t P st split V W s hPF hT h40
  refine ev_bind (th_a t P st split V W s hPF.fixed hPF.sti.valid hT) ?_
  rintro ⟨md, mpc⟩ (⟨hpc, hd, hB⟩ | ⟨hpc, hB⟩)
  · exact .done _ (Or.inl ⟨hpc, hd, hB⟩)
  · simp only at hpc
    subst hpc
    refine ev_post (th_b t P st split V md hPF.fixed hPF.sti.valid hB h40) ?_
    rintro m (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, V, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, V, h2⟩)

end Track4.Sp.Fn.T3Triv
