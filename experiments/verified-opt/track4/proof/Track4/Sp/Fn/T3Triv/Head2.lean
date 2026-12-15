import Track4.Sp.Fn.T3Triv.Head
import Track4.Sp.Fn.T3Triv.HeadD

/-!
# TPMC: the scan's set-up, part 2 (directives 41-131)

`th_b`: from `TH41`, the scan's registers (`r9 = HITCELL`, `r14 = vmark2`, `rbp = CELLSTART`,
`rdi = vmark1`, `rax = &e[vi]`, `rsi = &e[vi + di]`, `r8d = n`, `rcx = 0`), and by `di mod 16`
scan copy `c` with `(di + c) % 16 = 0` (`131 + 8 c`, `TSQ c 0`, `rax = &e[vi] - 4 c`): copy 0
through the `je` at 54 and the padding (127-130), else the tree `th_tree` (`HeadD.lean`).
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

/-- `4 d & 60 = 4 (d mod 16)`. -/
theorem tp_and60 (d : Nat) : (4 * d) &&& 60 = 4 * (d % 16) := by
  have h1 : 4 * d = d <<< 2 := by rw [Nat.shiftLeft_eq]; omega
  rw [h1, show (60 : Nat) = 15 <<< 2 from rfl, ← Nat.shiftLeft_and_distrib,
    show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  omega

theorem tp_m32 (d : Nat) (hd : 4 * d < 2 ^ 32) :
    BitVec.ofNat 32 (4 * d) &&& 60#32 = BitVec.ofNat 32 (4 * (d % 16)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 4 * (d % 16) < 2 ^ 32 by omega), Nat.mod_eq_of_lt hd,
    show (60 : Nat) % 2 ^ 32 = 60 from rfl, tp_and60]

theorem tp_m0 (d : Nat) :
    (BitVec.ofNat 32 (4 * (d % 16)) == BitVec.zero 32) = decide (d % 16 = 0) := by
  by_cases h : d % 16 = 0
  · rw [h, decide_eq_true rfl]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro h0
    have h1 := congrArg BitVec.toNat h0
    have hz : (BitVec.zero 32).toNat = 0 := rfl
    rw [hz, BitVec.toNat_ofNat] at h1
    omega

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
/-- 51-131: `rdx = (rsi - rax) & 60 = 4 (d mod 16)`; to copy 0 (`d mod 16 = 0`) or by the tree to
copy `16 - d mod 16` with `rax -= 4 c`. -/
theorem th_disp [WellFormedLayout tpProg] (s : MachineData) (a : BitVec 64) (d : Nat)
    (hrax : s.regs.rax.toBitVec = a) (hrsi : s.regs.rsi.toBitVec = a + BitVec.ofNat 64 (4 * d))
    (hd : 4 * d < 2 ^ 32) {Q : MachineState → Prop}
    (hQ : ∀ c, c < 16 → (d + c) % 16 = 0 → ∀ s' : MachineData, Keep s' s →
      s'.regs.rax.toBitVec + BitVec.ofNat 64 (4 * c) = a → Q ⟨s', tA (131 + 8 * c)⟩) :
    Eventually (step1 tpProg.toExecutable) Q ⟨s, tA 51⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (4 * (d % 16)) := by
    simp (config := { zetaDelta := true }) only [va, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax, hrsi]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have e : BitVec.setWidth 32 (BitVec.ofNat 64 (4 * d)) = BitVec.ofNat 32 (4 * d) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [e, tp_m32 d hd]
  clear_value va
  subst hva
  rw [tp_m0]
  by_cases h : d % 16 = 0
  · rw [decide_eq_true h]
    sym =>
    kstep 1
    tactic =>
    simp only [↓reduceIte]
    sym =>
    kstep 3
    tactic =>
    exact .done _ (hQ 0 (by omega) (by omega) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩ (by rw [hrax]; exact BitVec.add_zero a))
  · rw [decide_eq_false h]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ev_bind (th_tree (d % 16) (by omega) (Nat.mod_lt _ (by decide)) _ ?_) ?_
    · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, th_u64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · rintro ⟨md, mpc⟩ ⟨hpc, hra, f, hf⟩
      simp only at hpc hra hf
      subst hpc
      refine .done _ (hQ (16 - d % 16) (by omega) (by omega) md ?_ ?_)
      · rw [hf]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl⟩
      · rw [hra, BitVec.sub_add_cancel]; exact hrax

set_option maxHeartbeats 8000000 in
theorem th_b [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (V : BV) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level)
    (hB : TH41 t P st split V s) (h40 : BitVec.ofInt 64 (V.fr .s40) = P.p2) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      ∃ c, m.pc = tA (131 + 8 * c) ∧ TSQ t P st split V c 0 m.data)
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
  refine th_disp _ (P.L.e + BitVec.ofNat 64 (4 * tvi P st split)) (tdi P st split) rfl ?_ (by simp only [tdi]; omega)
    ?_
  · show P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! +
      (Graph.ofGraph P.G).degree st.lab[split]!)) = _
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, tvi, tdi]
    have hgg : P.g.degree st.lab[split]! = (Graph.ofGraph P.G).degree st.lab[split]! := rfl
    omega
  · intro c hc hmd s' hK hax
    refine ⟨c, rfl, ⟨⟨⟨⟨⟨by rw [hK.rsp]; exact hrsp, by rw [hK.df]; exact hC.at_.mach.df,
        ⟨by rw [hK.rom]; exact hC.at_.mach.rom.1, by rw [hK.dmem]; exact hC.at_.mach.rom.2⟩⟩, hC.at_.fr, by rw [hK.dmem]; exact hm⟩,
      hC.rep, ⟨by rw [hK.r15]; exact hregs.lab, by rw [hK.r12]; exact hregs.ptn,
        by rw [hK.r11]; exact hregs.level⟩, hC.lc, hC.code, h40, by rw [hK.rbx]; exact hB.rbx,
      by rw [hK.r13]; exact hB.r13, by rw [hK.rsi], by rw [hK.r9], by rw [hK.r14],
      by rw [hK.rbp], by rw [hK.rdi], by rw [hK.r8]; exact hr8⟩,
      scanP_zero, mkRel_init hB.fresh1, mkRelNT_init _ hB.fresh2, w4Rel_init _,
      by rw [hK.rcx]; rfl, Nat.zero_le _⟩,
      by rw [hax, Nat.add_zero], by rw [Nat.sub_zero]; exact hmd, hB.d0, hc⟩⟩

/-- **The scan's set-up** (32-131). -/
theorem seg_scan_head : SegScanHead := by
  intro _ t P st split V W s hPF hT h40
  refine ev_bind (th_a t P st split V W s hPF.fixed hPF.sti.valid hT) ?_
  rintro ⟨md, mpc⟩ (⟨hpc, hd, hB⟩ | ⟨hpc, hB⟩)
  · exact .done _ (Or.inl ⟨hpc, hd, hB⟩)
  · simp only at hpc
    subst hpc
    refine ev_post (th_b t P st split V md hPF.fixed hPF.sti.valid hB h40) ?_
    rintro m ⟨c, h1, h2⟩
    exact Or.inr ⟨c, h1, V, h2⟩

end Track4.Sp.Fn.T3Triv
