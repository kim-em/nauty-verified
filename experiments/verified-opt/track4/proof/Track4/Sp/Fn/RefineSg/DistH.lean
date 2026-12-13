import Track4.Sp.Fn.RefineSg.DistDefs

/-!
# `refine_sg`'s distance split: the cell loop's head (226-237, 224-225)

`dh_226`: the bound test `v1 < n` (226-228; to 317 when `v1 = n`). `dh_229`: the `ptn[v1]`
test (229-237): a singleton goes back to the head with `v1 + 1` (224-225), a nontrivial cell
to `C238`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The low half of a 4-byte store into an 8-byte slot. -/
theorem ofInt32_lo32 (x v : Int) : BitVec.ofInt 32 (lo32 x v) = BitVec.ofInt 32 v := by
  rw [← ofInt_ofBytes_toBytes 32 4 rfl (lo32 x v), toBytes4_lo32, ofInt_ofBytes_toBytes 32 4 rfl]

/-- A store to a scratch slot keeps `DM`. -/
theorem DM.setfr {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DM t P s V m) (f : RSF) (v : Int)
    (hf : f ∉ [RSF.s24, .s08, .s18, .s30, .rbx, .rbp, .r12, .r13, .r14, .r15, .s50, .s58, .s60,
      .s68]) (m' : MachineData)
    (hmem : m'.dmem =⋆ Body P { V with fr := setF V.fr f v })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DM t P s { V with fr := setF V.fr f v } m' := by
  have k : ∀ g, g ∈ [RSF.s24, .s08, .s18, .s30, .rbx, .rbp, .r12, .r13, .r14, .r15, .s50, .s58,
      .s60, .s68] → setF V.fr f v g = V.fr g := fun g hg => setF_ne _ _ (fun e => hf (e ▸ hg))
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩,
    pk_frOk h.at_.fr f v (fun hh => hf (by simp at hh ⊢; rcases hh with h|h|h|h|h|h|h|h|h|h <;>
      simp [h])), hmem⟩,
    pk_rep_fr h.rep f v (fun e => hf (by simp [e])), h.hits, ?_, h.lc,
    by rw [h12]; exact h.lab, by rw [h15]; exact h.act, by rw [h8]; exact h.level,
    by rw [hcx]; exact h.hitsp, ?_, ?_⟩
  · show BitVec.ofInt 64 (setF V.fr f v .s08) = _; rw [k _ (by decide)]; exact h.code
  · show BitVec.ofInt 64 (setF V.fr f v .s18) = _; rw [k _ (by decide)]; exact h.s18
  · show BitVec.ofInt 64 (setF V.fr f v .s30) = _; rw [k _ (by decide)]; exact h.s30

theorem LH.congr {t : MachineData} {P : RP} {s : RefineSt P.n} {first : Nat} {V : BV}
    {m m' : MachineData} (h : LH t P s first V m) (hr : m'.regs = m.regs) (hd : m'.df = m.df)
    (hm : m'.dmem = m.dmem) (ho : m'.rom = m.rom) : LH t P s first V m' := by
  obtain ⟨r, z, st, d, dm, ro⟩ := m
  obtain ⟨r', z', st', d', dm', ro'⟩ := m'
  simp only at hr hd hm ho
  subst hr hd hm ho
  obtain ⟨⟨⟨⟨a1, a2, a3⟩, a4, a5⟩, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, b1, b2⟩ := h
  exact ⟨⟨⟨⟨a1, a2, a3⟩, a4, a5⟩, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, b1, b2⟩

theorem DM.congr {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV}
    {m m' : MachineData} (h : DM t P s V m) (hr : m'.regs = m.regs) (hd : m'.df = m.df)
    (hm : m'.dmem = m.dmem) (ho : m'.rom = m.rom) : DM t P s V m' := by
  obtain ⟨r, z, st, d, dm, ro⟩ := m
  obtain ⟨r', z', st', d', dm', ro'⟩ := m'
  simp only at hr hd hm ho
  subst hr hd hm ho
  obtain ⟨⟨⟨a1, a2, a3⟩, a4, a5⟩, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h
  exact ⟨⟨⟨a1, a2, a3⟩, a4, a5⟩, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- **226-228**: `cmp n, r13d; jge 317`. -/
theorem dh_226 (t : MachineData) (P : RP) (s : RefineSt P.n) (first : Nat) (V : BV)
    (m : MachineData) (hF : Fixed t P) (hL : LH t P s first V m) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => LH t P s first V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 229 1555) ∧ first < P.n) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 317 1555) ∧ first = P.n)))
      ⟨m, refineSgProg.toExecutable.addrOf 226⟩ := by
  have hm := hL.dm.at_.mem
  have hrsp := hL.dm.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hle := hL.le
  obtain ⟨vn, hvn, Fn, hFn⟩ := sa_n_load hm
  have hn32 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)) = BitVec.ofNat 32 P.n := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, Track4.ofInt32_toInt, hvn, BitVec.ofInt_natCast]
  have h13 : BitVec.ofNat 32 m.regs.r13.toNat = BitVec.ofNat 32 first := by
    show BitVec.ofNat 32 m.regs.r13.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hL.r13
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hn32, h13]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (sf.sf == sf.of) = decide (P.n ≤ first) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  by_cases hf : P.n ≤ first
  · simp only [hcnd, hf, decide_true, ↓reduceIte]
    exact .done _ ⟨hL.congr rfl rfl rfl rfl, Or.inr ⟨rfl, by omega⟩⟩
  · simp only [hcnd, hf, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hL.congr rfl rfl rfl rfl, Or.inl ⟨rfl, by omega⟩⟩

set_option maxHeartbeats 8000000 in
/-- **229-237** (and 224-225): load `ptn[v1]`; a singleton goes back to 226 with `v1 + 1`. -/
theorem dh_229 (t : MachineData) (P : RP) (s : RefineSt P.n) (first : Nat) (V : BV)
    (m : MachineData) (hF : Fixed t P) (hL : LH t P s first V m) (hlt : first < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 226 1555) ∧ s.ptn[first]! ≤ P.level ∧
          LH t P s (first + 1) V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 238 1555) ∧
          C238 t P s first V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 229⟩ := by
  have hD := hL.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hps := hD.rep.ptnSmall first hlt
  have h13 : BitVec.ofNat 32 m.regs.r13.toNat = BitVec.ofNat 32 first := by
    show BitVec.ofNat 32 m.regs.r13.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hL.r13
  have h18 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s18.width (V.fr .s18))) = P.pp := by
    rw [show RSF.s18.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.s18
  have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 first) = BitVec.ofNat 64 first :=
    pk_sext (by omega)
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h18, h13, hsx]
  have hr13n : m.regs.r13.toNat % 2 ^ 32 = first := by
    have := congrArg BitVec.toNat hL.r13
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    show m.regs.r13.toBitVec.toNat % 2 ^ 32 = first
    omega
  have hb : BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 m.regs.r13.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (first + 1) := by
    rw [BitVec.ofInt_toInt, show BitVec.ofInt 64 0 = 0#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s28 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  simp only [hb, h13, hsx]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s28 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl)
  clear hX
  generalize hY : (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64
    (BitVec.ofNat 32 (first + 1))).toNat).toNat).toInt = y at hm1
  have hy : BitVec.ofInt 32 y = BitVec.ofNat 32 (first + 1) := by
    rw [← hY, BitVec.ofInt_toInt]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  clear hY
  obtain ⟨Fp, hFp⟩ := ptn_load hm1 hlt
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn first))) =
      BitVec.ofNat 32 s.ptn[first]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.ptn _ hlt, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 m.regs.r8.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 m.regs.r8.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hD.level
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
    simp only [cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpv : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 s.ptn[first]!)).toNat).toNat =
      BitVec.ofNat 32 s.ptn[first]! := by
    rw [ofNat_toNat_bv, pk_sw32]
  have hrax : 0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 first).toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (4 * first) := by
    rw [ofNat_toNat_bv]
    have := pk_lea4 (j := first) (by omega)
    simpa only [BitVec.setWidth_eq, show BitVec.ofInt 64 0 = 0#64 from rfl] using this
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (s.ptn[first]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [hpa, Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, hD.level, Track4.Fn.RefineP.pk_sw3264]
    rw [cond_le32, toInt_ofNat32 hps, toInt_ofNat32 hlev]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  by_cases hp : s.ptn[first]! ≤ P.level
  · simp only [hcnd, decide_eq_true hp, ↓reduceIte]
    clear hcnd hsf
    sym =>
    kstep 1
    tactic =>
    refine .done _ ⟨_, Or.inl ⟨rfl, hp,
      ⟨hD.setfr .s28 _ (by decide) _ hm1 hab1 rfl rfl rfl rfl rfl rfl rfl, ?_, by omega⟩⟩⟩
    simp only [ofNat_toNat_bv, pk_sw32, Track4.Fn.RefineP.pk_sw3264]
  · simp only [hcnd, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    clear hcnd hsf
    refine .done _ ⟨_, Or.inr ⟨rfl, ⟨hD.setfr .s28 _ (by decide) _ hm1 hab1 rfl rfl rfl rfl rfl
      rfl rfl, hL.r13, hlt, rfl, ?_, ?_, ?_, rfl, ?_, by omega⟩⟩⟩
    · exact hrax
    · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (first + 1))) = _
      exact Track4.Fn.RefineP.pk_sw3264 _
    · show BitVec.ofInt 32 (setF V.fr .s28 (lo32 (V.fr .s28) y) .s28) = _
      rw [setF_self, ofInt32_lo32, hy]
    · exact (Track4.Fn.RefineP.pk_sw3264 _).trans hpa

end

end Track4.Sp.Fn.RefineSg
