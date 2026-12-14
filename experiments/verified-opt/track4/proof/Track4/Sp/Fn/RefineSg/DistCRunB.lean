import Track4.Sp.Fn.RefineSg.DistCRun

/-!
# `CellSeg`: the first run's loop (255-258, 249-254, 224-225)

`fr_255`: compare `HITS[lab[v2]]` with `w1` (to 249 when equal, to 259 when not); `fr_249`: the
next `ptn` test, back to 255 with `v2 + 1`, or (the run is the whole cell) `v1 := v2 + 1` and
back to 226.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

@[simp] theorem hash_lab {n : Nat} (s : RefineSt n) (v : Nat) : (s.hash v).lab = s.lab := rfl
@[simp] theorem hash_hits {n : Nat} (s : RefineSt n) (v : Nat) : (s.hash v).hits = s.hits := rfl
@[simp] theorem hash_ptn {n : Nat} (s : RefineSt n) (v : Nat) : (s.hash v).ptn = s.ptn := rfl

/-- `DM` across register-only steps. -/
theorem DM.mv {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m m' : MachineData}
    (h : DM t P s V m) (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) : DM t P s V m' :=
  ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, by rw [hmem]; exact h.at_.mach.rom.2⟩⟩,
    h.at_.fr, by rw [hmem]; exact h.at_.mem⟩,
    h.rep, h.hits, h.code, h.lc, by rw [h12]; exact h.lab, by rw [h15]; exact h.act,
    by rw [h8]; exact h.level, by rw [hcx]; exact h.hitsp, h.s18, h.s30⟩

theorem rep_lab {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) (lab : Array Nat)
    (hl : ∀ i < P.n, V.lab i = (lab[i]! : Int)) : Rep P V { s with lab := lab } :=
  ⟨hl, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive, h.marks, h.ptnSmall⟩

/-- `DM` of the same state with the `lab` the memory holds. -/
theorem DM.relab {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DM t P s V m) (lab : Array Nat) (hl : ∀ i < P.n, V.lab i = (lab[i]! : Int)) :
    DM t P { s with lab := lab } V m :=
  ⟨h.at_, rep_lab h.rep lab hl, h.hits, h.code, h.lc, h.lab, h.act, h.level, h.hitsp, h.s18, h.s30⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **255-257**: `HITS[lab[v2]] = w1`? -/
theorem fr_255 (t : MachineData) (P : RP) (s : RefineSt P.n) (first v2 : Nat) (V : BV)
    (m : MachineData) (hF : Fixed t P) (hR : R255 t P s first v2 V m) (hv2 : v2 < P.n)
    (hlab : s.lab[v2]! < P.n) (hw : s.hits[s.lab[v2]!]! ≤ P.n)
    (hw1 : s.hits[s.lab[first]!]! ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => R255 t P s first v2 V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 249 1555) ∧
            s.hits[s.lab[v2]!]! = s.hits[s.lab[first]!]!) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 259 1555) ∧
            s.hits[s.lab[v2]!]! ≠ s.hits[s.lab[first]!]!)))
      ⟨m, refineSgProg.toExecutable.addrOf 255⟩ := by
  have hD := hR.dm
  have hm := hD.at_.mem
  have hn1 := hF.nm.nlt
  have hl3 : s.lab[v2]! < P.c3 := by have := hF.c3; omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hv2
  obtain ⟨Fw, hFw⟩ := w3_load hm hl3
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab v2)))) =
      BitVec.ofNat 64 s.lab[v2]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.lab _ hv2, hash_lab, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  have hwv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 s.lab[v2]!))) =
      BitVec.ofNat 32 s.hits[s.lab[v2]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.hits _ hlab, hash_hits, BitVec.ofInt_natCast]
  have hsi : BitVec.ofNat 32 m.regs.rsi.toNat = BitVec.ofNat 32 s.hits[s.lab[first]!]! := by
    show BitVec.ofNat 32 m.regs.rsi.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hR.rsi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hD.lab, hR.rax, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one,
      BitVec.ofInt_toInt, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 1 = 1#64 from rfl, BitVec.mul_one]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    kaddr
    simp only [cellAddr, hD.hitsp, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hwv, hsi]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (s.hits[s.lab[v2]!]! = s.hits[s.lab[first]!]!) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32]
    rw [cond_z32]
    by_cases h : s.hits[s.lab[v2]!]! = s.hits[s.lab[first]!]!
    · simp [h]
    · simp only [h, decide_false, decide_eq_false_iff_not]
      intro h'
      apply h
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      omega
  sym =>
  kstep 1
  tactic =>
  have hR' : ∀ (d : MachineData), d.dmem = m.dmem → d.rom = m.rom → d.regs.rsp = m.regs.rsp →
      d.df = m.df → d.regs.r12 = m.regs.r12 → d.regs.r15 = m.regs.r15 → d.regs.r8 = m.regs.r8 →
      d.regs.rcx = m.regs.rcx → d.regs.rax = m.regs.rax → d.regs.rbx = m.regs.rbx →
      d.regs.rdx = m.regs.rdx → d.regs.rsi = m.regs.rsi → d.regs.r10 = m.regs.r10 →
      d.regs.r11 = m.regs.r11 → d.regs.r13 = m.regs.r13 → R255 t P s first v2 V d :=
    fun d a b c e f g h i j k l o p q r => ⟨hD.mv a b c e f g h i, by rw [j]; exact hR.rax,
      by rw [k]; exact hR.rbx, by rw [l]; exact hR.rdx, by rw [o]; exact hR.rsi,
      by rw [p]; exact hR.r10, by rw [q]; exact hR.r11, by rw [r]; exact hR.r13, hR.s28⟩
  by_cases he : s.hits[s.lab[v2]!]! = s.hits[s.lab[first]!]!
  · simp only [hcnd, decide_eq_true he, ↓reduceIte]
    exact .done _ ⟨hR' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      Or.inl ⟨rfl, he⟩⟩
  · simp only [hcnd, decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hR' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      Or.inr ⟨rfl, he⟩⟩

set_option maxHeartbeats 8000000 in
/-- **249-254** (and 224-225): `v2 + 1`, test `ptn[v2]`: the run is the whole cell (to 226 with
`v1 := v2 + 1`) or the run's head again. -/
theorem fr_249 (t : MachineData) (P : RP) (s : RefineSt P.n) (first v2 : Nat) (V : BV)
    (m : MachineData) (hF : Fixed t P) (hR : R255 t P s first v2 V m) (hv2 : v2 < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => (m'.pc = refineSgProg.toExecutable.addrOf (min 226 1555) ∧
          s.ptn[v2]! ≤ P.level ∧ DM t P (s.hash first) V m'.data ∧
          m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + 1)) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 255 1555) ∧ P.level < s.ptn[v2]! ∧
          R255 t P s first (v2 + 1) V m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 249⟩ := by
  have hD := hR.dm
  have hm := hD.at_.mem
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hps : s.ptn[v2]! < 2147483648 := by simpa using hD.rep.ptnSmall v2 hv2
  obtain ⟨Fp, hFp⟩ := ptn_load hm hv2
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn v2))) =
      BitVec.ofNat 32 s.ptn[v2]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.ptn _ hv2, hash_ptn, BitVec.ofInt_natCast]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (v2 + 1)) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hR.rax]
    try bv_omega
  have hrbx : s1.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hR.rbx,
      Track4.Fn.RefineP.pk_sw3264]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧ s1.regs.r10 = m.regs.r10 ∧
      s1.regs.r11 = m.regs.r11 ∧ s1.regs.r13 = m.regs.r13 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  have hlv : BitVec.ofNat 32 s1.regs.r8.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s1.regs.r8.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, e1.2.2.2.2.2.2.1]; exact hD.level
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (e1.2.2.2.1 ▸ hFp) ?_
    kaddr
    simp only [cellAddr, e1.2.2.2.2.2.2.2.2.2.1, hR.r10, hrax, show ((1 : Nat) : Int) = 1 from rfl,
      Int.mul_one, BitVec.ofInt_toInt,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 1 = 1#64 from rfl, BitVec.mul_one]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hpa, hlv]
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hr8 : s1.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level := by
    rw [e1.2.2.2.2.2.2.1]; exact hD.level
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (s.ptn[v2]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hr8]
    rw [cond_le32, toInt_ofNat32 hps, toInt_ofNat32 hlev]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  by_cases hp : s.ptn[v2]! ≤ P.level
  · simp only [hcnd, decide_eq_true hp, ↓reduceIte]
    clear hcnd hsf
    sym =>
    kstep 1
    tactic =>
    refine pk_ckpt fun s2 hs2 => ?_
    have e2 : s2.dmem = m.dmem ∧ s2.rom = m.rom ∧ s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧
        s2.regs.r12 = m.regs.r12 ∧ s2.regs.r15 = m.regs.r15 ∧ s2.regs.r8 = m.regs.r8 ∧
        s2.regs.rcx = m.regs.rcx ∧
        s2.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + 1) := by
      subst hs2
      refine ⟨e1.2.2.2.1, e1.2.2.1, e1.1, e1.2.1, e1.2.2.2.2.2.1, e1.2.2.2.2.1, e1.2.2.2.2.2.2.1,
        e1.2.2.2.2.2.2.2.1, ?_⟩
      simp only [ofNat_toNat_bv, pk_lo32, hrbx, Track4.Fn.RefineP.pk_sw3264]
    clear hs2
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := e2
    exact .done _ (Or.inl ⟨rfl, hp, hD.mv f1 f2 f3 f4 f5 f6 f7 f8, f9⟩)
  · simp only [hcnd, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    clear hcnd hsf
    refine pk_ckpt fun s2 hs2 => ?_
    have e2 : s2.dmem = m.dmem ∧ s2.rom = m.rom ∧ s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧
        s2.regs.r12 = m.regs.r12 ∧ s2.regs.r15 = m.regs.r15 ∧ s2.regs.r8 = m.regs.r8 ∧
        s2.regs.rcx = m.regs.rcx ∧ s2.regs.rsi = m.regs.rsi ∧ s2.regs.r10 = m.regs.r10 ∧
        s2.regs.r11 = m.regs.r11 ∧ s2.regs.r13 = m.regs.r13 ∧ s2.regs.rax = s1.regs.rax ∧
        s2.regs.rbx = s1.regs.rbx ∧
        s2.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 s.ptn[v2 + 1 - 1]! := by
      subst hs2
      refine ⟨e1.2.2.2.1, e1.2.2.1, e1.1, e1.2.1, e1.2.2.2.2.2.1, e1.2.2.2.2.1, e1.2.2.2.2.2.2.1,
        e1.2.2.2.2.2.2.2.1, e1.2.2.2.2.2.2.2.2.1, e1.2.2.2.2.2.2.2.2.2.1, e1.2.2.2.2.2.2.2.2.2.2.1,
        e1.2.2.2.2.2.2.2.2.2.2.2, rfl, rfl, ?_⟩
      simp only [Nat.add_sub_cancel, ofNat_toNat_bv, pk_sw32, Track4.Fn.RefineP.pk_sw3264]
    clear hs2
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := e2
    exact .done _ (Or.inr ⟨rfl, by omega, ⟨hD.mv f1 f2 f3 f4 f5 f6 f7 f8, by rw [f13]; exact hrax,
      by rw [f14]; exact hrbx, f15, by rw [f9]; exact hR.rsi, by rw [f10]; exact hR.r10,
      by rw [f11]; exact hR.r11, by rw [f12]; exact hR.r13, hR.s28⟩⟩)

set_option maxHeartbeats 8000000 in
/-- **259-268**: a second key at `v2 = u` (259-260 `jge` not taken: `ptn[u - 1] > level`); the
insertion's head (291) at `j = u` with `(w1, u, n + 2, u, lab)`. -/
theorem fr_259 (t : MachineData) (P : RP) (s : RefineSt P.n) (first u : Nat) (V : BV)
    (m : MachineData) (hF : Fixed t P) (hR : R255 t P s first u V m) (hu : u < P.n)
    (hfu : first < u) (hp : P.level < s.ptn[u - 1]!) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 291 1555) ∧ ∃ V',
        MH t P s first u (s.hits[s.lab[first]!]!, u, P.n + 2, u, s.lab) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 259⟩ := by
  have hD := hR.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hps : s.ptn[u - 1]! < 2147483648 := by simpa using hD.rep.ptnSmall (u - 1) (by omega)
  have hlv : BitVec.ofNat 32 m.regs.r8.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 m.regs.r8.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hD.level
  have hdx : BitVec.ofNat 32 m.regs.rdx.toNat = BitVec.ofNat 32 s.ptn[u - 1]! := by
    show BitVec.ofNat 32 m.regs.rdx.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hR.rdx
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (sf.sf == sf.of) = decide (s.ptn[u - 1]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hD.level,
      hR.rdx, hlv, hdx]
    rw [cond_ge32, toInt_ofNat32 hps, toInt_ofNat32 hlev]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  simp only [hcnd, decide_eq_false (show ¬ s.ptn[u - 1]! ≤ P.level by omega), Bool.false_eq_true,
    ↓reduceIte]
  clear hcnd hsf
  obtain ⟨F28, hF28⟩ := fr_load4 hm .s28 rfl
  have h28 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s28)))) =
      BitVec.ofNat 64 (first + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hR.s28]; exact pk_sext (by omega)
  have hbx : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbx.toNat) = BitVec.ofNat 64 u := by
    show BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbx.toBitVec.toNat) = _
    rw [BitVec.ofNat_toNat, hR.rbx]; exact pk_sext (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF28 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h28]
  sym =>
  kstep 1
  tactic =>
  simp only [hbx]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s40 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s40 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl)
  clear hX
  generalize hY : (BitVec.ofNat 32 m.regs.r13.toNat).toInt = y at hm1
  have hy : BitVec.ofInt 32 y = BitVec.ofNat 32 first := by
    rw [← hY, BitVec.ofInt_toInt]
    show BitVec.ofNat 32 m.regs.r13.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hR.r13
  clear hY
  obtain ⟨F38, hF38⟩ := fr_load hm1 .s38
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF38 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s38 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl) rfl
  clear hX
  generalize hZ : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 (first + 1)).toNat).toNat).toInt
    = z at hm2
  have hz : BitVec.ofInt 64 z = BitVec.ofNat 64 (first + 1) := by
    rw [← hZ, BitVec.ofInt_toInt, ofNat_toNat_bv, ofNat_toNat_bv]
  clear hZ
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = dm2 ∧ s2.rom = m.rom ∧ s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧
      s2.regs.r12 = m.regs.r12 ∧ s2.regs.r15 = m.regs.r15 ∧ s2.regs.r8 = m.regs.r8 ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.rsi = m.regs.rsi ∧ s2.regs.r11 = m.regs.r11 ∧
      s2.regs.rax.toBitVec = BitVec.ofNat 64 u ∧ s2.regs.rdx.toBitVec = BitVec.ofNat 64 u ∧
      s2.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 u ∧
      s2.regs.rbx = m.regs.rbx ∧
      s2.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (cw P.n (P.n + 2)) := by
    subst hs2
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_⟩
    · simp only [ofNat_toNat_bv]
    · simp only [ofNat_toNat_bv]
    · simp only [ofNat_toNat_bv, pk_lo32, hR.rbx, Track4.Fn.RefineP.pk_sw3264]
    · rw [show cw P.n (P.n + 2) = 2000000002 by simp [cw]]
      simp only [ofNat_toNat_bv, Track4.Fn.RefineP.pk_sw3264]; rfl
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := e2
  have hD1 := hD.setfr .s40 _ (by decide) { m with dmem := dm1 } hm1 hab1 rfl rfl rfl rfl rfl rfl rfl
  have hm2' : s2.dmem =⋆ Body P { { V with fr := setF V.fr .s40 (lo32 (V.fr .s40) y) } with
      fr := setF (setF V.fr .s40 (lo32 (V.fr .s40) y)) .s38 z } := by rw [f1]; exact hm2
  have hab2' : Absent sparseBit 512 s2.dmem := by rw [f1]; exact hab2
  have hD2 := hD1.setfr .s38 z (by decide) s2 hm2' hab2' f2 f3 f4 f5 f6 f7 f8
  refine .done _ ⟨rfl, _, ⟨hD2.relab s.lab (fun i hi => by rw [hD.rep.lab i hi, hash_lab]),
    ⟨by rw [f9]; exact hR.rsi, f13, f15, by rw [f14]; exact hR.rbx, by rw [f10]; exact hR.r11,
      ?_, ?_, ?_⟩, f11, f12⟩⟩
  · show BitVec.ofInt 32 (setF (setF V.fr .s40 (lo32 (V.fr .s40) y)) .s38 z .s28) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hR.s28
  · show BitVec.ofInt 64 (setF (setF V.fr .s40 (lo32 (V.fr .s40) y)) .s38 z .s38) = _
    rw [setF_self]; exact hz
  · show BitVec.ofInt 32 (setF (setF V.fr .s40 (lo32 (V.fr .s40) y)) .s38 z .s40) = _
    rw [setF_ne _ _ (by decide), setF_self, ofInt32_lo32, hy]

end

end Track4.Sp.Fn.RefineSg
