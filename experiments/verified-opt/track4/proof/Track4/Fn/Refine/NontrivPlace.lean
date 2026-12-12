import Track4.Fn.Refine.NontrivScanL

/-!
# The nontrivial pass: the placement `L4082e0`

For the members `i = cell1, …, cell2` in order: `pos = bucket[count[i]]++`, `workperm[pos] =
lab[i]`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)
open Track4.Fn.Refine1.Place (cmin cmax cur wpv dst cur_get cur_succ wpv_succ dst_range get_mem
  multOf_get_pos)
open Hex.GraphIso.Nauty (multOf)

theorem nt_wst {m : Mem 64} {P : RP} {V : BV} (hm : m =⋆ Body P V)
    (habs : Absent bitTbl 512 m) {i : Nat} (hi : i < P.n) {a : BitVec 64}
    (ha : a = cellAddr 4 P.pW i) {k : Nat} (hk : k = 4) (v : Int) :
    (m.storeInt a k v =⋆ Body P { V with wp := upd V.wp i v }) ∧
      Absent bitTbl 512 (m.storeInt a k v) := by
  subst ha hk
  obtain ⟨F, hF⟩ := wp_load hm hi
  exact ⟨wp_store hm hi v, habs.store hF (Int.toBytes_length _ _) v⟩

theorem nt_sub_beq {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    (BitVec.ofNat 64 x - BitVec.ofNat 64 y == BitVec.zero 64) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp [BitVec.zero]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have h2 : BitVec.ofNat 64 x = BitVec.ofNat 64 y := by
      have := congrArg (· + BitVec.ofNat 64 y) he
      simpa [BitVec.sub_add_cancel, BitVec.zero] using this
    have := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- What one placement leaves. -/
structure PB (P : RP) (V : BV) (v pos u i : Nat) (s s1 : MachineData) : Prop where
  mem : s1.dmem =⋆ Body P { V with bk := upd V.bk v ((pos + 1 : Nat) : Int), wp := upd V.wp pos (u : Int) }
  abs : Absent bitTbl 512 s1.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rax, .rcx, .rdx, .rsi] s s1
  rax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1)

theorem nt_sx64 {x : Nat} (hx : x < 2147483648) :
    BitVec.signExtend 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 hx, toInt_ofNat64 (by omega)]

theorem nt_inc_val (pos : Nat) (hp : pos + 1 < 2147483648) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofInt 64 (BitVec.ofNat 64 (BitVec.ofNat 64 pos).toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 1)))).toNat).toNat).toInt = ((pos + 1 : Nat) : Int) := by
  have e : (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofInt 64 (BitVec.ofNat 64 (BitVec.ofNat 64 pos).toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 1)))).toNat).toNat) = BitVec.ofNat 32 (pos + 1) := by
    have h1 : Int64.toInt 1 = 1 := rfl
    rw [h1, BitVec.ofInt_toInt]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt]
    omega
  rw [e]; exact toInt_ofNat32 hp

theorem nt_u_val (u : Nat) (hu : u < 2147483648) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 u)).toNat).toNat).toInt =
      (u : Int) := by
  have e : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 u)).toNat).toNat =
      BitVec.ofNat 32 u := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  rw [e]; exact toInt_ofNat32 hu

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
theorem nt_p364 (P : RP) (V : BV) (i v pos u E : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem) (hnlt : P.n < 1073741824)
    (hi : i < P.n) (hv : v ≤ P.n) (hpos : pos < P.n) (hu : u < P.n) (hE : E ≤ P.n)
    (hcnt : V.cnt i = (v : Int)) (hbk : V.bk v = (pos : Int)) (hlab : V.lab i = (u : Int))
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hr11 : s.regs.r11.toBitVec = P.pcnt)
    (hr12 : s.regs.r12.toBitVec = P.pB) (hr10 : s.regs.r10.toBitVec = P.pl)
    (hr9 : s.regs.r9.toBitVec = P.pW) (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 E)
    (hk : ∀ s1 : MachineData, PB P V v pos u i s s1 →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s1, refineProg.toExecutable.addrOf (if i + 1 = E then 375 else 364)⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 364⟩ := by
  generalize hA : refineProg.toExecutable.addrOf (if i + 1 = E then 375 else 364) = A at hk
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨Fc, hFc⟩ := cnt_load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFc ?_
    tsimp
    rw [hr11, hrax, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hcnt, BitVec.ofInt_natCast,
    nt_sx64 (show v < 2147483648 by omega)]
  sym =>
  kstep 1
  tactic =>
  tsimp
  simp only [hr12, idx_addrK 4 v (by omega)]
  obtain ⟨Fb, hFb⟩ := bk_load hm (show v < P.n + 2 by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp; simp only [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hbk, BitVec.ofInt_natCast,
    nt_sx64 (show pos < 2147483648 by omega)]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp; simp only [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  rw [nt_inc_val pos (by omega)] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with bk := upd V.bk v ((pos + 1 : Nat) : Int) }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm]
    exact nt_bst hm habs (show v < P.n + 2 by omega) (by tsimp; simp only [cellAddr]) rfl _
  clear hdm
  obtain ⟨Fl, hFl⟩ := lab_load hm1 hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    tsimp
    rw [hr10, hrax, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hlab, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  tactic =>
  rename_i vax stax
  have hvax : vax = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  clear_value vax stax
  subst hvax
  obtain ⟨Fw, hFw⟩ := wp_load hm1 hpos
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hr9, idx_addrK 4 pos (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  rw [nt_u_val u (by omega)] at hdm
  obtain ⟨hm2, habs2⟩ : (dm2 =⋆ Body P { V with bk := upd V.bk v ((pos + 1 : Nat) : Int), wp := upd V.wp pos (u : Int) }) ∧
      Absent bitTbl 512 dm2 := by
    rw [← hdm]
    exact nt_wst hm1 habs1 hpos (by tsimp; rw [hr9, idx_addrK 4 pos (by omega), cellAddr]) rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  refine gen_status (q := refineProg) _ _ fun st hst => ?_
  have hz : st.zf = decide (E = i + 1) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [hrdi, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact nt_sub_beq (by omega) (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases h : i + 1 = E
  · simp only [show E = i + 1 from h.symm, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Kraken.Effects.All]
    simp only [h, ↓reduceIte] at hA
    subst hA
    exact hk'.out _ ⟨hm2, habs2, rfl, rfl, by regk, rfl⟩
  · simp only [show ¬ (E = i + 1) by omega, decide_false, Bool.not_false, ↓reduceIte,
      Kraken.Effects.All]
    simp only [h, ↓reduceIte] at hA
    subst hA
    exact hk'.out _ ⟨hm2, habs2, rfl, rfl, by regk, rfl⟩

set_option maxHeartbeats 4000000 in
/-- `L4082ab` to the placement loop: `cell2 < cell1` is false, `rax = cell1`, `rdi = cell2 + 1`. -/
theorem nt_p351 (P : RP) (V : BV) (c1 e : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hc1e : c1 < e) (hen : e < P.n)
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1)
    (h5c : BitVec.ofInt 32 (V.fr .s5c) = BitVec.ofNat 32 (e - 1))
    (h68 : BitVec.ofInt 64 (V.fr .s68) = BitVec.ofNat 64 c1)
    (h78 : BitVec.ofInt 64 (V.fr .s78) = P.pW) (h48 : BitVec.ofInt 64 (V.fr .s48) = P.pl)
    (h80 : BitVec.ofInt 64 (V.fr .s80) = P.pcnt)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 e)
    (hk : ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rax, .rdi, .r8, .r9, .r10, .r11] s s1 →
      s1.regs.rax.toBitVec = BitVec.ofNat 64 c1 → s1.regs.rdi.toBitVec = BitVec.ofNat 64 (e + 1) →
      s1.regs.r9.toBitVec = P.pW → s1.regs.r10.toBitVec = P.pl → s1.regs.r11.toBitVec = P.pcnt →
      s1.regs.r8.toBitVec = BitVec.ofNat 64 (c1 + 1) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 364⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 351⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h18]
  refine gen_status (q := refineProg) _ _ fun st hst => ?_
  have hc : (st.sf != st.of) = false := by
    rw [← hst]
    simp only [nt_u32, BitVec.setWidth_eq, hr14]
    rw [cond_l32, toInt_ofNat32 (show e < 2 ^ 31 by omega), toInt_ofNat32 (show c1 < 2 ^ 31 by omega)]
    simp only [decide_eq_false_iff_not, Int.not_lt]
    omega
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hc, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  obtain ⟨F5c, hF5c⟩ := fr_load hm .s5c
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF5c ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h5c]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h18]
  sym =>
  kstep 1
  tactic =>
  obtain ⟨Fs68, hFs68⟩ := fr_load hm .s68
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFs68 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h68]
  obtain ⟨Fs78, hFs78⟩ := fr_load hm .s78
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFs78 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h78]
  obtain ⟨Fs48, hFs48⟩ := fr_load hm .s48
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFs48 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h48]
  obtain ⟨Fs80, hFs80⟩ := fr_load hm .s80
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFs80 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h80]
  sym =>
  kstep 3
  tactic =>
  rename_i vdi stdi
  have hvdi : vdi = BitVec.ofNat 64 (e + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, ofNat_toNat_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_sub,
      UInt64.toNat, BitVec.toNat_ofInt]
    rw [show (Int64.toInt 1 % ((2 ^ 64 : Nat) : Int)).toNat = 1 from rfl]
    omega
  clear_value vdi stdi
  subst hvdi
  refine hk'.out _ rfl rfl rfl (by regk) rfl rfl rfl rfl rfl ?_
  simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, ofNat_toNat_bv]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_sub,
    UInt64.toNat, BitVec.toNat_ofInt]
  rw [show (Int64.toInt 1 % ((2 ^ 64 : Nat) : Int)).toNat = 1 from rfl]
  omega

end

/-- The placement's invariant after `o` members. -/
structure PI (P : RP) (V0 : BV) (cs : List Nat) (c1 : Nat) (mem : Array Nat) (o : Nat)
    (s0 s : MachineData) (V : BV) : Prop where
  mem_ : s.dmem =⋆ Body P V
  abs : Absent bitTbl 512 s.dmem
  rom : s.rom = s0.rom
  df : s.df = s0.df
  regs : RegK [.rax, .rcx, .rdx, .rsi] s0 s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (c1 + o)
  fr : V.fr = V0.fr
  lab : V.lab = V0.lab
  ptn : V.ptn = V0.ptn
  nc : V.nc = V0.nc
  cnt : V.cnt = V0.cnt
  aw : V.aw = V0.aw
  ws : V.ws = V0.ws
  bk : ∀ y, cmin cs ≤ y → 0 < multOf cs y → V.bk y = cur cs (cmin cs) c1 o y
  wp : ∀ q, V.wp q = wpv cs (cmin cs) c1 mem P.n o V0.wp q

/-- The placement's constants. -/
structure PK (P : RP) (V0 : BV) (cs : List Nat) (c1 e : Nat) (mem : Array Nat) (s0 : MachineData) :
    Prop where
  nlt : P.n < 1073741824
  rdi : s0.regs.rdi.toBitVec = BitVec.ofNat 64 (e + 1)
  r9 : s0.regs.r9.toBitVec = P.pW
  r10 : s0.regs.r10.toBitVec = P.pl
  r11 : s0.regs.r11.toBitVec = P.pcnt
  r12 : s0.regs.r12.toBitVec = P.pB
  len : cs.length = e + 1 - c1
  c1e : c1 < e
  en : e < P.n
  csn : ∀ o : Nat, cs[o]! ≤ P.n
  cnt : ∀ o < cs.length, V0.cnt (c1 + o) = (cs[o]! : Int)
  lab : ∀ o < cs.length, V0.lab (c1 + o) = (mem[o]! : Int)
  memn : ∀ o < cs.length, mem[o]! < P.n

section
variable [WellFormedLayout refineProg]

/-- **The placement loop** `L4082e0`, by induction on the members left. -/
theorem nt_place_loop {P : RP} {V0 : BV} {cs : List Nat} {c1 e : Nat} {mem : Array Nat}
    {s0 : MachineData} (hK : PK P V0 cs c1 e mem s0) (Q : MachineState → Prop)
    (hk : ∀ (s : MachineData) (V : BV), PI P V0 cs c1 mem cs.length s0 s V →
      Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 375⟩) :
    ∀ (d o : Nat) (s : MachineData) (V : BV), cs.length - o = d → o < cs.length →
      PI P V0 cs c1 mem o s0 s V →
      Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 364⟩ := by
  intro d
  induction d with
  | zero => intro o s V hd ho; omega
  | succ d ih =>
    intro o s V hd ho hI
    have hlen := hK.len
    have hen := hK.en
    have hc1e := hK.c1e
    have hdr := dst_range (cs := cs) (cell1 := c1) o ho
    have hAo : cmin cs ≤ cs[o]! := Track4.Fn.Refine1.Place.cmin_le (get_mem ho)
    have hmo := multOf_get_pos ho
    have hcsn := hK.csn o
    have hmn := hK.memn o ho
    have hreg : ∀ r : Reg64, r ∉ [Reg64.rax, .rcx, .rdx, .rsi] →
        s.regs.get64 r = s0.regs.get64 r := hI.regs
    refine nt_p364 P V (c1 + o) cs[o]! (dst cs (cmin cs) c1 o) mem[o]! (e + 1) s Q hI.mem_ hI.abs
      hK.nlt (by omega) hcsn (by omega) hmn (by omega)
      (by rw [hI.cnt]; exact hK.cnt o ho)
      (by rw [hI.bk _ hAo hmo, cur_get ho])
      (by rw [hI.lab]; exact hK.lab o ho) hI.rax
      (by rw [show s.regs.r11.toBitVec = s0.regs.r11.toBitVec from hreg .r11 (by simp)]; exact hK.r11)
      (by rw [show s.regs.r12.toBitVec = s0.regs.r12.toBitVec from hreg .r12 (by simp)]; exact hK.r12)
      (by rw [show s.regs.r10.toBitVec = s0.regs.r10.toBitVec from hreg .r10 (by simp)]; exact hK.r10)
      (by rw [show s.regs.r9.toBitVec = s0.regs.r9.toBitVec from hreg .r9 (by simp)]; exact hK.r9)
      (by rw [show s.regs.rdi.toBitVec = s0.regs.rdi.toBitVec from hreg .rdi (by simp)]; exact hK.rdi)
      ?_
    intro s1 hB
    have hI' : PI P V0 cs c1 mem (o + 1) s0 s1
        { V with bk := upd V.bk cs[o]! ((dst cs (cmin cs) c1 o + 1 : Nat) : Int), wp := upd V.wp (dst cs (cmin cs) c1 o) (mem[o]! : Int) } := by
      refine ⟨hB.mem, hB.abs, by rw [hB.rom, hI.rom], by rw [hB.df, hI.df],
        RegK.trans hI.regs hB.regs, by rw [hB.rax]; congr 1, hI.fr, hI.lab, hI.ptn, hI.nc, hI.cnt,
        hI.aw, hI.ws, ?_, ?_⟩
      · intro y hy hmy
        simp only [upd]
        rw [cur_succ hAo hy ho]
        by_cases hyo : y = cs[o]!
        · rw [if_pos hyo, if_pos hyo]; push_cast; rfl
        · rw [if_neg hyo, if_neg hyo]; exact hI.bk y hy hmy
      · intro q
        simp only [upd]
        rw [wpv_succ _ _ _ _ _ _ _ (by omega)]
        by_cases hq : q = dst cs (cmin cs) c1 o
        · rw [if_pos hq, if_pos hq]
        · rw [if_neg hq, if_neg hq]; exact hI.wp q
    by_cases hend : c1 + o + 1 = e + 1
    · rw [if_pos hend]
      have : o + 1 = cs.length := by omega
      rw [this] at hI'
      exact hk _ _ hI'
    · rw [if_neg hend]
      exact ih (o + 1) s1 _ (by omega) (by omega) hI'

end

end Track4.Fn.RefineP
