import Track4.Sp.Fn.RefineSg.TrivA
import Track4.Sp.Fn.RefineSg.StartC

/-!
# `refine_sg`'s trivial pass: the stamp overflows (directives 1165-1194)

`L40bc72` (1180-1194): `memset(vmark1, 0, 2 vmark1_sz)` (`r11d` spilled to slot `0x08`), stamp
`1`, back to 775. `L40bc33` (1165-1179): the same for `vmark2`, back to 781. The `memset` call
state for `vmark1` is NtReset's `TrK`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr bv_ne_zero)

theorem tr_sz_ne {t : MachineData} {P : RP} (hF : Fixed t P) {f : NausparseF} (h1 : f ≠ .snworkSz)
    (h2 : f ≠ .snwork) (hn : P.n ≤ (P.b f).toNat) :
    (BitVec.ofInt 64 (P.b f) == BitVec.zero 64) = false := by
  have hs := hF.szs f h1 h2
  have hn0 := hF.nm.n0
  rw [beq_eq_false_iff_ne]
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofInt] at this
  simp at this
  omega

theorem tr_dbl (y : BitVec 64) :
    BitVec.ofNat 64 y.toNat + BitVec.ofInt 64 ((BitVec.ofNat 64 y.toNat).toInt * ((1 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = y + y := by
  rw [show Int64.toInt 0 = 0 from rfl]; simp

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
/-- 1180-1188: the overflow of stamp 1 up to `memset`'s entry (`TrK`, returning to 1189). -/
theorem ov1_call (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hO : TrOv1 t P st split V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 1189 1555) + -41797 ∧
        ∃ x, TrK t P st split V x (refineSgProg.toExecutable.addrOf (min 1189 1555)) m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 1180⟩ := by
  have hm := hO.at_.mem
  have hrsp := hO.at_.mach.rsp
  have hab := hO.at_.mach.rom.2
  have r1181 := hAd.ripC.r1181
  have r1184 := hAd.ripC.r1184
  obtain ⟨F1, hF1⟩ := b_load hm .vmark1Sz
  obtain ⟨F2, hF2⟩ := b_load hm .vmark1
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r1181]
    exact at_eq hF1 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rename_i vt va
  have hvt : vt = BitVec.ofInt 64 (P.b .vmark1Sz) := by
    simp (config := { zetaDelta := true }) only [vt, nausparse_width, BitVec.and_self,
      ofInt_ofBytes_toBytes 64 8 rfl, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value vt
  subst hvt
  have hz := tr_sz_ne hF (f := .vmark1Sz) (by decide) (by decide) hF.mc1
  simp only [nausparse_width, ofInt_ofBytes_toBytes 64 8 rfl]
  refine gen_status _ _ fun sf hsf => ?_
  have hcnd : sf.zf = false := by rw [← hsf]; exact hz
  clear hsf
  sym =>
  kstep 1
  tactic =>
  simp only [hcnd, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  clear hcnd
  obtain ⟨F3, hF3⟩ := fr_load4 hm .s08 rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r1184]
    exact at_eq hF2 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access,
    Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s08 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl)
  clear hX
  rw [tms_body_eq] at hm1
  have hsz1 := hF.szs .vmark1Sz (by decide) (by decide)
  have hm2 := sep_mono (fun _ h => h) (fun _ h => CellsAt.owned_sep (by show 2 * (P.b .vmark1Sz).toNat ≤ 2 ^ 64; omega) h) hm1
  have hc := Kraken.Stack.Owned.elim hm2
  have hbs := hc.choose_spec.1
  have hmc := hc.choose_spec.2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hmc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 192#64 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r8
  subst hr8
  have hregs := hO.regs
  refine .done _ ⟨rfl, _, ⟨by simp only [hrsp] <;> bv_omega, hO.at_.mach.df,
    hO.at_.fr, Mem.storeInt_sep _ 8 _ _ _ ⟨hmc, hbs⟩ _, hO.rep, hregs.lab,
    hregs.ptn, hO.lt, hO.rbp, hO.code, ?_, ?_, ?_, ?_, hO.lc⟩⟩
  · rw [toBytes4_lo32]
    congr 1
    show (BitVec.ofNat 32 s.regs.r11.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hregs.level]
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b .vmark1))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl]
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; decide
  · have hs := hF.szs .vmark1Sz (by decide) (by decide)
    show _ = 2 * (P.b .vmark1Sz).toNat
    rw [tr_dbl]
    simp only [BitVec.toNat_add, BitVec.toNat_ofInt]
    omega


/-- **Back from the stamp-1 `memset`** (1189): `vmark1` all zero. -/
structure MsB (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (x : Int)
    (s : MachineData) : Prop where
  at_ : At t P { V with st1 := 32001, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } s
  rep : Rep P V st
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  lt : split < P.n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * split)
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  x4 : Int.toBytes 4 x = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt
  lc : st.longcode < 32768

theorem memset_bv : sparseMemset.toBitVec = 0x401950#64 := by
  rw [sparseMemset, ← chunk004_addrOf' 0 (by decide)]; decide +kernel

theorem tM1188 : sA 1189 + -41797 = sparseMemset :=
  sA_tgt (by omega) (by rw [calls_sgA.c1188, memset_bv])
theorem tM1173 : sA 1174 + -41734 = sparseMemset :=
  sA_tgt (by omega) (by rw [calls_sgA.c1173, memset_bv])

/-- **`memset(vmark1, 0, 2 vmark1_sz)`** from the overflow block, in the process. -/
theorem tr_ms1 {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V : BV} {x : Int}
    {ret : Int64} {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hK : TrK t P st split V x ret s) (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s', MsB t P st split V x s' → RomInv sparseImage.romMem sparseBit 512 s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sparseMemset⟩, os, none⟩ := by
  have hal : P.r.toNat % 16 = 8 := by rw [hF.r]; exact hF.al
  have hs := hF.szs .vmark1Sz (by decide) (by decide)
  have hcall : SysV.Call 0 (Owned (2 * P.mc1) P.pm1 ⋆
      TMsR P { V with st1 := 32001, fr := setF V.fr .s08 x }) ret s := by
    refine ⟨?_, hK.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hK.rsp, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := P.r.isLt
      omega
    · rw [hK.rsp, Reserve, Owned.zero, emp_sep]; exact hK.mem
  refine ProcSpec.call (ProcSpec.romInv (Fn.sparse_memset_spec P.pm1 0 (2 * P.mc1) _ ret)
    Track4.Sp.Search.sparse_sparseBit_inRom) ⟨⟨hcall, hK.rdi, hK.rsi, hK.rdx⟩, hrom⟩ ?_
  rintro os' s' ⟨⟨rfl, ⟨hrsp', hdf', hsv, hm'⟩, -⟩, hrom'⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv
  refine hk s' ⟨⟨⟨by rw [hrsp', hK.rsp]; bv_omega, hdf', hrom'⟩, frOk_set hK.fr (by decide) x, ?_⟩, hK.rep,
    by rw [s15]; exact hK.lab, by rw [s12]; exact hK.ptn, hK.lt, by rw [sbp]; exact hK.rbp,
    hK.code, hK.x4, hK.lc⟩ hrom'
  have e := tmsR_mk1 P { V with st1 := 32001, fr := setF V.fr .s08 x } (fun _ => 0)
  rw [tms_body_eq, e, ← CellsAt.zeros 2 P.mc1 P.pm1 (by show 2 * (P.b .vmark1Sz).toNat ≤ 2 ^ 64; omega)]
  rw [hK.rsp, Reserve, Owned.zero, emp_sep] at hm'
  exact hm'

/-- `Rep` after the overflow: stamp `1`, marks zero, slot `0x08` changed. -/
theorem tr_rep_ov {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (x : Int) :
    Rep P { V with st1 := 1, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, by
    show BitVec.ofInt 32 (setF V.fr .s08 x .s24) = _
    rw [setF_ne _ _ (by decide)]; exact h.nactive,
    ⟨⟨show (1 : Int) ≤ 1 by omega, show (1 : Int) ≤ 32000 by omega⟩, h.marks.st2,
      fun _ _ => ⟨Int.le_refl _, show (0 : Int) ≤ 1 by omega⟩,
      h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

set_option maxHeartbeats 4000000 in
/-- 1189-1194: `r11d` back from slot `0x08`, stamp `1`, to 775. -/
theorem ov1_ret (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (x : Int)
    (s : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hB : MsB t P st split V x s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 775 1555) ∧
        TrA t P st split { V with st1 := 1, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 1189⟩ := by
  have hm := hB.at_.mem
  have hrsp := hB.at_.mach.rsp
  have hab := hB.at_.mach.rom.2
  have r1193 := hAd.ripC.r1193
  obtain ⟨F8, h8⟩ := fr_load4 hm .s08 rfl
  have hl : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      (({ V with st1 := 32001, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } : BV).fr .s08))) =
      BitVec.ofNat 32 P.level := by
    show BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (setF V.fr .s08 x .s08))) = _
    rw [setF_self, hB.x4, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_toInt]
  have hs1 := st1_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h8 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hl]
  sym =>
  kstep 3
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r1193]
    exact at_eq hs1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  have e : BitVec.setWidth 64 (BitVec.ofInt 64 (refineSgProg.toExecutable.addrOf 1194).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 33751)) = vmark1ValA :=
    (rip_addr _ _).trans r1193
  have hm1 : dm1 =⋆ Body P { V with st1 := 1, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } := by
    rw [← hX, e]; exact st1_store hm 1
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX, e]; exact hab.store hs1 (Int.toBytes_length _ _) _
  clear hX
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ⟨⟨⟨⟨hrsp, hB.at_.mach.df, hB.at_.mach.rom.1, hab1⟩,
      by exact hB.at_.fr, hm1⟩,
    tr_rep_ov hB.rep x, ⟨hB.lab, hB.ptn, by
      show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 P.level)) = _
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega⟩,
    hB.lt, hB.rbp, by show BitVec.ofInt 64 (setF V.fr .s08 x .s28) = _; rw [setF_ne _ _ (by decide)]; exact hB.code,
    hB.lc⟩, rfl, fun _ _ => show (0 : Int) < 1 by omega⟩⟩

end
end Track4.Sp.Fn.RefineSg
