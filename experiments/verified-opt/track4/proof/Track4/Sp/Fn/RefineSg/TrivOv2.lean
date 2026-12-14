import Track4.Sp.Fn.RefineSg.TrivOv

/-!
# `refine_sg`'s trivial pass: the stamp-2 overflow (directives 1165-1179)

`L40bc33`: `memset(vmark2, 0, 2 vmark2_sz)` (`r11d` spilled to slot `0x08`), stamp `1` in
`vmark2_val` and `r13w`, back to 781.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr bv_ne_zero)

/-- The body but the return-address slot and `vmark2` (`memset`'s frame). -/
def TMsR2 (P : RP) (V : BV) : Mem 64 → Prop :=
  Owned 720 (P.r - 912#64) ⋆ sepList (((items P V).eraseIdx 0).eraseIdx 12)

theorem tms2_body_eq (P : RP) (V : BV) :
    Body P V = Owned 8 (P.r - 192#64) ⋆ (CellsAt 2 P.pm2 V.mk2 P.mc2 ⋆ TMsR2 P V) := by
  rw [body_focus P V 0 (by decide)]
  have e1 : rest P V 0 = CellsAt 2 P.pm2 V.mk2 P.mc2 ⋆
      sepList (((items P V).eraseIdx 0).eraseIdx 12) :=
    sgSepList_focus _ 12 (by simp [items])
  have e0 : (items P V)[0]'(by simp [items]) = Owned 728 (P.r - 912#64) := rfl
  rw [e1, e0, show (728 : Nat) = 720 + 8 from rfl, Owned.split 720 8 _ (by omega),
    show P.r - 912#64 + BitVec.ofNat 64 720 = P.r - 192#64 by bv_omega]
  unfold TMsR2; ac_rfl

theorem tmsR2_mk2 (P : RP) (V : BV) (x : Nat → Int) : TMsR2 P { V with mk2 := x } = TMsR2 P V := by
  simp only [TMsR2, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

/-- At the stamp-2 `memset`'s entry (from 1173, returning to `ret`). -/
structure TrK2 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (x : Int)
    (ret : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 192#64
  df : s.df = false
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ RetCell ret (P.r - 192#64) ⋆
    (Owned (2 * P.mc2) P.pm2 ⋆ TMsR2 P { V with st2 := 32001, fr := setF V.fr .s08 x })
  rep : Rep P V st
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  lt : split < P.n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * split)
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  x4 : Int.toBytes 4 x = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt
  rdi : s.regs.rdi.toBitVec = P.pm2
  rsi : s.regs.rsi.toBitVec.setWidth 8 = (0 : UInt8).toBitVec
  rdx : s.regs.rdx.toBitVec.toNat = 2 * P.mc2
  rbx : s.regs.rbx.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st1
  fresh1 : ∀ i < P.mc1, V.mk1 i < V.st1
  lc : st.longcode < 32768

/-- **Back from the stamp-2 `memset`** (1174): `vmark2` all zero. -/
structure MsB2 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (x : Int)
    (s : MachineData) : Prop where
  at_ : At t P { V with st2 := 32001, fr := setF V.fr .s08 x, mk2 := fun _ => 0 } s
  rep : Rep P V st
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  lt : split < P.n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * split)
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  x4 : Int.toBytes 4 x = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt
  rbx : s.regs.rbx.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st1
  fresh1 : ∀ i < P.mc1, V.mk1 i < V.st1
  lc : st.longcode < 32768

/-- `Rep` after the stamp-2 overflow: stamp `1`, marks zero, slot `0x08` changed. -/
theorem tr_rep_ov2 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (x : Int) :
    Rep P { V with st2 := 1, fr := setF V.fr .s08 x, mk2 := fun _ => 0 } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, by
    show BitVec.ofInt 32 (setF V.fr .s08 x .s24) = _
    rw [setF_ne _ _ (by decide)]; exact h.nactive,
    ⟨h.marks.st1, ⟨show (1 : Int) ≤ 1 by omega, show (1 : Int) ≤ 32000 by omega⟩, h.marks.mk1,
      fun _ _ => ⟨Int.le_refl _, show (0 : Int) ≤ 1 by omega⟩, h.marks.hits⟩, h.ptnSmall⟩

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
/-- 1165-1173: the overflow of stamp 2 up to `memset`'s entry (`TrK2`, returning to 1174). -/
theorem ov2_call (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hO : TrOv2 t P st split V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 1174 1555) + -41734 ∧
        ∃ x, TrK2 t P st split V x (refineSgProg.toExecutable.addrOf (min 1174 1555)) m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 1165⟩ := by
  have hm := hO.at_.mem
  have hrsp := hO.at_.mach.rsp
  have hab := hO.at_.mach.rom.2
  have r1166 := hAd.ripC.r1166
  have r1169 := hAd.ripC.r1169
  obtain ⟨F1, hF1⟩ := b_load hm .vmark2Sz
  obtain ⟨F2, hF2⟩ := b_load hm .vmark2
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r1166]
    exact at_eq hF1 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rename_i vt va
  have hvt : vt = BitVec.ofInt 64 (P.b .vmark2Sz) := by
    simp (config := { zetaDelta := true }) only [vt, nausparse_width, BitVec.and_self,
      ofInt_ofBytes_toBytes 64 8 rfl, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value vt
  subst hvt
  have hz := tr_sz_ne hF (f := .vmark2Sz) (by decide) (by decide) hF.mc2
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
    simp only [address_size, rip_addr, r1169]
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
  rw [tms2_body_eq] at hm1
  have hsz2 := hF.szs .vmark2Sz (by decide) (by decide)
  have hm2 := sep_mono (fun _ h => h) (fun _ h => CellsAt.owned_sep (by show 2 * (P.b .vmark2Sz).toNat ≤ 2 ^ 64; omega) h) hm1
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
    hregs.ptn, hO.lt, hO.rbp, hO.code, ?_, ?_, ?_, ?_, hO.rbx, hO.fresh1, hO.lc⟩⟩
  · rw [toBytes4_lo32]
    congr 1
    show (BitVec.ofNat 32 s.regs.r11.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hregs.level]
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b .vmark2))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl]
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; decide
  · have hs := hF.szs .vmark2Sz (by decide) (by decide)
    show _ = 2 * (P.b .vmark2Sz).toNat
    rw [tr_dbl]
    simp only [BitVec.toNat_add, BitVec.toNat_ofInt]
    omega

/-- **`memset(vmark2, 0, 2 vmark2_sz)`** from the overflow block, in the process. -/
theorem tr_ms2 {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V : BV} {x : Int}
    {ret : Int64} {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hK : TrK2 t P st split V x ret s) (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s', MsB2 t P st split V x s' → RomInv sparseImage.romMem sparseBit 512 s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sparseMemset⟩, os, none⟩ := by
  have hal : P.r.toNat % 16 = 8 := by rw [hF.r]; exact hF.al
  have hs := hF.szs .vmark2Sz (by decide) (by decide)
  have hcall : SysV.Call 0 (Owned (2 * P.mc2) P.pm2 ⋆
      TMsR2 P { V with st2 := 32001, fr := setF V.fr .s08 x }) ret s := by
    refine ⟨?_, hK.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hK.rsp, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := P.r.isLt
      omega
    · rw [hK.rsp, Reserve, Owned.zero, emp_sep]; exact hK.mem
  refine ProcSpec.call (ProcSpec.romInv (Fn.sparse_memset_spec P.pm2 0 (2 * P.mc2) _ ret)
    Track4.Sp.Search.sparse_sparseBit_inRom) ⟨⟨hcall, hK.rdi, hK.rsi, hK.rdx⟩, hrom⟩ ?_
  rintro os' s' ⟨⟨rfl, ⟨hrsp', hdf', hsv, hm'⟩, -⟩, hrom'⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv
  refine hk s' ⟨⟨⟨by rw [hrsp', hK.rsp]; bv_omega, hdf', hrom'⟩, frOk_set hK.fr (by decide) x, ?_⟩, hK.rep,
    by rw [s15]; exact hK.lab, by rw [s12]; exact hK.ptn, hK.lt, by rw [sbp]; exact hK.rbp,
    hK.code, hK.x4, by rw [sbx]; exact hK.rbx, hK.fresh1, hK.lc⟩ hrom'
  have e := tmsR2_mk2 P { V with st2 := 32001, fr := setF V.fr .s08 x } (fun _ => 0)
  rw [tms2_body_eq, e, ← CellsAt.zeros 2 P.mc2 P.pm2 (by show 2 * (P.b .vmark2Sz).toNat ≤ 2 ^ 64; omega)]
  rw [hK.rsp, Reserve, Owned.zero, emp_sep] at hm'
  exact hm'

set_option maxHeartbeats 4000000 in
/-- 1174-1179: `r11d` back from slot `0x08`, stamp `1` in `vmark2_val` and `r13w`, to 781. -/
theorem ov2_ret (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (x : Int)
    (s : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hB : MsB2 t P st split V x s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 781 1555) ∧
        T781 t P st split { V with st2 := 1, fr := setF V.fr .s08 x, mk2 := fun _ => 0 } m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 1174⟩ := by
  have hm := hB.at_.mem
  have hrsp := hB.at_.mach.rsp
  have hab := hB.at_.mach.rom.2
  have r1178 := hAd.ripC.r1178
  obtain ⟨F8, h8⟩ := fr_load4 hm .s08 rfl
  have hl : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      (({ V with st2 := 32001, fr := setF V.fr .s08 x, mk2 := fun _ => 0 } : BV).fr .s08))) =
      BitVec.ofNat 32 P.level := by
    show BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (setF V.fr .s08 x .s08))) = _
    rw [setF_self, hB.x4, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_toInt]
  have hs2 := st2_load hm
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
    simp only [address_size, rip_addr, r1178]
    exact at_eq hs2 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  have e : BitVec.setWidth 64 (BitVec.ofInt 64 (refineSgProg.toExecutable.addrOf 1179).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 33811)) = vmark2ValA :=
    (rip_addr _ _).trans r1178
  have hm1 : dm1 =⋆ Body P { V with st2 := 1, fr := setF V.fr .s08 x, mk2 := fun _ => 0 } := by
    rw [← hX, e]; exact st2_store hm 1
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX, e]; exact hab.store hs2 (Int.toBytes_length _ _) _
  clear hX
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ⟨⟨⟨⟨hrsp, hB.at_.mach.df, hB.at_.mach.rom.1, hab1⟩,
      by exact hB.at_.fr, hm1⟩,
    tr_rep_ov2 hB.rep x, ⟨hB.lab, hB.ptn, by
      show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 P.level)) = _
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega⟩,
    hB.lt, hB.rbp, by show BitVec.ofInt 64 (setF V.fr .s08 x .s28) = _; rw [setF_ne _ _ (by decide)]; exact hB.code,
    hB.lc⟩, hB.rbx, rfl, hB.fresh1, fun _ _ => show (0 : Int) < 1 by omega⟩⟩

end
end Track4.Sp.Fn.RefineSg
