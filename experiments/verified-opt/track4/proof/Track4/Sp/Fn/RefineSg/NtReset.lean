import Track4.Sp.Fn.RefineSg.PickC
import Track4.Sp.Fn.RefineSg.Pro0

/-!
# `refine_sg`'s nontrivial pass, part 0: `RESETMARKS1` (directives 443-446, 1195-1209)

`nr_a` (443-445): `vmark1_val = r9w` (the old stamp plus one), `cmp $0x7cff,%ax; jg`: on to
`L40b161` (446, `NtR`) or, the old stamp being `32000`, to the overflow block `L40bcb0` (1195,
`NtOv`). The overflow block (`memset(vmark1, 0, 2 vmark1_sz)`, stamp `1`) is `MsK`/`ms_body_eq`
here; its kstep proofs are in progress (see HANDOFF-sp-refine.txt, spRefNt).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr bv_ne_zero)

theorem nt_ax16 {x : Int} (h0 : 1 ≤ x) (h1 : x ≤ 32000) :
    (BitVec.ofInt 16 x).toNat = x.toNat := by
  rw [BitVec.toNat_ofInt]; omega

theorem nt_cmp16 {x : Int} (h0 : 1 ≤ x) (h1 : x ≤ 32000) :
    ((BitVec.ofInt 16 x - 31999#16) == BitVec.zero 16) = decide (x = 31999) ∧
    (BitVec.ofInt 16 x - 31999#16).msb = decide (x < 31999) ∧
    ((BitVec.ofInt 16 x - 31999#16).toInt != (BitVec.ofInt 16 x).toInt - 31999) = false := by
  have ha := nt_ax16 h0 h1
  have hs : (BitVec.ofInt 16 x - 31999#16).toNat = (x.toNat + 65536 - 31999) % 65536 := by
    rw [BitVec.toNat_sub, ha]; simp; omega
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : x = 31999
    · subst h; decide
    · rw [decide_eq_false h]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e; have := congrArg BitVec.toNat e; rw [hs] at this; simp at this; omega
  · rw [BitVec.msb_eq_decide, hs]; simp only [decide_eq_decide]; omega
  · rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, hs, ha]
    simp only [bne_eq_false_iff_eq]
    split <;> split <;> omega

/-- `Rep` with a larger stamp `vmark1_val`. -/
theorem rep_st1 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (x : Int) (h1 : 1 ≤ x)
    (h2 : x ≤ 32000) (h3 : V.st1 ≤ x) : Rep P { V with st1 := x } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive,
    ⟨⟨h1, h2⟩, h.marks.st2, fun i hi => ⟨(h.marks.mk1 i hi).1, Int.le_trans (h.marks.mk1 i hi).2 h3⟩,
      h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

/-- **After `RESETMARKS1`** (`L40b161`, directive 446): the new stamp in `vmark1_val` and `r9w`,
every mark below it; the pass's entry facts otherwise. -/
structure NtR (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  regs : LoopRegs P s
  lt : split < P.n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * split)
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  r9 : s.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st1
  fresh : ∀ i < P.mc1, V.mk1 i < V.st1
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2

/-- **The stamp overflow `L40bcb0`** (1195): `vmark1_val` holds `32001` (the old stamp was
`32000`); `Rep` of the values before the store. -/
structure NtOv (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  at_ : At t P { V with st1 := 32001 } s
  rep : Rep P V st
  regs : LoopRegs P s
  lt : split < P.n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * split)
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  ov : V.st1 = 32000
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2

/-- The body but the return-address slot and `vmark1` (`memset`'s frame). -/
def MsR (P : RP) (V : BV) : Mem 64 → Prop :=
  Owned 720 (P.r - 912#64) ⋆ sepList (((items P V).eraseIdx 0).eraseIdx 11)

theorem ms_body_eq (P : RP) (V : BV) :
    Body P V = Owned 8 (P.r - 192#64) ⋆ (CellsAt 2 P.pm1 V.mk1 P.mc1 ⋆ MsR P V) := by
  rw [body_focus P V 0 (by decide)]
  have e1 : rest P V 0 = CellsAt 2 P.pm1 V.mk1 P.mc1 ⋆
      sepList (((items P V).eraseIdx 0).eraseIdx 11) :=
    sgSepList_focus _ 11 (by simp [items])
  have e0 : (items P V)[0]'(by simp [items]) = Owned 728 (P.r - 912#64) := rfl
  rw [e1, e0, show (728 : Nat) = 720 + 8 from rfl, Owned.split 720 8 _ (by omega),
    show P.r - 912#64 + BitVec.ofNat 64 720 = P.r - 192#64 by bv_omega]
  unfold MsR; ac_rfl

theorem msR_mk1 (P : RP) (V : BV) (x : Nat → Int) : MsR P { V with mk1 := x } = MsR P V := by
  simp only [MsR, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

/-- At `memset`'s entry (from 1203, returning to `ret`): `vmark1` as `Owned`, the arguments in
`rdi`/`esi`/`rdx`; `x` is slot `0x08` (its low 4 bytes are `r11d = level`). -/
structure MsK (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (x : Int)
    (ret : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 192#64
  df : s.df = false
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ RetCell ret (P.r - 192#64) ⋆
    (Owned (2 * P.mc1) P.pm1 ⋆ MsR P { V with st1 := 32001, fr := setF V.fr .s08 x })
  rep : Rep P V st
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  lt : split < P.n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * split)
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  x4 : Int.toBytes 4 x = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt
  rdi : s.regs.rdi.toBitVec = P.pm1
  rsi : s.regs.rsi.toBitVec.setWidth 8 = (0 : UInt8).toBitVec
  rdx : s.regs.rdx.toBitVec.toNat = 2 * P.mc1
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem nr_a (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (s : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hP : PassIn t P st split V s)
    (hr9 : s.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V.st1 + 1)) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 446 1555) ∧
        NtR t P st split { V with st1 := V.st1 + 1 } m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 1195 1555) ∧ NtOv t P st split V m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 443⟩ := by
  have hm := hP.at_.mem
  have hrsp := hP.at_.mach.rsp
  have hab := hP.at_.mach.rom.2
  have r443 := hAd.ripB.r443
  have hs1 := st1_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r443]
    exact at_eq hs1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  have hst := hP.rep.marks.st1
  have hv : (BitVec.ofNat 16 s.regs.r9.toNat).toInt = V.st1 + 1 := by
    have e : BitVec.ofNat 16 s.regs.r9.toNat = s.regs.r9.toBitVec.setWidth 16 := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [e, hr9, BitVec.toInt_ofInt]; unfold Int.bmod; dsimp only; split <;> omega
  have e : BitVec.setWidth 64 (BitVec.ofInt 64 (refineSgProg.toExecutable.addrOf 444).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 36651)) = vmark1ValA :=
    (rip_addr _ _).trans r443
  rw [hv, e] at hX
  have hm1 : dm1 =⋆ Body P { V with st1 := V.st1 + 1 } := by
    rw [← hX]; exact st1_store hm _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX]; exact hab.store hs1 (Int.toBytes_length _ _) _
  clear hX
  sym =>
  kstep 1
  tactic =>
  rename_i vt fl
  have hax : BitVec.ofNat 16 ((BitVec.ofNat 64 (s.regs.rax.toBitVec.toNat >>> 0)).toNat >>> 0) =
      BitVec.ofInt 16 V.st1 := by
    simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat, hP.eax]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hvt : vt = BitVec.ofInt 16 V.st1 - 31999#16 := by
    simp (config := { zetaDelta := true }) only [vt]; rw [hax]
  clear_value vt
  subst hvt
  simp (config := { zetaDelta := true }) only [fl, hax]
  have hfl := nt_cmp16 hst.1 hst.2
  rw [hfl.1, hfl.2.1, hfl.2.2]
  have hregs : LoopRegs P s := hP.regs
  by_cases hov : V.st1 = 32000
  · have e1 : decide (V.st1 = 31999) = false := decide_eq_false (by omega)
    have e2 : decide (V.st1 < 31999) = false := decide_eq_false (by omega)
    rw [e1, e2]
    have hm1' : dm1 =⋆ Body P { V with st1 := 32001 } := by
      rw [show (32001 : Int) = V.st1 + 1 by omega]; exact hm1
    sym =>
    kstep 1
    tactic =>
    simp only [if_true]
    sym =>
    kstep 0
    tactic =>
    exact .done _ (Or.inr ⟨rfl, ⟨⟨hP.at_.mach.rsp, hP.at_.mach.df, hP.at_.mach.rom.1, hab1⟩,
      hP.at_.fr, hm1'⟩, hP.rep, ⟨hregs.lab, hregs.ptn, hregs.level⟩, hP.lt, hP.rbp, hP.code, hov, hP.s40⟩)
  · have hout : ∀ fl' : StatusFlags, NtR t P st split { V with st1 := V.st1 + 1 }
        { s with dmem := dm1, status := fl' } := fun _ =>
      ⟨⟨⟨hP.at_.mach.rsp, hP.at_.mach.df, hP.at_.mach.rom.1, hab1⟩, hP.at_.fr, hm1⟩,
        rep_st1 hP.rep _ (by omega) (by omega) (by omega), ⟨hregs.lab, hregs.ptn, hregs.level⟩,
        hP.lt, hP.rbp, hP.code, hr9,
        fun i hi => Int.lt_of_le_of_lt (hP.rep.marks.mk1 i hi).2 (by show V.st1 < V.st1 + 1; omega),
        hP.s40⟩
    by_cases h9 : V.st1 = 31999
    · rw [decide_eq_true h9, decide_eq_false (show ¬ V.st1 < 31999 by omega)]
      sym =>
      kstep 1
      tactic =>
      simp only [ite_false]
      sym =>
      kstep 0
      tactic =>
      exact .done _ (Or.inl ⟨rfl, hout _⟩)
    · rw [decide_eq_false h9, decide_eq_true (show V.st1 < 31999 by omega)]
      sym =>
      kstep 1
      tactic =>
      simp only [ite_false]
      sym =>
      kstep 0
      tactic =>
      exact .done _ (Or.inl ⟨rfl, hout _⟩)

end
end Track4.Sp.Fn.RefineSg
