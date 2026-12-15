import Track4.Sp.Fn.RefineSg.PickC
import Track4.Sp.Fn.RefineSg.Pro0
import Track4.Sp.Fn.RefineSg.Callees

/-!
# `refine_sg`'s trivial pass, part A: `RESETMARKS1/2` (directives 770-780)

`tr_a` (770-774): `vmark1_val = ++stamp1` (`ebx` the new stamp), `cmp $0x7cff,%ax; jg`: on to
775 (`TrA`) or to the overflow block `L40bc72` (1180, `TrOv1`). `tr_b` (775-780): the same for
`vmark2_val` (`r13d` the new stamp): on to 781 (`T781`) or to `L40bc33` (1165, `TrOv2`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr bv_ne_zero)

theorem tr_ax16 {x : Int} (h0 : 1 ≤ x) (h1 : x ≤ 32000) :
    (BitVec.ofInt 16 x).toNat = x.toNat := by
  rw [BitVec.toNat_ofInt]; omega

theorem tr_cmp16 {x : Int} (h0 : 1 ≤ x) (h1 : x ≤ 32000) :
    ((BitVec.ofInt 16 x - 31999#16) == BitVec.zero 16) = decide (x = 31999) ∧
    (BitVec.ofInt 16 x - 31999#16).msb = decide (x < 31999) ∧
    ((BitVec.ofInt 16 x - 31999#16).toInt != (BitVec.ofInt 16 x).toInt - 31999) = false := by
  have ha := tr_ax16 h0 h1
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
theorem tr_rep_st1 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (x : Int) (h1 : 1 ≤ x)
    (h2 : x ≤ 32000) (h3 : V.st1 ≤ x) : Rep P { V with st1 := x } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive,
    ⟨⟨h1, h2⟩, h.marks.st2, fun i hi => ⟨(h.marks.mk1 i hi).1, Int.le_trans (h.marks.mk1 i hi).2 h3⟩,
      h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

/-- The body but the return-address slot and `vmark1` (`memset`'s frame). -/
def TMsR (P : RP) (V : BV) : Mem 64 → Prop :=
  Owned 720 (P.r - 912#64) ⋆ sepList (((items P V).eraseIdx 0).eraseIdx 11)

theorem tms_body_eq (P : RP) (V : BV) :
    Body P V = Owned 8 (P.r - 192#64) ⋆ (CellsAt 2 P.pm1 V.mk1 P.mc1 ⋆ TMsR P V) := by
  rw [body_focus P V 0 (by decide)]
  have e1 : rest P V 0 = CellsAt 2 P.pm1 V.mk1 P.mc1 ⋆
      sepList (((items P V).eraseIdx 0).eraseIdx 11) :=
    sgSepList_focus _ 11 (by simp [items])
  have e0 : (items P V)[0]'(by simp [items]) = Owned 728 (P.r - 912#64) := rfl
  rw [e1, e0, show (728 : Nat) = 720 + 8 from rfl, Owned.split 720 8 _ (by omega),
    show P.r - 912#64 + BitVec.ofNat 64 720 = P.r - 192#64 by bv_omega]
  unfold TMsR; ac_rfl

theorem tmsR_mk1 (P : RP) (V : BV) (x : Nat → Int) : TMsR P { V with mk1 := x } = TMsR P V := by
  simp only [TMsR, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

/-- At `memset`'s entry (from 1203, returning to `ret`): `vmark1` as `Owned`, the arguments in
`rdi`/`esi`/`rdx`; `x` is slot `0x08` (its low 4 bytes are `r11d = level`). -/
structure TrK (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (x : Int)
    (ret : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 192#64
  df : s.df = false
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ RetCell ret (P.r - 192#64) ⋆
    (Owned (2 * P.mc1) P.pm1 ⋆ TMsR P { V with st1 := 32001, fr := setF V.fr .s08 x })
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
  lc : st.longcode < 32768

/-- `Rep` with a larger stamp `vmark2_val`. -/
theorem rep_st2 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (x : Int) (h1 : 1 ≤ x)
    (h2 : x ≤ 32000) (h3 : V.st2 ≤ x) : Rep P { V with st2 := x } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive,
    ⟨h.marks.st1, ⟨h1, h2⟩, h.marks.mk1,
      fun i hi => ⟨(h.marks.mk2 i hi).1, Int.le_trans (h.marks.mk2 i hi).2 h3⟩, h.marks.hits⟩,
    h.ptnSmall⟩

/-- The pass's entry facts that `RESETMARKS` keeps. -/
structure TrC (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  regs : LoopRegs P s
  lt : split < P.n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * split)
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  lc : st.longcode < 32768

/-- **After `RESETMARKS1`** (775): the new stamp in `vmark1_val` and `bx`, every mark below it. -/
structure TrA (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  c : TrC t P st split V s
  rbx : s.regs.rbx.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st1
  fresh1 : ∀ i < P.mc1, V.mk1 i < V.st1

/-- **The stamp-1 overflow `L40bc72`** (1180): `vmark1_val` holds `32001`. -/
structure TrOv1 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  at_ : At t P { V with st1 := 32001 } s
  rep : Rep P V st
  regs : LoopRegs P s
  lt : split < P.n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * split)
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  ov : V.st1 = 32000
  lc : st.longcode < 32768

/-- **After `RESETMARKS2`** (781): both new stamps (`bx`, `r13w`), every mark below its stamp. -/
structure T781 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  c : TrC t P st split V s
  rbx : s.regs.rbx.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st1
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  fresh1 : ∀ i < P.mc1, V.mk1 i < V.st1
  fresh2 : ∀ i < P.mc2, V.mk2 i < V.st2

/-- **The stamp-2 overflow `L40bc33`** (1165): `vmark2_val` holds `32001`. -/
structure TrOv2 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  at_ : At t P { V with st2 := 32001 } s
  rep : Rep P V st
  regs : LoopRegs P s
  lt : split < P.n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * split)
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  rbx : s.regs.rbx.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st1
  fresh1 : ∀ i < P.mc1, V.mk1 i < V.st1
  ov : V.st2 = 32000
  lc : st.longcode < 32768

theorem tr_lea16 {x : Int} (h0 : 1 ≤ x) (h1 : x ≤ 32000) (r : UInt64)
    (hr : r.toBitVec = BitVec.ofInt 64 x) :
    (BitVec.ofNat 16 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofInt 64 (BitVec.ofNat 64 r.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 1)))).toNat).toNat).toInt = x + 1 := by
  have e : BitVec.ofNat 64 r.toNat = r.toBitVec := by
    show BitVec.ofNat 64 r.toBitVec.toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e, hr, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt,
    BitVec.ofInt_toInt, show Int64.toInt 1 = 1 from rfl]
  split <;> omega

theorem tr_lea16b {x : Int} (h0 : 1 ≤ x) (h1 : x ≤ 32000) (r : UInt64)
    (hr : r.toBitVec = BitVec.ofInt 64 x) :
    (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofInt 64 (BitVec.ofNat 64 r.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 1)))).setWidth 16 = BitVec.ofInt 16 (x + 1) := by
  have e : BitVec.ofNat 64 r.toNat = r.toBitVec := by
    show BitVec.ofNat 64 r.toBitVec.toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e, hr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt,
    BitVec.ofInt_toInt, show Int64.toInt 1 = 1 from rfl]
  omega

theorem tr_L1 {x : Int} (h0 : 1 ≤ x) (h1 : x ≤ 32000) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 16 x)) = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem tr_L2 {x : Int} (h0 : 1 ≤ x) (h1 : x ≤ 32000) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 (BitVec.ofInt 64 x).toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1))) = BitVec.ofInt 64 (x + 1) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt,
    show Int64.toInt 1 = 1 from rfl]
  omega

theorem tr_L3 {x : Int} (h0 : 1 ≤ x) (h1 : x ≤ 32001) :
    (BitVec.ofNat 16 (BitVec.ofNat 64 (BitVec.ofInt 64 x).toNat).toNat).toInt = x := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  split <;> omega

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem tr_a (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (s : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hP : PassIn t P st split V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 775 1555) ∧
        TrA t P st split { V with st1 := V.st1 + 1 } m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 1180 1555) ∧ TrOv1 t P st split V m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 770⟩ := by
  have hm := hP.at_.mem
  have hrsp := hP.at_.mach.rsp
  have hab := hP.at_.mach.rom.2
  have r772 := hAd.ripC.r772
  have hs1 := st1_load hm
  have hst := hP.rep.marks.st1
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r772]
    exact at_eq hs1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  rw [tr_lea16 hst.1 hst.2 _ hP.eax] at hX
  have e : BitVec.setWidth 64 (BitVec.ofInt 64 (refineSgProg.toExecutable.addrOf 773).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 35388)) = vmark1ValA :=
    (rip_addr _ _).trans r772
  rw [e] at hX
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
  have hfl := tr_cmp16 hst.1 hst.2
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
      hP.at_.fr, hm1'⟩, hP.rep, ⟨hregs.lab, hregs.ptn, hregs.level⟩, hP.lt, hP.rbp, hP.code, hov,
      hP.code15⟩)
  · have hout : ∀ (fl' : StatusFlags) (x : UInt64), x.toBitVec.setWidth 16 =
        BitVec.ofInt 16 (V.st1 + 1) →
        TrA t P st split { V with st1 := V.st1 + 1 }
          { s with dmem := dm1, status := fl', regs := s.regs.set .rbx x } := fun _ x hx =>
      ⟨⟨⟨⟨hP.at_.mach.rsp, hP.at_.mach.df, hP.at_.mach.rom.1, hab1⟩, hP.at_.fr, hm1⟩,
        tr_rep_st1 hP.rep _ (by omega) (by omega) (by omega), ⟨hregs.lab, hregs.ptn, hregs.level⟩,
        hP.lt, hP.rbp, hP.code, hP.code15⟩, hx,
        fun i hi => Int.lt_of_le_of_lt (hP.rep.marks.mk1 i hi).2 (by show V.st1 < V.st1 + 1; omega)⟩
    by_cases h9 : V.st1 = 31999
    · rw [decide_eq_true h9, decide_eq_false (show ¬ V.st1 < 31999 by omega)]
      sym =>
      kstep 1
      tactic =>
      simp only [ite_false]
      sym =>
      kstep 0
      tactic =>
      exact .done _ (Or.inl ⟨rfl, hout _ _ (by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth]
        show (BitVec.setWidth 32 (s.regs.rax.toBitVec + BitVec.ofInt 64 (Int64.toInt 1))).toNat % 2 ^ 16 = _
        rw [hP.eax]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt,
          show Int64.toInt 1 = 1 from rfl]
        omega)⟩)
    · rw [decide_eq_false h9, decide_eq_true (show V.st1 < 31999 by omega)]
      sym =>
      kstep 1
      tactic =>
      simp only [ite_false]
      sym =>
      kstep 0
      tactic =>
      exact .done _ (Or.inl ⟨rfl, hout _ _ (by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth]
        show (BitVec.setWidth 32 (s.regs.rax.toBitVec + BitVec.ofInt 64 (Int64.toInt 1))).toNat % 2 ^ 16 = _
        rw [hP.eax]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt,
          show Int64.toInt 1 = 1 from rfl]
        omega)⟩)

set_option maxHeartbeats 4000000 in
theorem tr_b (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (s : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hP : TrA t P st split V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 781 1555) ∧
        T781 t P st split { V with st2 := V.st2 + 1 } m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 1165 1555) ∧ TrOv2 t P st split V m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 775⟩ := by
  have hC := hP.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have r776 := hAd.ripC.r776
  have r778 := hAd.ripC.r778
  have hs2 := st2_load hm
  have hst := hC.rep.marks.st2
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r776]
    exact at_eq hs2 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r778]
    exact at_eq hs2 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  rw [ofInt_ofBytes_toBytes 16 2 rfl, tr_L1 hst.1 hst.2, tr_L2 hst.1 hst.2]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  rw [tr_L3 (by omega) (by omega)] at hX
  have e : BitVec.setWidth 64 (BitVec.ofInt 64 (refineSgProg.toExecutable.addrOf 779).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 35357)) = vmark2ValA :=
    (rip_addr _ _).trans r778
  rw [e] at hX
  have hm1 : dm1 =⋆ Body P { V with st2 := V.st2 + 1 } := by
    rw [← hX]; exact st2_store hm _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX]; exact hab.store hs2 (Int.toBytes_length _ _) _
  clear hX
  sym =>
  kstep 1
  tactic =>
  rename_i vt fl
  have hax : BitVec.ofNat 16 ((BitVec.ofNat 64 ((BitVec.ofInt 64 V.st2).toNat >>> 0)).toNat >>> 0) =
      BitVec.ofInt 16 V.st2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hvt : vt = BitVec.ofInt 16 V.st2 - 31999#16 := by
    simp (config := { zetaDelta := true }) only [vt]; rw [hax]
  clear_value vt
  subst hvt
  simp (config := { zetaDelta := true }) only [fl]
  have hfl := tr_cmp16 hst.1 hst.2
  simp only [hax]
  rw [hfl.1, hfl.2.1, hfl.2.2]
  have hregs : LoopRegs P s := hC.regs
  have hr13 : (BitVec.ofInt 64 (V.st2 + 1)).setWidth 16 = BitVec.ofInt 16 (V.st2 + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  by_cases hov : V.st2 = 32000
  · have e1 : decide (V.st2 = 31999) = false := decide_eq_false (by omega)
    have e2 : decide (V.st2 < 31999) = false := decide_eq_false (by omega)
    rw [e1, e2]
    have hm1' : dm1 =⋆ Body P { V with st2 := 32001 } := by
      rw [show (32001 : Int) = V.st2 + 1 by omega]; exact hm1
    sym =>
    kstep 1
    tactic =>
    simp only [if_true]
    sym =>
    kstep 0
    tactic =>
    exact .done _ (Or.inr ⟨rfl, ⟨⟨hC.at_.mach.rsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      hC.at_.fr, hm1'⟩, hC.rep, ⟨hregs.lab, hregs.ptn, hregs.level⟩, hC.lt, hC.rbp, hC.code,
      hP.rbx, hP.fresh1, hov, hC.lc⟩)
  · have hout : ∀ (fl' : StatusFlags) (x : UInt64), x.toBitVec.setWidth 16 =
        BitVec.ofInt 16 (V.st2 + 1) → ∀ y : UInt64,
        T781 t P st split { V with st2 := V.st2 + 1 }
          { s with dmem := dm1, status := fl', regs := (s.regs.set .rax y).set .r13 x } :=
      fun _ x hx _ =>
      ⟨⟨⟨⟨hC.at_.mach.rsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩, hC.at_.fr, hm1⟩,
        rep_st2 hC.rep _ (by omega) (by omega) (by omega), ⟨hregs.lab, hregs.ptn, hregs.level⟩,
        hC.lt, hC.rbp, hC.code, hC.lc⟩, hP.rbx, hx, hP.fresh1,
        fun i hi => Int.lt_of_le_of_lt (hC.rep.marks.mk2 i hi).2 (by show V.st2 < V.st2 + 1; omega)⟩
    by_cases h9 : V.st2 = 31999
    · rw [decide_eq_true h9, decide_eq_false (show ¬ V.st2 < 31999 by omega)]
      sym =>
      kstep 1
      tactic =>
      simp only [ite_false]
      sym =>
      kstep 0
      tactic =>
      exact .done _ (Or.inl ⟨rfl, hout _ _ (by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
        omega) _⟩)
    · rw [decide_eq_false h9, decide_eq_true (show V.st2 < 31999 by omega)]
      sym =>
      kstep 1
      tactic =>
      simp only [ite_false]
      sym =>
      kstep 0
      tactic =>
      exact .done _ (Or.inl ⟨rfl, hout _ _ (by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
        omega) _⟩)
end
end Track4.Sp.Fn.RefineSg
