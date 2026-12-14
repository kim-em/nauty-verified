import Track4.Sp.Fn.RefineSg.TrivLD

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: its bottom (954-959, 681-682)

`tl_954`: `q += 1`; another cell -> 836 (`TLH (q + 1)`), else -> 683 (`PassEnd`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- `store_sep` for a state whose memory is `m` up to defeq. -/
theorem tl_store_sepI {m : Mem 64} (s : MachineData) (addr : BitVec 64) (w : Width) (v : w.type)
    (ret : MachineData → Effects) (bs : List UInt8) (R : Mem 64 → Prop) (hd : s.dmem = m)
    (h_mem : m =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    MachineData.store s addr v ret =
      Kraken.require_access Kraken.Effects.require_write_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret { s with dmem := Mem.storeInt m addr w.bytes v.toInt }) := by
  subst hd; exact store_sep s addr w v ret bs R h_mem h_len

variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **954-959** (and 681-682). -/
theorem tl_954 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (V : BV) (s : MachineData) (hF : Fixed t P) (hH : TLH t P L q w V s) (hL : L.size < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 836 1555) ∧ q + 1 < L.size ∧
        ∃ V', TLH t P L (q + 1) w V' m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf 683 ∧ q + 1 = L.size ∧
        ∃ V', PassEnd t P w V' m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 954⟩ := by
  have hC := hH.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hrsp := hC.at_.mach.rsp
  have hq := hC.hq
  obtain ⟨F10, hF10⟩ := fr_load hm .s10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have ev : 1#64 + BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s10.width (V.fr .s10))) =
      BitVec.ofNat 64 (q + 1) := by
    rw [show RSF.s10.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hC.s10]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ev]
  rw [tl_store_sepI (hd := ?hd) (h_mem := at_eq hF10 ?ea) (h_len := Int.toBytes_length _ _)]
  case hd => rfl
  case ea => kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s10 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨F10', hF10'⟩ := fr_load hm1 .s10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF10' ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, setF_self,
    show RSF.s10.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  have h38 : Int.toBytes 4 (setF V.fr .s10 (BitVec.ofNat 64 (q + 1)).toInt .s38) =
      Int.toBytes 4 (L.size : Int) := by
    rw [setF_ne _ _ (by decide)]; exact hC.s38
  obtain ⟨F38, hF38⟩ := fr_load4 hm1 .s38 rfl
  rw [h38] at hF38
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF38 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ofInt_ofBytes_toBytes 32 4 rfl]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hb : BitVec.ofNat 32 ({ toBitVec := BitVec.ofNat 64 (q + 1) } : UInt64).toNat =
      BitVec.ofNat 32 (q + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, show ({ toBitVec := BitVec.ofNat 64 (q + 1) } : UInt64).toNat =
      (BitVec.ofNat 64 (q + 1)).toNat from rfl]
    omega
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (q + 1 < L.size) := by
    rw [← hsf]
    simp only [hb, BitVec.ofInt_natCast]
    rw [cond_g32, toInt_ofNat32 (show q + 1 < 2147483648 by omega),
      toInt_ofNat32 (show L.size < 2147483648 by omega)]
    simp only [Int.ofNat_lt]
  have hfr := frOk_set hC.at_.fr (f := RSF.s10) (by decide) (BitVec.ofNat 64 (q + 1)).toInt
  have hrep := rep_fr hC.rep .s10 (by decide) (BitVec.ofNat 64 (q + 1)).toInt
  have h08 : BitVec.ofInt 64 (setF V.fr .s10 (BitVec.ofNat 64 (q + 1)).toInt .s08) =
      BitVec.ofNat 64 w.longcode := by
    rw [setF_ne _ _ (by decide)]; exact hH.s08
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, hcnd]
  by_cases hlt : q + 1 < L.size
  · simp only [decide_eq_true hlt, ↓reduceIte]
    refine .done _ (Or.inl ⟨rfl, hlt, _, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, ⟨hC.at_.mach.rom.1, hab1⟩⟩, hfr, hm1⟩,
      hrep, ⟨hC.regs.lab, hC.regs.ptn, hC.regs.level⟩, ?_, ?_, ?_, ?_, hC.r9, hC.r13, hC.r14, hC.rbp,
      hC.mk2, hC.w4, hlt⟩, h08, hH.lc⟩⟩)
    · dsimp only; rw [setF_self, BitVec.ofInt_toInt]
    · dsimp only; rw [setF_ne _ _ (by decide)]; exact hC.s30
    · dsimp only; rw [setF_ne _ _ (by decide)]; exact hC.s38
    · dsimp only; rw [setF_ne _ _ (by decide)]; exact hC.s48
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F08, hF08⟩ := fr_load hm1 .s08
    sym =>
    kstep 2
    case h_mem => tactic =>
      refine at_eq hF08 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]
    refine .done _ (Or.inr ⟨rfl, by omega, _, ⟨⟨⟨hrsp, hC.at_.mach.df, ⟨hC.at_.mach.rom.1, hab1⟩⟩, hfr, hm1⟩,
      hrep, ⟨hC.regs.lab, hC.regs.ptn, hC.regs.level⟩, h08, h08⟩⟩)

end Track4.Sp.Fn.RefineSg
