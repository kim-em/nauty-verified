import Track4.Fn.T3Refine.B2Sum

/-!
# DN-B2 (`t3_rb2`): the placement's setup (70 to 76) and end (89 to `.Ln_placed`)
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem b2_lea_m1 (x : UInt64) (b : Nat) (hx : x.toBitVec = BitVec.ofNat 64 (b + 1)) :
    BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt (-1)) = BitVec.ofNat 64 b := by
  rw [show x.toNat = x.toBitVec.toNat from rfl]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
  have h1 : BitVec.ofInt 64 0 = 0#64 := by decide
  have h2 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := by decide
  rw [h1, h2, BitVec.add_zero, hx, ← nc_succ b, ← BitVec.sub_eq_add_neg]
  exact BitVec.add_sub_cancel _ _

theorem b2_addr4 (p : BitVec 64) (b : Nat) :
    p + BitVec.ofNat 64 (4 * b) + BitVec.ofInt 64 (Int64.toInt 4) = cellAddr 4 p (b + 1) := by
  have h : BitVec.ofInt 64 (Int64.toInt 4) = 4#64 := by decide
  rw [h, cellAddr, BitVec.add_assoc, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]

variable [WellFormedLayout t3rb2Prog]

set_option maxHeartbeats 4000000 in
/-- **`.Lb2_grouped`** (70) to `.Lb2_place` (76): `r10 = cell1`, `rsi = workperm`, `r8 = bmin`,
`r11 = pb = bucket[bmin+1]`, `rdi = pa = bucket[bmin]`. -/
theorem b2_grouped (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (cell1 bmin pa pb : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hcl : fr .cell1 = (cell1 : Int)) (hwp : fr .wp = P.pW.toInt)
    (hbm : bmin + 1 < P.n + 2) (hnlt : P.n < 1073741824)
    (hpa : S.bucket bmin = (pa : Int)) (hpb : S.bucket (bmin + 1) = (pb : Int))
    (hpa2 : pa < 2147483648) (hpb2 : pb < 2147483648)
    (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 (bmin + 1)) (hdi : d.regs.rdi.toBitVec = P.pB)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
      RegK [.r8, .r10, .r11, .rsi, .rdi] d d' → d'.regs.r10.toBitVec = BitVec.ofNat 64 cell1 →
      d'.regs.rsi.toBitVec = P.pW → d'.regs.r8.toBitVec = BitVec.ofNat 64 bmin →
      d'.regs.r11.toBitVec = BitVec.ofNat 64 pb → d'.regs.rdi.toBitVec = BitVec.ofNat 64 pa →
      Eventually (step1 t3rb2Prog.toExecutable) Q ⟨d', bA 76⟩) :
    Eventually (step1 t3rb2Prog.toExecutable) Q ⟨d, bA 70⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .cell1) ?_
    tsimp; exact slot_eq hrsp .cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hcl]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .wp) ?_
    tsimp; exact slot_eq hrsp .wp rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hwp]
  sym =>
  kstep 1
  tactic =>
  simp only [BitVec.setWidth_eq]
  simp only [b2_lea_m1 _ _ h11]
  obtain ⟨Fb, hFb⟩ := bucket_load hm (show bmin + 1 < P.n + 2 from hbm)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp
    rw [hdi, idx_addrK 4 bmin (by omega)]
    exact (b2_addr4 _ _).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hpb, b2_sxb hpb2]
  obtain ⟨Fa, hFa⟩ := bucket_load hm (show bmin < P.n + 2 by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFa ?_
    tsimp
    rw [hdi, idx_addrK 4 bmin (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hpa, b2_sxb hpa2]
  refine hk'.out _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · regk
  · exact BitVec.ofInt_natCast _ _
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxHeartbeats 4000000 in
/-- **After the placement** (89): `bucket[bmin] = pa`, `bucket[bmin+1] = pb`, `jmp .Ln_placed`. -/
theorem b2_pend (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (bmin pa pb : Nat)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hfb : fr .bucket = P.pB.toInt) (hbm : bmin + 1 < P.n + 2) (hnlt : P.n < 1073741824)
    (hpa2 : pa < 2147483648) (hpb2 : pb < 2147483648)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 bmin)
    (hdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 pa) (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 pb) :
    Eventually (step1 t3rb2Prog.toExecutable) (fun st => st.pc = bA 93 + -5280 ∧
      (st.data.dmem =⋆ Body P { S with bucket := upd (upd S.bucket bmin (pa : Int)) (bmin + 1) (pb : Int) } fr) ∧
      st.data.rom = d.rom ∧ st.data.df = d.df ∧ RegK [.rax] d st.data)
      ⟨d, bA 89⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .bucket) ?_
    tsimp; exact slot_eq hrsp .bucket rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hfb, BitVec.ofInt_toInt]
  obtain ⟨Fa, hFa⟩ := bucket_load hm (show bmin < P.n + 2 by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFa ?_
    tsimp
    rw [h8, idx_addrK 4 bmin (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P { S with bucket := upd S.bucket bmin (pa : Int) } fr := by
    rw [← hdm]
    tsimp
    rw [h8, idx_addrK 4 bmin (by omega), hdi, b2_lo32 hpa2]
    exact bucket_store hm (show bmin < P.n + 2 by omega) _
  clear hdm
  obtain ⟨Fb, hFb⟩ := bucket_load hm1 hbm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp
    rw [h8, idx_addrK 4 bmin (by omega)]
    exact (b2_addr4 _ _).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P { S with bucket := upd (upd S.bucket bmin (pa : Int)) (bmin + 1) (pb : Int) } fr := by
    rw [← hdm]
    tsimp
    rw [h8, idx_addrK 4 bmin (by omega), b2_addr4, h11, b2_lo32 hpb2]
    exact bucket_store hm1 hbm _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, hm2, rfl, rfl, by regk⟩

end Track3.Refine.Nc
