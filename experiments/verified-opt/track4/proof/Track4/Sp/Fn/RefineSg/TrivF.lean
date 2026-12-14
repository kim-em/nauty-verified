import Track4.Sp.Fn.RefineSg.TrivE
import Track4.Sp.Fn.RefineSg.NtHitC

/-!
# `refine_sg`'s trivial pass, part F: `sortints(HITCELL, hitcells)` (1140-1146)

`te_call` (1140-1144): `rdi = HITCELL` (slot `0x30`), `esi = ecx`, slot `0x10 := r11d`, `call`.
`te_si`: `sortints`' contract. `te_ret` (1145-1146): `r11d` reloaded, to the cell loop's set-up
(830). `te_sort`: the three in the process, from `TF` with `HITCELL` unsorted to `TF` sorted.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.SortStmt

set_option maxRecDepth 100000

/-- **At `sortints`' entry** (called from 1144, back to `ret`). -/
structure TK (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (ret : Int64)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 192#64
  df : s.df = false
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ RetCell ret (P.r - 192#64) ⋆ HB P V
  rep : Rep P V st
  s08 : BitVec.ofInt 64 (V.fr .s08) =
    BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (tT P st split).size)
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.p4
  s38 : Int.toBytes 4 (V.fr .s38) = Int.toBytes 4 ((tT P st split).size : Int)
  sp : ScanP P.n (tsc P st split (P.g.degree st.lab[split]!))
  mk2 : MkRel P.mc2 P.n V.mk2 V.st2 (tsc P st split (P.g.degree st.lab[split]!)).2.2
  w4 : W4Rel V.w4 (tT P st split)
  pos : 1 < (tT P st split).size
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1
  rdi : s.regs.rdi.toBitVec = P.p4
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (tT P st split).size
  s10 : Int.toBytes 4 (V.fr .s10) = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt

/-- **Back from `sortints`** (1145): `HITCELL[0, hitcells)` sorted. -/
structure TR (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  s08 : BitVec.ofInt 64 (V.fr .s08) =
    BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (tT P st split).size)
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.p4
  s38 : Int.toBytes 4 (V.fr .s38) = Int.toBytes 4 ((tT P st split).size : Int)
  sp : ScanP P.n (tsc P st split (P.g.degree st.lab[split]!))
  mk2 : MkRel P.mc2 P.n V.mk2 V.st2 (tsc P st split (P.g.degree st.lab[split]!)).2.2
  w4 : W4Rel V.w4 (sortCells (tT P st split))
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1
  s10 : Int.toBytes 4 (V.fr .s10) = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt

theorem tS1144 : sA 1145 + 7648 = Int64.ofInt t3sSortintsA :=
  sA_tgt (by omega) (by rw [calls_sgA.c1144, sortints_bv])

/-- `HITCELL` after `sortints`: `Z` below `k`. -/
def w4S (V : BV) (Z : Array Nat) (k : Nat) : Nat → Int := fun i => if i < k then (Z[i]! : Int) else V.w4 i

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
theorem te_call (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) (hT : TF t P st split V (tT P st split) s) (h1 : 1 < (tT P st split).size)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tT P st split).size) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 1145 1555) + 7648 ∧
        ∃ x, TK t P st split { V with fr := setF V.fr .s10 x }
          (refineSgProg.toExecutable.addrOf (min 1145 1555)) m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 1140⟩ := by
  have hm := hT.at_.mem
  have hrsp := hT.at_.mach.rsp
  have hab := hT.at_.mach.rom.2
  have e30 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s30.width (V.fr .s30))) = P.p4 := by
    rw [show RSF.s30.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hT.s30
  obtain ⟨F30, h30⟩ := fr_load hm .s30
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h30 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e30]
  obtain ⟨F10, h10⟩ := fr_load4 hm .s10 rfl
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq h10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s10 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl)
  clear hX
  rw [hb_body_eq] at hm1
  have hc := Kraken.Stack.Owned.elim hm1
  have hbs := hc.choose_spec.1
  have hmc1 := hc.choose_spec.2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hmc1 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 192#64 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, _, ⟨by simp only [hrsp] <;> bv_omega, hT.at_.mach.df,
    frOk_set hT.at_.fr (by decide) _, Mem.storeInt_sep _ 8 _ _ _ ⟨hmc1, hbs⟩ _,
    rep_fr hT.rep .s10 (by decide) _, ?_, ?_, ?_, hT.sp, hT.mk2, hT.w4, h1, hT.regs.lab,
    hT.regs.ptn, hT.r13, hT.r14, hT.rbp, rfl, ?_, ?_⟩⟩
  · dsimp only
    rw [setF_ne _ _ (by decide)]; exact hT.s08
  · dsimp only
    rw [setF_ne _ _ (by decide)]; exact hT.s30
  · dsimp only
    rw [setF_ne _ _ (by decide)]; exact hT.s38
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rcx.toBitVec.toNat)) = _
    rw [Track4.Fn.RefineP.pk_sw3264, BitVec.ofNat_toNat, hrcx]
  · simp only [setF_self]
    rw [toBytes4_lo32]
    show Int.toBytes 4 (BitVec.ofNat 32 s.regs.r11.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hT.regs.level]

set_option maxHeartbeats 4000000 in
theorem te_ret (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) (hR : TR t P st split V s) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 830 1555) ∧
        TF t P st split V (sortCells (tT P st split)) m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 1145⟩ := by
  have hm := hR.at_.mem
  have hrsp := hR.at_.mach.rsp
  obtain ⟨F10, h10⟩ := fr_load4 hm .s10 rfl
  have hl : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s10))) = BitVec.ofNat 32 P.level := by
    rw [hR.s10, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hl]
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ⟨⟨hrsp, hR.at_.mach.df, hR.at_.mach.rom⟩, hR.at_.fr, hm⟩, hR.rep,
    ⟨hR.lab, hR.ptn, by
      show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 P.level)) = _
      exact Track4.Fn.RefineP.pk_sw3264 _⟩, hR.s08, hR.s30, hR.s38, hR.r13, hR.r14, hR.rbp, hR.sp,
    hR.mk2, hR.w4⟩

end

set_option maxHeartbeats 4000000 in
/-- **`sortints(HITCELL, hitcells)`** from 1144: back at `ret` with `HITCELL[0, k)` sorted. -/
theorem te_si (hSI : SortintsSpec) {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat}
    {V : BV} {ret : Int64} {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hK : TK t P st split V ret s)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ V' s', TR t P st split V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, Int64.ofInt t3sSortintsA⟩, os, none⟩ := by
  have hal : P.r.toNat % 16 = 8 := by rw [hF.r]; exact hF.al
  have hn := hF.nm.nlt
  have hb4 := hF.b4
  have hb4lo := hF.b4lo
  have hc4 : P.n ≤ P.c4 := hF.c4
  generalize hT : tT P st split = T at hK
  have hTn : T.size ≤ P.n := by rw [← hT]; exact hK.sp.size_le
  have hTl : ∀ i < T.size, T[i]! < P.n := by
    intro i hi
    rw [← hT] at hi ⊢
    have hmem : (tT P st split)[i]! ∈ (tT P st split).toList := by
      rw [show (tT P st split)[i]! = (tT P st split)[i] from getElem!_pos (tT P st split) i hi]
      exact Array.getElem_mem_toList hi
    exact hK.sp.lt _ hmem
  have htc : ∀ i < T.size, V.w4 i = (T[i]! : Int) := by rw [← hT]; exact hK.w4
  have hsplit := hb_split P V T.size T rfl (by omega) htc
  have hcall : SysV.Call sortD (CellsAt 4 P.p4 (arrInt T) T.size ⋆ HR P V T.size) ret s := by
    refine ⟨?_, hK.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hK.rsp, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := P.r.isLt
      omega
    · rw [hK.rsp, show sortD = 720 from rfl, ← hsplit]; exact hK.mem
  have hp4 : ((P.p4.toNat : Nat) : Int) = P.b .work4 := by
    show ((BitVec.ofInt 64 (P.b .work4)).toNat : Int) = _
    rw [BitVec.toNat_ofInt]
    have : (P.b .work4) % (2 ^ 64 : Nat) = P.b .work4 := Int.emod_eq_of_lt hb4.1 (by omega)
    rw [this]; exact Int.toNat_of_nonneg hb4.1
  have hc : ((P.c4 : Nat) : Int) = P.b .work4Sz := by
    have := hF.szs .work4Sz (by decide) (by decide)
    exact Int.toNat_of_nonneg this.2
  have hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 T.size := by rw [← hT]; exact hK.rsi
  refine ProcSpec.call (ProcSpec.romInv (hSI P.p4 T 0 T.size (HR P V T.size) ret)
    Track4.Sp.Search.sparse_sparseBit_inRom)
    ⟨⟨hcall, by rw [hK.rdi]; exact (BitVec.add_zero _).symm, hrsi, by omega, by omega,
      fun i _ h2 => by have := hTl i (by omega); omega, by omega, by omega⟩, hrom⟩ ?_
  rintro os' s' ⟨⟨rfl, Z, hZs, hZe, -, hrsp', hdf', hsv, hm'⟩, hrom'⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv
  have hZ : Z = sortCells T := by
    rw [Nat.zero_add, Array.extract_eq_self_of_le (by omega), Array.extract_eq_self_of_le (by omega)]
      at hZe
    exact hZe
  subst hT
  refine hk { V with w4 := w4S V Z (tT P st split).size } s'
    ⟨⟨⟨by rw [hrsp', hK.rsp]; bv_omega, hdf', hrom'⟩, hK.fr, ?_⟩, rep_w4 hK.rep _, hK.s08, hK.s30,
      hK.s38, hK.sp, hK.mk2, ?_, by rw [s15]; exact hK.lab, by rw [s12]; exact hK.ptn,
      by rw [s13]; exact hK.r13, by rw [s14]; exact hK.r14, by rw [sbp]; exact hK.rbp, hK.s10⟩
  · have hs2 := hb_split P { V with w4 := w4S V Z (tT P st split).size } (tT P st split).size Z hZs
      (by omega) (fun i hi => by simp only [w4S, if_pos hi])
    rw [hb_body_eq, hs2, hr_w4 P V (tT P st split).size _
      (fun i hi => by simp only [w4S, if_neg (by omega : ¬ i < (tT P st split).size)]), hZs]
    rw [hK.rsp, show sortD = 720 from rfl] at hm'
    exact hm'
  · intro i hi
    rw [← hZ] at hi ⊢
    have : i < (tT P st split).size := by omega
    simp only [w4S, if_pos this]

/-- **`sortints` in the process** (1140 -> 830). -/
theorem te_sort (hSI : SortintsSpec) {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat}
    {V : BV} {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hT : TF t P st split V (tT P st split) s) (h1 : 1 < (tT P st split).size)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tT P st split).size)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ V' s', TF t P st split V' (sortCells (tT P st split)) s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 830⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 1140⟩, os, none⟩ := by
  refine pro_lift (xfer (fun A m => m.pc = A 1145 + 7648 ∧ ∃ x, TK t P st split
      { V with fr := setF V.fr .s10 x } (A 1145) m.data) 1140 (by omega) s
    fun {_} _ => te_call t P st split V s hT h1 hrcx) hrom ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, x, hK⟩ hrom3
  obtain rfl : pc3 = _ := hpc3
  rw [show ((fun j => sA (min j 1555)) 1145 + 7648 : Int64) = Int64.ofInt t3sSortintsA from tS1144]
  refine te_si hSI hF hK hrom3 fun V4 s4 hS => ?_
  refine pro_lift (xfer (fun A m => m.pc = A 830 ∧
      TF t P st split V4 (sortCells (tT P st split)) m.data) 1145 (by omega) s4
    fun {_} _ => te_ret t P st split V4 s4 hS) hS.at_.mach.rom ?_
  rintro ⟨s5, pc5⟩ ⟨hpc5, hT5⟩ _
  obtain rfl : pc5 = _ := hpc5
  exact hk _ _ hT5

end Track4.Sp.Fn.RefineSg
