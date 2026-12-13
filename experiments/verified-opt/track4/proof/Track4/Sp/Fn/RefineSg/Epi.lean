import Track4.Sp.Fn.RefineSg.Base
import Track4.Sp.Fn.RefineSg.Body
import Track4.Sp.Fn.KStep
import Track4.Sp.Fn.Nextelement

/-!
# `refine_sg`'s epilogue: `L40b54b` (directive 705) to `ret`

`*code = ecx`, `add $0x88, %rsp`, six pops, `ret` (`SegEpi`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch

theorem at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-! ## Memory at the end -/

/-- The body with `*code` written. -/
def FinM (P : RP) (V : BV) (v : Int) : Mem 64 → Prop :=
  Owned 728 (P.r - 912#64) ⋆ ((frameS P.r).At V.fr ⋆ (RetCell P.ra P.r ⋆
    (cell 4 P.pcode v ⋆ sepList ((items P V).drop 4))))

theorem body_eq (P : RP) (V : BV) : Body P V = Owned 728 (P.r - 912#64) ⋆ ((frameS P.r).At V.fr ⋆
    (RetCell P.ra P.r ⋆ (Owned 4 P.pcode ⋆ sepList ((items P V).drop 4)))) := rfl

/-- The pointer `code` among the stack arguments (`rsp + 0xc8` in the body). -/
theorem code_load {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr P.pcode)).At (P.r + 16#64)) ⋆ F := by
  have h18 := body_get h 18 (by decide)
  refine ⟨cell 8 (P.r + 8#64) (ptr P.pact) ⋆ StackInt (P.r + 24#64) P.M ⋆
    StackInt (P.r + 32#64) P.n ⋆ rest P V 18, ?_⟩
  have e : (items P V)[18]'(by simp [items]) = StackArgs P.r P.pact P.pcode P.M P.n := rfl
  rw [e, StackArgs] at h18
  have e2 : cell 8 (P.r + 8) (ptr P.pact) ⋆ cell 8 (P.r + 16) (ptr P.pcode) ⋆
      StackInt (P.r + 24) P.M ⋆ StackInt (P.r + 32) P.n ⋆ rest P V 18 =
      cell 8 (P.r + 16#64) (ptr P.pcode) ⋆ (cell 8 (P.r + 8#64) (ptr P.pact) ⋆
        StackInt (P.r + 24#64) P.M ⋆ StackInt (P.r + 32#64) P.n ⋆ rest P V 18) := by
    ac_rfl
  rw [e2] at h18; exact h18

theorem code_owned {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧ (m =⋆ Eq (bs.At P.pcode) ⋆ F) := by
  have h3 := body_get h 3 (by decide)
  obtain ⟨bs, hl, h⟩ := Owned.elim h3
  exact ⟨bs, _, hl, h⟩

/-- The store to `*code`. -/
theorem fin_store {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) {a : BitVec 64}
    (ha : a = P.pcode) (v : Int) : m.storeInt a 4 v =⋆ FinM P V v := by
  subst ha
  rw [body_eq] at h
  have e : Owned 728 (P.r - 912#64) ⋆ ((frameS P.r).At V.fr ⋆ (RetCell P.ra P.r ⋆
      (Owned 4 P.pcode ⋆ sepList ((items P V).drop 4)))) = Owned 4 P.pcode ⋆
      (Owned 728 (P.r - 912#64) ⋆ ((frameS P.r).At V.fr ⋆ (RetCell P.ra P.r ⋆
        sepList ((items P V).drop 4)))) := by ac_rfl
  rw [e] at h
  obtain ⟨bs, hl, h⟩ := Owned.elim h
  have := Mem.storeInt_sep _ 4 _ _ m ⟨h, hl⟩ v
  have e2 : FinM P V v = cell 4 P.pcode v ⋆ (Owned 728 (P.r - 912#64) ⋆
      ((frameS P.r).At V.fr ⋆ (RetCell P.ra P.r ⋆ sepList ((items P V).drop 4)))) := by
    unfold FinM; ac_rfl
  rw [e2]; exact this

theorem finM_fr_load {m : Mem 64} {P : RP} {V : BV} {v : Int} (h : m =⋆ FinM P V v) (f : RSF) :
    m =⋆ Eq ((Int.toBytes f.width (V.fr f)).At (P.r - 184#64 + BitVec.ofNat 64 f.off)) ⋆
      ((frameS P.r).rest V.fr f ⋆ (Owned 728 (P.r - 912#64) ⋆ (RetCell P.ra P.r ⋆
        (cell 4 P.pcode v ⋆ sepList ((items P V).drop 4))))) := by
  unfold FinM at h
  rw [sep_comm_l] at h
  exact (frameS P.r).load h f

theorem finM_ret_load {m : Mem 64} {P : RP} {V : BV} {v : Int} (h : m =⋆ FinM P V v) :
    m =⋆ RetCell P.ra P.r ⋆ (Owned 728 (P.r - 912#64) ⋆
      ((frameS P.r).At V.fr ⋆ (cell 4 P.pcode v ⋆ sepList ((items P V).drop 4)))) := by
  unfold FinM at h
  have e : Owned 728 (P.r - 912#64) ⋆ ((frameS P.r).At V.fr ⋆ (RetCell P.ra P.r ⋆
      (cell 4 P.pcode v ⋆ sepList ((items P V).drop 4)))) = RetCell P.ra P.r ⋆
      (Owned 728 (P.r - 912#64) ⋆ ((frameS P.r).At V.fr ⋆
        (cell 4 P.pcode v ⋆ sepList ((items P V).drop 4)))) := by ac_rfl
  rw [e] at h
  exact h

theorem ofInt_toInt_bytes8' (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl]; simp

theorem finM_ret {m : Mem 64} {P : RP} {V : BV} {v : Int} (h : m =⋆ FinM P V v) :
    m =⋆ Owned 8 P.r ⋆ (Reserve 912 P.r ⋆ (cell 4 P.pcode v ⋆ sepList ((items P V).drop 4))) := by
  unfold FinM at h
  rw [reserve912]
  have h' : m =⋆ Owned 728 (P.r - 912#64) ⋆ (Owned 184 (P.r - 184#64) ⋆ (Owned 8 P.r ⋆
      (cell 4 P.pcode v ⋆ sepList ((items P V).drop 4)))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => owned_of_frameS h)
      (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h
  have e : Owned 728 (P.r - 912#64) ⋆ (Owned 184 (P.r - 184#64) ⋆ (Owned 8 P.r ⋆
      (cell 4 P.pcode v ⋆ sepList ((items P V).drop 4)))) = Owned 8 P.r ⋆
      (Owned 728 (P.r - 912#64) ⋆ Owned 184 (P.r - 184#64) ⋆
        (cell 4 P.pcode v ⋆ sepList ((items P V).drop 4))) := by ac_rfl
  rw [e] at h'; exact h'

/-- Close a frame-slot address goal after `kaddr`. -/
macro "sfaddr" : tactic => `(tactic| (
  try simp only [ofNat_toNat_shr0, BitVec.setWidth_eq, RSF.off]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega))

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 1000000 in
/-- `L40b54b` to `ret`, in `refineSgProg`. -/
theorem epi_prog (t : MachineData) (P : RP) (V : BV) (s : MachineData) (code : Nat)
    (hr : P.r = t.regs.rsp.toBitVec) (hsv : Saved t V.fr)
    (hrsp : s.regs.rsp.toBitVec = P.r - 184#64) (hdf : s.df = false)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hm : s.dmem =⋆ Body P V)
    (hecx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 code) :
    Eventually (step1 refineSgProg.toExecutable) (Done t P V code)
      ⟨s, refineSgProg.toExecutable.addrOf 705⟩ := by
  obtain ⟨Fc, hFc⟩ := code_load hm
  obtain ⟨bs, Fb, hbl, hbs⟩ := code_owned hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFc ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 200) = 200#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hbs ?_
    kaddr
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store hm ?_ _) .rbx) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hrsp]; sfaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store hm ?_ _) .rbp) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hrsp]; sfaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store hm ?_ _) .r12) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hrsp]; sfaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store hm ?_ _) .r13) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hrsp]; sfaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store hm ?_ _) .r14) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hrsp]; sfaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_fr_load (fin_store hm ?_ _) .r15) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hrsp]; sfaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (finM_ret_load (fin_store hm ?_ _)) ?_
    · kaddr
      rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · kaddr; rw [hrsp]; sfaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hA : BitVec.ofNat 64 (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ↑P.pcode.toNat))).toNat +
      BitVec.ofInt 64 (Int64.toInt 0) = P.pcode := by
    kaddr
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hW : cell 4 P.pcode (BitVec.ofNat 32 s.regs.rcx.toNat).toInt = cell 4 P.pcode (code : Int) := by
    have hv : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 code := by
      rw [← hecx]; apply BitVec.eq_of_toNat_eq; simp
    unfold cell
    rw [hv, Track4.toBytes_toInt (n := 4), ← Int.toBytes_emod 4 (code : Int)]
    congr 3
  have hm' := finM_ret (fin_store hm hA (BitVec.ofNat 32 s.regs.rcx.toNat).toInt)
  rw [hW, hr] at hm'
  refine .done _ ?_
  unfold Done
  dsimp only
  refine ⟨?_, ⟨?_, hdf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hm'⟩, hrom.1, ?_⟩
  · rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp, hr]
    sfaddr
  · simp only [RSF.width, hsv.rbx]; exact ofInt_toInt_bytes8' _
  · simp only [RSF.width, hsv.rbp]; exact ofInt_toInt_bytes8' _
  · simp only [RSF.width, hsv.r12]; exact ofInt_toInt_bytes8' _
  · simp only [RSF.width, hsv.r13]; exact ofInt_toInt_bytes8' _
  · simp only [RSF.width, hsv.r14]; exact ofInt_toInt_bytes8' _
  · simp only [RSF.width, hsv.r15]; exact ofInt_toInt_bytes8' _
  · rw [hA]; exact hrom.2.store hbs hbl _

end

/-- **`L40b54b` to `ret`** in the sparse program. -/
theorem segEpi : SegEpi := by
  intro t P V code s hF hE
  exact xfer (fun _ => Done t P V code) 705 (by omega) s fun {_} _ =>
    epi_prog t P V s code hF.r hE.at_.fr.saved hE.at_.mach.rsp hE.at_.mach.df hE.at_.mach.rom
      hE.at_.mem hE.ecx

end Track4.Sp.Fn.RefineSg
