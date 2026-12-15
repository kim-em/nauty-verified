import Track4.Fn.NvWrite
import Track4.Fn.T3NvWrite.Spec
import Track4.Fn.Search.Spec

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

/-!
# `emit_generator` (`0x401fe0`, chunk016): the user hook `userautomproc`

`Emit.dense_userautom : Search.UserautomC`. `emit_generator` saves `rbx`/`rbp`, writes `1` with
`nv_write`, then `nv_write(perm[i])` for `i < n` (`n = r9d`), and returns. It is proved by blocks
of chunk016: `segA` (entry to the first call), `segB` (`n = 0` test), `segC` (load `perm[i]`, call),
`segD` (loop test), `segF` (epilogue); `nv_call` composes a call with `Track3.NvWrite.t3_nv_write_spec` (the calls land on
`t3_nv_write` at 0x40a7c0 since track 3's dense iteration 10); `loop`
is the loop by induction on `n - i`; `fin` is the epilogue in the process. `EFr` is the saved-slot
frame. No branch of `emit_generator` is unreached.
-/

namespace Track4.Fn
open Track4.Dense Track4.IO
namespace Emit

theorem sep_at_eq' {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-- `emit_generator`'s saved slots and the caller's frame, below the return address at `r`. -/
def EFr (r bx bp : BitVec 64) (ra : Int64) (Q : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 8 (r - 80) ⋆ (Owned 8 (r - 24) ⋆ (Eq ((Int.toBytes 8 bx.toInt).At (r - 16)) ⋆
    (Eq ((Int.toBytes 8 bp.toInt).At (r - 8)) ⋆ (RetCell ra r ⋆ Q))))

theorem res80 (r : BitVec 64) : Reserve 80 r = Owned 8 (r - 80) ⋆ (Owned 40 (r - 72) ⋆
    (Owned 8 (r - 32) ⋆ (Owned 8 (r - 24) ⋆ (Owned 8 (r - 16) ⋆ Owned 8 (r - 8))))) := by
  rw [Reserve, show (80 : Nat) = 8 + (40 + (8 + (8 + (8 + 8)))) from rfl,
    Owned.split 8 _ _ (by omega), Owned.split 40 _ _ (by omega), Owned.split 8 _ _ (by omega),
    Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega)]
  rw [show r - BitVec.ofNat 64 (8 + (40 + (8 + (8 + (8 + 8))))) = r - 80 by bv_omega,
    show r - 80 + 8#64 = r - 72 by bv_omega, show r - 72 + 40#64 = r - 32 by bv_omega,
    show r - 32 + 8#64 = r - 24 by bv_omega, show r - 24 + 8#64 = r - 16 by bv_omega,
    show r - 16 + 8#64 = r - 8 by bv_omega]

theorem res40 (r : BitVec 64) : Reserve 40 (r - 32) = Owned 40 (r - 72) := by
  rw [Reserve]; congr 1; bv_omega

theorem sx_ofInt (v : Int) (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

section seg
attribute [local instance] chunk016_layout

theorem nvw_target0 : chunk016.toExecutable.addrOf 7 + 34762 = Int64.ofInt 0x40a7c0 := by
  decide

theorem nvw_target1 : chunk016.toExecutable.addrOf 16 + 34732 = Int64.ofInt 0x40a7c0 := by
  decide

set_option maxRecDepth 100000 in
theorem segA (t : MachineData) (ra : Int64) (P : Mem 64 → Prop) (hdf : t.df = false)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 80 t.regs.rsp.toBitVec ⋆ P)) :
    Eventually (step1 chunk016.toExecutable)
      (fun st => st.pc = chunk016.toExecutable.addrOf 7 + -3126 ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 32 ∧ st.data.df = false ∧
        st.data.rom = t.rom ∧ SameKeys t.dmem st.data.dmem ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 1 ∧ st.data.regs.rbx = t.regs.rsi ∧
        st.data.regs.rbp.toBitVec.setWidth 32 = t.regs.r9.toBitVec.setWidth 32 ∧
        st.data.regs.r12 = t.regs.r12 ∧ st.data.regs.r13 = t.regs.r13 ∧
        st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk016.toExecutable.addrOf 7) (t.regs.rsp.toBitVec - 32) ⋆
          (Owned 40 (t.regs.rsp.toBitVec - 72) ⋆
            EFr t.regs.rsp.toBitVec t.regs.rbx.toBitVec t.regs.rbp.toBitVec ra P)))
      ⟨t, chunk016.toExecutable.addrOf 0⟩ := by
  rw [res80] at hm
  have h1 : t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 16) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 32) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 80) ⋆
        (Owned 40 (t.regs.rsp.toBitVec - 72) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆
          (RetCell ra t.regs.rsp.toBitVec ⋆ P)))))) := by ecancel
  obtain ⟨b1, hb1, h2⟩ := Owned.elim h1
  obtain ⟨b2, hb2, h3⟩ := Owned.elim (nvw_swap h2)
  obtain ⟨b3, hb3, h4⟩ := Owned.elim (nvw_rot3 h3)
  have hA := nvw_rot3 h4
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hA (by simp (config := { zetaDelta := true }) only []; bv_omega)
  case h_len => exact hb1
  tactic =>
  rename_i r1
  have hr1 : r1 = t.regs.rsp.toBitVec - 8 := by
    simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value r1; subst hr1
  have hB := nvw_rot3 (Mem.storeInt_sep _ 8 b1 _ _ ⟨hA, hb1⟩ t.regs.rbp.toBitVec.toInt)
  have k1 := sameKeys_storeBytes hA (cs := Int.toBytes 8 t.regs.rbp.toBitVec.toInt)
    (by rw [Int.toBytes_length, hb1])
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq' hB (by simp (config := { zetaDelta := true }) only []; bv_omega)
  case h_len => exact hb2
  tactic =>
  rename_i r2
  have hr2 : r2 = t.regs.rsp.toBitVec - 16 := by
    simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value r2; subst hr2
  have hC := nvw_rot3 (Mem.storeInt_sep _ 8 b2 _ _ ⟨hB, hb2⟩ t.regs.rbx.toBitVec.toInt)
  have k2 := sameKeys_storeBytes hB (cs := Int.toBytes 8 t.regs.rbx.toBitVec.toInt)
    (by rw [Int.toBytes_length, hb2])
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq' hC (by simp (config := { zetaDelta := true }) only []; bv_omega)
  case h_len => exact hb3
  tactic =>
  rename_i r3
  have hr3 : r3 = t.regs.rsp.toBitVec - 32 := by
    simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value r3; subst hr3
  have hD := Mem.storeInt_sep _ 8 b3 _ _ ⟨hC, hb3⟩
    (chunk016.toExecutable.addrOf 7).toBitVec.toInt
  have k3 := sameKeys_storeBytes hC (cs := Int.toBytes 8 (chunk016.toExecutable.addrOf 7).toBitVec.toInt)
    (by rw [Int.toBytes_length, hb3])
  sym => kstep 0; tactic =>
  refine .done _ ⟨rfl, rfl, hdf, rfl, sameKeys_trans k1 (sameKeys_trans k2 k3), rfl, rfl, ?_, rfl, rfl, rfl,
    rfl, ?_⟩
  · exact sw3264 _
  · unfold EFr
    ecancel

set_option maxRecDepth 100000 in
theorem segF (s : MachineData) (r bx bp : BitVec 64) (ra : Int64) (Q : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = r - 24) (hm : s.dmem =⋆ EFr r bx bp ra Q) :
    Eventually (step1 chunk016.toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = r + 8 ∧ st.data.regs.rbx.toBitVec = bx ∧
        st.data.regs.rbp.toBitVec = bp ∧ st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.dmem = s.dmem)
      ⟨s, chunk016.toExecutable.addrOf 18⟩ := by
  unfold EFr at hm
  have h1 : s.dmem =⋆ Eq ((Int.toBytes 8 bx.toInt).At (r - 16)) ⋆ (Owned 8 (r - 80) ⋆ (Owned 8 (r - 24) ⋆
      (Eq ((Int.toBytes 8 bp.toInt).At (r - 8)) ⋆ (RetCell ra r ⋆ Q)))) := by ecancel
  have h2 : s.dmem =⋆ Eq ((Int.toBytes 8 bp.toInt).At (r - 8)) ⋆ (Owned 8 (r - 80) ⋆ (Owned 8 (r - 24) ⋆
      (Eq ((Int.toBytes 8 bx.toInt).At (r - 16)) ⋆ (RetCell ra r ⋆ Q)))) := by ecancel
  have h3 : s.dmem =⋆ RetCell ra r ⋆ (Owned 8 (r - 80) ⋆ (Owned 8 (r - 24) ⋆
      (Eq ((Int.toBytes 8 bx.toInt).At (r - 16)) ⋆ (Eq ((Int.toBytes 8 bp.toInt).At (r - 8)) ⋆ Q)))) := by
    ecancel
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq' h1 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h2 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h3 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show Int64.ofBitVec _ = _
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  · exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _

set_option maxRecDepth 100000 in
theorem segB (s : MachineData) (pp : BitVec 64) (n : Nat) (hn : n < 2147483648)
    (hrbx : s.regs.rbx.toBitVec = pp) (hrbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 n) :
    Eventually (step1 chunk016.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.dmem = s.dmem ∧
        ((n = 0 ∧ st.pc = chunk016.toExecutable.addrOf 18) ∨
          (0 < n ∧ st.pc = chunk016.toExecutable.addrOf 12 ∧
            st.data.regs.rbp.toBitVec = pp + BitVec.ofNat 64 (4 * n))))
      ⟨s, chunk016.toExecutable.addrOf 7⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v af
  have hv : v = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [v, BitVec.and_self, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbp]
  clear_value v; subst hv
  have hz := nvw_eqz32 n (by omega)
  have hs : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  rw [hz, hs]
  sym => kstep 1; tactic =>
  by_cases h0 : n = 0
  · simp only [h0, decide_true, Bool.or_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨trivial, rfl⟩⟩
  · simp only [h0, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    simp only [address_size, ofNat_toNat_u64, ofNat_toNat_bv, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
    rw [nvw_idx32 _ n 1 _ hrbp (by omega) (by omega) (by decide)]
    sym => kstep 3; tactic =>
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨by omega, rfl, ?_⟩⟩
    dsimp only
    simp only [address_size, ofNat_toNat_u64, ofNat_toNat_bv, BitVec.ofInt_toInt, BitVec.setWidth_eq,
      sw64_ofNat (show n - 1 < 2 ^ 32 by omega), toInt_ofNat_small (show n - 1 < 2 ^ 63 by omega), hrbx]
    rw [show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from by decide,
      show ((n - 1 : Nat) : Int) * ((4 : Nat) : Int) = (((n - 1) * 4 : Nat) : Int) by push_cast; omega,
      BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := pp.isLt
    rw [show 4 * n = (n - 1) * 4 + 4 by omega]
    omega

set_option maxRecDepth 100000 in
theorem segC (s : MachineData) (r pp : BitVec 64) (i : Nat) (v : Int) (G : Mem 64 → Prop)
    (hv1 : 0 ≤ v) (hv2 : v < 2147483648) (hi : 4 * (i + 1) < 2 ^ 63)
    (hrsp : s.regs.rsp.toBitVec = r - 24) (hrbx : s.regs.rbx.toBitVec = pp + BitVec.ofNat 64 (4 * i))
    (hc : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 v).At (pp + BitVec.ofNat 64 (4 * i))) ⋆ F)
    (hm : s.dmem =⋆ Owned 8 (r - 32) ⋆ G) :
    Eventually (step1 chunk016.toExecutable)
      (fun st => st.pc = chunk016.toExecutable.addrOf 16 + -3156 ∧
        st.data.regs.rsp.toBitVec = r - 32 ∧ st.data.regs.rdi.toBitVec = BitVec.ofInt 64 v ∧
        st.data.regs.rbx.toBitVec = pp + BitVec.ofNat 64 (4 * (i + 1)) ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ SameKeys s.dmem st.data.dmem ∧
        (st.data.dmem =⋆ RetCell (chunk016.toExecutable.addrOf 16) (r - 32) ⋆ G))
      ⟨s, chunk016.toExecutable.addrOf 12⟩ := by
  obtain ⟨F, hF⟩ := hc
  obtain ⟨b, hb, hm'⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, hrbx]
    rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide, BitVec.add_zero]
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hm' (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hb
  tactic =>
  rename_i vb _ r3
  have hr3 : r3 = r - 32 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  have hvb : vb = pp + BitVec.ofNat 64 (4 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [vb, hrbx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]; omega
  clear_value r3; subst hr3
  sym => kstep 0; tactic =>
  refine .done _ ⟨rfl, rfl, ?_, hvb, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    sameKeys_storeBytes hm' (by rw [Int.toBytes_length, hb]), Mem.storeInt_sep _ 8 b _ _ ⟨hm', hb⟩ _⟩
  show BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v))) = _
  rw [ofInt_ofBytes_toBytes 32 4 rfl, sx_ofInt v (by omega) (by omega)]

set_option maxRecDepth 100000 in
theorem segD (s : MachineData) (pp : BitVec 64) (i n : Nat) (hin : i + 1 ≤ n) (hn : 4 * n < 2 ^ 63)
    (hrbx : s.regs.rbx.toBitVec = pp + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbp : s.regs.rbp.toBitVec = pp + BitVec.ofNat 64 (4 * n)) :
    Eventually (step1 chunk016.toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧ st.data.df = s.df ∧
        st.data.rom = s.rom ∧ st.data.dmem = s.dmem ∧
        ((i + 1 < n ∧ st.pc = chunk016.toExecutable.addrOf 12) ∨
          (i + 1 = n ∧ st.pc = chunk016.toExecutable.addrOf 18)))
      ⟨s, chunk016.toExecutable.addrOf 16⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : (v == BitVec.zero 64) = decide (i + 1 = n) := by
    simp (config := { zetaDelta := true }) only [v, hrbx, hrbp, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [zf_sub64]
    have := pp.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_decide]
    omega
  clear_value v
  simp only [hv]
  by_cases he : i + 1 = n
  · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨trivial, rfl⟩⟩
  · simp only [he, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨by omega, rfl⟩⟩

end seg
/-- The state at a call of `nv_write` from `emit_generator`. -/
structure CallOk (r : BitVec 64) (retA : Int64) (x : Int) (O' : List UInt8) (R' : Mem 64 → Prop)
    (t0 : MachineData) (os : OS) (d : MachineData) : Prop where
  rsp : d.regs.rsp.toBitVec = r - 32
  df : d.df = false
  rom : d.rom = t0.rom
  keys : SameKeys t0.dmem d.dmem
  rdi : d.regs.rdi.toBitVec = BitVec.ofInt 64 x
  mem : d.dmem =⋆ RetCell retA (r - 32) ⋆ (Owned 40 (r - 72) ⋆ (OutState os.out O' ⋆ R'))

/-- A call of `nv_write`, in the process. -/
theorem nv_call {P : Proc → Prop} {os : OS} {init : MachineState} (x : Int) (hx1 : -2 ^ 63 ≤ x)
    (hx2 : x < 2 ^ 63) (r : BitVec 64) (hr : r.toNat % 16 = 8) (retA : Int64) (O' : List UInt8)
    (R' : Mem 64 → Prop) (t0 : MachineData) (hrom : RomOk t0) (Q : MachineData → Prop)
    (hseg : Eventually (step1 denseImage.exe)
      (fun st => st.pc = Int64.ofInt 0x40a7c0 ∧ CallOk r retA x O' R' t0 os st.data ∧ Q st.data) init)
    (hk : ∀ d os' s, Q d → SavedRegs d s → s.regs.rsp.toBitVec = r - 24 → s.df = false →
      s.rom = t0.rom → SameKeys t0.dmem s.dmem → os'.stdin = os.stdin →
      (s.dmem =⋆ Owned 8 (r - 32) ⋆ (Owned 40 (r - 72) ⋆ (OutState os'.out (O' ++ decimal x ++ [10]) ⋆ R'))) →
      Eventually (Proc.step denseImage) P ⟨⟨s, retA⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨init, os, none⟩ := by
  refine call_proc (Q := fun d => CallOk r retA x O' R' t0 os d ∧ Q d) hseg
    (Track3.NvWrite.t3_nv_write_spec x O' R' retA) (fun d ⟨hc, _⟩ => ⟨⟨?_, hc.df, ?_⟩, romOk_of hrom hc.rom hc.keys,
      hc.rdi, hx1, hx2⟩) ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hc.rsp, BitVec.toNat_sub, show (32 : BitVec 64).toNat = 32 from rfl]; have := r.isLt; omega
  · rw [hc.rsp, res40]; exact hc.mem
  · rintro d os' s ⟨hc, hq⟩ ⟨hst, ⟨hrsp, hdf, hsv, hm⟩, hrom', hkeys⟩
    rw [hc.rsp, res40] at hm
    exact hk d os' s hq hsv (by rw [hrsp, hc.rsp]; bv_omega) hdf (hrom'.trans hc.rom)
      (sameKeys_trans hc.keys hkeys) hst hm

/-- What `emit_generator` has written after `i` points: `1` and `perm[0..i)`, one per line. -/
def emitOut (O : List UInt8) (perm : Array Nat) (i : Nat) : List UInt8 :=
  O ++ decimalLines (1 :: (List.range i).map fun k => ((perm[k]! : Nat) : Int))

theorem emitOut_zero (O : List UInt8) (perm : Array Nat) : emitOut O perm 0 = O ++ decimal 1 ++ [10] := by
  simp [emitOut, decimalLines]

theorem emitOut_succ (O : List UInt8) (perm : Array Nat) (i : Nat) :
    emitOut O perm (i + 1) = emitOut O perm i ++ decimal ((perm[i]! : Nat) : Int) ++ [10] := by
  simp [emitOut, decimalLines, List.range_succ, List.map_append, List.flatMap_append]

theorem sep_ac {m : Mem 64} {P Q : Mem 64 → Prop} (e : P = Q) (h : m =⋆ P) : m =⋆ Q := e ▸ h

theorem fin_mem {m : Mem 64} {r bx bp : BitVec 64} {ra : Int64} {out : List (Nat × List UInt8)}
    {O' : List UInt8} {Cs R : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (r - 32) ⋆ (Owned 40 (r - 72) ⋆ (OutState out O' ⋆ (Cs ⋆ EFr r bx bp ra R)))) :
    m =⋆ Owned 8 r ⋆ (Reserve 80 r ⋆ (Cs ⋆ (OutState out O' ⋆ R))) := by
  unfold EFr at h
  have q1 : m =⋆ Eq ((Int.toBytes 8 bx.toInt).At (r - 16)) ⋆ (Owned 8 (r - 32) ⋆ (Owned 40 (r - 72) ⋆
      (OutState out O' ⋆ (Cs ⋆ (Owned 8 (r - 80) ⋆ (Owned 8 (r - 24) ⋆
        (Eq ((Int.toBytes 8 bp.toInt).At (r - 8)) ⋆ (RetCell ra r ⋆ R)))))))) := by ecancel
  have q2 := Owned.intro q1 (Int.toBytes_length _ _)
  have q3 : m =⋆ Eq ((Int.toBytes 8 bp.toInt).At (r - 8)) ⋆ (Owned 8 (r - 16) ⋆ (Owned 8 (r - 32) ⋆
      (Owned 40 (r - 72) ⋆ (OutState out O' ⋆ (Cs ⋆ (Owned 8 (r - 80) ⋆ (Owned 8 (r - 24) ⋆
        (RetCell ra r ⋆ R)))))))) := by ecancel
  have q4 := Owned.intro q3 (Int.toBytes_length _ _)
  have q5 : m =⋆ RetCell ra r ⋆ (Owned 8 (r - 8) ⋆ (Owned 8 (r - 16) ⋆ (Owned 8 (r - 32) ⋆
      (Owned 40 (r - 72) ⋆ (OutState out O' ⋆ (Cs ⋆ (Owned 8 (r - 80) ⋆ (Owned 8 (r - 24) ⋆ R)))))))) := by
    ecancel
  have q6 := Owned.intro q5 (Int.toBytes_length _ _)
  clear q1 q2 q3 q4 q5 h
  rw [res80]
  exact sep_ac (by ac_rfl) q6

section pr
attribute [local instance] chunk016_layout

theorem run016 {P : Proc → Prop} {os : OS} {s : MachineData} {k : Nat} {Q : MachineState → Prop}
    (h : Eventually (step1 chunk016.toExecutable) Q ⟨s, chunk016.toExecutable.addrOf k⟩)
    (hQ : ∀ m, Q m → Eventually (Proc.step denseImage) P ⟨m, os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk016.toExecutable.addrOf k⟩, os, none⟩ :=
  lift (by rw [denseImage_exe]; exact chunk016_eventually' h) hQ

/-- The post of `UserautomC` with the output `O'`. -/
abbrev EPost (pp : BitVec 64) (perm : Array Nat) (n : Nat) (O' : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (os' : OS) (s : MachineData) : Prop :=
  os'.stdin = os.stdin ∧
    SysV.Ret Search.emitStack (CellsAt 4 pp (arrInt perm) n ⋆ (OutState os'.out O' ⋆ R)) ra t s

theorem fin (t : MachineData) (ra : Int64) (pp : BitVec 64) (perm : Array Nat) (n : Nat)
    (O' : List UInt8) (R : Mem 64 → Prop) (os0 os' : OS) (s : MachineData)
    (hst : os'.stdin = os0.stdin) (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24)
    (hdf : s.df = false) (h12 : s.regs.r12 = t.regs.r12) (h13 : s.regs.r13 = t.regs.r13)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hm : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 32) ⋆ (Owned 40 (t.regs.rsp.toBitVec - 72) ⋆
      (OutState os'.out O' ⋆ (CellsAt 4 pp (arrInt perm) n ⋆
        EFr t.regs.rsp.toBitVec t.regs.rbx.toBitVec t.regs.rbp.toBitVec ra R)))) :
    Eventually (Proc.step denseImage)
      (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧ EPost pp perm n O' R ra os0 t σ.os σ.m.data)
      ⟨⟨s, chunk016.toExecutable.addrOf 18⟩, os', none⟩ := by
  have hF : s.dmem =⋆ EFr t.regs.rsp.toBitVec t.regs.rbx.toBitVec t.regs.rbp.toBitVec ra
      (Owned 8 (t.regs.rsp.toBitVec - 32) ⋆ (Owned 40 (t.regs.rsp.toBitVec - 72) ⋆
        (OutState os'.out O' ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R)))) := by
    unfold EFr at hm ⊢
    exact sep_ac (by ac_rfl) hm
  refine run016 (segF s _ _ _ ra _ hrsp hF) ?_
  rintro ⟨d, pc⟩ ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩
  simp only at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 ⊢
  subst p1
  refine .done _ ⟨rfl, rfl, hst, p2, p9.trans hdf, ⟨UInt64.toBitVec_inj.1 p3, UInt64.toBitVec_inj.1 p4,
    p5.trans h12, p6.trans h13, p7.trans h14, p8.trans h15⟩, ?_⟩
  rw [p11]; exact fin_mem hm

theorem ev_mono {S : Type} {tr : S → (S → Prop) → Prop} {P Q : S → Prop} {s : S}
    (h : Eventually tr P s) (hpq : ∀ x, P x → Q x) : Eventually tr Q s :=
  eventually_trans tr P Q s h fun x hx => .done _ (hpq x hx)

set_option maxHeartbeats 1000000 in
theorem loop (t : MachineData) (ra : Int64) (pp : BitVec 64) (perm : Array Nat) (n : Nat)
    (O : List UInt8) (R : Mem 64 → Prop) (os0 : OS) (hrom : RomOk t)
    (hr : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2147483648)
    (hperm : ∀ i < n, perm[i]! < 2147483648) :
    ∀ k i (os : OS) (s : MachineData), n - i = k → i < n →
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24 →
      s.regs.rbx.toBitVec = pp + BitVec.ofNat 64 (4 * i) →
      s.regs.rbp.toBitVec = pp + BitVec.ofNat 64 (4 * n) →
      s.df = false → s.rom = t.rom → SameKeys t.dmem s.dmem →
      s.regs.r12 = t.regs.r12 → s.regs.r13 = t.regs.r13 → s.regs.r14 = t.regs.r14 →
      s.regs.r15 = t.regs.r15 → os.stdin = os0.stdin →
      (s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 32) ⋆ (Owned 40 (t.regs.rsp.toBitVec - 72) ⋆
        (OutState os.out (emitOut O perm i) ⋆ (CellsAt 4 pp (arrInt perm) n ⋆
          EFr t.regs.rsp.toBitVec t.regs.rbx.toBitVec t.regs.rbp.toBitVec ra R)))) →
      Eventually (Proc.step denseImage)
        (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧
          EPost pp perm n (emitOut O perm n) R ra os0 t σ.os σ.m.data)
        ⟨⟨s, chunk016.toExecutable.addrOf 12⟩, os, none⟩ := by
  intro k
  induction k with
  | zero => intro i _ _ hk hi; omega
  | succ k ih =>
  intro i os s hk hi hrsp hrbx hrbp hdf hsr hkeys h12 h13 h14 h15 hst hm
  have hcl : s.dmem =⋆ CellsAt 4 pp (arrInt perm) n ⋆ (Owned 8 (t.regs.rsp.toBitVec - 32) ⋆
      (Owned 40 (t.regs.rsp.toBitVec - 72) ⋆ (OutState os.out (emitOut O perm i) ⋆
        EFr t.regs.rsp.toBitVec t.regs.rbx.toBitVec t.regs.rbp.toBitVec ra R))) :=
    sep_ac (by ac_rfl) hm
  obtain ⟨F, hF⟩ := CellsAt.load hcl hi
  have hv2 : ((perm[i]! : Nat) : Int) < 2147483648 := by have := hperm i hi; omega
  refine nv_call ((perm[i]! : Nat) : Int) (by omega) (by omega) t.regs.rsp.toBitVec hr
    (chunk016.toExecutable.addrOf 16) (emitOut O perm i)
    (CellsAt 4 pp (arrInt perm) n ⋆ EFr t.regs.rsp.toBitVec t.regs.rbx.toBitVec t.regs.rbp.toBitVec ra R)
    t hrom (Q := fun d => d.regs.rbx.toBitVec = pp + BitVec.ofNat 64 (4 * (i + 1)) ∧
      d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧ d.regs.r13 = s.regs.r13 ∧
      d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15) ?_ ?_
  · rw [denseImage_exe]
    refine chunk016_eventually' (ev_mono (segC s t.regs.rsp.toBitVec pp i _ _ (by omega) hv2
      (by omega) hrsp hrbx ⟨F, hF⟩ hm) ?_)
    rintro ⟨d, pc⟩ ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩
    simp only at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 ⊢
    exact ⟨p1.trans nvw_target1, ⟨p2, p10.trans hdf, p11.trans hsr, sameKeys_trans hkeys p12, p3, p13⟩,
      p4, p5, p6, p7, p8, p9⟩
  · rintro d os' s' ⟨q1, q2, q3, q4, q5, q6⟩ ⟨w1, w2, w3, w4, w5, w6⟩ hrsp' hdf' hsr' hkeys' hst' hm'
    rw [← emitOut_succ] at hm'
    have hrbx' : s'.regs.rbx.toBitVec = pp + BitVec.ofNat 64 (4 * (i + 1)) := by rw [w1]; exact q1
    have hrbp' : s'.regs.rbp.toBitVec = pp + BitVec.ofNat 64 (4 * n) := by rw [w2, q2]; exact hrbp
    refine run016 (segD s' pp i n (by omega) (by omega) hrbx' hrbp') ?_
    rintro ⟨d2, pc⟩ ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩
    simp only at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 ⊢
    rcases p11 with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩ <;> subst hpc
    · refine ih (i + 1) os' d2 (by omega) hlt (by rw [p1]; exact hrsp') (by rw [p2]; exact hrbx')
        (by rw [p3]; exact hrbp') (p8.trans hdf') (p9.trans hsr') (by rw [p10]; exact hkeys')
        (by rw [p4, w3, q3, h12]) (by rw [p5, w4, q4, h13]) (by rw [p6, w5, q5, h14])
        (by rw [p7, w6, q6, h15]) (hst'.trans hst) (by rw [p10]; exact hm')
    · subst heq
      exact fin t ra pp perm (i + 1) _ R os0 os' d2 (hst'.trans hst) (by rw [p1]; exact hrsp')
        (p8.trans hdf') (by rw [p4, w3, q3, h12]) (by rw [p5, w4, q4, h13]) (by rw [p6, w5, q5, h14])
        (by rw [p7, w6, q6, h15]) (by rw [p10]; exact hm')

theorem emit_entry : Int64.ofInt NautyState.emitGeneratorA = chunk016.toExecutable.addrOf 0 := by
  rw [Search.entry_emit]; decide

set_option maxHeartbeats 1000000 in
/-- **`emit_generator` (`0x401fe0`) satisfies `Search.UserautomC`.** -/
theorem dense_userautom : Search.UserautomC := by
  intro perm n pp O R ra os t ⟨⟨hal, hdf, hmem⟩, hrsi, hr9, hn, hperm, hrom⟩
  rw [emit_entry, show O ++ decimalLines (Search.genWords perm n) = emitOut O perm n from rfl]
  refine nv_call 1 (by omega) (by omega) t.regs.rsp.toBitVec hal (chunk016.toExecutable.addrOf 7) O
    (CellsAt 4 pp (arrInt perm) n ⋆ EFr t.regs.rsp.toBitVec t.regs.rbx.toBitVec t.regs.rbp.toBitVec ra R)
    t hrom (Q := fun d => d.regs.rbx = t.regs.rsi ∧
      d.regs.rbp.toBitVec.setWidth 32 = t.regs.r9.toBitVec.setWidth 32 ∧
      d.regs.r12 = t.regs.r12 ∧ d.regs.r13 = t.regs.r13 ∧
      d.regs.r14 = t.regs.r14 ∧ d.regs.r15 = t.regs.r15) ?_ ?_
  · rw [denseImage_exe]
    refine chunk016_eventually' (ev_mono (segA t ra _ hdf hmem) ?_)
    rintro ⟨d, pc⟩ ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩
    simp only at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 ⊢
    refine ⟨p1.trans nvw_target0, ⟨p2, p3, p4, p5, p6, ?_⟩, p7, p8, p9, p10, p11, p12⟩
    unfold EFr at p13 ⊢; exact sep_ac (by ac_rfl) p13
  · rintro d os' s' ⟨q1, q2, q3, q4, q5, q6⟩ ⟨w1, w2, w3, w4, w5, w6⟩ hrsp' hdf' hsr' hkeys' hst' hm'
    rw [← emitOut_zero] at hm'
    have hrbx' : s'.regs.rbx.toBitVec = pp := by rw [w1, q1]; exact hrsi
    have hrbp' : s'.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by rw [w2, q2]; exact hr9
    refine run016 (segB s' pp n hn hrbx' hrbp') ?_
    rintro ⟨d2, pc⟩ ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
    simp only at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 ⊢
    rcases p10 with ⟨hn0, hpc⟩ | ⟨hn0, hpc, hbp⟩ <;> subst hpc
    · subst hn0
      exact fin t ra pp perm 0 _ R os os' d2 hst' (by rw [p1]; exact hrsp')
        (p7.trans hdf') (by rw [p3, w3, q3]) (by rw [p4, w4, q4]) (by rw [p5, w5, q5])
        (by rw [p6, w6, q6]) (by rw [p9]; exact hm')
    · refine loop t ra pp perm n O R os hrom hal hn hperm n 0 os' d2 (by omega) hn0
        (by rw [p1]; exact hrsp') (by rw [p2, hrbx']; simp) hbp (p7.trans hdf') (p8.trans hsr')
        (by rw [p9]; exact hkeys') (by rw [p3, w3, q3]) (by rw [p4, w4, q4]) (by rw [p5, w5, q5])
        (by rw [p6, w6, q6]) hst' (by rw [p9]; exact hm')

end pr

end Emit
end Track4.Fn
