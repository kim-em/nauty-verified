import Track4.Fn.T3Isautom.Loop

/-!
# `t3_isautom`: the prologue (indices 0..6) and the whole routine (Tier A, any layout)

`ia_spec`: from the contract's entry conditions, `t3_isautom` returns (`Done`) with `eax` the
model's `run`.
-/

namespace Track3.Isautom

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

theorem push_mem {m : Mem 64} {a : BitVec 64} {A F : Mem 64 → Prop}
    (h : m =⋆ A ⋆ (Owned 8 a ⋆ F)) : ∃ bs : List UInt8, bs.length = 8 ∧
      m =⋆ Eq (bs.At a) ⋆ (A ⋆ F) := by
  rw [sep_comm_l] at h
  exact Owned.elim h

theorem push_mem2 {m : Mem 64} {a : BitVec 64} {A B F : Mem 64 → Prop}
    (h : m =⋆ A ⋆ (B ⋆ (Owned 8 a ⋆ F))) : ∃ bs : List UInt8, bs.length = 8 ∧
      m =⋆ Eq (bs.At a) ⋆ (A ⋆ (B ⋆ F)) := by
  have e : A ⋆ (B ⋆ (Owned 8 a ⋆ F)) = Owned 8 a ⋆ (A ⋆ (B ⋆ F)) := by ac_rfl
  rw [e] at h
  exact Owned.elim h

theorem fr3_of {m : Mem 64} {C0 C1 C2 X : Mem 64 → Prop} (h : m =⋆ C2 ⋆ (C1 ⋆ (C0 ⋆ X))) :
    m =⋆ C0 ⋆ (C1 ⋆ (C2 ⋆ X)) := by
  have e : C0 ⋆ (C1 ⋆ (C2 ⋆ X)) = C2 ⋆ (C1 ⋆ (C0 ⋆ X)) := by ac_rfl
  rw [e]; exact h

section
variable [WellFormedLayout iaProg]

theorem zx32 (x : UInt64) (k : Nat) (hk : k < 2 ^ 32)
    (h : x.toBitVec.setWidth 32 = BitVec.ofNat 32 k) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x.toNat) = BitVec.ofNat 64 k := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem sub16 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by bv_omega
theorem sub24 (r : BitVec 64) : r - 8#64 - 8#64 - 8#64 = r - 24#64 := by bv_omega

set_option maxHeartbeats 4000000 in
/-- `push %rbx; push %rbp; push %r12` (0..2). -/
theorem push3_spec (t : MachineData) (ra : Int64) (X : Mem 64 → Prop) (Q : MachineState → Prop)
    (hm : t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 16#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 24#64) ⋆ X)))
    (hK : Hid <| ∀ s' : MachineData, s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 → s'.df = t.df →
      (s'.dmem =⋆ cell 8 (t.regs.rsp.toBitVec - 8#64) t.regs.rbx.toBitVec.toInt ⋆
        (cell 8 (t.regs.rsp.toBitVec - 16#64) t.regs.rbp.toBitVec.toInt ⋆
        (cell 8 (t.regs.rsp.toBitVec - 24#64) t.regs.r12.toBitVec.toInt ⋆ X))) →
      s'.regs.rdi = t.regs.rdi → s'.regs.rsi = t.regs.rsi → s'.regs.rcx = t.regs.rcx →
      s'.regs.r8 = t.regs.r8 → s'.regs.r13 = t.regs.r13 → s'.regs.r14 = t.regs.r14 →
      s'.regs.r15 = t.regs.r15 →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 3⟩) :
    Eventually (step1 iaProg.toExecutable) Q ⟨t, iaProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨bs0, hl0, h0⟩ := Owned.elim hm
  clear hm
  sym =>
  kstep 1
  tactic =>
  rename_i a1
  have ha1 : a1 = t.regs.rsp.toBitVec - 8#64 := by simp (config := { zetaDelta := true })
  clear_value a1; subst ha1
  have hm1 := Mem.storeInt_sep _ 8 _ _ _ ⟨h0, hl0⟩ t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt t.dmem _ 8 _ = dm1 at hm1 ⊢
  obtain ⟨bs1, hl1, h1⟩ := push_mem hm1
  rw [← sub16] at h1
  clear hm1 h0
  sym =>
  kstep 1
  tactic =>
  rename_i a2
  have ha2 : a2 = t.regs.rsp.toBitVec - 8#64 - 8#64 := by simp (config := { zetaDelta := true })
  clear_value a2; subst ha2
  have hm2 := Mem.storeInt_sep _ 8 _ _ _ ⟨h1, hl1⟩ t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt dm1 _ 8 _ = dm2 at hm2 ⊢
  obtain ⟨bs2, hl2, h2⟩ := push_mem2 hm2
  rw [← sub24] at h2
  clear hm2 h1
  sym =>
  kstep 1
  tactic =>
  rename_i a3
  have ha3 : a3 = t.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64 := by
    simp (config := { zetaDelta := true })
  clear_value a3; subst ha3
  have hm3 := Mem.storeInt_sep _ 8 _ _ _ ⟨h2, hl2⟩ t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt dm2 _ 8 _ = dm3 at hm3 ⊢
  rw [sub24, sub16] at hm3
  clear h2
  exact hK.out _ (sub24 _) rfl (fr3_of hm3) rfl rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 4000000 in
/-- `mov %ecx, %r9d; mov %r8d, %r8d; xor %r12d, %r12d; lea (%rdi,%r9,8), %rbp` (3..6). -/
theorem movs_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (Q : MachineState → Prop) (s : MachineData) (hfx : Fix t ra Rest s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 32) (hM : M < 2 ^ 32)
    (hK : Hid <| ∀ s', MapR t ra Rest n M g pp 0 s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 7⟩) :
    Eventually (step1 iaProg.toExecutable) Q ⟨s, iaProg.toExecutable.addrOf 3⟩ := by
  have h9 := zx32 _ M hM hrcx
  sym =>
  kstep 4
  tactic =>
  rename_i v12 _
  have h12 : v12 = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v12; subst h12
  exact hK.out _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi,
    zx32 _ n hn hr8, h9, rfl, by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_toInt_mul, Track4.Fn.ofInt_zero64,
        Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hrdi, h9]
      rw [addr_mul, Nat.zero_add, Nat.mul_one]⟩

set_option maxHeartbeats 4000000 in
theorem pro_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (Q : MachineState → Prop)
    (hcall : SysV.Call 96 Rest ra t)
    (hrdi : t.regs.rdi.toBitVec = g) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 32) (hM : M < 2 ^ 32)
    (hK : Hid <| ∀ s', MapR t ra Rest n M g pp 0 s' →
      Eventually (step1 iaProg.toExecutable) Q ⟨s', iaProg.toExecutable.addrOf 7⟩) :
    Eventually (step1 iaProg.toExecutable) Q ⟨t, iaProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  refine push3_spec t ra _ Q (fr3_entry hmem) ⟨fun s' h1 h2 h3 h4 h5 h6 h7 h13 h14 h15 => ?_⟩
  exact movs_spec t ra Rest n M g pp Q s' ⟨h1, by rw [h2, hdf], h3, h13, h14, h15⟩
    (by rw [h4]; exact hrdi) (by rw [h5]; exact hrsi) (by rw [h6]; exact hrcx)
    (by rw [h7]; exact hr8) hn hM hK

/-- **`t3_isautom`, for any layout of its chunk**: from the contract's entry conditions it
returns (SysV, 96 bytes) with `eax` the model's answer `b` (`run P = some b`). -/
theorem ia_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat} (M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (rws : Array (VSet n))
    (hcall : SysV.Call 96 (IRest R n M g gw pp perm) ra t)
    (hrdi : t.regs.rdi.toBitVec = g) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hrep : ∀ v < n, SetRep (fun k => gw (M * v + k)) M rws[v]!)
    (hperm : ∀ x < n, perm[x]! < n) (hb : Bnd n M) (b : Bool)
    (hrun : run (par n M gw perm) = some b) :
    Eventually (step1 iaProg.toExecutable) (Done t (IRest R n M g gw pp perm) ra b)
      ⟨t, iaProg.toExecutable.addrOf 0⟩ := by
  have hn : n < 2 ^ 32 := by unfold Bnd at hb; omega
  have hM : M < 2 ^ 32 := by unfold Bnd at hb; omega
  exact pro_spec t ra _ n M g pp _ hcall hrdi hrsi hrcx hr8 hn hM
    ⟨fun s' hs' => rows_loop t ra R M g gw pp perm rws hb hperm hrep (n + 1) 0 s' b
      (Nat.zero_le _) hrun hs'⟩

end

end Track3.Isautom
