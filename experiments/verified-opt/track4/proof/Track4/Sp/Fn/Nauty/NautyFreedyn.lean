import Track4.Sp.Fn.Nauty.Common
import Track4.Sp.Lib.NautyState

/-!
# `nauty_freedyn`

`nauty_freedyn()` (chunk 24, `0x403c40`): walk the target-cell list from `tcnode0.next`,
`free(node->tcellptr); free(node);` for each node, then `alloc_m = 0; tcnode0.next = NULL;` and
`DYNFREE` of `firsttc`, `canoncode`, `firstcode`, `workperm`, `canonlab`, `firstlab`,
`defltwork`, `fixedpts`, `active`. `free` is `ret`, so the list stays where it is (owned by the
caller, `TcChainAt M chain`) and memory changes only in nauty.c's statics.

Frame: `push %rbp; push %rbx; sub $8, %rsp`, so `Call 32`; the `call`s push at `rsp₀ - 32`.
Segments (chunk indices): `pro` (0 → label 7 or label 16), the loop body `bodyA` (7 → `call` 11),
`bodyB` (12 → `call` 13), `bodyC` (14 → label 7 or 16), the `DYNFREE` segments `seg_p` from the
labels 16, 23, …, 72 to the next `call` or label, and `segE` from label 79 to the `ret`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.NautyState (nautyR NautyF setF ptr TcNode TcChainAt chainHead)
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense

namespace NautyFreedyn

open NautyCommon

theorem ofInt_ptr (p : BitVec 64) : BitVec.ofInt 64 (ptr p) = p := by
  simp [ptr]

/-- A saved register's stack cell. -/
abbrev Sv (v : UInt64) (a : BitVec 64) : Mem 64 → Prop := Eq ((Int.toBytes 8 v.toBitVec.toInt).At a)

/-- The frame after the prologue, above the statics: the return address, the saved `rbp` and
`rbx`, the 16 bytes for the calls and the padding word, and `W`. -/
abbrev Fr (t : MachineData) (ra : Int64) (W : Mem 64 → Prop) : Mem 64 → Prop :=
  RetCell ra t.regs.rsp.toBitVec ⋆ (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
    (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆ (Owned 16 (t.regs.rsp.toBitVec - 32) ⋆ W)))

/-- `Fr` with the `call`'s slot split off. -/
abbrev Fr8 (t : MachineData) (ra : Int64) (W : Mem 64 → Prop) : Mem 64 → Prop :=
  RetCell ra t.regs.rsp.toBitVec ⋆ (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
    (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆ W)))

/-- `r12`–`r15` are unchanged. -/
abbrev Hi (t s : MachineData) : Prop :=
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15

/-- The state after the prologue with the statics `b`. -/
structure At (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24
  df : s.df = false
  hi : Hi t s
  mem : s.dmem =⋆ nautyR.At b ⋆ Fr t ra W

/-- The state at `free`'s entry, with the return address `r` pushed. -/
structure CallSt (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (r : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 32
  df : s.df = false
  hi : Hi t s
  mem : s.dmem =⋆ RetCell r (t.regs.rsp.toBitVec - 32) ⋆ (nautyR.At b ⋆ Fr8 t ra W)

theorem fr_split (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop) :
    (nautyR.At b ⋆ Fr t ra W) =
      (Owned 8 (t.regs.rsp.toBitVec - 32) ⋆ (nautyR.At b ⋆ Fr8 t ra W)) := by
  rw [Fr, Fr8, owned16, show t.regs.rsp.toBitVec - 32 + 8#64 = t.regs.rsp.toBitVec - 24 by
    bv_omega]
  ac_rfl

/-- Bring a piece `C` of the frame's `W` to the front. -/
theorem pull (t : MachineData) (ra : Int64) (b : NautyF → Int) (C Y : Mem 64 → Prop) :
    (nautyR.At b ⋆ Fr t ra (C ⋆ Y)) = (C ⋆ (nautyR.At b ⋆ Fr t ra Y)) := by
  unfold Fr; ac_rfl

/-- A list node in front of the rest of the list. -/
theorem chain_cons (M : Nat) (nd : TcNode) (rest : List TcNode) (X : Mem 64 → Prop) :
    (TcChainAt M (nd :: rest) ⋆ X) = (Track4.cell 8 nd.1 (ptr (chainHead rest)) ⋆
      (Track4.cell 8 (nd.1 + 8) (ptr nd.2.1) ⋆ (CellsAt 8 nd.2.1 nd.2.2 M ⋆
        (TcChainAt M rest ⋆ X)))) := by
  simp only [TcChainAt, sep_assoc]

/-- The list after its first node, with that node's cells moved into the outer frame. -/
theorem chain_shift (M : Nat) (nd : TcNode) (rest : List TcNode) (X : Mem 64 → Prop) :
    (TcChainAt M (nd :: rest) ⋆ X) = (TcChainAt M rest ⋆ (Track4.cell 8 nd.1 (ptr (chainHead rest)) ⋆
      (Track4.cell 8 (nd.1 + 8) (ptr nd.2.1) ⋆ (CellsAt 8 nd.2.1 nd.2.2 M ⋆ X)))) := by
  rw [chain_cons]; ac_rfl

/-- A `call free` from `CallSt` returns to `r` in `At`, keeping every callee-saved register. -/
theorem call (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (r : Int64) (s : MachineData)
    (hs : CallSt t ra b W r s) :
    Eventually (step1 sparseProg.toExecutable)
      (fun st => st.pc = r ∧ At t ra b W st.data ∧ SavedRegs s st.data) ⟨s, freeEntry⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (free_call r _ _ s hs.rsp (by bv_omega) hs.df hs.mem)
  rintro st ⟨hpc, hrsp, hdf, hsv, hm⟩
  obtain ⟨-, -, h12, h13, h14, h15⟩ := id hsv
  obtain ⟨g12, g13, g14, g15⟩ := hs.hi
  refine ⟨hpc, ⟨?_, hdf, ⟨h12.trans g12, h13.trans g13, h14.trans g14, h15.trans g15⟩, ?_⟩, hsv⟩
  · rw [hrsp]; bv_omega
  · rw [fr_split]; exact hm

theorem owned32 (a : BitVec 64) :
    Owned 32 a = Owned 16 a ⋆ (Owned 8 (a + 16#64) ⋆ Owned 8 (a + 24#64)) := by
  rw [show (32 : Nat) = 16 + 16 from rfl, Owned.split 16 16 a (by decide),
    show BitVec.ofNat 64 16 = 16#64 from rfl]
  have h2 := Owned.split 8 8 (a + 16#64) (by decide)
  rw [show (8 : Nat) + 8 = 16 from rfl] at h2
  rw [h2, show a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 by bv_omega]

theorem entry_split (sp : BitVec 64) (ra : Int64) (Q : Mem 64 → Prop) :
    (RetCell ra sp ⋆ (Reserve 32 sp ⋆ Q)) = (Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 16) ⋆
      (RetCell ra sp ⋆ (Owned 16 (sp - 32) ⋆ Q)))) := by
  unfold Reserve
  rw [owned32, show sp - BitVec.ofNat 64 32 + 16#64 = sp - 16 by bv_omega,
    show sp - BitVec.ofNat 64 32 + 24#64 = sp - 8 by bv_omega,
    show sp - BitVec.ofNat 64 32 = sp - 32 by bv_omega]
  ac_rfl

theorem pull2 (t : MachineData) (ra : Int64) (b : NautyF → Int) (C1 C2 Y : Mem 64 → Prop) :
    (nautyR.At b ⋆ Fr t ra (C1 ⋆ (C2 ⋆ Y))) = (C2 ⋆ (nautyR.At b ⋆ Fr t ra (C1 ⋆ Y))) := by
  unfold Fr; ac_rfl

theorem ret_mem {t : MachineData} {ra : Int64} {b : NautyF → Int} {W : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ nautyR.At b ⋆ Fr t ra W) :
    m =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 32 t.regs.rsp.toBitVec ⋆ (nautyR.At b ⋆ W)) := by
  rw [entry_split]
  have e : (nautyR.At b ⋆ Fr t ra W) = (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
      (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        (Owned 16 (t.regs.rsp.toBitVec - 32) ⋆ (nautyR.At b ⋆ W))))) := by
    unfold Fr; ac_rfl
  rw [e] at h
  exact sep_mono (fun _ hx => ⟨_, Int.toBytes_length _ _, hx⟩)
    (fun _ hy => sep_mono (fun _ hx => ⟨_, Int.toBytes_length _ _, hx⟩) (fun _ h => h) hy) h

/-- `At` only depends on its frame `W` as a predicate. -/
theorem At.congr {t : MachineData} {ra : Int64} {b : NautyF → Int} {W W' : Mem 64 → Prop}
    {s : MachineData} (h : At t ra b W s) (e : W = W') : At t ra b W' s := e ▸ h

section
attribute [local instance] chunk024_layout
set_option maxRecDepth 8192

noncomputable abbrev A (k : Nat) : Int64 := chunk024.toExecutable.addrOf k

/-- The prologue and the list head's test: to label 16 (empty walk) or the loop head 7. -/
theorem pro (t : MachineData) (ra : Int64) (b : NautyF → Int) (M : Nat) (chain : List TcNode)
    (R : Mem 64 → Prop) (hcall : SysV.Call 32 (nautyR.At b ⋆ (TcChainAt M chain ⋆ R)) ra t)
    (hhd : b .tc0next = ptr (chainHead chain)) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A 16 ∧ At t ra b (TcChainAt M chain ⋆ R) st.data) ∨
        (st.pc = A 7 ∧ At t ra b (TcChainAt M chain ⋆ R) st.data ∧
          ∃ nd rest, chain = nd :: rest ∧ st.data.regs.rbx.toBitVec = nd.1))
      ⟨t, A 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  rw [entry_split] at hm
  obtain ⟨bs, hbs, hm1⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm1 (by simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat,
      BitVec.setWidth_eq] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = t.regs.rsp.toBitVec - 8 := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> bv_omega
  clear_value a1; subst ha1
  have h1 := Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at h1 ⊢
  rw [sep_comm_l] at h1
  obtain ⟨bs2, hbs2, hm2⟩ := Owned.elim h1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm2 (by simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat,
      BitVec.setWidth_eq] <;> bv_omega)
  case h_len => exact hbs2
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = t.regs.rsp.toBitVec - 16 := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> bv_omega
  clear_value a2; subst ha2
  have h2 := Mem.storeInt_sep _ 8 bs2 _ _ ⟨hm2, hbs2⟩ t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at h2 ⊢
  have hA : dm2 =⋆ nautyR.At b ⋆ Fr t ra (TcChainAt M chain ⋆ R) := by
    have e : (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆ (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 16 (t.regs.rsp.toBitVec - 32) ⋆
          (nautyR.At b ⋆ (TcChainAt M chain ⋆ R)))))) =
        (nautyR.At b ⋆ Fr t ra (TcChainAt M chain ⋆ R)) := by
      unfold Fr; ac_rfl
    rw [← e]; exact h2
  have hF := nautyR.load hA .tc0next
  sym =>
  kstep 1
  tactic =>
  rename_i vr _
  have hvr : vr = t.regs.rsp.toBitVec - 24 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq] <;> bv_omega
  clear_value vr; subst hvr
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.tc0next)
    (b NautyF.tc0next))) = chainHead chain by
    rw [hhd, show nautyR.width NautyF.tc0next = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl,
      ofInt_ptr]]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = chainHead chain := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  have hAt : ∀ (u : MachineData), u.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24 → u.df = false →
      Hi t u → u.dmem = dm2 → At t ra b (TcChainAt M chain ⋆ R) u :=
    fun u h1 h2 h3 h4 => ⟨h1, h2, h3, h4 ▸ hA⟩
  by_cases hw : chainHead chain = 0#64
  · rw [hw]
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, hAt _ rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl⟩)
  · simp only [show (chainHead chain == BitVec.zero 64) = false from by simpa using hw,
      Bool.false_eq_true, ↓reduceIte]
    obtain ⟨nd, rest, rfl⟩ : ∃ nd rest, chain = nd :: rest := by
      cases chain with
      | nil => exact absurd rfl hw
      | cons nd rest => exact ⟨nd, rest, rfl⟩
    sym =>
    kstep 1
    tactic =>
    exact .done _ (.inr ⟨rfl, hAt _ rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, nd, rest, rfl, rfl⟩)

/-- The push of a `call`'s return address `r` from `At`. -/
theorem push_mem {t : MachineData} {ra : Int64} {b : NautyF → Int} {W : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ nautyR.At b ⋆ Fr t ra W) (r : Int64) :
    ∃ bs : List UInt8, bs.length = 8 ∧ (m =⋆ Eq (bs.At (t.regs.rsp.toBitVec - 32)) ⋆
      (nautyR.At b ⋆ Fr8 t ra W)) ∧
      (m.storeInt (t.regs.rsp.toBitVec - 32) 8 r.toBitVec.toInt =⋆
        RetCell r (t.regs.rsp.toBitVec - 32) ⋆ (nautyR.At b ⋆ Fr8 t ra W)) := by
  rw [fr_split] at h
  obtain ⟨bs, hbs, hm1⟩ := Owned.elim h
  exact ⟨bs, hbs, hm1, Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ r.toBitVec.toInt⟩

/-- Loop head 7 to the first `call` (`free(node->tcellptr)`), with `rbx = node->next`,
`rbp = node`. -/
theorem bodyA (t : MachineData) (ra : Int64) (b : NautyF → Int) (M : Nat) (nd : TcNode)
    (rest : List TcNode) (X : Mem 64 → Prop) (s : MachineData)
    (ha : At t ra b (TcChainAt M (nd :: rest) ⋆ X) s) (hrbx : s.regs.rbx.toBitVec = nd.1) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => st.pc = A 12 + (-7671 : Int64) ∧
        CallSt t ra b (TcChainAt M (nd :: rest) ⋆ X) (A 12) st.data ∧
        st.data.regs.rbx.toBitVec = chainHead rest ∧ st.data.regs.rbp.toBitVec = nd.1)
      ⟨s, A 7⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  have hm' := hm
  rw [chain_cons, pull] at hm'
  have hm'' := hm
  rw [chain_cons, pull2] at hm''
  simp only [Track4.cell] at hm' hm''
  have hrbx' : BitVec.ofNat 64 s.regs.rbx.toNat = nd.1 := by
    rw [← hrbx, UInt64.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq hm' ?_
    simp (config := { zetaDelta := true }) only [hrbx']
    simp
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl, ofInt_ptr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hm'' ?_
    simp (config := { zetaDelta := true }) only [hrbx']
    simp [show Int64.toInt 8 = 8 from rfl]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨bs, hbs, hm1, hst⟩ := push_mem hm (A 12)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hm1 ?_
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrsp]
    bv_omega
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr : r = t.regs.rsp.toBitVec - 32 := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
    bv_omega
  clear_value r; subst hr
  exact .done _ ⟨rfl, ⟨rfl, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, hst⟩, rfl, hrbx⟩

/-- From the first call's return to the second `call` (`free(node)`). -/
theorem bodyB (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => st.pc = A 14 + (-7679 : Int64) ∧ CallSt t ra b W (A 14) st.data ∧
        st.data.regs.rbx = s.regs.rbx)
      ⟨s, A 12⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  obtain ⟨bs, hbs, hm1, hst⟩ := push_mem hm (A 14)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hm1 ?_
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrsp]
    bv_omega
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr : r = t.regs.rsp.toBitVec - 32 := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
    bv_omega
  clear_value r; subst hr
  exact .done _ ⟨rfl, ⟨rfl, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, hst⟩, rfl⟩

/-- `test %rbx; jne`: back to the loop head 7 or out to label 16. -/
theorem bodyC (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A 7 ∧ At t ra b W st.data ∧ st.data.regs.rbx = s.regs.rbx ∧
          s.regs.rbx.toBitVec ≠ 0) ∨ (st.pc = A 16 ∧ At t ra b W st.data))
      ⟨s, A 14⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = s.regs.rbx.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : s.regs.rbx.toBitVec = 0#64
  · rw [hw]
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte, Bool.not_true,
      Bool.false_eq_true]
    exact .done _ (.inr ⟨rfl, ⟨hrsp, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, hm⟩⟩)
  · simp only [show (s.regs.rbx.toBitVec == BitVec.zero 64) = false from by simpa using hw,
      ↓reduceIte, Bool.not_false]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, hm⟩, rfl, hw⟩)

/-- `b` with `f` and `g` set to `0`. -/
abbrev clr (b : NautyF → Int) (f g : NautyF) : NautyF → Int := setF (setF b f 0) g 0

/-- From label 16: load `firsttc`, clear `allocM` and `tc0next`, then the `call` at 22 (`firsttc ≠ NULL`)
or the label 23. -/
theorem seg_16 (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A 23 ∧ At t ra (clr b .allocM .tc0next) W st.data) ∨
        (st.pc = A 23 + (-7722 : Int64) ∧ CallSt t ra (clr b .allocM .tc0next) W (A 23) st.data))
      ⟨s, A 16⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  have hF := nautyR.load hm .firsttc
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.firsttc)
    (b NautyF.firsttc))) = w
  have hF1 := nautyR.load hm .allocM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 19) + 197955).toBitVec = nautyR.addr .allocM by decide]
  have h1 := nautyR.store hm .allocM 0
  rw [show nautyR.width .allocM = 4 from rfl] at h1
  generalize Mem.storeInt s.dmem (nautyR.addr .allocM) 4 0 = dm1 at h1 ⊢
  have hF2 := nautyR.load h1 .tc0next
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 20) + 197952).toBitVec = nautyR.addr .tc0next by decide]
  have h2 := nautyR.store h1 .tc0next 0
  rw [show nautyR.width .tc0next = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nautyR.addr .tc0next) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 32 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 23).toBitVec.toInt)

theorem tgt23 : A 23 + (-7722 : Int64) = freeEntry := by decide

/-- From label 23: load `canoncode`, clear `firsttc` and `firsttcSz`, then the `call` at 29 (`canoncode ≠ NULL`)
or the label 30. -/
theorem seg_23 (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A 30 ∧ At t ra (clr b .firsttc .firsttcSz) W st.data) ∨
        (st.pc = A 30 + (-7761 : Int64) ∧ CallSt t ra (clr b .firsttc .firsttcSz) W (A 30) st.data))
      ⟨s, A 23⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  have hF := nautyR.load hm .canoncode
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.canoncode)
    (b NautyF.canoncode))) = w
  have hF1 := nautyR.load hm .firsttc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 26) + 197964).toBitVec = nautyR.addr .firsttc by decide]
  have h1 := nautyR.store hm .firsttc 0
  rw [show nautyR.width .firsttc = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nautyR.addr .firsttc) 8 0 = dm1 at h1 ⊢
  have hF2 := nautyR.load h1 .firsttcSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 27) + 197945).toBitVec = nautyR.addr .firsttcSz by decide]
  have h2 := nautyR.store h1 .firsttcSz 0
  rw [show nautyR.width .firsttcSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nautyR.addr .firsttcSz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 32 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 30).toBitVec.toInt)

theorem tgt30 : A 30 + (-7761 : Int64) = freeEntry := by decide

/-- From label 30: load `firstcode`, clear `canoncode` and `canoncodeSz`, then the `call` at 36 (`firstcode ≠ NULL`)
or the label 37. -/
theorem seg_30 (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A 37 ∧ At t ra (clr b .canoncode .canoncodeSz) W st.data) ∨
        (st.pc = A 37 + (-7800 : Int64) ∧ CallSt t ra (clr b .canoncode .canoncodeSz) W (A 37) st.data))
      ⟨s, A 30⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  have hF := nautyR.load hm .firstcode
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.firstcode)
    (b NautyF.firstcode))) = w
  have hF1 := nautyR.load hm .canoncode
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 33) + 197941).toBitVec = nautyR.addr .canoncode by decide]
  have h1 := nautyR.store hm .canoncode 0
  rw [show nautyR.width .canoncode = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nautyR.addr .canoncode) 8 0 = dm1 at h1 ⊢
  have hF2 := nautyR.load h1 .canoncodeSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 34) + 197922).toBitVec = nautyR.addr .canoncodeSz by decide]
  have h2 := nautyR.store h1 .canoncodeSz 0
  rw [show nautyR.width .canoncodeSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nautyR.addr .canoncodeSz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 32 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 37).toBitVec.toInt)

theorem tgt37 : A 37 + (-7800 : Int64) = freeEntry := by decide

/-- From label 37: load `workperm`, clear `firstcode` and `firstcodeSz`, then the `call` at 43 (`workperm ≠ NULL`)
or the label 44. -/
theorem seg_37 (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A 44 ∧ At t ra (clr b .firstcode .firstcodeSz) W st.data) ∨
        (st.pc = A 44 + (-7839 : Int64) ∧ CallSt t ra (clr b .firstcode .firstcodeSz) W (A 44) st.data))
      ⟨s, A 37⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  have hF := nautyR.load hm .workperm
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.workperm)
    (b NautyF.workperm))) = w
  have hF1 := nautyR.load hm .firstcode
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 40) + 197918).toBitVec = nautyR.addr .firstcode by decide]
  have h1 := nautyR.store hm .firstcode 0
  rw [show nautyR.width .firstcode = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nautyR.addr .firstcode) 8 0 = dm1 at h1 ⊢
  have hF2 := nautyR.load h1 .firstcodeSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 41) + 197899).toBitVec = nautyR.addr .firstcodeSz by decide]
  have h2 := nautyR.store h1 .firstcodeSz 0
  rw [show nautyR.width .firstcodeSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nautyR.addr .firstcodeSz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 32 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 44).toBitVec.toInt)

theorem tgt44 : A 44 + (-7839 : Int64) = freeEntry := by decide

/-- From label 44: load `canonlab`, clear `workperm` and `workpermSz`, then the `call` at 50 (`canonlab ≠ NULL`)
or the label 51. -/
theorem seg_44 (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A 51 ∧ At t ra (clr b .workperm .workpermSz) W st.data) ∨
        (st.pc = A 51 + (-7878 : Int64) ∧ CallSt t ra (clr b .workperm .workpermSz) W (A 51) st.data))
      ⟨s, A 44⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  have hF := nautyR.load hm .canonlab
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.canonlab)
    (b NautyF.canonlab))) = w
  have hF1 := nautyR.load hm .workperm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 47) + 197943).toBitVec = nautyR.addr .workperm by decide]
  have h1 := nautyR.store hm .workperm 0
  rw [show nautyR.width .workperm = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nautyR.addr .workperm) 8 0 = dm1 at h1 ⊢
  have hF2 := nautyR.load h1 .workpermSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 48) + 197924).toBitVec = nautyR.addr .workpermSz by decide]
  have h2 := nautyR.store h1 .workpermSz 0
  rw [show nautyR.width .workpermSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nautyR.addr .workpermSz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 32 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 51).toBitVec.toInt)

theorem tgt51 : A 51 + (-7878 : Int64) = freeEntry := by decide

/-- From label 51: load `firstlab`, clear `canonlab` and `canonlabSz`, then the `call` at 57 (`firstlab ≠ NULL`)
or the label 58. -/
theorem seg_51 (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A 58 ∧ At t ra (clr b .canonlab .canonlabSz) W st.data) ∨
        (st.pc = A 58 + (-7917 : Int64) ∧ CallSt t ra (clr b .canonlab .canonlabSz) W (A 58) st.data))
      ⟨s, A 51⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  have hF := nautyR.load hm .firstlab
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.firstlab)
    (b NautyF.firstlab))) = w
  have hF1 := nautyR.load hm .canonlab
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 54) + 197856).toBitVec = nautyR.addr .canonlab by decide]
  have h1 := nautyR.store hm .canonlab 0
  rw [show nautyR.width .canonlab = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nautyR.addr .canonlab) 8 0 = dm1 at h1 ⊢
  have hF2 := nautyR.load h1 .canonlabSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 55) + 197837).toBitVec = nautyR.addr .canonlabSz by decide]
  have h2 := nautyR.store h1 .canonlabSz 0
  rw [show nautyR.width .canonlabSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nautyR.addr .canonlabSz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 32 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 58).toBitVec.toInt)

theorem tgt58 : A 58 + (-7917 : Int64) = freeEntry := by decide

/-- From label 58: load `defltwork`, clear `firstlab` and `firstlabSz`, then the `call` at 64 (`defltwork ≠ NULL`)
or the label 65. -/
theorem seg_58 (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A 65 ∧ At t ra (clr b .firstlab .firstlabSz) W st.data) ∨
        (st.pc = A 65 + (-7956 : Int64) ∧ CallSt t ra (clr b .firstlab .firstlabSz) W (A 65) st.data))
      ⟨s, A 58⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  have hF := nautyR.load hm .defltwork
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.defltwork)
    (b NautyF.defltwork))) = w
  have hF1 := nautyR.load hm .firstlab
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 61) + 197833).toBitVec = nautyR.addr .firstlab by decide]
  have h1 := nautyR.store hm .firstlab 0
  rw [show nautyR.width .firstlab = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nautyR.addr .firstlab) 8 0 = dm1 at h1 ⊢
  have hF2 := nautyR.load h1 .firstlabSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 62) + 197814).toBitVec = nautyR.addr .firstlabSz by decide]
  have h2 := nautyR.store h1 .firstlabSz 0
  rw [show nautyR.width .firstlabSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nautyR.addr .firstlabSz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 32 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 65).toBitVec.toInt)

theorem tgt65 : A 65 + (-7956 : Int64) = freeEntry := by decide

/-- From label 65: load `fixedpts`, clear `defltwork` and `defltworkSz`, then the `call` at 71 (`fixedpts ≠ NULL`)
or the label 72. -/
theorem seg_65 (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A 72 ∧ At t ra (clr b .defltwork .defltworkSz) W st.data) ∨
        (st.pc = A 72 + (-7995 : Int64) ∧ CallSt t ra (clr b .defltwork .defltworkSz) W (A 72) st.data))
      ⟨s, A 65⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  have hF := nautyR.load hm .fixedpts
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.fixedpts)
    (b NautyF.fixedpts))) = w
  have hF1 := nautyR.load hm .defltwork
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 68) + 197842).toBitVec = nautyR.addr .defltwork by decide]
  have h1 := nautyR.store hm .defltwork 0
  rw [show nautyR.width .defltwork = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nautyR.addr .defltwork) 8 0 = dm1 at h1 ⊢
  have hF2 := nautyR.load h1 .defltworkSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 69) + 197823).toBitVec = nautyR.addr .defltworkSz by decide]
  have h2 := nautyR.store h1 .defltworkSz 0
  rw [show nautyR.width .defltworkSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nautyR.addr .defltworkSz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 32 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 72).toBitVec.toInt)

theorem tgt72 : A 72 + (-7995 : Int64) = freeEntry := by decide

/-- From label 72: load `active`, clear `fixedpts` and `fixedptsSz`, then the `call` at 78 (`active ≠ NULL`)
or the label 79. -/
theorem seg_72 (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A 79 ∧ At t ra (clr b .fixedpts .fixedptsSz) W st.data) ∨
        (st.pc = A 79 + (-8034 : Int64) ∧ CallSt t ra (clr b .fixedpts .fixedptsSz) W (A 79) st.data))
      ⟨s, A 72⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  have hF := nautyR.load hm .active
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.active)
    (b NautyF.active))) = w
  have hF1 := nautyR.load hm .fixedpts
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 75) + 197771).toBitVec = nautyR.addr .fixedpts by decide]
  have h1 := nautyR.store hm .fixedpts 0
  rw [show nautyR.width .fixedpts = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nautyR.addr .fixedpts) 8 0 = dm1 at h1 ⊢
  have hF2 := nautyR.load h1 .fixedptsSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 76) + 197752).toBitVec = nautyR.addr .fixedptsSz by decide]
  have h2 := nautyR.store h1 .fixedptsSz 0
  rw [show nautyR.width .fixedptsSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nautyR.addr .fixedptsSz) 8 0 = dm2 at h2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = w := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  by_cases hw : vt = 0#64
  · subst hw
    simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨hrsp, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, h2⟩⟩)
  · simp only [show (vt == BitVec.zero 64) = false from by simpa using hw, Bool.false_eq_true,
      ↓reduceIte]
    rw [fr_split] at h2
    obtain ⟨bs, hbs, hm1⟩ := Owned.elim h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hm1 ?_
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      bv_omega
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r
    have hr : r = t.regs.rsp.toBitVec - 32 := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
      bv_omega
    clear_value r; subst hr
    refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, ⟨hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, ?_⟩⟩)
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ ((A 79).toBitVec.toInt)

theorem tgt79 : A 79 + (-8034 : Int64) = freeEntry := by decide

/-- The statics after `nauty_freedyn`. -/
abbrev freed (b : NautyF → Int) : NautyF → Int :=
  clr (clr (clr (clr (clr (clr (clr (clr (clr (clr b .allocM .tc0next) .firsttc .firsttcSz)
    .canoncode .canoncodeSz) .firstcode .firstcodeSz) .workperm .workpermSz) .canonlab
    .canonlabSz) .firstlab .firstlabSz) .defltwork .defltworkSz) .fixedpts .fixedptsSz) .active
    .activeSz

/-- From label 79 to the return: clear `active` and `active_sz`, `add`, the two `pop`s, `ret`. -/
theorem segE (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 chunk024.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 32 (nautyR.At (clr b .active .activeSz) ⋆ W) ra t st.data)
      ⟨s, A 79⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm⟩ := ha
  have hF1 := nautyR.load hm .active
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 81) + 197643).toBitVec = nautyR.addr .active by decide]
  have h1 := nautyR.store hm .active 0
  rw [show nautyR.width .active = 8 from rfl] at h1
  generalize Mem.storeInt s.dmem (nautyR.addr .active) 8 0 = dm1 at h1 ⊢
  have hF2 := nautyR.load h1 .activeSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr,
    show ((A 82) + 197624).toBitVec = nautyR.addr .activeSz by decide]
  have h2 := nautyR.store h1 .activeSz 0
  rw [show nautyR.width .activeSz = 8 from rfl] at h2
  generalize Mem.storeInt dm1 (nautyR.addr .activeSz) 8 0 = dm2 at h2 ⊢
  have hx : dm2 =⋆ Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆ (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 16 (t.regs.rsp.toBitVec - 32) ⋆
        (nautyR.At (clr b .active .activeSz) ⋆ W)))) := by
    have e : (nautyR.At (clr b .active .activeSz) ⋆ Fr t ra W) = (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
        (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
          (Owned 16 (t.regs.rsp.toBitVec - 32) ⋆ (nautyR.At (clr b .active .activeSz) ⋆ W))))) := by
      unfold Fr; ac_rfl
    rw [← e]; exact h2
  have hy := hx
  rw [sep_comm_l] at hy
  have h3 := ret_mem h2
  sym =>
  kstep 1
  tactic =>
  rename_i vr _
  have hvr : vr = t.regs.rsp.toBitVec - 16 := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.shiftRight_zero, hrsp] <;> bv_omega
  clear_value vr; subst hvr
  sym =>
  kstep 1
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hy ?_
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ?_, hdf, ⟨rfl, rfl, hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩,
    Owned.intro h3 (Int.toBytes_length _ _)⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
    bv_omega

theorem tgtA : A 12 + (-7671 : Int64) = freeEntry := by decide
theorem tgtB : A 14 + (-7679 : Int64) = freeEntry := by decide

/-- One pass of the list walk, in the sparse program: back to the loop head with
`rbx = node->next ≠ NULL`, or out to label 16. -/
theorem iter (t : MachineData) (ra : Int64) (b : NautyF → Int) (M : Nat) (nd : TcNode)
    (rest : List TcNode) (X : Mem 64 → Prop) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (s : MachineData) (ha : At t ra b (TcChainAt M (nd :: rest) ⋆ X) s)
    (hrbx : s.regs.rbx.toBitVec = nd.1) :
    Eventually (step1 sparseProg.toExecutable)
      (fun st => (st.pc = A 7 ∧ At t ra b (TcChainAt M (nd :: rest) ⋆ X) st.data ∧
          st.data.regs.rbx.toBitVec = chainHead rest ∧ chainHead rest ≠ 0) ∨
        (st.pc = A 16 ∧ At t ra b (TcChainAt M (nd :: rest) ⋆ X) st.data))
      ⟨s, A 7⟩ := by
  refine eventually_trans _ _ _ _ (chunk024_eventually' (bodyA t ra b M nd rest X s ha hrbx)) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hc1, hb1, -⟩
  simp only at hpc1; subst hpc1; rw [tgtA]
  refine eventually_trans _ _ _ _ (call t ra b _ hal _ s1 hc1) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, ha2, hsv2⟩
  simp only at hpc2; subst hpc2
  refine eventually_trans _ _ _ _ (chunk024_eventually' (bodyB t ra b _ s2 ha2)) ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hc3, hb3⟩
  simp only at hpc3; subst hpc3; rw [tgtB]
  refine eventually_trans _ _ _ _ (call t ra b _ hal _ s3 hc3) ?_
  rintro ⟨s4, pc4⟩ ⟨hpc4, ha4, hsv4⟩
  simp only at hpc4; subst hpc4
  refine eventually_weaken _ _ _ _ ?_ (chunk024_eventually' (bodyC t ra b _ s4 ha4))
  have e : s4.regs.rbx = s1.regs.rbx := hsv4.1.trans (hb3.trans hsv2.1)
  rintro st (⟨hpc, ha5, hb5, hne⟩ | h)
  · refine .inl ⟨hpc, ha5, ?_, ?_⟩
    · rw [hb5, e, hb1]
    · rw [e, hb1] at hne; exact hne
  · exact .inr h

/-- The list walk from the loop head to label 16. -/
theorem loop (t : MachineData) (ra : Int64) (b : NautyF → Int) (M : Nat)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) :
    ∀ (rest : List TcNode) (nd : TcNode) (X : Mem 64 → Prop) (s : MachineData),
      At t ra b (TcChainAt M (nd :: rest) ⋆ X) s → s.regs.rbx.toBitVec = nd.1 →
      Eventually (step1 sparseProg.toExecutable)
        (fun st => st.pc = A 16 ∧ At t ra b (TcChainAt M (nd :: rest) ⋆ X) st.data)
        ⟨s, A 7⟩ := by
  intro rest
  induction rest with
  | nil =>
    intro nd X s ha hrbx
    refine eventually_weaken _ _ _ _ ?_ (iter t ra b M nd [] X hal s ha hrbx)
    rintro st (⟨-, -, -, hne⟩ | h)
    · exact absurd rfl hne
    · exact h
  | cons nd' rest' ih =>
    intro nd X s ha hrbx
    refine eventually_trans _ _ _ _ (iter t ra b M nd (nd' :: rest') X hal s ha hrbx) ?_
    rintro ⟨s', pc'⟩ (⟨hpc, ha', hb', -⟩ | ⟨hpc, ha'⟩) <;> simp only at hpc <;> subst hpc
    · have h := ih nd' _ s' (ha'.congr (chain_shift M nd (nd' :: rest') X)) hb'
      refine eventually_weaken _ _ _ _ ?_ h
      rintro st ⟨hpc, hst⟩
      exact ⟨hpc, hst.congr (chain_shift M nd (nd' :: rest') X).symm⟩
    · exact .done _ ⟨rfl, ha'⟩

/-- A `DYNFREE` segment ending at the label `q` or at a `call free` returning there, then `hk`. -/
theorem join {t : MachineData} {ra : Int64} {b : NautyF → Int} {W : Mem 64 → Prop}
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) {init : MachineState} {q : Nat} {d : Int64}
    {P : MachineState → Prop}
    (hseg : Eventually (step1 chunk024.toExecutable)
      (fun st => (st.pc = A q ∧ At t ra b W st.data) ∨
        (st.pc = A q + d ∧ CallSt t ra b W (A q) st.data)) init)
    (htgt : A q + d = freeEntry)
    (hk : ∀ s, At t ra b W s → Eventually (step1 sparseProg.toExecutable) P ⟨s, A q⟩) :
    Eventually (step1 sparseProg.toExecutable) P init := by
  refine eventually_trans _ _ _ _ (chunk024_eventually' hseg) ?_
  rintro ⟨s, pc⟩ (⟨hpc, ha⟩ | ⟨hpc, hc⟩) <;> simp only at hpc <;> subst hpc
  · exact hk s ha
  · rw [htgt]
    refine eventually_trans _ _ _ _ (call t ra b W hal (A q) s hc) ?_
    rintro ⟨s', pc'⟩ ⟨hpc', ha', -⟩
    simp only at hpc'; subst hpc'
    exact hk s' ha'

theorem entry : A 0 = sparseProg.toExecutable.addrOf 2932 := chunk024_addrOf' 0 (by decide)

/-- From label 16 (the list walked) to the return. -/
theorem tail (t : MachineData) (ra : Int64) (b : NautyF → Int) (W : Mem 64 → Prop)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (s : MachineData) (ha : At t ra b W s) :
    Eventually (step1 sparseProg.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 32 (nautyR.At (freed b) ⋆ W) ra t st.data) ⟨s, A 16⟩ := by
  refine join hal (seg_16 t ra b W s ha) tgt23 fun s1 h1 => ?_
  refine join hal (seg_23 t ra _ W s1 h1) tgt30 fun s2 h2 => ?_
  refine join hal (seg_30 t ra _ W s2 h2) tgt37 fun s3 h3 => ?_
  refine join hal (seg_37 t ra _ W s3 h3) tgt44 fun s4 h4 => ?_
  refine join hal (seg_44 t ra _ W s4 h4) tgt51 fun s5 h5 => ?_
  refine join hal (seg_51 t ra _ W s5 h5) tgt58 fun s6 h6 => ?_
  refine join hal (seg_58 t ra _ W s6 h6) tgt65 fun s7 h7 => ?_
  refine join hal (seg_65 t ra _ W s7 h7) tgt72 fun s8 h8 => ?_
  refine join hal (seg_72 t ra _ W s8 h8) tgt79 fun s9 h9 => ?_
  exact chunk024_eventually' (segE t ra _ W s9 h9)

end

/-- `nauty_freedyn`'s entry in the sparse image (chunk 24, `0x403c40`). -/
noncomputable def sparseNautyFreedyn : Int64 := sparseProg.toExecutable.addrOf 2932

/-- **`nauty_freedyn()` in the sparse image**: with `tcnode0.next` the head of the target-cell
list `chain`, it walks the list (freeing nothing: `free` is `ret`), and resets `alloc_m`,
`tcnode0.next` and the nine `DYNALLOC` pairs to `0` (`freed b`); the list's memory is unchanged. -/
theorem sparse_nauty_freedyn_spec (b : NautyF → Int) (M : Nat) (chain : List TcNode)
    (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseNautyFreedyn ra
      (fun _ t => SysV.Call 32 (nautyR.At b ⋆ (TcChainAt M chain ⋆ R)) ra t ∧
        b .tc0next = ptr (chainHead chain))
      (fun os t os' s => os' = os ∧
        SysV.Ret 32 (nautyR.At (freed b) ⋆ (TcChainAt M chain ⋆ R)) ra t s) := by
  refine ProcSpec.of_step1 fun t ⟨hcall, hhd⟩ => ?_
  have hal := hcall.1
  rw [sparseImage_exe, sparseNautyFreedyn, ← entry]
  refine eventually_trans _ _ _ _ (chunk024_eventually' (pro t ra b M chain R hcall hhd)) ?_
  rintro ⟨s, pc⟩ (⟨hpc, ha⟩ | ⟨hpc, ha, nd, rest, rfl, hrbx⟩) <;> simp only at hpc <;> subst hpc
  · exact tail t ra b _ hal s ha
  · refine eventually_trans _ _ _ _ (loop t ra b M hal rest nd R s ha hrbx) ?_
    rintro ⟨s', pc'⟩ ⟨hpc', ha'⟩
    simp only at hpc'; subst hpc'
    exact tail t ra b _ hal s' ha'

end NautyFreedyn

end Track4.Sp.Fn
