import Track4.Fn.Refine1.PlaceScan

/-!
# A new group's start in `active` (`L408be1`, indices 248–256)

Unless the group starts at `cell1`: `active |= bit[c1]` (a `bit[]` load from `.rodata`, in
`or_spec`), `*active` stored, `hint = c1` for a singleton, `++*numcells`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

theorem bitA {v : Nat} (hv : v < 64) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 v).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4250528) = cellAddr 8 bitTbl v := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4250528 = 4250528 from by decide]
  have e : ((v : Int) * ((8 : Nat) : Int)) = ((8 * v : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
    show BitVec.ofInt 64 (4250528 : Int) = 4250528#64 from rfl]
  bv_omega

section Bit
variable [WellFormedLayout refine1Prog]
use_load_rom

/-- `L408be1+6` (indices 251–252): `r9 = (int64) c1`, `rsi |= bit[c1]` from `.rodata`. -/
theorem or_spec (E : Env n) (hok : E.Ok) (v : Nat) (hv : v < n) {P : MachineState → Prop}
    (s : MachineData) (hbase : Base E s)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hk : ∀ (r9 rsi : UInt64) (st : StatusFlags), rsi.toBitVec = s.regs.rsi.toBitVec ||| bitAt v →
      Eventually (step1 refine1Prog.toExecutable) P
        ⟨{ s with regs := { s.regs with r9 := r9, rsi := rsi }, status := st },
          refine1Prog.toExecutable.addrOf 253⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 251⟩ := by
  have hn64 := hok.n64
  sym =>
  kstep 2
  case h_none => tactic =>
    knorm
    rw [hrax, signExtend_ofNat32' (by omega), bitA (by omega)]
    exact loadInt_none (by decide) (hbase.rom.2 (8 * v) (by omega))
  case h_rom => tactic =>
    knorm
    rw [hrax, signExtend_ofNat32' (by omega), bitA (by omega), hbase.rom.1]
    exact hok.rom v (by omega)
  kstep 0
  tactic =>
  rename_i va _
  refine hk _ ⟨va⟩ _ ?_
  simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, u64_ofNat, bitsU, BitVec.ofInt_natCast]

end Bit

theorem ofN32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    decide (BitVec.ofNat 32 a = BitVec.ofNat 32 b) = decide (a = b) := by
  simp only [decide_eq_decide]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · intro h; rw [h]

/-- `L408be1` (index 248), in the group of `bmin + j`: `longcode`, `maxpos`, `bucket` done. -/
structure G248 (C : PC n) (j : Nat) (x : Int) (w : BitVec 64) (bk : Nat → Int)
    (s : MachineData) : Prop where
  base : Base C.E s
  mem : MemAt C.E (setF C.b0 .maxpos x) (Bd C.E (arrInt C.st.lab) (arrInt (C.sa j).2.2.ptn)
    (C.sa j).2.2.numcells w C.cnt bk C.WP0) s
  maxpos : BitVec.ofInt 32 x = BitVec.ofNat 32 (C.sa (j + 1)).2.2.maxpos
  act : SetRep (fun _ => w) 1 (C.sa j).2.2.active
  rsi : s.regs.rsi.toBitVec = w
  bk : ∀ v, C.A ≤ v → v ≤ C.B → bk v = C.bkJ (j + 1) v
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (C.A + j)
  rax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.sa j).1
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (Hex.GraphIso.Nauty.multOf C.cs (C.A + j))
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.sa (j + 1)).1
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (C.sa (j + 1)).2.2.longcode
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofInt 32 (C.sa (j + 1)).2.1
  r10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.sa j).2.2.hint
  r12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c1
  r11 : s.regs.r11.toBitVec = C.E.pnc
  r15 : s.regs.r15.toBitVec = C.E.pact
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2
  rbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 C.B
  r14 : s.regs.r14.toBitVec = C.E.bkp
  pos : 0 < Hex.GraphIso.Nauty.multOf C.cs (C.A + j)

section Blocks
variable [WellFormedLayout refine1Prog]

theorem act_spec (C : PC n) (hC : C.Ok) (j : Nat) (hj : C.A + j ≤ C.B)
    (hk : ∀ x w bk s, G257 C j x w bk s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 257⟩)
    (x : Int) (w : BitVec 64) (bk : Nat → Int) (s : MachineData) (h : G248 C j x w bk s) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 248⟩ := by
  have hrsp := h.base.rsp
  have hB := B_le C hC
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hsp := sa_pos C j h.pos
  have hc0 := sa_c1 C j
  have hbl := below_le C.cs (C.A + j)
  have hl := cs_len C
  have hc12 := hC.cok.c12
  have hW := windowStep_eq C.E.level C.c1 C.c2 (C.A + j) (C.sa j).1
    (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) (C.sa j).2.1 (C.sa j).2.2
  have hWa : (C.sa (j + 1)).2.2.active = (if ((C.sa j).1 != C.c1) = true then
      (C.sa j).2.2.active.insert (C.sa j).1 else (C.sa j).2.2.active) := by
    rw [hsp]; exact hW.2.2.2.1
  have hWn : (C.sa (j + 1)).2.2.numcells = (if ((C.sa j).1 != C.c1) = true then
      (C.sa j).2.2.numcells + 1 else (C.sa j).2.2.numcells) := by
    rw [hsp]; exact hW.2.2.2.2.1
  have hWh : (C.sa (j + 1)).2.2.hint = (if ((C.sa j).1 != C.c1) = true ∧
      (Hex.GraphIso.Nauty.multOf C.cs (C.A + j) == 1) = true then (C.sa j).1
      else (C.sa j).2.2.hint) := by
    rw [hsp]; exact hW.2.2.2.2.2.1
  clear hW
  have hcc : (C.sa j).1 ≤ C.c2 := by
    rw [hc0]; have := below_succ C.cs (C.A + j); have := below_le C.cs (C.A + j + 1)
    have := h.pos; omega
  have hcn : (C.sa j).1 < n := by omega
  have hi32 : (C.sa j).1 < 2 ^ 32 := by omega
  have hc32 : C.c1 < 2 ^ 32 := by omega
  have hm32 : Hex.GraphIso.Nauty.multOf C.cs (C.A + j) < 2 ^ 32 := by
    have := multOf_le C.cs (C.A + j); omega
  have hnc : (C.sa j).2.2.numcells + 1 < 2 ^ 31 := by
    have := (sa_sb C hC j).nc; have := hC.cok.inv.ncSmall; omega
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 C.c1 - BitVec.ofNat 32 (C.sa j).1 := by
    knorm; rw [h.r12, h.rax]
  clear_value v; subst hv
  simp only [cond_z32, ofN32_inj hc32 hi32]
  by_cases he : C.c1 = (C.sa j).1
  · simp only [decide_eq_true he, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hne : ((C.sa j).1 != C.c1) = false := by rw [← he]; exact bne_self_eq_false C.c1
    rw [hne] at hWa hWn hWh
    simp only [Bool.false_eq_true, ↓reduceIte, false_and] at hWa hWn hWh
    exact hk x w bk _ ⟨⟨h.base.rsp, h.base.df, h.base.rom⟩, by rw [hWn]; exact h.mem, h.maxpos,
      by rw [hWa]; exact h.act, h.rsi, h.bk, h.rcx, h.rax, h.r8, h.rdi, h.rbx, by rw [hWh]; exact h.r10,
      h.r12, h.r11, h.r15, h.r13, h.rbp, h.r14, h.pos⟩
  · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine or_spec C.E hC.eok (C.sa j).1 hcn _ ⟨h.base.rsp, h.base.df, h.base.rom⟩ h.rax ?_
    intro r9 rsi st hrsi
    have hA := (memAt_focus C.E (bd_act C.E _ _ _ _ _ _ _)).1 h.mem
    sym =>
    kstep 2
    case h_mem => tactic =>
      refine sep_at_eq hA ?_
      kaddr
      exact h.r15.symm
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hd1 : Mem.storeInt s.dmem _ 8 _ = dm1
    have hm1 : dm1 =⋆ cell 8 C.E.pact (w ||| bitAt (C.sa j).1).toInt ⋆
        ((frameR C.E.a).At (setF C.b0 .maxpos x) ⋆ (Above C.E ⋆ BdW C.E (arrInt C.st.lab)
          (arrInt (C.sa j).2.2.ptn) ((C.sa j).2.2.numcells : Int) C.cnt bk C.WP0)) := by
      rw [← hd1]
      refine cell_store' hA ?_ rfl ?_
      · kaddr; exact h.r15
      · rw [hrsi, h.rsi]
    have hm2 : dm1 =⋆ (frameR C.E.a).At (setF C.b0 .maxpos x) ⋆ (Above C.E ⋆ Bd C.E (arrInt C.st.lab)
        (arrInt (C.sa j).2.2.ptn) ((C.sa j).2.2.numcells : Int) (w ||| bitAt (C.sa j).1) C.cnt bk
        C.WP0) := (memAt_focus' C.E (bd_act C.E _ _ _ _ _ _ _)).2 hm1
    have hm1' := (memAt_focus' C.E (bd_nc C.E _ _ _ _ _ _ _)).1 hm2
    sym =>
    kstep 2
    case h_mem => tactic =>
      refine sep_at_eq hm1' ?_
      kaddr
      exact h.r11.symm
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    case h_mem => tactic =>
      refine sep_at_eq hm1' ?_
      kaddr
      exact h.r11.symm
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i vh va _
    have hva : va = BitVec.ofNat 32 ((C.sa j).2.2.numcells + 1) := by
      knorm
      rw [BitVec.ofInt_natCast, BitVec.ofNat_add, BitVec.add_comm]
    have hvh : vh = BitVec.ofNat 32 (if Hex.GraphIso.Nauty.multOf C.cs (C.A + j) = 1 then (C.sa j).1
        else (C.sa j).2.2.hint) := by
      knorm
      rw [h.rdx, h.rax, h.r10, show (1#32) = BitVec.ofNat 32 1 from rfl, cond_z32,
        ofN32_inj hm32 (by decide)]
      by_cases hm1 : Hex.GraphIso.Nauty.multOf C.cs (C.A + j) = 1 <;> simp [hm1]
    clear_value va vh; subst hva hvh
    have hne : ((C.sa j).1 != C.c1) = true := bne_iff_ne.mpr (Ne.symm he)
    have hnc' : (C.sa (j + 1)).2.2.numcells = (C.sa j).2.2.numcells + 1 := by
      rw [hWn, if_pos hne]
    refine hk x (w ||| bitAt (C.sa j).1) bk _ ⟨⟨hrsp, h.base.df, h.base.rom.1, ?_⟩,
      (memAt_focus C.E (bd_nc C.E _ _ _ _ _ _ _)).2 (cell_store' hm1' ?_ rfl ?_), h.maxpos, ?_,
      by rw [hrsi, h.rsi], h.bk, h.rcx, h.rax, h.r8, h.rdi, h.rbx, ?_, h.r12, h.r11, h.r15, h.r13,
      h.rbp, h.r14, h.pos⟩
    · refine cell_absent' ?_ hm1' ?_ rfl _
      · rw [← hd1]; exact cell_absent' h.base.rom.2 hA (by kaddr; exact h.r15) rfl _
      · kaddr; exact h.r11
    · kaddr; exact h.r11
    · rw [hnc', toInt_ofNat32 hnc]
    · rw [hWa, if_pos hne]; exact setRep_or h.act hcn
    · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 _)) = _
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, hWh]
      by_cases hm1 : Hex.GraphIso.Nauty.multOf C.cs (C.A + j) = 1 <;> simp [hm1, hne]

end Blocks

end Track4.Fn.Refine1.Place
