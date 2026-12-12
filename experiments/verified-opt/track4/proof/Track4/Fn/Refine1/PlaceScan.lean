import Track4.Fn.Refine1.PlaceBase

/-!
# The window scan

`L408bb0` (indices 234–268): for `i` from `bmin` to `bmax`, a nonempty `bucket[i]` (the
multiplicity `m` of the count `i`) is a group `[c1, c1 + m)`: `longcode = MASH(longcode, i + c1)`,
`bucket[i] = c1`, the largest group's start in the slot `maxpos`, the group start added to
`active` (and `*numcells` incremented, `hint` set for a singleton) unless it is `cell1`, and the
group end marked in `ptn`. This is HexGraphIso's `windowScan` (`scanAt`). Indices 269–270 store
`longcode` and `hint` back.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

namespace PC
variable (C : PC n)

/-- The scan after `j` values. -/
def sa (j : Nat) : Nat × Int × RefineSt n :=
  scanAt C.E.level C.c1 C.c2 C.cs C.st C.A j

/-- `bucket` after `j` values: group starts below `bmin + j`, multiplicities from there. -/
def bkJ (j v : Nat) : Int :=
  if v < C.A + j then
    (if Hex.GraphIso.Nauty.multOf C.cs v = 0 then 0 else ((C.c1 + below C.cs v : Nat) : Int))
  else Hex.GraphIso.Nauty.multOf C.cs v

/-- `workperm`'s block. -/
abbrev WP0 : Mem 64 → Prop := DynBlock 4 (C.E.nb .workpermSz) (C.E.nb .workperm)

/-- The scan's result. -/
abbrev WS : RefineSt n := (C.sa (C.B + 1 - C.A)).2.2

end PC

/-- The loop head `L408bb0` after `j` values, with `rcx = i`. -/
structure SInv (C : PC n) (j i : Nat) (x : Int) (w : BitVec 64) (bk : Nat → Int)
    (s : MachineData) : Prop where
  base : Base C.E s
  mem : MemAt C.E (setF C.b0 .maxpos x) (Bd C.E (arrInt C.st.lab) (arrInt (C.sa j).2.2.ptn)
    (C.sa j).2.2.numcells w C.cnt bk C.WP0) s
  maxpos : BitVec.ofInt 32 x = BitVec.ofNat 32 (C.sa j).2.2.maxpos
  act : SetRep (fun _ => w) 1 (C.sa j).2.2.active
  rsi : s.regs.rsi.toBitVec = w
  bk : ∀ v, C.A ≤ v → v ≤ C.B → bk v = C.bkJ j v
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i
  rax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.sa j).1
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (C.sa j).2.2.longcode
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofInt 32 (C.sa j).2.1
  r10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.sa j).2.2.hint
  r12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c1
  r11 : s.regs.r11.toBitVec = C.E.pnc
  r15 : s.regs.r15.toBitVec = C.E.pact
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2
  rbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 C.B
  r14 : s.regs.r14.toBitVec = C.E.bkp

/-- After the scan (`L408c2b`, index 271), with the frame `b`. -/
structure SDone (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (bk : Nat → Int)
    (s : MachineData) : Prop where
  hW : W = C.WS
  base : Base C.E s
  mem : MemAt C.E b (Bd C.E (arrInt C.st.lab) (arrInt W.ptn) W.numcells w C.cnt bk C.WP0) s
  hb : ∀ f, f ≠ .code → f ≠ .hint → f ≠ .maxpos → b f = C.b0 f
  scal : Scal b W
  act : SetRep (fun _ => w) 1 W.active
  rsi : s.regs.rsi.toBitVec = w
  bk : ∀ v, C.A ≤ v → v ≤ C.B →
    bk v = if Hex.GraphIso.Nauty.multOf C.cs v = 0 then 0 else ((C.c1 + below C.cs v : Nat) : Int)
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2
  r14 : s.regs.r14.toBitVec = C.E.bkp

/-- `L408bff` (index 257), in the group of the value `bmin + j`: everything of `windowStep` done
but the end mark in `ptn`; `eax = c1`, `r8d = c2`. -/
structure G257 (C : PC n) (j : Nat) (x : Int) (w : BitVec 64) (bk : Nat → Int)
    (s : MachineData) : Prop where
  base : Base C.E s
  mem : MemAt C.E (setF C.b0 .maxpos x) (Bd C.E (arrInt C.st.lab) (arrInt (C.sa j).2.2.ptn)
    (C.sa (j + 1)).2.2.numcells w C.cnt bk C.WP0) s
  maxpos : BitVec.ofInt 32 x = BitVec.ofNat 32 (C.sa (j + 1)).2.2.maxpos
  act : SetRep (fun _ => w) 1 (C.sa (j + 1)).2.2.active
  rsi : s.regs.rsi.toBitVec = w
  bk : ∀ v, C.A ≤ v → v ≤ C.B → bk v = C.bkJ (j + 1) v
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (C.A + j)
  rax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.sa j).1
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.sa (j + 1)).1
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (C.sa (j + 1)).2.2.longcode
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofInt 32 (C.sa (j + 1)).2.1
  r10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.sa (j + 1)).2.2.hint
  r12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c1
  r11 : s.regs.r11.toBitVec = C.E.pnc
  r15 : s.regs.r15.toBitVec = C.E.pact
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2
  rbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 C.B
  r14 : s.regs.r14.toBitVec = C.E.bkp
  pos : 0 < Hex.GraphIso.Nauty.multOf C.cs (C.A + j)

theorem sa_pos (C : PC n) (j : Nat) (hm : 0 < Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) :
    C.sa (j + 1) = ((C.sa j).1 + Hex.GraphIso.Nauty.multOf C.cs (C.A + j),
      (if Int.ofNat (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) > (C.sa j).2.1 then
        Int.ofNat (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) else (C.sa j).2.1),
      Hex.GraphIso.Nauty.windowStep C.E.level C.c1 C.c2 (C.A + j) (C.sa j).1
        ((C.sa j).1 + Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) (C.sa j).2.1 (C.sa j).2.2) := by
  simp only [PC.sa]; rw [scanAt_succ, grp, if_pos hm]; rfl

theorem sa_zero (C : PC n) (j : Nat) (hm : Hex.GraphIso.Nauty.multOf C.cs (C.A + j) = 0) :
    C.sa (j + 1) = C.sa j := by
  simp only [PC.sa]; rw [scanAt_succ, grp, if_neg (by omega)]

theorem cs_mem_A (C : PC n) : ∀ c ∈ C.cs, C.A ≤ c := fun _ hc => cmin_le hc

theorem sa_c1 (C : PC n) (j : Nat) : (C.sa j).1 = C.c1 + below C.cs (C.A + j) :=
  scanAt_c1 _ _ _ _ _ (cs_mem_A C) j

theorem sa_sb (C : PC n) (hC : C.Ok) (j : Nat) :
    SB C.c1 C.cs C.st (C.sa j).2.2 (C.sa j).1 (C.sa j).2.1 :=
  scanAt_sb _ _ _ _ _ hC.cok.c2n (cs_mem_A C) (cs_length _ _ _ _ _) hC.cok.inv.code
    hC.cok.inv.maxpos j

theorem cs_len (C : PC n) : C.cs.length = C.c2 + 1 - C.c1 := cs_length _ _ _ _ _

theorem addr_m4 (p : BitVec 64) (c : Nat) (hc : 0 < c) (hc' : c < 2 ^ 60) :
    cellAddr 4 p (c - 1) =
      p + BitVec.ofNat 64 c * BitVec.ofInt 64 ((4 : Nat) : Int) + BitVec.ofInt 64 (-4 : BitVec 64).toInt := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [BitVec.ofInt_toInt, cellAddr, Nat.add_sub_cancel]
  have h4 : BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 := rfl
  rw [h4]
  bv_omega

section Blocks
variable [WellFormedLayout refine1Prog]

/-- `L408bff` (index 257): `eax = c2`; mark the group end in `ptn` unless it is past `cell2`. -/
theorem ptn_spec (C : PC n) (hC : C.Ok) (j : Nat) (hj : C.A + j ≤ C.B)
    (hk : ∀ x w bk s, SInv C (j + 1) (C.A + j) x w bk s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 265⟩)
    (x : Int) (w : BitVec 64) (bk : Nat → Int) (s : MachineData) (h : G257 C j x w bk s) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 257⟩ := by
  have hrsp := h.base.rsp
  have hB := B_le C hC
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hsp := sa_pos C j h.pos
  have e1 : (C.sa (j + 1)).1 = (C.sa j).1 + Hex.GraphIso.Nauty.multOf C.cs (C.A + j) := by
    rw [hsp]
  have hpos : 0 < (C.sa (j + 1)).1 := by have := h.pos; omega
  have hc1 := sa_c1 C (j + 1)
  have hbl := below_le C.cs (C.A + (j + 1))
  have hl := cs_len C
  have hc12 := hC.cok.c12
  have hWp : (C.sa (j + 1)).2.2.ptn = (if (C.sa (j + 1)).1 ≤ C.c2 then
      (C.sa j).2.2.ptn.set! ((C.sa (j + 1)).1 - 1) C.E.level else (C.sa j).2.2.ptn) := by
    rw [hsp]
    exact (windowStep_eq C.E.level C.c1 C.c2 (C.A + j) (C.sa j).1
      (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) (C.sa j).2.1 (C.sa j).2.2).2.2.2.2.2.2
  have hc2' : (C.sa (j + 1)).1 ≤ C.c2 + 1 := by rw [hc1]; omega
  have hi31 : (C.sa (j + 1)).1 < 2 ^ 31 := by omega
  have hc31 : C.c2 < 2 ^ 31 := by omega
  sym =>
  kstep 3
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (C.sa (j + 1)).1 - BitVec.ofNat 32 C.c2 := by
    knorm; rw [h.r8, h.r13]
  clear_value v; subst hv
  have hc := cond_g32 (BitVec.ofNat 32 (C.sa (j + 1)).1) (BitVec.ofNat 32 C.c2)
  have e2 : decide ((BitVec.ofNat 32 C.c2).toInt < (BitVec.ofNat 32 (C.sa (j + 1)).1).toInt) =
      decide (C.c2 < (C.sa (j + 1)).1) := by
    rw [toInt_ofNat32 hc31, toInt_ofNat32 hi31]; exact decide_eq_decide.mpr Int.ofNat_lt
  rw [e2] at hc
  simp only [u64_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, h.r8, h.r13, hc]
  by_cases hlt : C.c2 < (C.sa (j + 1)).1
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hp : (C.sa (j + 1)).2.2.ptn = (C.sa j).2.2.ptn := by rw [hWp, if_neg (by omega)]
    refine hk x w bk _ ⟨⟨h.base.rsp, h.base.df, h.base.rom⟩, by rw [hp]; exact h.mem, h.maxpos,
      h.act, h.rsi, h.bk, h.rcx, ?_, h.rdi, h.rbx, h.r10, h.r12, h.r11, h.r15, h.r13, h.rbp, h.r14⟩
    show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 _)) = _
    rw [sw_up 64 (by omega) (by decide), sw_ofNat _ (by decide)]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle : (C.sa (j + 1)).1 ≤ C.c2 := Nat.le_of_not_lt hlt
    have hi : (C.sa (j + 1)).1 - 1 < n := by omega
    have hps : (C.sa j).2.2.ptn.size = n := by
      rw [(sa_sb C hC j).psize]; exact hC.cok.inv.ok.ptnSize
    have hP := (memAt_focus C.E (bd_ptn C.E _ _ _ _ _ _ _)).1 h.mem
    obtain ⟨F, hF⟩ := CellsAt.load hP hi
    have hp : (C.sa (j + 1)).2.2.ptn = (C.sa j).2.2.ptn.set! ((C.sa (j + 1)).1 - 1) C.E.level := by
      rw [hWp, if_pos hle]
    have hlv := hC.eok.levlt
    sym =>
    kstep 2
    case h_mem => tactic =>
      refine sep_at_eq (frame_load h.mem .ptn) ?_
      simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq (frame_load h.mem .level) ?_
      simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF ?_
      kaddr
      simp only [FrameF.width, ofInt_ofBytes_toBytes 64 8 rfl,
        setF_ne _ _ (show FrameF.ptn ≠ FrameF.maxpos by decide), hC.slots.ptn, u64_ofNat, h.r8,
        signExtend_ofNat32' hi31]
      exact addr_m4 _ _ hpos (by omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    refine hk x w bk _ ⟨⟨hrsp, h.base.df, h.base.rom.1, cells_absent' h.base.rom.2 hP hi ?_ rfl _⟩,
      (memAt_focus C.E (bd_ptn C.E _ _ _ _ _ _ _)).2 ?_, h.maxpos, h.act, h.rsi, h.bk, h.rcx, ?_,
      h.rdi, h.rbx, h.r10, h.r12, h.r11, h.r15, h.r13, h.rbp, h.r14⟩
    · kaddr
      simp only [FrameF.width, ofInt_ofBytes_toBytes 64 8 rfl,
        setF_ne _ _ (show FrameF.ptn ≠ FrameF.maxpos by decide), hC.slots.ptn, u64_ofNat, h.r8,
        signExtend_ofNat32' hi31]
      exact (addr_m4 _ _ hpos (by omega)).symm
    · rw [hp, arrInt_set _ _ (by omega)]
      refine cells_store' hP hi ?_ rfl ?_
      · kaddr
        simp only [FrameF.width, ofInt_ofBytes_toBytes 64 8 rfl,
          setF_ne _ _ (show FrameF.ptn ≠ FrameF.maxpos by decide), hC.slots.ptn, u64_ofNat, h.r8,
          signExtend_ofNat32' hi31]
        exact (addr_m4 _ _ hpos (by omega)).symm
      · knorm
        simp only [setF_ne _ _ (show FrameF.level ≠ FrameF.maxpos by decide), hC.level]
        rw [sw_up 64 (by omega) (by decide), sw_ofNat _ (by decide), toInt_ofNat32 hlv]
    · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 _)) = _
      rw [sw_up 64 (by omega) (by decide), sw_ofNat _ (by decide)]

/-- `L408c19` (index 265): `++i`, then the next value or the end of the scan. -/
theorem ctl_spec (C : PC n) (hC : C.Ok) (j : Nat) (hj : C.A + j ≤ C.B)
    (ih : C.A + j + 1 ≤ C.B → ∀ x w bk s, SInv C (j + 1) (C.A + j + 1) x w bk s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 234⟩)
    (hK : ∀ W b w bk s, SDone C W b w bk s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 271⟩)
    (x : Int) (w : BitVec 64) (bk : Nat → Int) (s : MachineData)
    (h : SInv C (j + 1) (C.A + j) x w bk s) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 265⟩ := by
  have hrsp := h.base.rsp
  have hB := B_le C hC
  have hn64 := hC.eok.n64
  sym =>
  kstep 3
  tactic =>
  rename_i r _ v _
  have hr : r = BitVec.ofNat 64 (C.A + j + 1) := by
    knorm; rw [h.rcx, one_add_ofNat64]
  clear_value r; subst hr
  have hv : v = BitVec.ofNat 32 C.B - BitVec.ofNat 32 (C.A + j + 1) := by
    knorm; rw [h.rbp, sw_ofNat _ (by decide)]
  clear_value v; subst hv
  have hc := cond_ge32 (BitVec.ofNat 32 C.B) (BitVec.ofNat 32 (C.A + j + 1))
  have e2 : decide ((BitVec.ofNat 32 (C.A + j + 1)).toInt ≤ (BitVec.ofNat 32 C.B).toInt) =
      decide (C.A + j + 1 ≤ C.B) := by
    rw [toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]; simp only [decide_eq_decide]; omega
  rw [e2] at hc
  simp only [u64_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, h.rbp, sw_ofNat _ (by decide : 32 ≤ 64), hc]
  by_cases hlt : C.A + j + 1 ≤ C.B
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ih hlt x w bk _ ⟨⟨h.base.rsp, h.base.df, h.base.rom⟩, h.mem, h.maxpos, h.act, h.rsi, h.bk, rfl, h.rax, h.rdi, h.rbx,
      h.r10, h.r12, h.r11, h.r15, h.r13, h.rbp, h.r14⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq (frame_load h.mem .code) ?_
      simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq (frame_load (frame_store' h.mem .code ?_ rfl _) .hint) ?_ <;>
      · simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hj1 : C.B + 1 - C.A = j + 1 := by omega
    refine hK _ _ w bk _ ⟨by rw [PC.WS, hj1], ⟨hrsp, h.base.df, h.base.rom.1,
      absent_frame (absent_frame h.base.rom.2 h.mem .code ?_ rfl _)
        (frame_store' h.mem .code ?_ rfl _) .hint ?_ rfl _⟩,
      frame_store' (frame_store' h.mem .code ?_ rfl _) .hint ?_ rfl _, ?_, ⟨?_, ?_, ?_⟩, h.act,
      h.rsi, ?_, h.r13, h.r14⟩
    iterate 5 (· simp only [FrameF.off]; kaddr; rw [hrsp]; rfl)
    · intro f h1 h2 h3
      rw [setF_ne _ _ h2, setF_ne _ _ h1, setF_ne _ _ h3]
    · simp only [setF_ne _ _ (show FrameF.code ≠ FrameF.hint by decide), setF_self, u64_ofNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt]
      exact h.rdi
    · simp only [setF_self, u64_ofNat, BitVec.ofInt_toInt]
      exact h.r10
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self]
      exact h.maxpos
    · intro v hv1 hv2
      rw [h.bk v hv1 hv2, PC.bkJ, if_pos (by omega)]

end Blocks

end Track4.Fn.Refine1.Place
