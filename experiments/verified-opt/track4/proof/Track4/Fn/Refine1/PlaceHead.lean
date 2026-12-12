import Track4.Fn.Refine1.PlaceAct

/-!
# The scan's loop head (`L408bb0`, indices 234–247)

`edx = bucket[i]`; an empty bucket goes on to `L408c19`. Otherwise `longcode = MASH(longcode,
c1 + i)`, `bucket[i] = c1`, `r8d = c1 + m`, and a larger group's start in the slot `maxpos`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

theorem sibA (base : BitVec 64) (L k : Nat) :
    base + BitVec.ofNat 64 L * BitVec.ofInt 64 (k : Int) = cellAddr k base L := by
  rw [BitVec.ofInt_natCast, ← BitVec.ofNat_mul, cellAddr, Nat.mul_comm]

theorem bkJ_self (C : PC n) (j : Nat) : C.bkJ j (C.A + j) = Hex.GraphIso.Nauty.multOf C.cs (C.A + j) := by
  rw [PC.bkJ, if_neg (by omega)]

theorem z_ofNat32 {m : Nat} (hm : m < 2 ^ 32) :
    (BitVec.ofNat 32 m == BitVec.zero 32) = decide (m = 0) := by
  have := ofN32_inj hm (show 0 < 2 ^ 32 by decide)
  simp only [BitVec.zero] at *
  rw [← this]; rfl

theorem bkJ_zero (C : PC n) (j : Nat) (hm0 : Hex.GraphIso.Nauty.multOf C.cs (C.A + j) = 0) :
    C.bkJ (j + 1) = C.bkJ j := by
  funext v
  unfold PC.bkJ
  by_cases h1 : v < C.A + j
  · rw [if_pos (by omega), if_pos h1]
  · by_cases h2 : v = C.A + j
    · subst h2; rw [if_pos (by omega), if_neg h1, if_pos hm0, hm0]; rfl
    · rw [if_neg (by omega), if_neg h1]

theorem lea32 {a b : BitVec 64} {x y : Nat} (ha : a.setWidth 32 = BitVec.ofNat 32 x)
    (hb : b.setWidth 32 = BitVec.ofNat 32 y) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (hxy : x + y < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (a + BitVec.ofInt 64 (b.toInt * ((1 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0))) = BitVec.ofNat 64 (x + y) := by
  have h0 : BitVec.ofInt 64 (Int64.toInt 0) = 0#64 := rfl
  rw [h0, BitVec.add_zero, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, BitVec.ofInt_toInt]
  have ha' := congrArg BitVec.toNat ha
  have hb' := congrArg BitVec.toNat hb
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy] at ha' hb'
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem toI32 {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega

theorem setF_twice {α : Type} [DecidableEq α] (b : α → Int) (f : α) (v v' : Int) :
    setF (setF b f v) f v' = setF b f v' := by
  funext g; by_cases h : g = f
  · subst h; simp
  · rw [setF_ne _ _ h, setF_ne _ _ h, setF_ne _ _ h]

theorem bkJ_pos (C : PC n) (j : Nat) (hm0 : Hex.GraphIso.Nauty.multOf C.cs (C.A + j) ≠ 0)
    (bk : Nat → Int) (hb : ∀ v, C.A ≤ v → v ≤ C.B → bk v = C.bkJ j v) :
    ∀ v, C.A ≤ v → v ≤ C.B → upd bk (C.A + j) ((C.sa j).1 : Int) v = C.bkJ (j + 1) v := by
  intro v h1 h2
  simp only [upd]
  by_cases hv : v = C.A + j
  · subst hv; rw [if_pos rfl, PC.bkJ, if_pos (by omega), if_neg hm0, sa_c1]
  · rw [if_neg hv, hb v h1 h2, PC.bkJ, PC.bkJ]
    by_cases h3 : v < C.A + j
    · rw [if_pos h3, if_pos (show v < C.A + (j + 1) by omega)]
    · rw [if_neg h3, if_neg (show ¬v < C.A + (j + 1) by omega)]

theorem frame_storeV {a : BitVec 64} {b : FrameF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frameR a).At b ⋆ F) (f : FrameF) {addr : BitVec 64}
    (e : addr = a + BitVec.ofNat 64 f.off) {k : Nat} (hk : k = f.width) {v v' : Int}
    (hv : v = v') : m.storeInt addr k v =⋆ (frameR a).At (setF b f v') ⋆ F := by
  subst hv; exact frame_store' h f e hk v

section Blocks
variable [WellFormedLayout refine1Prog]

theorem head_spec (C : PC n) (hC : C.Ok) (j : Nat) (hj : C.A + j ≤ C.B)
    (hz : ∀ x w bk s, SInv C (j + 1) (C.A + j) x w bk s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 265⟩)
    (hk : ∀ x w bk s, G248 C j x w bk s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 248⟩)
    (x : Int) (w : BitVec 64) (bk : Nat → Int) (s : MachineData) (h : SInv C j (C.A + j) x w bk s) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 234⟩ := by
  have hrsp := h.base.rsp
  have hB := B_le C hC
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hbkN : C.A + j < C.E.bkN := by
    have := hC.eok.bcap; show C.A + j < (C.E.nb .bucketSz).toNat; omega
  have hm32 : Hex.GraphIso.Nauty.multOf C.cs (C.A + j) < 2 ^ 31 := by
    have := multOf_le C.cs (C.A + j); have := cs_len C; omega
  have hbv : bk (C.A + j) = Hex.GraphIso.Nauty.multOf C.cs (C.A + j) := by
    rw [h.bk _ (by omega) hj, bkJ_self]
  have hcc : (C.sa j).1 ≤ C.c2 + 1 := by
    rw [sa_c1]; have := below_le C.cs (C.A + j); have := cs_len C; have := hC.cok.c12; omega
  have hc31 : (C.sa j).1 < 2 ^ 31 := by omega
  have hcx : (C.sa j).1 < 2 ^ 32 := by omega
  have hy32 : C.A + j < 2 ^ 32 := by omega
  have hxy' : (C.sa j).1 + (C.A + j) < 2 ^ 32 := by omega
  have hl31 : (C.sa j).2.2.longcode < 2 ^ 31 := (sa_sb C hC j).code
  have hmc1 := (sa_sb C hC j).mc1
  have hmc2 := (sa_sb C hC j).mc2
  have hcl := cs_len C
  have hmA : -2 ^ 31 ≤ (C.sa j).2.1 := by omega
  have hmB : (C.sa j).2.1 < 2 ^ 31 := by omega
  have hl64 : (C.sa j).2.2.longcode < 2 ^ 64 := by omega
  have hi64 : C.A + j + (C.sa j).1 < 2 ^ 64 := by omega
  have hK := (memAt_focus C.E (bd_bk C.E _ _ _ _ _ _ _)).1 h.mem
  obtain ⟨F, hF⟩ := CellsAt.load hK hbkN
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [h.r14, h.rcx, sibA]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) := by
    knorm; rw [hbv, BitVec.ofInt_natCast, BitVec.and_self,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  clear_value v; subst hv
  simp only [z_ofNat32 (show Hex.GraphIso.Nauty.multOf C.cs (C.A + j) < 2 ^ 32 by omega)]
  by_cases hm0 : Hex.GraphIso.Nauty.multOf C.cs (C.A + j) = 0
  · simp only [decide_eq_true hm0, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hs0 := sa_zero C j hm0
    have hb0 := bkJ_zero C j hm0
    refine hz x w bk _ ⟨⟨h.base.rsp, h.base.df, h.base.rom⟩, by rw [hs0]; exact h.mem,
      by rw [hs0]; exact h.maxpos, by rw [hs0]; exact h.act, h.rsi, by rw [hb0]; exact h.bk,
      h.rcx, by rw [hs0]; exact h.rax, by rw [hs0]; exact h.rdi, by rw [hs0]; exact h.rbx,
      by rw [hs0]; exact h.r10, h.r12, h.r11, h.r15, h.r13, h.rbp, h.r14⟩
  · simp only [decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 3
    case h_mem => tactic =>
      refine sep_at_eq hF ?_
      kaddr
      rw [h.r14, h.rcx, sibA]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hd1 : Mem.storeInt s.dmem _ 4 _ = dm1
    have hm1 : dm1 =⋆ CellsAt 4 C.E.bkp (upd bk (C.A + j) ((C.sa j).1 : Int)) C.E.bkN ⋆
        ((frameR C.E.a).At (setF C.b0 .maxpos x) ⋆ (Above C.E ⋆ BdK C.E (arrInt C.st.lab)
          (arrInt (C.sa j).2.2.ptn) ((C.sa j).2.2.numcells : Int) w C.cnt C.WP0)) := by
      rw [← hd1]
      refine cells_store' hK hbkN ?_ rfl ?_
      · kaddr; rw [h.r14, h.rcx, sibA]
      · knorm; rw [h.rax, toInt_ofNat32 hc31]
    have habs1 : Absent bitTbl 512 dm1 := by
      rw [← hd1]
      exact cells_absent' h.base.rom.2 hK hbkN (by kaddr; rw [h.r14, h.rcx, sibA]) rfl _
    have hm2 := (memAt_focus' C.E (bd_bk C.E _ _ _ _ _ _ _)).2 hm1
    sym =>
    kstep 5
    tactic =>
    rename_i v5 _ v3 _ v2 _ v _
    have hv5 : v5 = BitVec.ofNat 64 (C.sa j).2.2.longcode ^^^ 0x6b1d#64 := by
      knorm; rw [h.rdi]
    clear_value v5; subst hv5
    have hv3 : v3 = BitVec.ofNat 64 ((C.sa j).1 + (C.A + j)) +
        (BitVec.ofNat 64 (C.sa j).2.2.longcode ^^^ 0x6b1d#64) := by
      knorm; rw [lea32 h.rax (by rw [h.rcx, sw_ofNat _ (by decide)]) hcx hy32 hxy']
    clear_value v3; subst hv3
    have hv2 : v2 = BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash (C.sa j).2.2.longcode
        (C.A + j + (C.sa j).1)) := by
      knorm
      rw [BitVec.add_comm, Nat.add_comm (C.sa j).1, ← mash_bv _ _ hl64 hi64]
    clear_value v2; subst hv2
    have hv : v = BitVec.ofNat 32 (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) -
        BitVec.ofInt 32 (C.sa j).2.1 := by
      knorm; rw [hbv, BitVec.ofInt_natCast, BitVec.setWidth_setWidth_of_le _ (by decide),
        BitVec.setWidth_eq, h.rbx]
    clear_value v; subst hv
    have hc := cond_le32 (BitVec.ofNat 32 (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)))
      (BitVec.ofInt 32 (C.sa j).2.1)
    have e2 : decide ((BitVec.ofNat 32 (Hex.GraphIso.Nauty.multOf C.cs (C.A + j))).toInt ≤
        (BitVec.ofInt 32 (C.sa j).2.1).toInt) =
        decide ((Hex.GraphIso.Nauty.multOf C.cs (C.A + j) : Int) ≤ (C.sa j).2.1) := by
      rw [toInt_ofNat32 hm32, toI32 hmA hmB]
    rw [e2] at hc
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, u64_ofNat,
      ofInt_ofBytes_toBytes 32 4 rfl, hbv, BitVec.ofInt_natCast,
      BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), h.rbx]
    rw [hc]
    have hsp := sa_pos C j (Nat.pos_of_ne_zero hm0)
    have hW := windowStep_eq C.E.level C.c1 C.c2 (C.A + j) (C.sa j).1
      (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) (C.sa j).2.1 (C.sa j).2.2
    have hWl : (C.sa (j + 1)).2.2.longcode =
        Hex.GraphIso.Nauty.mash (C.sa j).2.2.longcode (C.A + j + (C.sa j).1) := by
      rw [hsp]; exact hW.2.1
    have hWm : (C.sa (j + 1)).2.2.maxpos = (if Int.ofNat (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) >
        (C.sa j).2.1 then (C.sa j).1 else (C.sa j).2.2.maxpos) := by
      rw [hsp]; exact hW.2.2.1
    have hWb : (C.sa (j + 1)).2.1 = (if Int.ofNat (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) >
        (C.sa j).2.1 then Int.ofNat (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) else (C.sa j).2.1) := by
      rw [hsp]
    have hW1 : (C.sa (j + 1)).1 = (C.sa j).1 + Hex.GraphIso.Nauty.multOf C.cs (C.A + j) := by
      rw [hsp]
    clear hW
    simp only [Int.ofNat_eq_coe] at hWm hWb
    have hdx : (BitVec.setWidth 64 (BitVec.ofNat 32 (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)))).setWidth 32
        = BitVec.ofNat 32 (Hex.GraphIso.Nauty.multOf C.cs (C.A + j)) := by
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    have hs8 : Hex.GraphIso.Nauty.multOf C.cs (C.A + j) + (C.sa j).1 < 2 ^ 32 := by omega
    have hpos := Nat.pos_of_ne_zero hm0
    have hbk' := bkJ_pos C j hm0 bk h.bk
    have hmash := mash_lt32768 (C.sa j).2.2.longcode (C.A + j + (C.sa j).1)
    by_cases hle : (Hex.GraphIso.Nauty.multOf C.cs (C.A + j) : Int) ≤ (C.sa j).2.1
    · simp only [decide_eq_true hle, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hk x w _ _ ⟨⟨hrsp, h.base.df, h.base.rom.1, habs1⟩, hm2, ?_, h.act, h.rsi, hbk', h.rcx,
        h.rax, hdx, ?_, ?_, ?_, h.r10, h.r12, h.r11, h.r15, h.r13, h.rbp, h.r14, hpos⟩
      · rw [hWm, if_neg (by omega)]; exact h.maxpos
      · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 _)) = _
        rw [lea32 hdx h.rax (by omega) hcx hs8, sw_ofNat _ (by decide), hW1, Nat.add_comm]
      · show BitVec.setWidth 64 (BitVec.ofNat 32 _) = _
        rw [hWl, sw_up 64 (by omega) (by decide)]
      · rw [hWb, if_neg (by omega)]; exact h.rbx
    · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq (frame_load hm2 .maxpos) ?_
        simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      kstep 1
      tactic =>
      refine hk ((C.sa j).1 : Int) w _ _ ⟨⟨hrsp, h.base.df, h.base.rom.1,
        absent_frame habs1 hm2 .maxpos ?_ rfl _⟩,
        ?_, ?_, h.act,
        h.rsi, hbk', h.rcx, h.rax, hdx, ?_, ?_, ?_, h.r10, h.r12, h.r11, h.r15, h.r13, h.rbp, h.r14,
        hpos⟩
      · simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
      · rw [← setF_twice C.b0 .maxpos x]
        refine frame_storeV hm2 .maxpos ?_ rfl ?_
        · simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
        · knorm; rw [h.rax, toInt_ofNat32 hc31]
      · rw [hWm, if_pos (by omega), BitVec.ofInt_natCast]
      · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 _)) = _
        rw [lea32 hdx h.rax (by omega) hcx hs8, sw_ofNat _ (by decide), hW1, Nat.add_comm]
      · show BitVec.setWidth 64 (BitVec.ofNat 32 _) = _
        rw [hWl, sw_up 64 (by omega) (by decide)]
      · show BitVec.setWidth 32 (BitVec.setWidth 64 _) = _
        rw [hWb, if_pos (by omega), BitVec.ofInt_natCast]
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide),
          BitVec.setWidth_eq]

end Blocks

end Track4.Fn.Refine1.Place
