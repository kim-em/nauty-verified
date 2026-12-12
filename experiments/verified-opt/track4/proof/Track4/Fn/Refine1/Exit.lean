import Track4.Fn.Refine1.PrologueMain
import Track4.Fn.Refine1.Access

/-!
# `refine1`'s exit (`L409014`, index 538, to `ret`)

`*code = CLEANUP(MASH(longcode, *numcells))` and the epilogue (`exit538`); `exit_mem`: the memory
at the exit in the contract's shape (the frame and the scratch go back to the stack reserve and
`Junk`).
-/

set_option maxRecDepth 100000

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Loop
open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn Track4.Fn.Refine1

theorem ret_owned {ra : Int64} {r : BitVec 64} {m : Mem 64} (h : RetCell ra r m) : Owned 8 r m :=
  ⟨_, Int.toBytes_length _ _, h⟩

theorem frame_owned {a : BitVec 64} {b : FrameF → Int} {m : Mem 64} (h : (frameR a).At b m) :
    Owned 216 a m := by
  rw [Pro.p_frame]; exact ⟨b, h⟩

theorem graph_at {n : Nat} {g : BitVec 64} {gw : Nat → BitVec 64}
    {rows : Array (VSet n)} (hrows : ∀ v < n, SetRep (fun w => gw (1 * v + w)) 1 rows[v]!)
    {m : Mem 64} (h : CellsAt 8 g (words gw) n m) : GraphAt g 1 gw rows m :=
  ⟨hrows, by rw [Nat.one_mul]; exact h⟩

theorem set_at {n : Nat} {p w : BitVec 64} {s : VSet n} (hs : SetRep (fun _ => w) 1 s)
    {m : Mem 64} (h : cell 8 p w.toInt m) : SetAt p 1 s m :=
  ⟨fun _ => w, hs, by rw [Pro.cells1]; exact h⟩

theorem naug_at {nb : NaugraphF → Int} {m : Mem 64} (h : WorkB nb m) :
    NaugraphAt (nb .dnworkSz) (nb .dnwork) m := by
  refine ⟨nb, rfl, rfl, ?_⟩
  unfold WorkB at h
  have h' : m =⋆ ((naugraphR.At nb ⋆ DynBlock 4 (nb .bucketSz) (nb .bucket)) ⋆
      DynBlock 4 (nb .workpermSz) (nb .workperm)) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset) := by
    ecancel
  exact h'

/-- **The memory at the exit**, for the contract: the frame and the scratch go back to the stack
reserve and `Junk`. -/
theorem exit_mem {n : Nat} (E : Env n) (d : Nat) (hd : 216 ≤ d) (hlt : d < 2 ^ 64)
    (R : Mem 64 → Prop) (hRest : E.Rest = Reserve (d - 216) E.a ⋆ (Heap ⋆ (Junk ⋆ R)))
    (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int) (v : Int) (m : Mem 64)
    (hrows : ∀ u < n, SetRep (fun x => E.gw (1 * u + x)) 1 E.ctx.g[u]!)
    (hact : SetRep (fun _ => w) 1 st.active)
    (h : m =⋆ (frameR E.a).At b ⋆ (Above E ⋆ BodyS E st w (Owned (4 * n) E.pcnt ⋆
      (WorkB E.nb ⋆ (cell 4 E.pcode v ⋆ E.Rest))))) :
    m =⋆ Owned 8 E.r ⋆ (Reserve d E.r ⋆ (StackArgs E.r E.pact E.pcode 1 n ⋆
      (RefineMem E.ctx E.g E.gw 1 E.pl E.pp E.pnc E.pcnt E.pact st (E.nb .dnworkSz)
        (E.nb .dnwork) ⋆ cell 4 E.pcode v ⋆ Heap ⋆ Junk ⋆ R))) := by
  rw [hRest] at h
  unfold Above BodyS at h
  have h1 : m =⋆ RetCell E.ra E.r ⋆ (Reserve (d - 216) E.a ⋆ ((frameR E.a).At b ⋆
      (StackArgs E.r E.pact E.pcode 1 n ⋆ (CellsAt 8 E.g (words E.gw) n ⋆
        (CellsAt 4 E.pl (arrInt st.lab) n ⋆ (CellsAt 4 E.pp (arrInt st.ptn) n ⋆
          (cell 4 E.pnc st.numcells ⋆ (Owned (4 * n) E.pcnt ⋆ (cell 8 E.pact w.toInt ⋆
            (WorkB E.nb ⋆ (cell 4 E.pcode v ⋆ (Heap ⋆ (Junk ⋆ R))))))))))))) := by
    ecancel
  have h2 : m =⋆ Owned 8 E.r ⋆ (Reserve (d - 216) E.a ⋆ (Owned 216 E.a ⋆
      (StackArgs E.r E.pact E.pcode 1 n ⋆ (GraphAt E.g 1 E.gw E.ctx.g ⋆
        (CellsAt 4 E.pl (arrInt st.lab) n ⋆ (CellsAt 4 E.pp (arrInt st.ptn) n ⋆
          (cell 4 E.pnc st.numcells ⋆ (Owned (4 * n) E.pcnt ⋆ (SetAt E.pact 1 st.active ⋆
            (NaugraphAt (E.nb .dnworkSz) (E.nb .dnwork) ⋆ (cell 4 E.pcode v ⋆ (Heap ⋆ (Junk ⋆ R))))))))))))) := by
    refine sep_mono (fun _ x => ret_owned x) (fun _ y0 => ?_) h1
    refine sep_mono (fun _ x => x) (fun _ y1 => ?_) y0
    refine sep_mono (fun _ x => frame_owned x) (fun _ y2 => ?_) y1
    refine sep_mono (fun _ x => x) (fun _ y3 => ?_) y2
    refine sep_mono (fun _ x => graph_at hrows x) (fun _ y4 => ?_) y3
    refine sep_mono (fun _ x => x) (fun _ y5 => ?_) y4
    refine sep_mono (fun _ x => x) (fun _ y6 => ?_) y5
    refine sep_mono (fun _ x => x) (fun _ y7 => ?_) y6
    refine sep_mono (fun _ x => x) (fun _ y8 => ?_) y7
    refine sep_mono (fun _ x => set_at hact x) (fun _ y9 => ?_) y8
    exact sep_mono (fun _ x => naug_at x) (fun _ x => x) y9
  rw [Pro.res216 E.r d hd hlt]
  unfold RefineMem
  have ea : E.a = E.r - 216#64 := rfl
  rw [ea] at h2
  simp only [sep_assoc]
  exact h2


/-- The body with `*code = v`. -/
abbrev BodyC {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (v : Int) : Mem 64 → Prop :=
  BodyS E st w (Owned (4 * n) E.pcnt ⋆ (WorkB E.nb ⋆ (cell 4 E.pcode v ⋆ E.Rest)))

theorem code_store {n : Nat} {E : Env n} {st : RefineSt n} {w : BitVec 64} {b : FrameF → Int}
    {m : Mem 64} (h : m =⋆ (frameR E.a).At b ⋆ (Above E ⋆ Body E st w)) (v : Int) :
    m.storeInt E.pcode 4 v =⋆ (frameR E.a).At b ⋆ (Above E ⋆ BodyC E st w v) := by
  unfold Body BodyS Scratch at h
  have h' : m =⋆ Owned 4 E.pcode ⋆ ((frameR E.a).At b ⋆ (Above E ⋆
      (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl (arrInt st.lab) n ⋆
        (CellsAt 4 E.pp (arrInt st.ptn) n ⋆ (cell 4 E.pnc st.numcells ⋆
          (cell 8 E.pact w.toInt ⋆ (Owned (4 * n) E.pcnt ⋆ (WorkB E.nb ⋆ E.Rest))))))))) := by
    ecancel
  obtain ⟨bs, hbs, hm⟩ := Owned.elim h'
  have h2 : m.storeInt E.pcode 4 v =⋆ cell 4 E.pcode v ⋆ ((frameR E.a).At b ⋆ (Above E ⋆
      (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl (arrInt st.lab) n ⋆
        (CellsAt 4 E.pp (arrInt st.ptn) n ⋆ (cell 4 E.pnc st.numcells ⋆
          (cell 8 E.pact w.toInt ⋆ (Owned (4 * n) E.pcnt ⋆ (WorkB E.nb ⋆ E.Rest))))))))) :=
    Mem.storeInt_sep _ 4 bs _ _ ⟨hm, hbs⟩ v
  unfold BodyC BodyS
  generalize m.storeInt E.pcode 4 v = m' at h2 ⊢
  clear h h' hm hbs
  simp only [sep_comm_l (cell 4 E.pcode v)] at h2
  exact h2


/-! ## `CLEANUP(MASH(longcode, numcells))`

The arithmetic lemmas are agent G's (`Track4/Fn/Refine/Finish.lean`), restated here so that this
file does not depend on `refine`'s files. -/

theorem mash_bits (lc nc : Nat) (hlc : lc < 2147483648) (hnc : nc < 2147483648) :
    BitVec.setWidth 32 (BitVec.ofNat 64 nc + (BitVec.ofNat 64 lc ^^^ 27421#64)) &&& 32767#32 =
      BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash lc nc) := by
  have hx : lc ^^^ 27421 < 2 ^ 31 := Nat.xor_lt_two_pow (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_xor,
    BitVec.toNat_ofNat, Hex.GraphIso.Nauty.mash]
  rw [show ((32767 : Nat) % 2 ^ 32) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (a := lc) (by omega), Nat.mod_eq_of_lt (a := nc) (by omega),
    Nat.mod_eq_of_lt (a := 27421) (by omega)]
  generalize lc ^^^ 27421 = x at *
  omega

theorem hiPartI (v : Int) : v % 2^128 / 2^64 % 2^64 = v / 2^64 % 2^64 := by
  omega

theorem hi_part (v : Int) :
    BitVec.ofNat 64 ((BitVec.ofInt 128 v).toNat >>> 64) = BitVec.ofInt 64 (v / 2^64) := by
  have h := hiPartI v
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h0 : 0 ≤ v % ((2 ^ 128 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  have h1 : 0 ≤ v / 2 ^ 64 % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  omega

theorem hi_add (C : Nat) :
    BitVec.ofNat 64 ((BitVec.ofInt 128 ((C : Int) * -9223090553287868407)).toNat >>> 64) +
      BitVec.ofNat 64 C = BitVec.ofNat 64 (C * 9223653520421683209 / 2^64) := by
  rw [hi_part, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_natCast]
  congr 1
  rw [Int.natCast_ediv, Int.natCast_mul, show ((2 ^ 64 : Nat) : Int) = 2 ^ 64 from rfl,
    show ((9223653520421683209 : Nat) : Int) = -9223090553287868407 + 1 * 2 ^ 64 from rfl,
    Int.mul_add, ← Int.mul_assoc, Int.add_mul_ediv_right _ _ (by decide), Int.mul_one]

theorem magic15 (C : Nat) (h : C < 32768) : C * 9223653520421683209 / 2^78 = C / 32767 := by omega

theorem cleanup_bits (C : Nat) (hC : C < 32768) :
    BitVec.ofNat 64 C - (((BitVec.ofNat 64 ((BitVec.ofInt 128 ((C : Int) * -9223090553287868407)).toNat >>> 64) +
      BitVec.ofNat 64 C).sshiftRight 14 <<< 15) - (BitVec.ofNat 64 ((BitVec.ofInt 128
      ((C : Int) * -9223090553287868407)).toNat >>> 64) + BitVec.ofNat 64 C).sshiftRight 14) =
      BitVec.ofNat 64 (C % 32767) := by
  rw [hi_add C]
  have hy : C * 9223653520421683209 / 2^64 < 2^63 := by omega
  have hq : (BitVec.ofNat 64 (C * 9223653520421683209 / 2^64)).sshiftRight 14 =
      BitVec.ofNat 64 (C / 32767) := by
    rw [BitVec.sshiftRight_eq_of_msb_false (by
      rw [BitVec.msb_eq_decide]
      simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : C * 9223653520421683209 / 2^64 < 2^64),
      Nat.div_div_eq_div_mul, magic15 C hC]
    omega
  rw [hq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem mash_lt15 (l i : Nat) : Hex.GraphIso.Nauty.mash l i < 32768 := by
  unfold Hex.GraphIso.Nauty.mash
  have := Nat.and_le_right (n := (l ^^^ 27421) + i) (m := 32767)
  omega

set_option hygiene false in
macro "faddr" : tactic => `(tactic| ((try kaddr); (try simp only [Int64.reduceToInt, FrameF.off]); (try rw [hrsp]); bv_omega))

theorem r16 (r : BitVec 64) : r + 16 = r - 216#64 + BitVec.ofInt 64 (Int64.toInt 232) := by
  simp only [Int64.reduceToInt]; bv_omega

section Exit
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 10000000 in
/-- `L409014` (index 538) to `ret`: `*code = CLEANUP(MASH(longcode, *numcells))`, the
epilogue. -/
theorem exit538 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (hok : E.Ok) (hat : At E st w b s) (hinv : StInv n E.level st)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 st.numcells) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = E.ra ∧ t.data.regs.rsp.toBitVec = E.r + 8 ∧ t.data.df = false ∧
        SysV.SavedRegs E.t t.data ∧ t.data.rom = s.rom ∧
        t.data.dmem =⋆ (frameR E.a).At b ⋆ (Above E ⋆ BodyC E st w
          (Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash st.longcode st.numcells))))
      ⟨s, refine1Prog.toExecutable.addrOf 538⟩ := by
  obtain ⟨⟨hrsp, hdf, hrom, habs⟩, hsl, hsc, hact, hmem⟩ := hat
  have hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Above E ⋆ Body E st w) := hmem
  have hlc' : st.longcode < 2147483648 := hinv.code
  have hnc : st.numcells < 2147483648 := by have := hinv.ncSmall; have := hok.n64; omega
  obtain ⟨Fc, hFc⟩ := hmem.pcodeArg
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq (frame_load hm .code) (by faddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 4
  tactic =>
  rename_i c _
  have hc : c = BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash st.longcode st.numcells) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax,
      FrameF.width, Track4.ofInt_ofBytes_toBytes 64 8 rfl, hsc.code]
    exact mash_bits _ _ hlc' hnc
  clear_value c
  subst hc
  sym =>
  kstep 1
  tactic =>
  rename_i a v s' _ _ _ _ low cf
  have hs1 : s'.dmem = s.dmem := by simp only [s']; split <;> rfl
  have hs2 : s'.rom = s.rom := by simp only [s']; split <;> rfl
  have hs3 : s'.df = s.df := by simp only [s']; split <;> rfl
  have hs4 : s'.regs.rsp = s.regs.rsp := by simp only [s']; split <;> rfl
  have hC := mash_lt15 st.longcode st.numcells
  have ha : a.toInt = (Hex.GraphIso.Nauty.mash st.longcode st.numcells : Int) := by
    simp only [a, ofNat_toNat_shr0, BitVec.setWidth_eq, ofNat_toNat_bv]
    rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hs5 : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode st.numcells) := by
    simp only [s']; split
    · contradiction
    · dsimp only
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
  have hs6 : s'.regs.rdx.toBitVec = BitVec.ofNat 64 ((BitVec.ofInt 128
      ((Hex.GraphIso.Nauty.mash st.longcode st.numcells : Int) * -9223090553287868407)).toNat >>> 64) := by
    simp only [s']; split
    · contradiction
    · dsimp only
      rw [BitVec.setWidth_eq, show v = (Hex.GraphIso.Nauty.mash st.longcode st.numcells : Int) * -9223090553287868407
        by simp only [v, ha]]
  clear_value s'
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 14 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, if_false]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 15 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  case h_mem => tactic =>
    rw [hs1]; refine sep_at_eq hFc ?_
    kaddr; rw [hs4, hrsp]; exact r16 _
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i r3 _ c' _
  have hc' : c' = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode st.numcells % 32767) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat_toNat_bv, Int.ofNat_one, Int.mul_one, BitVec.ofInt_toInt, ofInt_disp_zero,
      BitVec.add_zero, hs5, hs6]
    exact cleanup_bits _ (mash_lt15 _ _)
  clear_value c'
  subst hc'
  have hpc : s'.dmem =⋆ Owned 4 E.pcode ⋆ ((frameR E.a).At b ⋆ (Above E ⋆
      (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl (arrInt st.lab) n ⋆
        (CellsAt 4 E.pp (arrInt st.ptn) n ⋆ (cell 4 E.pnc st.numcells ⋆
          (cell 8 E.pact w.toInt ⋆ (Owned (4 * n) E.pcnt ⋆ (WorkB E.nb ⋆ E.Rest))))))))) := by
    rw [hs1]; unfold BodyS Scratch at hm; ecancel
  obtain ⟨bs, hbl, hbs⟩ := Owned.elim hpc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hbs ?_
    kaddr
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hA : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 (BitVec.ofInt 64
      (Int.ofBytes (Int.toBytes 8 ↑E.pcode.toNat))).toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 0)) = E.pcode := by
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.ofInt_toInt]
    simp
  have hW : (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64
      (Hex.GraphIso.Nauty.mash st.longcode st.numcells % 32767)).toNat).toNat).toInt =
      ((Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash st.longcode st.numcells) : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat, Hex.GraphIso.Nauty.cleanup]
    omega
  generalize hdm : Mem.storeInt s'.dmem _ 4 _ = dm'
  rw [hA, hW, hs1] at hdm
  have hmC : dm' =⋆ (frameR E.a).At b ⋆ (Above E ⋆ BodyC E st w
      (Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash st.longcode st.numcells))) := by
    rw [← hdm]; exact code_store hm _
  clear hdm hpc hbs hFc hs5 hs6 ha hC hm
  have hrsp' : s'.regs.rsp.toBitVec = E.a := by rw [hs4, hrsp]
  clear hs4
  have hmA : MemAt E b (BodyC E st w
      (Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash st.longcode st.numcells)))
      { s' with dmem := dm' } := hmC
  obtain ⟨Fr, hFr⟩ := hmA.retCell
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hmC .sRbx) ?_
    simp (config := { zetaDelta := true }) only [hrsp', FrameF.off, Int64.reduceToInt]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hmC .sRbp) ?_
    simp (config := { zetaDelta := true }) only [hrsp', FrameF.off, Int64.reduceToInt]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hmC .sR12) ?_
    simp (config := { zetaDelta := true }) only [hrsp', FrameF.off, Int64.reduceToInt]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hmC .sR13) ?_
    simp (config := { zetaDelta := true }) only [hrsp', FrameF.off, Int64.reduceToInt]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hmC .sR14) ?_
    simp (config := { zetaDelta := true }) only [hrsp', FrameF.off, Int64.reduceToInt]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hmC .sR15) ?_
    simp (config := { zetaDelta := true }) only [hrsp', FrameF.off, Int64.reduceToInt]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFr ?_
    simp (config := { zetaDelta := true }) only [hrsp', Int64.reduceToInt]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpc : (Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 E.ra.toBitVec.toInt)))) =
      E.ra := by
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, Int64.ofBitVec_toBitVec]
  refine .done _ ⟨?_, ?_, by simp only; rw [hs3, hdf], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp only; rw [hs2], hmC⟩
  · simp only; exact hpc
  · simp (config := { zetaDelta := true }) only [hrsp', Int64.reduceToInt]
    bv_omega
  · apply UInt64.toBitVec_inj.1
    simp only [FrameF.width]
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, hsl.rbx]
  · apply UInt64.toBitVec_inj.1
    simp only [FrameF.width]
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, hsl.rbp]
  · apply UInt64.toBitVec_inj.1
    simp only [FrameF.width]
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, hsl.r12]
  · apply UInt64.toBitVec_inj.1
    simp only [FrameF.width]
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, hsl.r13]
  · apply UInt64.toBitVec_inj.1
    simp only [FrameF.width]
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, hsl.r14]
  · apply UInt64.toBitVec_inj.1
    simp only [FrameF.width]
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, hsl.r15]

end Exit

end Track4.Fn.Refine1.Loop
