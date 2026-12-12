import Track4.Fn.Refine1.PrologueAddr

/-!
# `refine1`'s prologue

From the entry (index 0) through the two `DYNALLOC1`s to the first loop test (`Head`, index 47)
or the exit (`ExitPt`, index 538): `prologue_spec : PrologueSpec`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)
open Track4.IO (rip_addr bv_ne_zero)

namespace Track4.Fn.Refine1.Pro

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

variable {n : Nat}

/-! ## Memory -/

/-- naugraph.c's three work blocks for the statics `nb`. -/
abbrev WZ (nb : NaugraphF → Int) : Mem 64 → Prop :=
  DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
    (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset))

/-- The prologue's memory: the frame (slots `b`), the stack above it, `st`'s cells with the
`active` word `w`, `count`, naugraph.c's statics `nb` with the blocks `Z`, `*code` and the rest. -/
abbrev PMem (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (nb : NaugraphF → Int) (Z : Mem 64 → Prop) : Mem 64 → Prop :=
  (frameR E.a).At b ⋆ (Above E ⋆ BodyS E st w (Owned (4 * n) E.pcnt ⋆
    ((naugraphR.At nb ⋆ Z) ⋆ (Owned 4 E.pcode ⋆ E.Rest))))

/-- `PMem` without the statics. -/
def NR (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int) (Z : Mem 64 → Prop) :
    Mem 64 → Prop :=
  (frameR E.a).At b ⋆ (Above E ⋆ BodyS E st w (Owned (4 * n) E.pcnt ⋆
    (Z ⋆ (Owned 4 E.pcode ⋆ E.Rest))))

theorem pmem_nb (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (nb : NaugraphF → Int) (Z : Mem 64 → Prop) :
    PMem E st w b nb Z = naugraphR.At nb ⋆ NR E st w b Z := by
  unfold PMem NR BodyS; ac_rfl

theorem naugraph_width (f : NaugraphF) : naugraphR.width f = 8 := by cases f <;> rfl

section MemL
variable {E : Env n} {st : RefineSt n} {w : BitVec 64} {b : FrameF → Int}
  {nb : NaugraphF → Int} {Z : Mem 64 → Prop} {m : Mem 64}

theorem nb_load (h : m =⋆ PMem E st w b nb Z) (f : NaugraphF) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (nb f)).At (naugraphR.addr f)) ⋆ F := by
  rw [pmem_nb] at h
  have := naugraphR.load h f
  rw [naugraph_width] at this
  exact ⟨_, this⟩

theorem nb_store (h : m =⋆ PMem E st w b nb Z) (habs : Absent bitTbl 512 m) (f : NaugraphF)
    {x : BitVec 64} (hx : x = naugraphR.addr f) (v : Int) :
    (m.storeInt x 8 v =⋆ PMem E st w b (setF nb f v) Z) ∧ Absent bitTbl 512 (m.storeInt x 8 v) := by
  subst hx
  rw [pmem_nb] at h ⊢
  have h1 := naugraphR.store h f v
  have h2 := naugraphR.load h f
  rw [naugraph_width] at h1 h2
  exact ⟨h1, habs.store h2 (Int.toBytes_length _ _) v⟩

theorem nb_store' (h : m =⋆ PMem E st w b nb Z) (habs : Absent bitTbl 512 m) (f : NaugraphF)
    {x : BitVec 64} {v : Int} {m' : Mem 64} (hm' : m.storeInt x 8 v = m')
    (hx : x = naugraphR.addr f) :
    (m' =⋆ PMem E st w b (setF nb f v) Z) ∧ Absent bitTbl 512 m' := by
  subst hm'; exact nb_store h habs f hx v

theorem slot_st {a : BitVec 64} {F : Mem 64 → Prop} (h : m =⋆ (frameR a).At b ⋆ F)
    (habs : Absent bitTbl 512 m) (f : FrameF) {x : BitVec 64} (hx : x = a + BitVec.ofNat 64 f.off)
    {k : Nat} (hk : f.width = k) (v : Int) :
    (m.storeInt x k v =⋆ (frameR a).At (setF b f v) ⋆ F) ∧ Absent bitTbl 512 (m.storeInt x k v) := by
  subst hx hk
  exact ⟨frame_store h f v, habs.store (frame_load h f) (Int.toBytes_length _ _) v⟩

theorem n_load {B : Mem 64 → Prop} (h : m =⋆ (frameR E.a).At b ⋆ (Above E ⋆ B)) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 (n : Int) ∧
      (m =⋆ Eq (bs.At (E.r + 32)) ⋆ F) := by
  unfold Above StackArgs at h
  exact StackInt.load (F := (frameR E.a).At b ⋆ (RetCell E.ra E.r ⋆
    (cell 8 (E.r + 8) (ptr E.pact) ⋆ cell 8 (E.r + 16) (ptr E.pcode) ⋆
      StackInt (E.r + 24) ((1 : Nat) : Int)) ⋆ B)) (by ecancel)

theorem nc_load {S : Mem 64 → Prop}
    (h : m =⋆ (frameR E.a).At b ⋆ (Above E ⋆ BodyS E st w S)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (st.numcells : Int)).At E.pnc) ⋆ F := by
  unfold BodyS cell at h
  exact ⟨_, by ecancel⟩

end MemL

/-! ## Values -/

theorem p_toInt64 {k : Nat} (h : k < 2 ^ 63) : (BitVec.ofNat 64 k).toInt = k := by
  unfold BitVec.toInt; simp only [BitVec.toNat_ofNat]; split <;> omega

theorem p_sext {k : Nat} (h : k < 2 ^ 31) : (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k :=
  signExtend_ofNat32' h

theorem p_ofInt_i64 (x : Int64) : BitVec.ofInt 64 x.toInt = x.toBitVec := by
  rw [Int64.toInt, BitVec.ofInt_toInt]

theorem p_lea2 {n : Nat} (hn : n < 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.ofNat 32
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 n) + 2))).toNat) =
      BitVec.ofNat 64 (n + 2) := by
  have e1 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 n) + 2) =
      BitVec.ofNat 32 (n + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl]; omega
  have e2 : (BitVec.setWidth 64 (BitVec.ofNat 32 (n + 2))).toNat = n + 2 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [e1, e2, p_sext (by omega)]

/-- Normalise and prove a `kstep` address equation. -/
macro "paddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
  address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
  ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, p_ofInt_i64,
  Int64.toBitVec_ofNat, FrameF.off] <;> bv_omega))

theorem slot_st' {m : Mem 64} {b : FrameF → Int} {a : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ (frameR a).At b ⋆ F)
    (habs : Absent bitTbl 512 m) (f : FrameF) {x : BitVec 64} {k : Nat} {v : Int} {m' : Mem 64}
    (hm' : m.storeInt x k v = m') (hx : x = a + BitVec.ofNat 64 f.off) (hk : f.width = k) :
    (m' =⋆ (frameR a).At (setF b f v) ⋆ F) ∧ Absent bitTbl 512 m' := by
  subst hm'; exact slot_st h habs f hx hk v

/-- The `jbe` condition after `cmp %y, %x` (carry or zero): `x ≤ y`, unsigned. -/
theorem p_jbe (x y : BitVec 64) :
    ((x - y).unsigned != x.unsigned - y.unsigned || x - y == BitVec.zero 64) =
      decide (x.toNat ≤ y.toNat) := by
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x.toNat ≤ y.toNat
  · simp only [h, decide_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    by_cases he : x.toNat = y.toNat
    · right; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    · left; simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
  · simp only [h, decide_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
      ne_eq]
    refine ⟨?_, ?_⟩
    · simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    · intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub] at this; omega

/-- The `ja` condition after `cmp %y, %x` (neither carry nor zero): `y < x`, unsigned. -/
theorem p_ja (x y : BitVec 64) :
    ((!((x - y).unsigned != x.unsigned - y.unsigned)) && !(x - y == BitVec.zero 64)) =
      decide (y.toNat < x.toNat) := by
  rw [← Bool.not_or, p_jbe]
  by_cases h : x.toNat ≤ y.toNat
  · simp [h]
  · simp [h]; omega

theorem p_ofNat32 (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

theorem p_toNat_ofInt {c : Int} (h0 : 0 ≤ c) (h1 : c < 2 ^ 62) : (BitVec.ofInt 64 c).toNat = c.toNat := by
  rw [BitVec.toNat_ofInt]; omega

/-- Monotonicity of `PMem` in the blocks. -/
theorem pmem_mono {E : Env n} {st : RefineSt n} {w : BitVec 64} {b : FrameF → Int}
    {nb : NaugraphF → Int} {Z Z' : Mem 64 → Prop} (hZ : ∀ m, Z m → Z' m) {m : Mem 64}
    (h : m =⋆ PMem E st w b nb Z) : m =⋆ PMem E st w b nb Z' := by
  simp only [PMem, BodyS] at h ⊢
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => ?_) h) h
  iterate 5 refine sep_mono (fun _ h => h) (fun _ h => ?_) h
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h) hZ h)
    (fun _ h => h) h) h

/-! ## The frame's saved registers and argument copies -/

/-- The slots holding the argument copies and the saved registers (`Slots` without `lab8`). -/
structure Sl0 (E : Env n) (b : FrameF → Int) : Prop where
  g : BitVec.ofInt 64 (b .g) = E.g
  lab : BitVec.ofInt 64 (b .lab) = E.pl
  ptn : BitVec.ofInt 64 (b .ptn) = E.pp
  nc : BitVec.ofInt 64 (b .nc) = E.pnc
  cnt : BitVec.ofInt 64 (b .cnt) = E.pcnt
  rbx : BitVec.ofInt 64 (b .sRbx) = E.t.regs.rbx.toBitVec
  rbp : BitVec.ofInt 64 (b .sRbp) = E.t.regs.rbp.toBitVec
  r12 : BitVec.ofInt 64 (b .sR12) = E.t.regs.r12.toBitVec
  r13 : BitVec.ofInt 64 (b .sR13) = E.t.regs.r13.toBitVec
  r14 : BitVec.ofInt 64 (b .sR14) = E.t.regs.r14.toBitVec
  r15 : BitVec.ofInt 64 (b .sR15) = E.t.regs.r15.toBitVec

/-! ## The prologue's states -/

/-- The caller's frame at a `call` from the body: `PMem` without the return-address slot, the
callee's reservation and the heap. -/
def CR (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) (d : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  (frameR E.a).At b ⋆ (Above E ⋆ BodyS E st w (Owned (4 * n) E.pcnt ⋆
    ((naugraphR.At nb ⋆ Z) ⋆ (Owned 4 E.pcode ⋆ (Reserve (d - 248) (E.a - 32) ⋆ (Junk ⋆ R))))))

/-- `E.Rest` cut for a call from the body. -/
def RestCut (E : Env n) (d : Nat) (R : Mem 64 → Prop) : Prop :=
  E.Rest = Owned 8 (E.a - 8) ⋆ (Reserve 24 (E.a - 8) ⋆
    (Heap ⋆ (Reserve (d - 248) (E.a - 32) ⋆ (Junk ⋆ R))))

theorem pmem_cut {E : Env n} {d : Nat} {R : Mem 64 → Prop} (hR : RestCut E d R)
    (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) :
    PMem E st w b nb Z = Owned 8 (E.a - 8) ⋆ (Reserve 24 (E.a - 8) ⋆
      (Heap ⋆ CR E st w b nb Z d R)) := by
  unfold RestCut at hR
  simp only [PMem, CR, BodyS, hR]; ac_rfl

/-- Read-only memory is the image's (an opaque statement, so `kstep` does not rewrite with it). -/
def RomOk (s : MachineData) : Prop := s.rom = denseImage.romMem

/-- The entry facts `b0` uses after its stores (a definition, so that `kstep`'s automation
leaves them alone). -/
def B0Facts (E : Env n) (nb : NaugraphF → Int) (dnSz dn : Int) : Prop :=
  E.t.df = false ∧ RomOk E.t ∧
    E.t.regs.rdi.toBitVec = E.g ∧ E.t.regs.rsi.toBitVec = E.pl ∧
    E.t.regs.rdx.toBitVec = E.pp ∧ E.t.regs.r8.toBitVec = E.pnc ∧
    E.t.regs.r9.toBitVec = E.pcnt ∧
    E.t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 E.level ∧
    nb .dnworkSz = dnSz ∧ nb .dnwork = dn ∧ 0 ≤ nb .workpermSz ∧ nb .workpermSz < 2 ^ 62

/-- An equation between memory predicates, as a definition (hidden from `kstep`). -/
def MEq (P Q : Mem 64 → Prop) : Prop := P = Q

/-- The prologue's state in the body (`rsp = a`): memory `PMem` with the frame `b`, the statics
`nb` and the blocks `Z`; `r12d = level`. -/
structure PS (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (nb : NaugraphF → Int) (Z : Mem 64 → Prop) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = E.a
  df : s.df = false
  rom : s.rom = denseImage.romMem
  abs : Absent bitTbl 512 s.dmem
  mem : s.dmem =⋆ PMem E st w b nb Z
  sl : Sl0 E b
  r12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 E.level

/-- The blocks while `workperm` is reallocated (the old one abandoned). -/
abbrev ZW (nb : NaugraphF → Int) : Mem 64 → Prop :=
  DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ Junk)

/-- The blocks while `bucket` is reallocated (the old one abandoned). -/
abbrev ZB (nb : NaugraphF → Int) : Mem 64 → Prop :=
  DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ Junk)

/-- `workperm` abandoned. -/
theorem zw_of_wz {nb : NaugraphF → Int} {m : Mem 64} (h : (WZ nb ⋆ Junk) m) : ZW nb m := by
  have e : (WZ nb ⋆ Junk) = DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ Junk)) := by
    ac_rfl
  rw [e] at h
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ _ => trivial) h) h

/-- `bucket` abandoned. -/
theorem zb_of_wz {nb : NaugraphF → Int} {m : Mem 64} (h : (WZ nb ⋆ Junk) m) : ZB nb m := by
  have e : (WZ nb ⋆ Junk) = DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆
      (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ Junk)) := by
    ac_rfl
  rw [e] at h
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ _ => trivial) h) h

/-- A fresh block of `c` zero ints at `p`, as a `DynBlock`. -/
theorem dyn_of_zeros {c p : Nat} {m : Mem 64} (hp : p + 4 * c ≤ 2 ^ 47)
    (h : Zeros (4 * c) (BitVec.ofNat 64 p) m) : DynBlock 4 (c : Int) (p : Int) m := by
  refine DynBlock.intro (by omega) (Or.inr ⟨by omega, by simp only [Int.toNat_natCast]; omega⟩) ?_
  rw [Int.toNat_natCast, BitVec.ofInt_natCast]
  exact ⟨_, List.length_replicate .., h⟩

/-- `workperm` reallocated. -/
theorem wz_of_zw {nb : NaugraphF → Int} {p : Nat} {m : Mem 64} (hp : p + 4 * n ≤ 2 ^ 47)
    (h : (Zeros (4 * n) (BitVec.ofNat 64 p) ⋆ ZW nb) m) :
    (WZ (setF (setF nb .workpermSz n) .workperm p) ⋆ Junk) m := by
  have h' := sep_mono (fun _ h => dyn_of_zeros hp h) (fun _ h => h) h
  simp only [WZ, ZW, setF, reduceCtorEq, ↓reduceIte] at h' ⊢
  have e : (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      (DynBlock 4 (n : Int) (p : Int) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset)) ⋆ Junk) =
      (DynBlock 4 (n : Int) (p : Int) ⋆ (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
        (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ Junk))) := by ac_rfl
  rw [e]; exact h'

/-- `bucket` reallocated. -/
theorem wz_of_zb {nb : NaugraphF → Int} {p : Nat} {m : Mem 64} (hp : p + 4 * (n + 2) ≤ 2 ^ 47)
    (h : (Zeros (4 * (n + 2)) (BitVec.ofNat 64 p) ⋆ ZB nb) m) :
    (WZ (setF (setF nb .bucketSz ((n : Int) + 2)) .bucket p) ⋆ Junk) m := by
  have h' := sep_mono (fun _ h => dyn_of_zeros hp h) (fun _ h => h) h
  simp only [WZ, ZB, setF, reduceCtorEq, ↓reduceIte] at h' ⊢
  push_cast at h'
  have e : (DynBlock 4 ((n : Int) + 2) (p : Int) ⋆ (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆
      DynBlock 8 (nb .worksetSz) (nb .workset)) ⋆ Junk) =
      (DynBlock 4 ((n : Int) + 2) (p : Int) ⋆ (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆
        (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ Junk))) := by ac_rfl
  rw [e]; exact h'

/-- `L408851` (index 26): `workperm` holds at least `n` ints. -/
def At26 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (s : MachineData) : Prop :=
  ∃ b nb, PS E st w b nb (WZ nb ⋆ Junk) s ∧ (n : Int) ≤ nb .workpermSz ∧
    nb .dnworkSz = dnSz ∧ nb .dnwork = dn

/-- `L40886e` (index 33): `bucket` holds at least `n + 2` ints too. -/
def At33 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (s : MachineData) : Prop :=
  ∃ b nb, PS E st w b nb (WZ nb ⋆ Junk) s ∧ (n : Int) ≤ nb .workpermSz ∧
    (n : Int) + 2 ≤ nb .bucketSz ∧ nb .dnworkSz = dnSz ∧ nb .dnwork = dn

/-- `L40882d` (index 19) or after `free(workperm)` (index 586): `workperm` abandoned,
`rbx = n`. -/
def AtW (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (s : MachineData) : Prop :=
  ∃ b nb, PS E st w b nb (ZW nb) s ∧ s.regs.rbx.toBitVec = BitVec.ofNat 64 n ∧
    nb .dnworkSz = dnSz ∧ nb .dnwork = dn

/-- `L40906f` (index 565) or after `free(bucket)` (index 579): `bucket` abandoned,
`rbx = n + 2`. -/
def AtB (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (s : MachineData) : Prop :=
  ∃ b nb, PS E st w b nb (ZB nb) s ∧ s.regs.rbx.toBitVec = BitVec.ofNat 64 (n + 2) ∧
    (n : Int) ≤ nb .workpermSz ∧ nb .dnworkSz = dnSz ∧ nb .dnwork = dn

/-- At a call from the body to `free` or `nauty_zalloc` (after the `call` pushed `ret`):
`rsp = a - 8`, the memory `PMem` with the return address in its slot. -/
structure AtCall (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (nb : NaugraphF → Int) (Z : Mem 64 → Prop) (d : Nat) (R : Mem 64 → Prop) (ret : Int64)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = E.a - 8
  df : s.df = false
  rom : s.rom = denseImage.romMem
  abs : Absent bitTbl 512 s.dmem
  mem : s.dmem =⋆ RetCell ret (E.a - 8) ⋆ (Reserve 24 (E.a - 8) ⋆ (Heap ⋆ CR E st w b nb Z d R))
  sl : Sl0 E b
  r12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 E.level

/-- At `free(workperm)` (from index 585, returning to 586). -/
def FreeW (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (A : Nat → Int64) (s : MachineData) : Prop :=
  ∃ b nb, AtCall E st w b nb (ZW nb) d R (A 586) s ∧ s.regs.rbx.toBitVec = BitVec.ofNat 64 n ∧
    nb .dnworkSz = dnSz ∧ nb .dnwork = dn

/-- At `nauty_zalloc(4 n)` for `workperm` (from index 22, returning to 23). -/
def ZallocW (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (A : Nat → Int64) (s : MachineData) : Prop :=
  ∃ b nb, AtCall E st w b (setF nb .workpermSz n) (ZW nb) d R (A 23) s ∧
    s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * n) ∧ nb .dnworkSz = dnSz ∧ nb .dnwork = dn

/-- At `free(bucket)` (from index 578, returning to 579). -/
def FreeB (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (A : Nat → Int64) (s : MachineData) : Prop :=
  ∃ b nb, AtCall E st w b nb (ZB nb) d R (A 579) s ∧
    s.regs.rbx.toBitVec = BitVec.ofNat 64 (n + 2) ∧ (n : Int) ≤ nb .workpermSz ∧
    nb .dnworkSz = dnSz ∧ nb .dnwork = dn

/-- At `nauty_zalloc(4 (n + 2))` for `bucket` (from index 568, returning to 569). -/
def ZallocB (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (A : Nat → Int64) (s : MachineData) : Prop :=
  ∃ b nb, AtCall E st w b (setF nb .bucketSz (n + 2)) (ZB nb) d R (A 569) s ∧
    s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * (n + 2)) ∧ (n : Int) ≤ nb .workpermSz ∧
    nb .dnworkSz = dnSz ∧ nb .dnwork = dn

/-- Back from `nauty_zalloc(4 n)` (index 23): the block `p` of zeros. -/
def BackW (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (s : MachineData) :
    Prop :=
  ∃ b nb p, PS E st w b (setF nb .workpermSz n) (Zeros (4 * n) (BitVec.ofNat 64 p) ⋆ ZW nb) s ∧
    s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧ 0 < p ∧ p + 4 * n ≤ 2 ^ 47 ∧
    nb .dnworkSz = dnSz ∧ nb .dnwork = dn

/-- Back from `nauty_zalloc(4 (n + 2))` (index 569). -/
def BackB (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (s : MachineData) :
    Prop :=
  ∃ b nb p, PS E st w b (setF nb .bucketSz (n + 2))
      (Zeros (4 * (n + 2)) (BitVec.ofNat 64 p) ⋆ ZB nb) s ∧
    s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧ 0 < p ∧ p + 4 * (n + 2) ≤ 2 ^ 47 ∧
    (n : Int) ≤ nb .workpermSz ∧ nb .dnworkSz = dnSz ∧ nb .dnwork = dn

/-- Where the prologue ends: `L4088bf` (index 47, `*numcells < n`, `rax = bit[0]`) or `L409014`
(index 538, `rax = *numcells`), with the initial slots `hint`, `maxpos`, `code`, `lab8` and
`r15d = level`. -/
def Fin (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (A : Nat → Int64)
    (m : MachineState) : Prop :=
  ∃ b nb, PS E st w b nb (WZ nb ⋆ Junk) m.data ∧ (n : Int) ≤ nb .workpermSz ∧
    (n : Int) + 2 ≤ nb .bucketSz ∧ nb .dnworkSz = dnSz ∧ nb .dnwork = dn ∧
    BitVec.ofInt 64 (b .lab8) = E.pl + 8#64 ∧
    BitVec.ofInt 64 (b .code) = BitVec.ofNat 64 st.numcells ∧
    BitVec.ofInt 32 (b .hint) = 0#32 ∧ BitVec.ofInt 32 (b .maxpos) = 0#32 ∧
    m.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 E.level ∧
    ((m.pc = A 47 ∧ st.numcells < n ∧ m.data.regs.rax.toBitVec = bitAt 0) ∨
     (m.pc = A 538 ∧ n ≤ st.numcells ∧ m.data.regs.rax.toBitVec = BitVec.ofNat 64 st.numcells))

/-- Where the first stage stops: at index 26, or at a call (`free`, `nauty_zalloc`). -/
def Out1 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (A : Nat → Int64) (m : MachineState) : Prop :=
  (m.pc = A 26 ∧ At26 E st w dnSz dn m.data) ∨
  (m.pc = A 586 + -29348 ∧ FreeW E st w dnSz dn d R A m.data) ∨
  (m.pc = A 23 + -26657 ∧ ZallocW E st w dnSz dn d R A m.data)

/-- At `nauty_zalloc(4 n)` for `workperm` (returning to 23). -/
def ZW1 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (A : Nat → Int64) (m : MachineState) : Prop :=
  m.pc = A 23 + -26657 ∧ ZallocW E st w dnSz dn d R A m.data

/-- At `nauty_zalloc(4 (n + 2))` for `bucket` (returning to 569). -/
def ZB1 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (A : Nat → Int64) (m : MachineState) : Prop :=
  m.pc = A 569 + -28771 ∧ ZallocB E st w dnSz dn d R A m.data

/-- Where the second stage (from index 26) stops: the init block's end, or one of
`bucket`'s calls. -/
def Out2 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (A : Nat → Int64) (m : MachineState) : Prop :=
  Fin E st w dnSz dn A m ∨
  (m.pc = A 579 + -29324 ∧ FreeB E st w dnSz dn d R A m.data) ∨
  (m.pc = A 569 + -28771 ∧ ZallocB E st w dnSz dn d R A m.data)

theorem bk_facts {E : Env n} {st : RefineSt n} {w : BitVec 64} {b : FrameF → Int}
    {nb : NaugraphF → Int} {m : Mem 64} (h : m =⋆ PMem E st w b nb (WZ nb ⋆ Junk)) :
    0 ≤ nb .bucketSz ∧ nb .bucketSz < 2 ^ 62 := by
  obtain ⟨F, hF⟩ : ∃ F, m =⋆ DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ F := by
    simp only [PMem, BodyS, WZ] at h; exact ⟨_, by ecancel⟩
  obtain ⟨_, _, _, _, ⟨h0, h1, _⟩, _⟩ := hF
  refine ⟨h0, ?_⟩
  rcases h1 with h1 | h1 <;> omega

theorem sl0_set4 {E : Env n} {b : FrameF → Int} (h : Sl0 E b) {v1 v2 v3 v4 : Int} :
    Sl0 E (setF (setF (setF (setF b .hint v1) .maxpos v2) .lab8 v3) .code v4) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  constructor <;> simpa [setF]

/-- Close the frame-value goals at the end of the init block. -/
macro "fin_vals" : tactic => `(tactic| (simp (config := { zetaDelta := true }) [setF,
  show FrameF.code.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt,
  BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> try bv_omega))

section Blocks
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 4000000 in
/-- `L40882d: lea 0(,%rbx,4), %rdi; mov %rbx, workperm_sz; call nauty_zalloc`. -/
theorem wp_alloc (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (hR : RestCut E d R)
    (hrip : Rip fun j => refine1Prog.toExecutable.addrOf j) (hn : n < 2 ^ 30)
    (s : MachineData) (h : AtW E st w dnSz dn s) :
    Eventually (step1 refine1Prog.toExecutable)
      (ZW1 E st w dnSz dn d R fun j => refine1Prog.toExecutable.addrOf j)
      ⟨s, refine1Prog.toExecutable.addrOf 19⟩ := by
  obtain ⟨b, nb, hP, hrbx, hd1, hd2⟩ := h
  have hrsp := hP.rsp
  have hvn : s.regs.rbx.toBitVec.toInt = (n : Int) := by rw [hrbx, p_toInt64 (by omega)]
  have r22 : (refine1Prog.toExecutable.addrOf 22 + 162676).toBitVec = 0x4303b0#64 := hrip.r22
  obtain ⟨Fw, hw⟩ := nb_load hP.mem .workpermSz
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r22]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  obtain ⟨hm1, habs1⟩ := nb_store' hP.mem hP.abs .workpermSz hA
    (by simp only [address_size, rip_addr, r22]; rfl)
  clear hA
  rw [hvn] at hm1
  rw [pmem_cut hR] at hm1
  obtain ⟨bs, hbs, hmc⟩ := Owned.elim hm1
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hmc (by paddr)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = E.a - 8 := by simp (config := { zetaDelta := true }) only; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, b, nb, ⟨rfl, hP.df, hP.rom, habs1.store hmc hbs _,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _, hP.sl, hP.r12⟩, ?_, hd1, hd2⟩
  dsimp only
  simp only [address_size, ofNat_toNat_u64, ofInt_toInt_mul, ofInt_zero64, ofInt_disp_zero,
    BitVec.add_zero, BitVec.zero_add, BitVec.setWidth_eq, hrbx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 ((4 : Nat) : Int)).toNat = 4 from rfl]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The entry: six `push`es, `sub $0xa8, %rsp`, the argument copies, and `workperm`'s
`DYNALLOC1` test. -/
theorem b0 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (hR : RestCut E d R)
    (hrip : Rip fun j => refine1Prog.toExecutable.addrOf j) (hn : n < 2 ^ 30)
    (b : FrameF → Int) (nb : NaugraphF → Int)
    (hm : E.t.dmem =⋆ PMem E st w b nb (WZ nb ⋆ Junk)) (habs : Absent bitTbl 512 E.t.dmem)
    (hF : B0Facts E nb dnSz dn) :
    Eventually (step1 refine1Prog.toExecutable)
      (Out1 E st w dnSz dn d R fun j => refine1Prog.toExecutable.addrOf j)
      ⟨E.t, refine1Prog.toExecutable.addrOf 0⟩ := by
  generalize hZ' : WZ nb ⋆ Junk = Z at hm
  have hZ : MEq (WZ nb ⋆ Junk) Z := hZ'
  clear hZ'
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm .sR15) (by simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a0
  have ha0 : a0 = E.a + BitVec.ofNat 64 FrameF.sR15.off := by
    simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega
  clear_value a0; subst ha0
  obtain ⟨hm0, habs0⟩ := slot_st hm habs .sR15 rfl (k := 8) rfl E.t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm0 at hm0 habs0 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm0 .sR14) (by simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = E.a + BitVec.ofNat 64 FrameF.sR14.off := by
    simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega
  clear_value a1; subst ha1
  obtain ⟨hm1, habs1⟩ := slot_st hm0 habs0 .sR14 rfl (k := 8) rfl E.t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 habs1 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm1 .sR13) (by simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = E.a + BitVec.ofNat 64 FrameF.sR13.off := by
    simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega
  clear_value a2; subst ha2
  obtain ⟨hm2, habs2⟩ := slot_st hm1 habs1 .sR13 rfl (k := 8) rfl E.t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 habs2 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm2 .sR12) (by simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = E.a + BitVec.ofNat 64 FrameF.sR12.off := by
    simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega
  clear_value a3; subst ha3
  obtain ⟨hm3, habs3⟩ := slot_st hm2 habs2 .sR12 rfl (k := 8) rfl E.t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 habs3 ⊢
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm3 .sRbp) (by simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = E.a + BitVec.ofNat 64 FrameF.sRbp.off := by
    simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega
  clear_value a4; subst ha4
  obtain ⟨hm4, habs4⟩ := slot_st hm3 habs3 .sRbp rfl (k := 8) rfl E.t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 habs4 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm4 .sRbx) (by simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = E.a + BitVec.ofNat 64 FrameF.sRbx.off := by
    simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega
  clear_value a5; subst ha5
  obtain ⟨hm5, habs5⟩ := slot_st hm4 habs4 .sRbx rfl (k := 8) rfl E.t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 habs5 ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i vsp _
  have hvsp : vsp = E.a := by simp (config := { zetaDelta := true }) only [FrameF.off]; bv_omega
  clear_value vsp; subst hvsp
  have r9 : (refine1Prog.toExecutable.addrOf 9 + 162741).toBitVec = 0x4303b0#64 := hrip.r9
  obtain ⟨Fw, hw⟩ := nb_load hm5 .workpermSz
  obtain ⟨bs, Fn, hbl, hbv, hbs⟩ := n_load hm5
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r9]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq hbs (by paddr)
  case h_len => exact hbl
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm5 .g) (by paddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm5 _ 8 _ = dm6
  obtain ⟨hm6, habs6⟩ := slot_st' hm5 habs5 .g hA (by paddr) rfl
  clear hA
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm6 .lab) (by paddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm6 _ 8 _ = dm7
  obtain ⟨hm7, habs7⟩ := slot_st' hm6 habs6 .lab hA (by paddr) rfl
  clear hA
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm7 .ptn) (by paddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm7 _ 8 _ = dm8
  obtain ⟨hm8, habs8⟩ := slot_st' hm7 habs7 .ptn hA (by paddr) rfl
  clear hA
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm8 .nc) (by paddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm8 _ 8 _ = dm9
  obtain ⟨hm9, habs9⟩ := slot_st' hm8 habs8 .nc hA (by paddr) rfl
  clear hA
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm9 .cnt) (by paddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm9 _ 8 _ = dm10
  obtain ⟨hm10, habs10⟩ := slot_st' hm9 habs9 .cnt hA (by paddr) rfl
  clear hA
  obtain ⟨hdf, hrom, hrdi, hrsi, hrdx, hr8, hr9, hrcx, hd1, hd2, hc0, hc1⟩ := hF
  have hr12 : (BitVec.setWidth 64 (BitVec.ofNat 32 E.t.regs.rcx.toNat)).setWidth 32 =
      BitVec.ofNat 32 E.level := by rw [setWidth_setWidth32, p_ofNat32, hrcx]
  have hsl : Sl0 E (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF b
      FrameF.sR15 E.t.regs.r15.toBitVec.toInt) FrameF.sR14 E.t.regs.r14.toBitVec.toInt)
      FrameF.sR13 E.t.regs.r13.toBitVec.toInt) FrameF.sR12 E.t.regs.r12.toBitVec.toInt)
      FrameF.sRbp E.t.regs.rbp.toBitVec.toInt) FrameF.sRbx E.t.regs.rbx.toBitVec.toInt)
      FrameF.g E.t.regs.rdi.toBitVec.toInt) FrameF.lab E.t.regs.rsi.toBitVec.toInt)
      FrameF.ptn E.t.regs.rdx.toBitVec.toInt) FrameF.nc E.t.regs.r8.toBitVec.toInt)
      FrameF.cnt E.t.regs.r9.toBitVec.toInt) := by
    constructor <;> simp [setF, hrdi, hrsi, hrdx, hr8, hr9]
  generalize setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF b
      FrameF.sR15 E.t.regs.r15.toBitVec.toInt) FrameF.sR14 E.t.regs.r14.toBitVec.toInt)
      FrameF.sR13 E.t.regs.r13.toBitVec.toInt) FrameF.sR12 E.t.regs.r12.toBitVec.toInt)
      FrameF.sRbp E.t.regs.rbp.toBitVec.toInt) FrameF.sRbx E.t.regs.rbx.toBitVec.toInt)
      FrameF.g E.t.regs.rdi.toBitVec.toInt) FrameF.lab E.t.regs.rsi.toBitVec.toInt)
      FrameF.ptn E.t.regs.rdx.toBitVec.toInt) FrameF.nc E.t.regs.r8.toBitVec.toInt)
      FrameF.cnt E.t.regs.r9.toBitVec.toInt = b1 at hsl hm10
  have hrbx : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes bs)) = BitVec.ofNat 64 n := by
    rw [hbv, BitVec.ofInt_natCast, p_sext (by omega)]
  have hrax : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (nb NaugraphF.workpermSz))) =
      BitVec.ofInt 64 (nb .workpermSz) := ofInt_ofBytes_toBytes 64 8 rfl _
  simp only [hrbx, hrax]
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 n - BitVec.ofInt 64 (nb .workpermSz) := by
    simp (config := { zetaDelta := true }) only [hrbx, hrax, ofNat_toNat_bv, ofNat_toNat_shr0']
  clear_value v; subst hv
  simp only [ofNat_toNat_bv, p_jbe]
  have hcn : (BitVec.ofInt 64 (nb .workpermSz)).toNat = (nb .workpermSz).toNat :=
    p_toNat_ofInt hc0 hc1
  have hn64 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  rw [hn64, hcn]
  by_cases hle : n ≤ (nb .workpermSz).toNat
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    unfold MEq at hZ; subst hZ
    exact .done _ (Or.inl ⟨rfl, b1, nb, ⟨rfl, hdf, hrom, habs10, hm10, hsl, hr12⟩, by omega, hd1,
      hd2⟩)
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    unfold MEq at hZ; subst hZ
    have hmw := pmem_mono (fun _ h => zw_of_wz h) hm10
    clear hm10
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofInt 64 (nb .workpermSz) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.and_self, ofNat_toNat_bv]
    clear_value vt; subst hvt
    by_cases hc : nb .workpermSz = 0
    · have hz : (BitVec.ofInt 64 (nb .workpermSz) == BitVec.zero 64) = true := by
        rw [hc]; rfl
      simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ (fun _ h => Or.inr (Or.inr h)) (wp_alloc E st w dnSz dn d R hR hrip hn _
        ⟨b1, nb, ⟨rfl, hdf, hrom, habs10, hmw, hsl, hr12⟩, rfl, hd1, hd2⟩)
    · have hz : (BitVec.ofInt 64 (nb .workpermSz) == BitVec.zero 64) = false := by
        apply bv_ne_zero; rw [hcn]; omega
      simp only [hz, Bool.not_false, ↓reduceIte]
      have r585 : (refine1Prog.toExecutable.addrOf 585 + 160505).toBitVec = 0x4303b8#64 :=
        hrip.r585
      obtain ⟨Fp, hp⟩ := nb_load hmw .workperm
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [address_size, rip_addr, r585]
        exact sep_at_eq hp rfl
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      have hmw' : dm10 =⋆ PMem E st w b1 nb (ZW nb) := hmw
      rw [pmem_cut hR] at hmw'
      obtain ⟨bs, hbs, hmc⟩ := Owned.elim hmw'
      sym =>
      kstep 1
      case h_mem => tactic => exact sep_at_eq hmc (by paddr)
      case h_len => exact hbs
      kstep 0
      tactic =>
      rename_i r8
      have hr8 : r8 = E.a - 8 := by simp (config := { zetaDelta := true }) only; bv_omega
      clear_value r8; subst hr8
      exact .done _ (Or.inr (Or.inl ⟨rfl, b1, nb, ⟨rfl, hdf, hrom, habs10.store hmc hbs _,
        Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _, hsl, hr12⟩, rfl, hd1, hd2⟩))

/-- After `free(workperm)` (index 586): `jmp L40882d`, then `wp_alloc`. -/
theorem af1 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (hR : RestCut E d R)
    (hrip : Rip fun j => refine1Prog.toExecutable.addrOf j) (hn : n < 2 ^ 30)
    (s : MachineData) (h : AtW E st w dnSz dn s) :
    Eventually (step1 refine1Prog.toExecutable)
      (ZW1 E st w dnSz dn d R fun j => refine1Prog.toExecutable.addrOf j)
      ⟨s, refine1Prog.toExecutable.addrOf 586⟩ := by
  sym => kstep 1; tactic =>
  exact wp_alloc E st w dnSz dn d R hR hrip hn _ h

set_option maxHeartbeats 4000000 in
/-- Back from `nauty_zalloc` (index 23): `mov %rax, workperm; test %rax, %rax; je L409093`
(`alloc_error`, not taken: the block is not `NULL`). -/
theorem az1 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int)
    (hrip : Rip fun j => refine1Prog.toExecutable.addrOf j) (hn : n < 2 ^ 30)
    (s : MachineData) (h : BackW E st w dnSz dn s) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun m => m.pc = refine1Prog.toExecutable.addrOf 26 ∧ At26 E st w dnSz dn m.data)
      ⟨s, refine1Prog.toExecutable.addrOf 23⟩ := by
  obtain ⟨b, nb, p, hP, hrax, hp0, hp1, hd1, hd2⟩ := h
  have r24 : (refine1Prog.toExecutable.addrOf 24 + 162672).toBitVec = 0x4303b8#64 := hrip.r24
  have hpv : s.regs.rax.toBitVec.toInt = (p : Int) := by rw [hrax, p_toInt64 (by omega)]
  obtain ⟨Fw, hw⟩ := nb_load hP.mem .workperm
  have hmP := hP.mem
  have habsP := hP.abs
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r24]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  obtain ⟨hm1, habs1⟩ := nb_store' hmP habsP .workperm hA
    (by simp only [address_size, rip_addr, r24]; rfl)
  clear hA
  rw [hpv] at hm1
  sym => kstep 2; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self, ofNat_toNat_bv, hrax]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    apply bv_ne_zero; rw [BitVec.toNat_ofNat]; omega
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  refine .done _ ⟨rfl, b, _, ⟨hP.rsp, hP.df, hP.rom, habs1,
    pmem_mono (fun _ h => wz_of_zw hp1 h) hm1, hP.sl, hP.r12⟩, ?_, ?_, ?_⟩
  · simp [setF]
  · simp [setF, hd1]
  · simp [setF, hd2]

set_option maxHeartbeats 4000000 in
/-- `L40886e`: the initial `hint`, `maxpos`, `lab + 1` (slot `lab8`), `code = *numcells`, and
the loop test `*numcells < n` (index 46: `jge L4090ae`, then `L409014`). -/
theorem b33 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (hn : n < 2 ^ 30)
    (hnc : st.numcells ≤ n) (s : MachineData) (h : At33 E st w dnSz dn s) :
    Eventually (step1 refine1Prog.toExecutable)
      (Fin E st w dnSz dn fun j => refine1Prog.toExecutable.addrOf j)
      ⟨s, refine1Prog.toExecutable.addrOf 33⟩ := by
  obtain ⟨b, nb, hP, hw1, hb1, hd1, hd2⟩ := h
  have hrsp := hP.rsp
  have hm := hP.mem
  have habs := hP.abs
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm .nc) (by paddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm .lab) (by paddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm .hint) (by paddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  obtain ⟨hm1, habs1⟩ := slot_st' hm habs .hint hA (by paddr) rfl
  clear hA
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq (frame_load hm1 .maxpos) (by paddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm1 _ 4 _ = dm2
  obtain ⟨hm2, habs2⟩ := slot_st' hm1 habs1 .maxpos hA (by paddr) rfl
  clear hA
  have hncv : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes FrameF.nc.width (b FrameF.nc))) = E.pnc := by
    rw [show FrameF.nc.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hP.sl.nc
  have hlabv : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes FrameF.lab.width (b FrameF.lab))) =
      E.pl := by
    rw [show FrameF.lab.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hP.sl.lab
  simp only [hncv, hlabv]
  obtain ⟨Fc, hc⟩ := nc_load hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hc ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm2 .lab8) (by paddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm2 _ 8 _ = dm3
  obtain ⟨hm3, habs3⟩ := slot_st' hm2 habs2 .lab8 hA (by paddr) rfl
  clear hA
  have hn31 : st.numcells < 2 ^ 31 := by omega
  have hraxv : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (st.numcells : Int))))
      = BitVec.ofNat 64 st.numcells := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, p_sext hn31]
  simp only [hraxv]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm3 .code) (by paddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm3 _ 8 _ = dm4
  obtain ⟨hm4, habs4⟩ := slot_st' hm3 habs3 .code hA (by paddr) rfl
  clear hA
  obtain ⟨bs, Fn, hbl, hbv, hbm⟩ := n_load hm4
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq hbm ?_
    have := hrsp
    paddr
  case h_len => exact hbl
  kstep 0
  tactic =>
  rename_i vc stc
  clear hc hbm hm hm1 hm2 hm3 hncv hlabv habs habs1 habs2 habs3
  have hnc64 : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64
      st.numcells).toNat).toNat).toNat).toNat = st.numcells := by
    simp only [BitVec.toNat_ofNat]; omega
  have hge : (stc.sf == stc.of) = decide (n ≤ st.numcells) := by
    simp (config := { zetaDelta := true }) only [stc, vc, hnc64, hbv, BitVec.ofInt_natCast]
    rw [cond_ge32, toInt_ofNat32 hn31, toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_le]
  clear_value stc vc
  sym =>
  kstep 1
  tactic =>
  have hsl := hP.sl
  have hr12 := hP.r12
  have hdf := hP.df
  have hrom := hP.rom
  clear hP
  have hr15 : (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r12.toNat)).setWidth 32 =
      BitVec.ofNat 32 E.level := by rw [setWidth_setWidth32, p_ofNat32, hr12]
  simp only [hge]
  by_cases hle : n ≤ st.numcells
  · simp only [hle, decide_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic => exact sep_at_eq (frame_load hm4 .code) (by paddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    kstep 0
    tactic =>
    refine .done _ ⟨_, nb, ⟨hrsp, hdf, hrom, habs4, hm4, ?_, hr12⟩, hw1, hb1, hd1, hd2, ?_, ?_, ?_,
      ?_, hr15, Or.inr ⟨rfl, hle, ?_⟩⟩
    · exact sl0_set4 hsl
    all_goals fin_vals
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine .done _ ⟨_, nb, ⟨hrsp, hdf, hrom, habs4, hm4, ?_, hr12⟩, hw1, hb1, hd1, hd2, ?_, ?_, ?_,
      ?_, hr15, Or.inl ⟨rfl, by omega, rfl⟩⟩
    · exact sl0_set4 hsl
    all_goals fin_vals

set_option maxHeartbeats 4000000 in
/-- `L40906f` (index 565): `lea 0(,%rbx,4), %rdi; mov %rbx, bucket_sz; call nauty_zalloc`. -/
theorem bk_alloc (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (hR : RestCut E d R)
    (hrip : Rip fun j => refine1Prog.toExecutable.addrOf j) (hn : n < 2 ^ 30)
    (s : MachineData) (h : AtB E st w dnSz dn s) :
    Eventually (step1 refine1Prog.toExecutable)
      (ZB1 E st w dnSz dn d R fun j => refine1Prog.toExecutable.addrOf j)
      ⟨s, refine1Prog.toExecutable.addrOf 565⟩ := by
  obtain ⟨b, nb, hP, hrbx, hw1, hd1, hd2⟩ := h
  have hrsp := hP.rsp
  have hvn : s.regs.rbx.toBitVec.toInt = (n : Int) + 2 := by
    rw [hrbx, p_toInt64 (by omega)]; push_cast; rfl
  have r568 : (refine1Prog.toExecutable.addrOf 568 + 160546).toBitVec = 0x4303a0#64 := hrip.r568
  obtain ⟨Fw, hw⟩ := nb_load hP.mem .bucketSz
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r568]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  obtain ⟨hm1, habs1⟩ := nb_store' hP.mem hP.abs .bucketSz hA
    (by simp only [address_size, rip_addr, r568]; rfl)
  clear hA
  rw [hvn] at hm1
  rw [pmem_cut hR] at hm1
  obtain ⟨bs, hbs, hmc⟩ := Owned.elim hm1
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hmc (by paddr)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = E.a - 8 := by simp (config := { zetaDelta := true }) only; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, b, nb, ⟨rfl, hP.df, hP.rom, habs1.store hmc hbs _,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _, hP.sl, hP.r12⟩, ?_, hw1, hd1, hd2⟩
  dsimp only
  simp only [address_size, ofNat_toNat_u64, ofInt_toInt_mul, ofInt_zero64, ofInt_disp_zero,
    BitVec.add_zero, BitVec.zero_add, BitVec.setWidth_eq, hrbx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 ((4 : Nat) : Int)).toNat = 4 from rfl]
  omega

/-- After `free(bucket)` (index 579): `jmp L40906f`, then `bk_alloc`. -/
theorem af2 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (hR : RestCut E d R)
    (hrip : Rip fun j => refine1Prog.toExecutable.addrOf j) (hn : n < 2 ^ 30)
    (s : MachineData) (h : AtB E st w dnSz dn s) :
    Eventually (step1 refine1Prog.toExecutable)
      (ZB1 E st w dnSz dn d R fun j => refine1Prog.toExecutable.addrOf j)
      ⟨s, refine1Prog.toExecutable.addrOf 579⟩ := by
  sym => kstep 1; tactic =>
  exact bk_alloc E st w dnSz dn d R hR hrip hn _ h

set_option maxHeartbeats 4000000 in
/-- Back from `nauty_zalloc` (index 569): `mov %rax, bucket; test %rax, %rax; jne L40886e`
(taken: the block is not `NULL`, so `alloc_error` at 572-574 is not reached), then `b33`. -/
theorem az2 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int)
    (hrip : Rip fun j => refine1Prog.toExecutable.addrOf j) (hn : n < 2 ^ 30)
    (hnc : st.numcells ≤ n) (s : MachineData) (h : BackB E st w dnSz dn s) :
    Eventually (step1 refine1Prog.toExecutable)
      (Fin E st w dnSz dn fun j => refine1Prog.toExecutable.addrOf j)
      ⟨s, refine1Prog.toExecutable.addrOf 569⟩ := by
  obtain ⟨b, nb, p, hP, hrax, hp0, hp1, hw1, hd1, hd2⟩ := h
  have r570 : (refine1Prog.toExecutable.addrOf 570 + 160542).toBitVec = 0x4303a8#64 := hrip.r570
  have hpv : s.regs.rax.toBitVec.toInt = (p : Int) := by rw [hrax, p_toInt64 (by omega)]
  obtain ⟨Fw, hw⟩ := nb_load hP.mem .bucket
  have hmP := hP.mem
  have habsP := hP.abs
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r570]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  obtain ⟨hm1, habs1⟩ := nb_store' hmP habsP .bucket hA
    (by simp only [address_size, rip_addr, r570]; rfl)
  clear hA
  rw [hpv] at hm1
  sym => kstep 2; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self, ofNat_toNat_bv, hrax]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    apply bv_ne_zero; rw [BitVec.toNat_ofNat]; omega
  simp only [hz, Bool.not_false, ↓reduceIte]
  sym => kstep 0; tactic =>
  refine b33 E st w dnSz dn hn hnc _ ⟨b, _, ⟨hP.rsp, hP.df, hP.rom, habs1,
    pmem_mono (fun _ h => wz_of_zb hp1 h) hm1, hP.sl, hP.r12⟩, ?_, ?_, ?_, ?_⟩
  · simp [setF, hw1]
  · simp [setF]
  · simp [setF, hd1]
  · simp [setF, hd2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L408851` (index 26): `bucket`'s `DYNALLOC1` test (`ja L40906a` when `n + 2 > bucket_sz`;
then `free(bucket)` unless `bucket_sz = 0`). -/
theorem b26 (E : Env n) (st : RefineSt n) (w : BitVec 64) (dnSz dn : Int) (d : Nat)
    (R : Mem 64 → Prop) (hR : RestCut E d R)
    (hrip : Rip fun j => refine1Prog.toExecutable.addrOf j) (hn : n < 2 ^ 30)
    (hnc : st.numcells ≤ n) (s : MachineData) (h : At26 E st w dnSz dn s) :
    Eventually (step1 refine1Prog.toExecutable)
      (Out2 E st w dnSz dn d R fun j => refine1Prog.toExecutable.addrOf j)
      ⟨s, refine1Prog.toExecutable.addrOf 26⟩ := by
  obtain ⟨b, nb, hP, hw1, hd1, hd2⟩ := h
  have hrsp := hP.rsp
  have hm := hP.mem
  have habs := hP.abs
  have hsl := hP.sl
  have hr12 := hP.r12
  have hdf := hP.df
  have hrom := hP.rom
  clear hP
  obtain ⟨hc0, hc1⟩ := bk_facts hm
  have r30 : (refine1Prog.toExecutable.addrOf 30 + 162622).toBitVec = 0x4303a0#64 := hrip.r30
  obtain ⟨bs, Fn, hbl, hbv, hbm⟩ := n_load hm
  obtain ⟨Fw, hw⟩ := nb_load hm .bucketSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hbm ?_
    have := hrsp
    paddr
  case h_len => exact hbl
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r30]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
    BitVec.setWidth_eq, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero,
    p_ofInt_i64, Int64.toBitVec_ofNat, ofInt_ofBytes_toBytes 64 8 rfl]
  simp only [hbv, BitVec.ofInt_natCast, p_lea2 hn, Nat.shiftRight_zero, ofNat_toNat_bv]
  sym => kstep 1; tactic =>
  simp only [p_ja]
  have hcn : (BitVec.ofInt 64 (nb .bucketSz)).toNat = (nb .bucketSz).toNat :=
    p_toNat_ofInt hc0 hc1
  have hn64 : (BitVec.ofNat 64 (n + 2)).toNat = n + 2 := by rw [BitVec.toNat_ofNat]; omega
  rw [hn64, hcn]
  by_cases hle : (nb .bucketSz).toNat < n + 2
  · simp only [hle, decide_true, ↓reduceIte]
    have hmw := pmem_mono (fun _ h => zb_of_wz h) hm
    clear hm hbm hw
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofInt 64 (nb .bucketSz) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.and_self, ofNat_toNat_bv]
    clear_value vt; subst hvt
    by_cases hc : nb .bucketSz = 0
    · have hz : (BitVec.ofInt 64 (nb .bucketSz) == BitVec.zero 64) = true := by
        rw [hc]; rfl
      simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ (fun _ h => Or.inr (Or.inr h)) (bk_alloc E st w dnSz dn d R hR hrip hn _
        ⟨b, nb, ⟨hrsp, hdf, hrom, habs, hmw, hsl, hr12⟩, rfl, hw1, hd1, hd2⟩)
    · have hz : (BitVec.ofInt 64 (nb .bucketSz) == BitVec.zero 64) = false := by
        apply bv_ne_zero; rw [hcn]; omega
      simp only [hz, Bool.not_false, ↓reduceIte]
      have r578 : (refine1Prog.toExecutable.addrOf 578 + 160513).toBitVec = 0x4303a8#64 :=
        hrip.r578
      obtain ⟨Fp, hp⟩ := nb_load hmw .bucket
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [address_size, rip_addr, r578]
        exact sep_at_eq hp rfl
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      have hmw' : s.dmem =⋆ PMem E st w b nb (ZB nb) := hmw
      rw [pmem_cut hR] at hmw'
      obtain ⟨bs, hbs, hmc⟩ := Owned.elim hmw'
      sym =>
      kstep 1
      case h_mem => tactic => exact sep_at_eq hmc (by paddr)
      case h_len => exact hbs
      kstep 0
      tactic =>
      rename_i r8
      have hr8 : r8 = E.a - 8 := by simp (config := { zetaDelta := true }) only; bv_omega
      clear_value r8; subst hr8
      exact .done _ (Or.inr (Or.inl ⟨rfl, b, nb, ⟨rfl, hdf, hrom, habs.store hmc hbs _,
        Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _, hsl, hr12⟩, rfl, hw1, hd1, hd2⟩))
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine eventually_weaken _ _ _ _ (fun _ h => Or.inl h) (b33 E st w dnSz dn hn hnc _
      ⟨b, nb, ⟨hrsp, hdf, hrom, habs, hm, hsl, hr12⟩, hw1, by omega, hd1, hd2⟩)

end Blocks

end Track4.Fn.Refine1.Pro
