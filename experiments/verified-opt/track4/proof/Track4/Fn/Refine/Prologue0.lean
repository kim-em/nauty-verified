import Track4.Fn.Refine.State
import Track4.Fn.Free

/-!
# `refine`'s prologue: memory, states and addresses

The prologue (directives 0 to 49 and the out-of-line `DYNALLOC1` blocks 683 to 708) touches the
frame, naugraph.c's statics, the callees' stack and the stack arguments: `pr_PM` puts those in
front of the rest `G` (behind the heap, which the `nauty_zalloc` calls need). `pr_B` is a state
in the body (`rsp` at the frame), `pr_K` one at a callee's entry (the return address pushed).
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList DynBlock)
open Track4.RefineC (StackArgs)

/-! ## Memory -/

/-- The prologue's memory: the frame, naugraph.c's statics, the callees' stack, the stack
arguments, the heap, and the rest `G`. -/
abbrev pr_PM (P : RP) (fr : RF → Int) (nb : NaugraphF → Int) (G : Mem 64 → Prop) :
    Mem 64 → Prop :=
  (frameR P.r).At fr ⋆ (naugraphR.At nb ⋆ (Owned 32 (P.r - 280#64) ⋆
    (StackArgs P.r P.pact P.pcode P.M P.n ⋆ (Heap ⋆ G))))

/-- At a callee's entry: the return address `ret` below the frame, the callee's `24` bytes. -/
abbrev pr_CM (P : RP) (fr : RF → Int) (nb : NaugraphF → Int) (G : Mem 64 → Prop) (ret : Int64) :
    Mem 64 → Prop :=
  RetCell ret (P.r - 256#64) ⋆ (Owned 24 (P.r - 280#64) ⋆ ((frameR P.r).At fr ⋆
    (naugraphR.At nb ⋆ (StackArgs P.r P.pact P.pcode P.M P.n ⋆ (Heap ⋆ G)))))

/-- The argument copies but `m` (`Args` without its last field). -/
structure pr_Ar (P : RP) (fr : RF → Int) : Prop where
  g : BitVec.ofInt 64 (fr .s30) = P.g
  lab : BitVec.ofInt 64 (fr .s48) = P.pl
  ptn : BitVec.ofInt 64 (fr .s60) = P.pp
  level : BitVec.ofInt 32 (fr .s58) = BitVec.ofNat 32 P.level
  nc : BitVec.ofInt 64 (fr .sa0) = P.pnc
  cnt : BitVec.ofInt 64 (fr .s80) = P.pcnt

/-- The slot of `m`. -/
def pr_Mf (P : RP) (fr : RF → Int) : Prop := BitVec.ofInt 64 (fr .sb0) = BitVec.ofNat 64 P.M

/-- A state in the body. -/
structure pr_B (t : MachineData) (P : RP) (fr : RF → Int) (nb : NaugraphF → Int)
    (G : Mem 64 → Prop) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 248#64
  df : s.df = false
  mem : s.dmem =⋆ pr_PM P fr nb G
  sv : Saved t fr
  ar : pr_Ar P fr

/-- At a callee's entry, called from the body to return to `ret`. -/
structure pr_K (t : MachineData) (P : RP) (fr : RF → Int) (nb : NaugraphF → Int)
    (G : Mem 64 → Prop) (ret : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 256#64
  df : s.df = false
  mem : s.dmem =⋆ pr_CM P fr nb G ret
  sv : Saved t fr
  ar : pr_Ar P fr

theorem pr_naugraph_width (f : NaugraphF) : naugraphR.width f = 8 := by cases f <;> rfl

theorem pr_PM_nb (P : RP) (fr : RF → Int) (nb : NaugraphF → Int) (G : Mem 64 → Prop) :
    pr_PM P fr nb G = naugraphR.At nb ⋆ ((frameR P.r).At fr ⋆ (Owned 32 (P.r - 280#64) ⋆
      (StackArgs P.r P.pact P.pcode P.M P.n ⋆ (Heap ⋆ G)))) := by
  unfold pr_PM; rw [sep_comm_l]

section MemL
variable {P : RP} {fr : RF → Int} {nb : NaugraphF → Int} {G : Mem 64 → Prop} {m : Mem 64}

theorem pr_nb_load (h : m =⋆ pr_PM P fr nb G) (f : NaugraphF) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (nb f)).At (naugraphR.addr f)) ⋆ F := by
  rw [pr_PM_nb] at h
  have := naugraphR.load h f
  rw [pr_naugraph_width] at this
  exact ⟨_, this⟩

theorem pr_nb_store (h : m =⋆ pr_PM P fr nb G) (f : NaugraphF) {x : BitVec 64} {v : Int}
    {m' : Mem 64} (hm' : m.storeInt x 8 v = m') (hx : x = naugraphR.addr f) :
    m' =⋆ pr_PM P fr (setF nb f v) G := by
  subst hm' hx
  rw [pr_PM_nb] at h ⊢
  have := naugraphR.store h f v
  rw [pr_naugraph_width] at this
  exact this

theorem pr_fr_load (h : m =⋆ pr_PM P fr nb G) (f : RF) :
    ∃ F, m =⋆ Eq ((Int.toBytes f.width (fr f)).At (P.r - 248#64 + BitVec.ofNat 64 f.off)) ⋆ F :=
  ⟨_, (frameR P.r).load h f⟩

theorem pr_fr_store (h : m =⋆ pr_PM P fr nb G) (f : RF) {x : BitVec 64} {k : Nat} {v : Int}
    {m' : Mem 64} (hm' : m.storeInt x k v = m') (hx : x = P.r - 248#64 + BitVec.ofNat 64 f.off)
    (hk : f.width = k) : m' =⋆ pr_PM P (setF fr f v) nb G := by
  subst hm' hx hk
  exact (frameR P.r).store h f v

/-- `n` (the stack argument at `r + 32`), as `movslq`/`movl` read it. -/
theorem pr_n_load (h : m =⋆ pr_PM P fr nb G) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 (P.n : Int) ∧
      (m =⋆ Eq (bs.At (P.r + 32)) ⋆ F) := by
  unfold pr_PM StackArgs at h
  exact StackInt.load (F := (frameR P.r).At fr ⋆ (naugraphR.At nb ⋆ (Owned 32 (P.r - 280#64) ⋆
    ((cell 8 (P.r + 8) (ptr P.pact) ⋆ cell 8 (P.r + 16) (ptr P.pcode) ⋆
      StackInt (P.r + 24) (P.M : Int)) ⋆ (Heap ⋆ G))))) (by ecancel)

/-- `m` (the stack argument at `r + 24`). -/
theorem pr_M_load (h : m =⋆ pr_PM P fr nb G) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 (P.M : Int) ∧
      (m =⋆ Eq (bs.At (P.r + 24)) ⋆ F) := by
  unfold pr_PM StackArgs at h
  exact StackInt.load (F := (frameR P.r).At fr ⋆ (naugraphR.At nb ⋆ (Owned 32 (P.r - 280#64) ⋆
    ((cell 8 (P.r + 8) (ptr P.pact) ⋆ cell 8 (P.r + 16) (ptr P.pcode) ⋆
      StackInt (P.r + 32) (P.n : Int)) ⋆ (Heap ⋆ G))))) (by ecancel)

/-- The callees' stack cut at the return-address slot `r - 256`. -/
theorem pr_cut (h : m =⋆ pr_PM P fr nb G) :
    m =⋆ Owned 8 (P.r - 256#64) ⋆ (Owned 24 (P.r - 280#64) ⋆ ((frameR P.r).At fr ⋆
      (naugraphR.At nb ⋆ (StackArgs P.r P.pact P.pcode P.M P.n ⋆ (Heap ⋆ G))))) := by
  unfold pr_PM at h
  rw [show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show P.r - 280#64 + BitVec.ofNat 64 24 = P.r - 256#64 by bv_omega] at h
  have e : (frameR P.r).At fr ⋆ (naugraphR.At nb ⋆ ((Owned 24 (P.r - 280#64) ⋆
      Owned 8 (P.r - 256#64)) ⋆ (StackArgs P.r P.pact P.pcode P.M P.n ⋆ (Heap ⋆ G)))) =
      Owned 8 (P.r - 256#64) ⋆ (Owned 24 (P.r - 280#64) ⋆ ((frameR P.r).At fr ⋆
      (naugraphR.At nb ⋆ (StackArgs P.r P.pact P.pcode P.M P.n ⋆ (Heap ⋆ G))))) := by ac_rfl
  rw [e] at h; exact h

/-- The `call`'s push of the return address. -/
theorem pr_push_ret (h : m =⋆ pr_PM P fr nb G) (ret : Int64) {x : BitVec 64} {m' : Mem 64}
    (hm' : m.storeInt x 8 ret.toBitVec.toInt = m') (hx : x = P.r - 256#64) :
    m' =⋆ pr_CM P fr nb G ret := by
  subst hm' hx
  obtain ⟨bs, hbs, hmc⟩ := Owned.elim (pr_cut h)
  exact Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _

end MemL

/-! ## The saved registers and the argument copies under frame stores -/

theorem pr_sv_set {t : MachineData} {fr : RF → Int} (h : Saved t fr) {f : RF}
    (hf : f ≠ .rbx ∧ f ≠ .rbp ∧ f ≠ .r12 ∧ f ≠ .r13 ∧ f ≠ .r14 ∧ f ≠ .r15) (v : Int) :
    Saved t (setF fr f v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  exact ⟨by rw [Track4.NautyState.setF_ne _ _ (Ne.symm h1)]; exact h.rbx,
    by rw [Track4.NautyState.setF_ne _ _ (Ne.symm h2)]; exact h.rbp,
    by rw [Track4.NautyState.setF_ne _ _ (Ne.symm h3)]; exact h.r12,
    by rw [Track4.NautyState.setF_ne _ _ (Ne.symm h4)]; exact h.r13,
    by rw [Track4.NautyState.setF_ne _ _ (Ne.symm h5)]; exact h.r14,
    by rw [Track4.NautyState.setF_ne _ _ (Ne.symm h6)]; exact h.r15⟩

theorem pr_ar_sb0 {P : RP} {fr : RF → Int} (h : pr_Ar P fr) (v : Int) :
    pr_Ar P (setF fr .sb0 v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Values -/

theorem pr_toInt64 {k : Nat} (h : k < 2 ^ 63) : (BitVec.ofNat 64 k).toInt = k := by
  unfold BitVec.toInt; simp only [BitVec.toNat_ofNat]; split <;> omega

theorem pr_toNat_ofInt {c : Int} (h0 : 0 ≤ c) (h1 : c < 2 ^ 62) :
    (BitVec.ofInt 64 c).toNat = c.toNat := by
  rw [BitVec.toNat_ofInt]; omega

theorem pr_ofInt_i64 (x : Int64) : BitVec.ofInt 64 x.toInt = x.toBitVec := by
  rw [Int64.toInt, BitVec.ofInt_toInt]

theorem pr_ofNat32 (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

/-- The `jbe` condition after `cmp %y, %x` (carry or zero): `x ≤ y`, unsigned. -/
theorem pr_jbe (x y : BitVec 64) :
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

/-! ## Addresses -/

/-- `chunk048`'s directive addresses (its well-formed layout). -/
noncomputable abbrev pr_A (k : Nat) : Int64 :=
  (letI := chunk048_WF; chunk048.toExecutable.addrOf k)

theorem pr_A_dA (k : Nat) (hk : k ≤ 709) : pr_A k = dA k := chunk048_addrOf k hk

/-- The `rip`-relative operands of the prologue (naugraph.c's statics), for the layout `A`. -/
structure pr_Rip (A : Nat → Int64) : Prop where
  r7 : (A 8 + 165512).toBitVec = 0x4303b0#64
  r21 : (A 22 + 165440).toBitVec = 0x4303b0#64
  r23 : (A 24 + 165436).toBitVec = 0x4303b8#64
  r30 : (A 31 + 165409).toBitVec = 0x4303c0#64
  r38 : (A 39 + 165372).toBitVec = 0x4303c0#64
  r40 : (A 41 + 165368).toBitVec = 0x4303c8#64
  r46 : (A 47 + 165302).toBitVec = 0x4303a0#64
  r688 : (A 689 + 162834).toBitVec = 0x4303a0#64
  r690 : (A 691 + 162830).toBitVec = 0x4303a8#64
  r698 : (A 699 + 162801).toBitVec = 0x4303a8#64
  r702 : (A 703 + 162803).toBitVec = 0x4303b8#64
  r706 : (A 707 + 162802).toBitVec = 0x4303c8#64

set_option maxHeartbeats 0 in
theorem pr_rip : pr_Rip pr_A := by
  unfold pr_A
  rw [chunk048_exe]
  constructor <;> decide +kernel

theorem pr_zalloc_entry :
    (letI := chunk017_layout; chunk017.toExecutable.addrOf 0) = 0x402020 := by
  decide +kernel

theorem pr_free_entry : (letI := chunk008_layout; chunk008.toExecutable.addrOf 0) = 0x401e20 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem pr_call22 : pr_A 23 + -23893 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide), pr_zalloc_entry, pr_A, chunk048_exe]
  decide +kernel

set_option maxHeartbeats 0 in
theorem pr_call39 : pr_A 40 + -23977 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide), pr_zalloc_entry, pr_A, chunk048_exe]
  decide +kernel

set_option maxHeartbeats 0 in
theorem pr_call689 : pr_A 690 + -26483 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide), pr_zalloc_entry, pr_A, chunk048_exe]
  decide +kernel

set_option maxHeartbeats 0 in
theorem pr_call699 : pr_A 700 + -27036 = denseFree := by
  rw [denseFree, ← chunk008_addrOf' 0 (by decide), pr_free_entry, pr_A, chunk048_exe]
  decide +kernel

set_option maxHeartbeats 0 in
theorem pr_call703 : pr_A 704 + -27050 = denseFree := by
  rw [denseFree, ← chunk008_addrOf' 0 (by decide), pr_free_entry, pr_A, chunk048_exe]
  decide +kernel

set_option maxHeartbeats 0 in
theorem pr_call707 : pr_A 708 + -27067 = denseFree := by
  rw [denseFree, ← chunk008_addrOf' 0 (by decide), pr_free_entry, pr_A, chunk048_exe]
  decide +kernel

/-- A block proof on `refineProg`, for any layout with the prologue's `rip` operands, holds in
the dense program with `chunk048`'s addresses. -/
theorem pr_lift {F : (Nat → Int64) → MachineState → Prop} {s : MachineData} {k : Nat}
    (h : ∀ [WellFormedLayout refineProg], pr_Rip (fun j => refineProg.toExecutable.addrOf j) →
      Eventually (step1 refineProg.toExecutable) (F fun j => refineProg.toExecutable.addrOf j)
        ⟨s, refineProg.toExecutable.addrOf k⟩) :
    Eventually (step1 denseProg.toExecutable) (F pr_A) ⟨s, pr_A k⟩ := by
  have key : ∀ (q : Program), q = refineProg → ∀ [WellFormedLayout q],
      pr_Rip (fun j => q.toExecutable.addrOf j) →
      Eventually (step1 q.toExecutable) (F fun j => q.toExecutable.addrOf j)
        ⟨s, q.toExecutable.addrOf k⟩ := by
    intro q hq; subst hq; intro _; exact h
  exact chunk048_eventually (@key chunk048 chunk048_eq chunk048_WF pr_rip)

/-! ## The reservation -/

/-- Data memory with a nonempty block at `b` beside `n` owned bytes: `n < 2^64`. -/
theorem pr_owned_lt {n : Nat} {a b : BitVec 64} {bs : List UInt8} {F : Mem 64 → Prop}
    {m : Mem 64} (hbs : bs ≠ []) (h : m =⋆ Eq (bs.At b) ⋆ (Owned n a ⋆ F)) : n < 2 ^ 64 := by
  obtain ⟨m1, m2, -, hd, rfl, m3, m4, hu', -, ⟨cs, hl, rfl⟩, -⟩ := h
  apply Classical.byContradiction
  intro hn
  have h1 : b ∈ bs.At b := (mem_At_iff _ _ _).2 ⟨0, List.length_pos_iff.2 hbs, by simp⟩
  have h2 : b ∈ cs.At a := (mem_At_iff _ _ _).2 ⟨(b - a).toNat, by have := (b - a).isLt; omega,
    by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
  have h3 : b ∈ m2 := by rw [← hu']; exact mem_union_iff.2 (Or.inl h2)
  have h4 : b ∈ (bs.At b).inter m2 := mem_inter_iff.2 ⟨h1, h3⟩
  rw [hd] at h4
  exact not_mem_empty h4

theorem pr_low_addr (r : BitVec 64) (d : Nat) (hd : 280 ≤ d) :
    r - BitVec.ofNat 64 d + BitVec.ofNat 64 (d - 280) = r - 280#64 := by
  have h1 : BitVec.ofNat 64 d = BitVec.ofNat 64 (d - 280) + 280#64 := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1]; generalize BitVec.ofNat 64 (d - 280) = x; bv_omega

/-- The caller's reservation, cut at `refine`'s `280` bytes. -/
theorem pr_reserve (r : BitVec 64) (d : Nat) (hd : 280 ≤ d) (hlt : d < 2 ^ 64) :
    Reserve d r = Owned (d - 280) (r - BitVec.ofNat 64 d) ⋆ Reserve 280 r := by
  have := Owned.split (d - 280) 280 (r - BitVec.ofNat 64 d) (by omega)
  rw [show d - 280 + 280 = d by omega, pr_low_addr r d hd] at this
  exact this

end Track4.Fn.RefineP
