import Track4.Sp.Fn.T3Sortints.Prog
import Track4.Sp.Fn.T3Sortints.Model
import Track4.Sp.Fn.SortStmt
import Track4.Fn.KStep
import Track4.Fn.T3Isautom.Maps
import Kraken.Tactics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `t3s_sortints`: parameters, frame and exits (any layout)

`siProg` is `chunk072` of the iteration-8 sparse image (78 directives). Indices:
0..8 the small path (`ret` at 10, label 9), 11 `.Lsi_big`, 16 `.Lsi_mm`, 25..31 the window,
32 `.Lsi_z`, 37 `xor r11d`, 38 `.Lsi_s`, 45 `leaq -512(%rsp,%rdx,8), %rcx`, 52..55 the
extraction's set-up (`mov r10, r8; xor r11d; xor edx; leaq -1(%rax), %rsi`), 56 `.Lsi_w`,
60 `.Lsi_b`, 70 `.Lsi_wn`, 75 `ret`, 76 `.Lsi_old`, 77 `jmp` (to `addrOf 78 + -23213`, the old
sortints).

The body's memory (`Body`): the 64 bitmap words at `r − 512` (`r` the entry `rsp`), the `int`
array `X` at `p` (values `xv`), the return cell, the other 208 reserved bytes and `R`.
-/

namespace Track3.SpSortints

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr arrInt)
open Track4.SparseDispatch (sortD)
open Hex.GraphIso.Nauty.Sparse (sortCells)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- One call's parameters (`SortintsC`'s). -/
structure Par where
  t : MachineData
  p : BitVec 64
  X : Array Nat
  start : Nat
  len : Nat
  R : Mem 64 → Prop
  ra : Int64

/-- The entry `rsp`. -/
abbrev Par.r (P : Par) : BitVec 64 := P.t.regs.rsp.toBitVec

/-- `SortintsC`'s precondition. -/
structure Par.Ok (P : Par) : Prop where
  call : SysV.Call sortD (CellsAt 4 P.p (arrInt P.X) P.X.size ⋆ P.R) P.ra P.t
  rdi : P.t.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start)
  rsi : P.t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.len
  hb : P.start + P.len ≤ P.X.size
  hl : P.len < 2 ^ 31
  hx : ∀ i, P.start ≤ i → i < P.start + P.len → P.X[i]! < 2 ^ 31
  hp4 : 4 ≤ P.p.toNat
  hp : P.p.toNat + 4 * P.X.size ≤ 2 ^ 47

/-- The body's memory: bitmap words `Bv`, array values `xv`. -/
def Body (P : Par) (Bv xv : Nat → Int) : Mem 64 → Prop :=
  CellsAt 8 (P.r - 512#64) Bv 64 ⋆ (CellsAt 4 P.p xv P.X.size ⋆
    (RetCell P.ra P.r ⋆ (Owned 208 (P.r - 720#64) ⋆ P.R)))

/-- What the body never changes: `rsp`, `df`, `rdi` and the callee-saved registers. -/
structure Fix (P : Par) (s : MachineData) : Prop where
  rsp : s.regs.rsp = P.t.regs.rsp
  df : s.df = false
  rdi : s.regs.rdi = P.t.regs.rdi
  rbx : s.regs.rbx = P.t.regs.rbx
  rbp : s.regs.rbp = P.t.regs.rbp
  r12 : s.regs.r12 = P.t.regs.r12
  r13 : s.regs.r13 = P.t.regs.r13
  r14 : s.regs.r14 = P.t.regs.r14
  r15 : s.regs.r15 = P.t.regs.r15

/-- Returned to `ra` with `SortintsC`'s post. -/
def Done (P : Par) (st : MachineState) : Prop :=
  st.pc = P.ra ∧ ∃ Z : Array Nat, Z.size = P.X.size ∧
    Z.extract P.start (P.start + P.len) = sortCells (P.X.extract P.start (P.start + P.len)) ∧
    (∀ q, q < P.start ∨ P.start + P.len ≤ q → Z[q]! = P.X[q]!) ∧
    SysV.Ret sortD (CellsAt 4 P.p (arrInt Z) P.X.size ⋆ P.R) P.ra P.t st.data

/-- At the fallback target `tgt`: the entry's registers that matter and its memory, up to the
bitmap's contents. -/
def Old (P : Par) (tgt : Int64) (st : MachineState) : Prop :=
  st.pc = tgt ∧ Fix P st.data ∧ st.data.regs.rsi = P.t.regs.rsi ∧
    ∃ Bv, st.data.dmem =⋆ Body P Bv (arrInt P.X)

/-! ## Flags -/

theorem cf_sub32 (a b : BitVec 32) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_sub]; omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub]; omega

theorem zf_sub32 (a b : BitVec 32) : ((a - b) == BitVec.zero 32) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [BitVec.zero]
  · have : a - b ≠ 0#32 := fun h' => h (by bv_omega)
    simp only [h, decide_false]
    simpa [BitVec.zero] using this

theorem cf_sub64 (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_sub]; omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub]; omega

theorem zf_sub64 (a b : BitVec 64) : ((a - b) == BitVec.zero 64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [BitVec.zero]
  · have : a - b ≠ 0#64 := fun h' => h (by bv_omega)
    simp only [h, decide_false]
    simpa [BitVec.zero] using this

theorem ofNat32_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a).toNat < (BitVec.ofNat 32 b).toNat ↔ a < b := by
  simp only [BitVec.toNat_ofNat]; omega

/-! ## Memory views -/

theorem reserve_split (r : BitVec 64) :
    Reserve 720 r = Owned 208 (r - 720#64) ⋆ Owned (8 * 64) (r - 512#64) := by
  show Owned (208 + 8 * 64) (r - 720#64) = _
  rw [Owned.split 208 _ _ (by omega), show r - 720#64 + BitVec.ofNat 64 208 = r - 512#64 by bv_omega]

theorem body_of_entry {P : Par} {m : Mem 64}
    (h : m =⋆ RetCell P.ra P.r ⋆ (Reserve 720 P.r ⋆ (CellsAt 4 P.p (arrInt P.X) P.X.size ⋆ P.R))) :
    ∃ Bv, m =⋆ Body P Bv (arrInt P.X) := by
  rw [reserve_split] at h
  have e : (RetCell P.ra P.r ⋆ ((Owned 208 (P.r - 720#64) ⋆ Owned (8 * 64) (P.r - 512#64)) ⋆
      (CellsAt 4 P.p (arrInt P.X) P.X.size ⋆ P.R))) =
      Owned (8 * 64) (P.r - 512#64) ⋆ (CellsAt 4 P.p (arrInt P.X) P.X.size ⋆
        (RetCell P.ra P.r ⋆ (Owned 208 (P.r - 720#64) ⋆ P.R))) := by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨Bv, hB⟩ := Track4.CellsAt.of_owned 8 (P.r - 512#64) 64 m1 (by omega) h1
  exact ⟨Bv, m1, m2, hu, hd, hB, h2⟩

theorem owned_body {P : Par} {Bv xv : Nat → Int} {m : Mem 64} (h : m =⋆ Body P Bv xv) :
    m =⋆ (RetCell P.ra P.r ⋆ Owned 208 (P.r - 720#64) ⋆ Owned (8 * 64) (P.r - 512#64)) ⋆
      (CellsAt 4 P.p xv P.X.size ⋆ P.R) := by
  unfold Body at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  have h1' := Track4.CellsAt.owned 8 (P.r - 512#64) Bv 64 m1 (by omega) h1
  have h' : m =⋆ Owned (8 * 64) (P.r - 512#64) ⋆ (CellsAt 4 P.p xv P.X.size ⋆
      (RetCell P.ra P.r ⋆ (Owned 208 (P.r - 720#64) ⋆ P.R))) := ⟨m1, m2, hu, hd, h1', h2⟩
  have e : (Owned (8 * 64) (P.r - 512#64) ⋆ (CellsAt 4 P.p xv P.X.size ⋆
      (RetCell P.ra P.r ⋆ (Owned 208 (P.r - 720#64) ⋆ P.R)))) =
      (RetCell P.ra P.r ⋆ Owned 208 (P.r - 720#64) ⋆ Owned (8 * 64) (P.r - 512#64)) ⋆
      (CellsAt 4 P.p xv P.X.size ⋆ P.R) := by ac_rfl
  rw [e] at h'; exact h'

/-- The entry view again (for the fallback's `SysV.Call`). -/
theorem entry_of_body {P : Par} {Bv xv : Nat → Int} {m : Mem 64} (h : m =⋆ Body P Bv xv) :
    m =⋆ RetCell P.ra P.r ⋆ (Reserve 720 P.r ⋆ (CellsAt 4 P.p xv P.X.size ⋆ P.R)) := by
  have h' := owned_body h
  rw [reserve_split]
  have e : ((RetCell P.ra P.r ⋆ Owned 208 (P.r - 720#64) ⋆ Owned (8 * 64) (P.r - 512#64)) ⋆
      (CellsAt 4 P.p xv P.X.size ⋆ P.R)) = (RetCell P.ra P.r ⋆
      ((Owned 208 (P.r - 720#64) ⋆ Owned (8 * 64) (P.r - 512#64)) ⋆
      (CellsAt 4 P.p xv P.X.size ⋆ P.R))) := by ac_rfl
  rw [e] at h'; exact h'

/-- The return view (for `SysV.Ret`). -/
theorem ret_of_body {P : Par} {Bv xv : Nat → Int} {m : Mem 64} (h : m =⋆ Body P Bv xv) :
    m =⋆ Owned 8 P.r ⋆ (Reserve 720 P.r ⋆ (CellsAt 4 P.p xv P.X.size ⋆ P.R)) := by
  have h' := entry_of_body h
  exact sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h'

/-- An array cell, from the entry's memory shape. -/
theorem ld_entry {m : Mem 64} {A B R : Mem 64 → Prop} {p : BitVec 64} {xv : Nat → Int} {N i : Nat}
    (h : m =⋆ A ⋆ (B ⋆ (CellsAt 4 p xv N ⋆ R))) (hi : i < N) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (xv i)).At (cellAddr 4 p i)) ⋆ F := by
  obtain ⟨F, hF⟩ := Track4.CellsAt.extract (k := 4) (a := p) (vs := xv) hi
  rw [hF] at h
  refine ⟨F ⋆ R ⋆ A ⋆ B, ?_⟩
  have e : (Eq ((Int.toBytes 4 (xv i)).At (cellAddr 4 p i)) ⋆ (F ⋆ R ⋆ A ⋆ B)) =
      A ⋆ (B ⋆ ((cell 4 (cellAddr 4 p i) (xv i) ⋆ F) ⋆ R)) := by unfold cell; ac_rfl
  rw [e]; exact h

theorem zx_nat {v : Nat} (hv : v < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int)))) =
      BitVec.ofNat 64 v := by
  rw [Track3.Isautom.ofInt_ofBytes_toBytes' 32 4 rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem x_addr (p : BitVec 64) (start i : Nat) :
    p + BitVec.ofNat 64 (4 * start) + BitVec.ofNat 64 (4 * i) = cellAddr 4 p (start + i) := by
  simp only [cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

end Track3.SpSortints
