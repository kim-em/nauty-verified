import Track4.Sp.Fn.RefineSg.TrivLRB

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the whole write-back (883-899)

`tl_rloop`: the write-back loop by induction. `TLQ`: the split bookkeeping's entry (900), generic
in the model state `w` (`midSt`), `v2`, the hits `h` and `first`. `tl_883r`: `TLR0` -> `TLQ`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- **900** (generic): the write-back done, model `w`; `v3 = v2 + h`. -/
structure TLQ (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 h : Nat) (V : BV) (s : MachineData) : Prop where
  c : TLC t P L q w V s
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 w.longcode
  lc : w.longcode < 32768
  s28 : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 first
  s18 : BitVec.ofInt 64 (V.fr .s18) = BitVec.ofNat 64 v2
  s40 : BitVec.ofInt 64 (V.fr .s40) = cellAddr 4 P.pl v2
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 first
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 h
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (4 * v2)

/-- `TLC` does not see the code. -/
theorem TLC.lc {t : MachineData} {P : RP} {L : Array Nat} {q : Nat} {w : RefineSt P.n} {V : BV}
    {s : MachineData} (h : TLC t P L q w V s) (x : Nat) :
    TLC t P L q { w with longcode := x } V s :=
  ⟨h.at_, tl_rep_lc h.rep x, h.regs, h.s10, h.s30, h.s38, h.s48, h.r9, h.r13, h.r14, h.rbp, h.mk2,
    h.w4, h.hq⟩

section
variable [WellFormedLayout refineSgProg]

/-- **The write-back loop** (892-899). -/
theorem tl_rloop (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (v2 : Nat) (hit lab0 : Array Nat) (hF : Fixed t P) (hp : TLRP P u v2 hit lab0) (d : Nat) :
    ∀ (k : Nat) (V : BV) (s : MachineData), k + d + 1 = hit.size →
      TLRG t P L q u v2 hit lab0 k V s →
      Eventually (step1 refineSgProg.toExecutable) (fun m =>
        m.pc = refineSgProg.toExecutable.addrOf 900 ∧ ∃ V', V'.fr = V.fr ∧
          m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.r8 = s.regs.r8 ∧
          m.data.regs.r10 = s.regs.r10 ∧
          TLC t P L q (tlrg u v2 hit lab0 hit.size) V' m.data ∧
          m.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v2)
        ⟨s, refineSgProg.toExecutable.addrOf 892⟩ := by
  induction d with
  | zero =>
    intro k V s hd hS
    refine eventually_trans _ _ _ _ (tl_892 t P L q u v2 hit lab0 k V s hF hp hS) ?_
    rintro ⟨s1, pc1⟩ ⟨V1, e1, e2, e3, e4, (⟨-, hk, -⟩ | ⟨hpc, hk, hC, hdx⟩)⟩
    · exact absurd hk (by omega)
    · rw [hk] at hC
      exact .done _ ⟨hpc, V1, e1, e2, e3, e4, hC, hdx⟩
  | succ d ih =>
    intro k V s hd hS
    refine eventually_trans _ _ _ _ (tl_892 t P L q u v2 hit lab0 k V s hF hp hS) ?_
    rintro ⟨s1, pc1⟩ ⟨V1, e1, e2, e3, e4, (⟨hpc, hk, hS1⟩ | ⟨-, hk, -⟩)⟩
    · simp only at hpc
      subst hpc
      refine eventually_trans _ _ _ _ (ih (k + 1) V1 s1 (by omega) hS1) ?_
      rintro ⟨s2, pc2⟩ ⟨hpc2, V2, f1, f2, f3, f4, hC, hdx⟩
      exact .done _ ⟨hpc2, V2, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, hC, hdx⟩
    · exact absurd hk (by omega)

/-- **883-899**: `TLR0` -> `TLQ` of `midSt` at 900. -/
theorem tl_883r (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first : Nat) (V : BV) (s : MachineData) (hF : Fixed t P) (hCF : TLF P u first)
    (hR : TLR0 t P L q u first V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf 900 ∧ ∃ V',
        TLQ t P L q (midSt 1 first u) first (tlpz u first).2.1 (tlpz u first).2.2.size V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 883⟩ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := tl_pz_bounds hCF
  have hen := hCF.en
  have hpos := hR.pos
  have hp : TLRP P u (tlpz u first).2.1 (tlpz u first).2.2 (tlpz u first).1 :=
    ⟨h1, h2, h4, hCF.css, by omega⟩
  refine eventually_trans _ _ _ _ (tl_883s t P L q u first V s hF hCF hR) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc, V1, hL⟩
  simp only at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (tl_rloop t P L q u _ _ _ hF hp
    ((tlpz u first).2.2.size - 1) 0 V1 s1 (by omega) ⟨hL.c, hL.w3, hL.rdx, hL.rax, hL.rcx, hL.hk⟩) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, V2, e1, e2, e3, e4, hC, hdx⟩
  refine .done _ ⟨hpc2, V2, ⟨hC.lc _, ?_, mash_lt _ _, ?_, ?_, ?_, ?_, hdx, ?_, ?_⟩⟩
  · (try dsimp only); rw [e1]; exact hL.s08
  · (try dsimp only); rw [e1]; exact hL.s28
  · (try dsimp only); rw [e1]; exact hL.s18
  · (try dsimp only); rw [e1]; exact hL.s40
  · (try dsimp only); rw [e2]; exact hL.rbx
  · (try dsimp only); rw [e3]; exact hL.r8
  · (try dsimp only); rw [e4]; exact hL.r10

end

end Track4.Sp.Fn.RefineSg
