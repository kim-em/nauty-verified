import RcFrames

/-!
# The native contract of `refine_core`

`RcNativeOf onB exe` is what the Kraken proof establishes for the linked bytes of `refine_core`
(`exe`), in the shape of `CellsNative`, for the byte-level model `onB`. Once the model is
frozen, `RcNative exe := RcNativeOf RefineCore.onBytes exe`.

From a native entry state, with `RDI` pointing to `struct nv_ref` and the eleven regions in the
order of `RefineCore.encode` (the graph, `lab`, `ptn`, `*numcells`, `count`, `active`,
`workset`, `bucket`, `workperm`, `posp` at `4(n+2)` bytes past `bucket`, and the scratch
`[A + 88, A + 416)`) laid out as `CellsMem` views, pairwise apart, apart from the struct's
read-only fields `[A, A + 84)` (a region may use the padding `[A + 84, A + 88)`, which the
routine never touches), and the regions and the struct's first 88 bytes at least 8 bytes above `RSP`
(apart from the return slot), every execution returns to the pushed address. It returns
`CLEANUP(longcode)` in `RAX`, preserves `RSP + 8`, the callee-saved registers and DF, and
writes the new contents of the regions given by `onB`, and nothing else.

`lay_ok` turns the separation hypotheses into `Lay.Ok` for the thirteen areas of `RcFrame`.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false

/-- The region lengths for `m` and `n`, in the order of `RefineCore.encode`. -/
def rcLengths (m n : Nat) : List Nat :=
  [8 * m * n, 4 * n, 4 * n, 4, 4 * n, 8 * m, 8 * m, 4 * (n + 2), 4 * n, 4 * n, 328]

/-- The native contract of the routine `exe` for the byte-level model `onB` (the code and the
    new region contents from `level`, `m`, `n` and the region bytes). -/
def RcNativeOf (onB : Int → Int → Int → List (List Nat) → Option (Int × List (List Nat)))
    (exe : Executable) : Prop :=
  ∀ (s : MachineState) (ra : _root_.Int64) (A : BitVec 64) (R : List Region)
    (level m n : BitVec 32) (res : Int) (outs : List (List Nat)),
    s.pc = exe.addrOf 0 →
    s.data.regs.get64 .rdi = A →
    Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    -- the struct: nine region pointers and three `int`s
    R.length = 11 →
    (∀ k < 9, Mem.loadInt s.data.dmem (A + BitVec.ofNat 64 (8 * k)) 8 = some (R[k]!.1.toNat : Int)) →
    R[9]!.1 = R[7]!.1 + BitVec.ofNat 64 (4 * (n.toInt.toNat + 2)) →
    R[10]!.1 = A + 88#64 →
    Mem.loadInt s.data.dmem (A + 72#64) 4 = some (level.toNat : Int) →
    Mem.loadInt s.data.dmem (A + 76#64) 4 = some (m.toNat : Int) →
    Mem.loadInt s.data.dmem (A + 80#64) 4 = some (n.toNat : Int) →
    -- the regions
    R.map (·.2.1) = rcLengths m.toInt.toNat n.toInt.toNat →
    Holds s.data.dmem (view R (s.data.dmem[·]?)) →
    R.Pairwise Apart →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → ¬ Inside A 84 a) →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - s.data.regs.rsp.toBitVec).toNat) →
    (∀ a, Inside A 88 a → 8 ≤ (a - s.data.regs.rsp.toBitVec).toNat) →
    (∀ r ∈ R, r.2.1 < 2 ^ 63) →
    onB level.toInt m.toInt n.toInt (R.map regionBytes) = some (res, outs) →
    Eventually (step1 exe) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 res ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧
        u.data.regs.r12 = s.data.regs.r12 ∧ u.data.regs.r13 = s.data.regs.r13 ∧
        u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧
      Holds u.data.dmem (view (written R outs) (s.data.dmem[·]?))) s

/-! ## The areas of a native entry -/

/-- A region's base and length. -/
def sh (r : Region) : BitVec 64 × Nat := (r.1, r.2.1)

theorem sep_symm {x y : BitVec 64 × Nat} (h : Sep x y) : Sep y x := fun a hy hx => h a hx hy

/-- The areas of a run whose regions are `r0 .. r10` (in the order of `rcLengths`). -/
def layOf (A RSP : BitVec 64) (r0 r1 r2 r3 r4 r5 r6 r7 r8 : Region) (m n : Nat) : Lay :=
  ⟨A, r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1, RSP, m, n⟩

/-- The separation hypotheses of `RcNativeOf` give `Lay.Ok`. -/
theorem lay_ok (A RSP : BitVec 64) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Region) (m n : Nat)
    (hlen : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].map (·.2.1) = rcLengths m n)
    (h9 : r9.1 = r7.1 + BitVec.ofNat 64 (4 * (n + 2))) (h10 : r10.1 = A + 88#64)
    (hp : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].Pairwise Apart)
    (hs : ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], ∀ a, Inside r.1 r.2.1 a → ¬ Inside A 84 a)
    (hst : ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - RSP).toNat)
    (hA : ∀ a, Inside A 88 a → 8 ≤ (a - RSP).toNat)
    (n_pos : 0 < n) (n_lt : n < 2 ^ 30) (n_le : n ≤ 64 * m) (m_lt : 64 * m < 2 ^ 31) :
    (layOf A RSP r0 r1 r2 r3 r4 r5 r6 r7 r8 m n).Ok := by
  simp only [rcLengths, List.map_cons, List.map_nil, List.cons.injEq] at hlen
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -⟩ := hlen
  refine ⟨?_, n_pos, n_lt, n_le, m_lt⟩
  have pm : [r10, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9].Perm [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] := by
    simpa using (List.perm_append_comm (l₁ := [r10]) (l₂ := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]))
  have mid : ([r10, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9].map sh).Pairwise Sep := by
    have := (pm.symm.pairwise (R := Apart) hp (fun {x y} h a hy hx => h a hx hy))
    exact List.pairwise_map.mpr this
  have e : (layOf A RSP r0 r1 r2 r3 r4 r5 r6 r7 r8 m n).areas =
      (A, 84) :: ([r10, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9].map sh ++ [(RSP, 8)]) := by
    simp only [Lay.areas, layOf, Lay.PP, List.map_cons, List.map_nil, sh, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
      e10, h9, h10, List.cons_append, List.nil_append]
  rw [e, List.pairwise_cons, List.pairwise_append]
  have mem : ∀ x ∈ [r10, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9].map sh,
      ∃ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], x = sh r := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact ⟨r, pm.subset hr, rfl⟩
  refine ⟨?_, mid, List.pairwise_singleton _ _, ?_⟩
  · intro y hy a ha hy'
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨r, hr, rfl⟩ := mem y hy
      exact hs r hr a hy' ha
    · simp only [List.mem_singleton] at hy
      subst hy
      have := hA a (by simp only [Inside] at ha ⊢; omega)
      simp only [Inside] at hy' this
      omega
  · intro x hx y hy a hxa hya
    simp only [List.mem_singleton] at hy
    subst hy
    obtain ⟨r, hr, rfl⟩ := mem x hx
    have := hst r hr a hxa
    simp only [Inside] at hya
    omega

end NautyVerified.Hybrid.RcAsm
