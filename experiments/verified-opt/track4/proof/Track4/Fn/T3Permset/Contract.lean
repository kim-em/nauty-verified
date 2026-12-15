import Track4.Fn.T3Permset.Loop

/-!
# `t3_permset` in the dense image: `permset`'s contract at `0x40a900`

`chunk068` (`[0x40a900, 0x40a97b)`, `t3_permset`) is the literal `pmProg`; `pm_spec` (any layout)
transfers to the dense program. `dense_t3_permset_spec` has exactly the statement of gcc's
`Track4.Fn.dense_permset_spec`, at `denseT3Permset` (`= 0x40a900`, `t3_permset_entry`) instead of
`densePermset`; the call sites switch by replacing the one with the other.

What `t3_permset` touches, beyond what the statement already pins down:
- reads: the `m` words of `set1` (`ld_p1`, word `wi < m`) and `perm[64 wi + b]` for the set bits
  `b` of `set1` only, all `< n` (`taken_lt`); no `bit[]` table, no stack;
- writes: only `set2`'s `m` cells, through `CellsAt.store` (zeroing, `zero_step`) and
  `CellsAt.addW` (`or2_spec`), so all other memory, the 48-byte reservation and the return address
  are unchanged (the frame `R ⋆ set1 ⋆ perm` is preserved by construction);
- the final words of `set2` are, cell by cell, `gcc`'s: both clear the `m` cells and then or in
  `bit[v % 64]` at word `v / 64` for each image `v`, so each word is the or of the bits of the
  images in it, which `SetRep w2' m (s.permset perm)` determines uniquely on the `m` words.
-/

namespace Track3.Permset

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 Track4.Dense
open Track4.Fn.Permset (Rest PDone)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

set_option maxRecDepth 100000

theorem chunk068_eq : chunk068 = pmProg := by decide

/-- `t3_permset`'s entry in the dense image. -/
noncomputable def denseT3Permset : Int64 := denseProg.toExecutable.addrOf 10642

theorem t3_permset_entry : denseT3Permset = Int64.ofInt 0x40a900 := by
  rw [denseT3Permset, ← chunk068_addrOf' 0 (by omega)]
  letI := chunk068_layout; decide

/-- **`permset`'s contract, met by `t3_permset` in the dense image.** The statement of
`Track4.Fn.dense_permset_spec`, at `t3_permset`'s entry `0x40a900`. -/
theorem dense_t3_permset_spec {n : Nat} (s : VSet n) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage denseT3Permset ra
      (fun _ t => SysV.Call 48 (CellsAt 8 p1 (words w1) M ⋆ (CellsAt 8 p2 (words w2) M ⋆
          (CellsAt 4 pp (arrInt perm) n ⋆ R))) ra t ∧
        t.regs.rdi.toBitVec = p1 ∧ t.regs.rsi.toBitVec = p2 ∧
        t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧ t.regs.rcx.toBitVec = pp ∧
        SetRep w1 M s ∧ (∀ u < n, perm[u]! < n) ∧ 0 < M ∧ M < 33554432 ∧
        p2.toNat + 8 * M < 2 ^ 64 ∧ t.rom = denseImage.romMem ∧ Absent nautilBit 512 t.dmem)
      (fun os t os' st => os' = os ∧ ∃ w2', SetRep w2' M (s.permset perm) ∧
        SysV.Ret 48 (CellsAt 8 p1 (words w1) M ⋆ (CellsAt 8 p2 (words w2') M ⋆
          (CellsAt 4 pp (arrInt perm) n ⋆ R))) ra t st ∧ st.rom = t.rom) := by
  refine ProcSpec.of_step1 fun t ⟨hcall, hrdi, hrsi, hrdx, hrcx, hs, hp, hM, hM2, hp2, _,
    _⟩ => ?_
  rw [denseImage_exe, denseT3Permset, ← show (letI := chunk068_WF;
    chunk068.toExecutable.addrOf 0) = denseProg.toExecutable.addrOf 10642 from chunk068_addrOf 0
    (by omega)]
  have key : ∀ (q : Program), q = pmProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable) (PDone t R ra p1 p2 pp w1 s perm M)
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact pm_spec t R ra p1 p2 pp w1 w2 s perm M hcall hrdi hrsi hrdx hrcx hs hp hM hM2 hp2
  exact chunk068_eventually (@key chunk068 chunk068_eq chunk068_WF)

end Track3.Permset
