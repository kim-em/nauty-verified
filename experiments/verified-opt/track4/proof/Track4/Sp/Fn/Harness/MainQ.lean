import Track4.Sp.Fn.Harness.MainP

/-!
# The sparse `main` (chunk 0): what the output section writes (definitions)

Interface between the output's machine-level proof (`fin159`, idx 159..241) and the pure
output lemma (`out_allS`):

* `rowOutS vv dv ev i`: what the rows loop (`L4012f8`/`L401320`, idx 189..213) writes for row
  `i` of a canonical store with value functions `vv` (`v[]`, 8-byte), `dv` (`d[]`) and `ev`
  (`e[]`): `d[i]`, then `e[v[i] + j]` for `j < d[i]`, each as the `int` the loop loads.
* `midOutS`: tags 2, 3, 4 with `lab`, `orbits` and the rows (idx 159..213).
* `statOutS`: the eight statistics (idx 216..231), as dense `statOut`.
* `FWS`: `main`'s frame slots not otherwise owned from `sparsenauty`'s return to `main`'s
  return (`sp` = `main`'s frame base, `rsp` after the prologue).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Fn.Harness.MainDefs (i32 i64)

/-- What the rows loop writes for row `i`: the degree `d[i]`, then the `d[i]` entries of `e`
from `v[i]`. -/
def rowOutS (vv dv ev : Nat → Int) (i : Nat) : List Int :=
  i32 (dv i) :: (List.range (dv i).toNat).map (fun j => i32 (ev ((vv i).toNat + j)))

/-- Tags 2, 3, 4: the labelling, the orbits, the canonical graph's `n` rows. -/
def midOutS (n : Nat) (vl vo vv dv ev : Nat → Int) : List Int :=
  (2 :: (List.range n).map (fun i => i32 (vl i))) ++
  (3 :: (List.range n).map (fun i => i32 (vo i))) ++
  (4 :: (List.range n).flatMap (rowOutS vv dv ev))

/-- The numbers the statistics calls write (idx 216..231), from the `statsblk` values `b`. -/
def statOutS (b : StatsF → Int) : List Int :=
  [i32 (b .numorbits), i32 (b .numgenerators), i64 (b .numnodes), i64 (b .numbadleaves),
    i32 (b .maxlevel), i64 (b .tctotal), i64 (b .canupdates), i32 (b .errstatus)]

/-- `main`'s frame slots carried from `sparsenauty`'s return to the epilogue, besides
`orbits` (`0x20`), `sg` (`0x40`), `canong` (`0x90`) and `stats` (`0xe0`): `0x0`, the loop
bound `4 n` (`0x8`), the slots `0x10..0x20` and `0x28..0x40`, the 16 spare bytes
(`0x138`), the saved registers and the return address, the caller's frame `Rj`. -/
def FWS (n : Nat) (sp : BitVec 64) (t0 : MachineData) (ra : Int64) (Rj : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Owned 8 sp ⋆ (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (Owned 8 (sp + 16) ⋆
  (Owned 4 (sp + 24) ⋆ (Owned 4 (sp + 28) ⋆ (Owned 8 (sp + 40) ⋆ (Owned 8 (sp + 48) ⋆
  (Owned 8 (sp + 56) ⋆ (Owned 16 (sp + 312) ⋆ (Saved (sp + 376) t0 ⋆
  (RetCell ra (sp + 376) ⋆ Rj))))))))))

theorem res40' (r : BitVec 64) : Reserve 40 (r - 8) = Owned 40 (r - 48) := by
  rw [Reserve]; congr 1; bv_omega

/-- A call of `nv_write(x)` at the end of a step1 segment, in the process. -/
theorem wcall {P : Proc → Prop} {os : OS} {init : MachineState} {ret target : Int64}
    {S : BitVec 64} (x : Int) (O : List UInt8) (F : Mem 64 → Prop)
    (Q : MachineData → Prop) (hS : S.toNat % 16 = 0) (ht : TT init.data)
    (htgt : target = Int64.ofInt 0x40dc00) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hseg : Eventually (step1 sparseImage.exe) (fun st => st.pc = target ∧
      st.data.regs.rsp.toBitVec = S - 8 ∧ st.data.df = false ∧ Q st.data ∧
      st.data.regs.rdi.toBitVec = BitVec.ofInt 64 x ∧
      (st.data.dmem =⋆ RetCell ret (S - 8) ⋆ (Owned 40 (S - 48) ⋆ (OutState os.out O ⋆ F)))) init)
    (hk : ∀ d s (os' : OS), Q d → SavedRegs d s → s.regs.rsp.toBitVec = S →
      s.df = false → os'.stdin = os.stdin →
      (s.dmem =⋆ Owned 8 (S - 8) ⋆ (Owned 40 (S - 48) ⋆
        (OutState os'.out (O ++ decimal x ++ [10]) ⋆ F))) → TT s →
      Eventually (Proc.step sparseImage) P ⟨⟨s, ret⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) P ⟨init, os, none⟩ := by
  refine lift_tt hseg ht ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrsp, hdf, hq, hdi, hm⟩ htt
  simp only at hpc hrsp hdf hq hdi hm htt ⊢
  subst hpc
  rw [htgt]
  refine ProcSpec.call (ProcSpec.tt (Track3.SpNvWrite.t3s_nv_write_spec x O F ret))
    ⟨⟨⟨?_, hdf, ?_⟩, htt.1.romOk, hdi, hx1, hx2⟩, htt⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; bv_omega
  · rw [hrsp, res40']; exact hm
  rintro os' s ⟨⟨hst, ⟨hrsp', hdf', hsav, hm'⟩, -, -⟩, htt'⟩
  rw [hrsp, res40'] at hm'
  exact hk d s os' hq hsav (by rw [hrsp', hrsp]; bv_omega) hdf' hst hm' htt'

end Track4.Sp.Fn.Harness.Main
