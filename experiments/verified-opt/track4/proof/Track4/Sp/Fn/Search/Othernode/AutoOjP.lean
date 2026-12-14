import Track4.Sp.Fn.Search.Othernode.AutoOj
import Track4.Sp.Fn.Search.Othernode.AutoOjT
import Track4.Sp.Fn.Search.Othernode.Entry

/-!
# `othernode0`: the `orbjoin` calls of the automorphism leaves, in the process

* `oj_call` (780 / 489 to 781 / 490): `call orbjoin` through `oseg_ojc` and
  `Fn.sparse_orbjoin_spec`: `orbits` becomes `(orbjoin o mp n).1`, `eax` its number of orbits.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search

open Hex.GraphIso.Nauty.Orbit (Descending)
open Track4.Sp.Search.Firstpath (Env Outer fp_conv)

section C
attribute [local instance] chunk019_layout

theorem oj_target (k off : Nat) (hk : (k = 780 ∧ off = 12250) ∨ (k = 489 ∧ off = 13480)) :
    chunk019.toExecutable.addrOf (k + 1) + Int64.ofNat off = Track4.Sp.Fn.sparseOrbjoin := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ojC_target
  · exact ojF_target

set_option maxHeartbeats 4000000 in
/-- **The `call orbjoin`** at index 780 (`autoCanon`) / 489 (`autoFirst`), in the process:
`orbjoin(orbits, workperm, n)` with `orbits` at `po` and `workperm` at `pm`; the continuation
starts at the return address with `orbits` replaced by `(orbjoin o mp n).1` and `eax` its
number of orbits. -/
theorem oj_call (k off : Nat) (hk : (k = 780 ∧ off = 12250) ∨ (k = 489 ∧ off = 13480))
    (E : Env) (s : MachineData) (os : OS) (G : Proc → Prop) (o mp : Array Nat) (n : Nat)
    (po pm : BitVec 64) (R : Mem 64 → Prop)
    (hal : E.r.toNat % 16 = 8) (hT : Tabs s)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrdi : s.regs.rdi.toBitVec = po) (hrsi : s.regs.rsi.toBitVec = pm)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 31) (hmp : ∀ i < n, mp[i]! < n) (hd : Descending o n)
    (hm : s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆
      (CellsAt 4 po (arrInt o) n ⋆ (CellsAt 4 pm (arrInt mp) n ⋆ R)))
    (hk' : ∀ s', s'.regs.rsp.toBitVec = E.a → s'.df = false →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      (s'.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ (CellsAt 4 po (arrInt (Hex.GraphIso.Nauty.orbjoin o mp n).1) n ⋆
        (CellsAt 4 pm (arrInt mp) n ⋆ R))) →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (Hex.GraphIso.Nauty.orbjoin o mp n).2 →
      Tabs s' →
      Eventually (Proc.step sparseImage) G
        ⟨⟨s', chunk019.toExecutable.addrOf (k + 1)⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf k⟩, os, none⟩ := by
  refine run019 (oseg_ojc k off hk E s _ hrsp hm) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrdi1, hrsi1, hrdx1, -, -, hrbx1, hrbp1, h121, h131,
    h141, h151, hm1⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hrdi1 hrsi1 hrdx1 hrbx1 hrbp1 h121 h131 h141 h151 hm1 hT1
  subst hpc1
  rw [oj_target k off hk]
  have hF : t1.dmem =⋆ RetCell (chunk019.toExecutable.addrOf (k + 1)) t1.regs.rsp.toBitVec ⋆
      (Reserve 0 t1.regs.rsp.toBitVec ⋆
        (CellsAt 4 po (arrInt o) n ⋆ CellsAt 4 pm (arrInt mp) n ⋆ R)) := by
    rw [hrsp1, Reserve, Owned.zero, emp_sep]; exact fp_conv (by ac_rfl) hm1
  refine ProcSpec.call (ProcSpec.tabs (Fn.sparse_orbjoin_spec o mp n po pm R _))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, by rw [hrdi1]; exact hrdi, by rw [hrsi1]; exact hrsi,
      by rw [hrdx1]; exact hrdx, hn, hmp, hd⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]
    simp only [Env.r] at hal; bv_omega
  rintro os' t2 ⟨⟨rfl, ⟨hrsp2, hdf2, hsv2, hm2⟩, hrax2⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  refine hk' t2 (by rw [hrsp2, hrsp1]; bv_omega) hdf2 (by rw [sbx, hrbx1]) (by rw [sbp, hrbp1])
    (by rw [s12, h121]) (by rw [s13, h131]) (by rw [s14, h141]) (by rw [s15, h151]) ?_ hrax2 hT2
  rw [hrsp1, Reserve, Owned.zero, emp_sep] at hm2; exact fp_conv (by ac_rfl) hm2

end C

end Track4.Sp.Search.Othernode
