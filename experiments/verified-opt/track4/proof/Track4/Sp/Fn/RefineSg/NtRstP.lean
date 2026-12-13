import Track4.Sp.Fn.RefineSg.NtRstB
import Track4.Sp.Fn.Memset

/-!
# `refine_sg`'s nontrivial pass, part 0d: `RESETMARKS1` in the process (443-446, 1195-1209)

`nr_ms`: `memset(vmark1, 0, 2 vmark1_sz)` through `sparse_memset_spec`; `nt_reset`: from the
pass's entry (443) to `L40b161` (446) with `NtR` (stamp `vmark1_val + 1`, or `1` after the
overflow's `memset`), `HITS` unchanged.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000

theorem nr_memset_bv : Fn.sparseMemset.toBitVec = 0x401950#64 := by
  rw [Fn.sparseMemset, ← chunk004_addrOf' 0 (by decide)]; decide +kernel

theorem tM1203 : sA 1204 + -41859 = Fn.sparseMemset :=
  sA_tgt (by omega) (by rw [calls_sgA.c1203, nr_memset_bv])

set_option maxHeartbeats 4000000 in
/-- **`memset(vmark1, 0, 2 vmark1_sz)`** from 1203: back at `ret` with `vmark1` all zero. -/
theorem nr_ms {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V : BV} {x : Int}
    {ret : Int64} {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hK : MsK t P st split V x ret s) (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ s', NtMR t P st split V x s' → RomInv sparseImage.romMem sparseBit 512 s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, Fn.sparseMemset⟩, os, none⟩ := by
  have hal : P.r.toNat % 16 = 8 := by rw [hF.r]; exact hF.al
  have hmc := hF.bm1
  have hcall : SysV.Call 0 (Owned (2 * P.mc1) P.pm1 ⋆
      MsR P { V with st1 := 32001, fr := setF V.fr .s08 x }) ret s := by
    refine ⟨?_, hK.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hK.rsp, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := P.r.isLt
      omega
    · rw [hK.rsp, Reserve, Owned.zero, emp_sep]; exact hK.mem
  have hs := hF.szs .vmark1Sz (by decide) (by decide)
  refine ProcSpec.call (ProcSpec.romInv (Fn.sparse_memset_spec P.pm1 0 (2 * P.mc1) _ ret)
    Track4.Sp.Search.sparse_sparseBit_inRom) ⟨⟨hcall, hK.rdi, hK.rsi, hK.rdx⟩, hrom⟩ ?_
  rintro os' s' ⟨⟨rfl, ⟨hrsp', hdf', hsv, hm'⟩, -⟩, hrom'⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv
  refine hk s' ⟨⟨⟨by rw [hrsp', hK.rsp]; bv_omega, hdf', hrom'⟩, frOk_set hK.fr (by decide) x, ?_⟩,
    hK.rep, by rw [s15]; exact hK.lab, by rw [s12]; exact hK.ptn, hK.lt, by rw [sbp]; exact hK.rbp,
    hK.code, hK.x4, hK.s40⟩ hrom'
  have e := msR_mk1 P { V with st1 := 32001, fr := setF V.fr .s08 x } (fun _ => 0)
  rw [ms_body_eq, e, ← CellsAt.zeros 2 P.mc1 P.pm1
    (by show 2 * (P.b .vmark1Sz).toNat ≤ 2 ^ 64; omega)]
  rw [hK.rsp, Reserve, Owned.zero, emp_sep] at hm'
  exact hm'

/-- **`RESETMARKS1`** in the process: from the nontrivial pass's entry (443) to `L40b161` (446)
with `NtR`; `HITS` and the facts `SegNontrivial`'s model uses are unchanged. -/
theorem nt_reset {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V : BV}
    {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hP : PassIn t P st split V s)
    (hr9 : s.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V.st1 + 1))
    (k446 : ∀ V' s', NtR t P st split V' s' → V'.w3 = V.w3 →
      RomInv sparseImage.romMem sparseBit 512 s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 446⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 443⟩, os, none⟩ := by
  refine pro_lift (xfer (fun A m =>
      (m.pc = A 446 ∧ NtR t P st split { V with st1 := V.st1 + 1 } m.data) ∨
      (m.pc = A 1195 ∧ NtOv t P st split V m.data)) 443 (by omega) s
    fun {_} hA => nr_a t P st split V s hA hP hr9) hP.at_.mach.rom ?_
  rintro ⟨s1, pc⟩ (⟨hpc, hR⟩ | ⟨hpc, hO⟩) hrom1
  · obtain rfl : pc = _ := hpc
    exact k446 _ s1 hR rfl hrom1
  · obtain rfl : pc = _ := hpc
    refine pro_lift (xfer (fun A m => m.pc = A 1204 + -41859 ∧
        ∃ x, MsK t P st split V x (A 1204) m.data) 1195 (by omega) s1
      fun {_} hA => nr_b t P st split V s1 hA hF hO) hrom1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, x, hK⟩ hrom2
    obtain rfl : pc2 = _ := hpc2
    rw [show ((fun j => sA (min j 1555)) 1204 + -41859 : Int64) = Fn.sparseMemset from tM1203]
    refine nr_ms hF hK hrom2 fun s3 hMR hrom3 => ?_
    refine pro_lift (xfer (fun A m => m.pc = A 446 ∧
        NtR t P st split { V with st1 := 1, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } m.data)
        1204 (by omega) s3 fun {_} hA => nr_c t P st split V x s3 hA hMR) hrom3 ?_
    rintro ⟨s4, pc4⟩ ⟨hpc4, hR4⟩ hrom4
    obtain rfl : pc4 = _ := hpc4
    exact k446 _ s4 hR4 rfl hrom4

end Track4.Sp.Fn.RefineSg
