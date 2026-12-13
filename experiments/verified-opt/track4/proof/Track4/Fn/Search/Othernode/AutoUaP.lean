import Track4.Fn.Search.Othernode.AutoUa3
import Track4.Fn.Search.Othernode.Entry
import Track4.Fn.EmitGenerator

/-!
# `othernode0`: the `userautomproc` calls of the automorphism leaves, in the process

* `ua_call` (796 / 498 to 802 / 504): `oseg_uac` and then `userautomproc = emit_generator`
  (`Fn.Emit.dense_userautom : UserautomC`): the output gains `decimalLines (genWords perm n)`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search Track4.IO
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv)

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- **The `call *%r10`** (`userautomproc`) at index 801 (`autoCanon`, `k = 796`) / 503
(`autoFirst`, `k = 498`), in the process: `emit_generator(…, workperm, …, n)` appends
`decimalLines (genWords perm n)` to the output; the continuation starts at the return address. -/
theorem ua_call (k : Nat) (hk : k = 796 ∨ k = 498)
    (E : Env) (s : MachineData) (os : OS) (G : Proc → Prop) (bs : NautyF → Int) (sb : BitVec 64)
    (sf : StatsF → Int) (perm : Array Nat) (n : Nat) (pw : BitVec 64) (O : List UInt8)
    (R : Mem 64 → Prop)
    (hal : E.r.toNat % 16 = 8) (hT : Tabs s)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hbn : bs .n = n) (hbw : bs .workperm = ptr pw)
    (hrax : s.regs.rax.toBitVec = sb)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofInt 64 emitGeneratorA)
    (hn : n < 2 ^ 31) (hperm : ∀ i < n, perm[i]! < 2147483648)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At sf ⋆ (Owned 8 (E.a - 8#64) ⋆
      (Reserve emitStack (E.a - 8#64) ⋆ (CellsAt 4 pw (arrInt perm) n ⋆ (OutState os.out O ⋆ R))))))
    (hk' : ∀ os' s', os'.stdin = os.stdin → s'.regs.rsp.toBitVec = E.a → s'.df = false →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      (s'.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At sf ⋆ (Owned 8 (E.a - 8#64) ⋆
        (Reserve emitStack (E.a - 8#64) ⋆ (CellsAt 4 pw (arrInt perm) n ⋆
          (OutState os'.out (O ++ decimalLines (genWords perm n)) ⋆ R)))))) →
      Tabs s' →
      Eventually (Proc.step denseImage) G
        ⟨⟨s', chunk019.toExecutable.addrOf (k + 6)⟩, os', none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf k⟩, os, none⟩ := by
  refine run019 (oseg_uac k hk E s bs sb sf _ n hn pw hbn hbw hrax hr10 hrsp hm) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrsi1, hr91, hrbx1, hrbp1, h121, h131, h141, h151, hm1⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hrsi1 hr91 hrbx1 hrbp1 h121 h131 h141 h151 hm1 hT1
  subst hpc1
  rw [show Int64.ofBitVec (BitVec.ofInt 64 emitGeneratorA) = Int64.ofInt emitGeneratorA from rfl]
  have hF : t1.dmem =⋆ RetCell (chunk019.toExecutable.addrOf (k + 6)) t1.regs.rsp.toBitVec ⋆
      (Reserve emitStack t1.regs.rsp.toBitVec ⋆ (CellsAt 4 pw (arrInt perm) n ⋆
        (OutState os.out O ⋆ (nautyR.At bs ⋆ ((statsR sb).At sf ⋆ R))))) := by
    rw [hrsp1]; exact fp_conv (by ac_rfl) hm1
  refine ProcSpec.call (ProcSpec.tabs (Fn.Emit.dense_userautom perm n pw O
    (nautyR.At bs ⋆ ((statsR sb).At sf ⋆ R)) _))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, hrsi1, hr91, hn, hperm, hT1.romOk⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]
    simp only [Env.r] at hal; bv_omega
  rintro os' t2 ⟨⟨hst, ⟨hrsp2, hdf2, hsv2, hm2⟩⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  refine hk' os' t2 hst (by rw [hrsp2, hrsp1]; bv_omega) hdf2 (by rw [sbx, hrbx1])
    (by rw [sbp, hrbp1]) (by rw [s12, h121]) (by rw [s13, h131]) (by rw [s14, h141])
    (by rw [s15, h151]) ?_ hT2
  rw [hrsp1] at hm2; exact fp_conv (by ac_rfl) hm2

end C

end Track4.Search.Othernode
