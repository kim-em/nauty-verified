import Track4.Fn.T3Isautom.ExLoop2
import Track4.Fn.T3Isautom.ExCount

/-!
# `t3_iaex` (any layout): the count, then phase 1 and phase 2, or the fallback

`iaex_spec`: from directive 0 with the contract's entry state `t`, `t3_iaex` either returns
`runE`'s answer (`Done`), or (more than `n / 4` moved points) jumps to `.Lia_orig` with the entry
registers and memory unchanged (`Ent t`). `Ent.call`/`Ent.done`: the old body, run from such a
state, meets `t`'s calling convention.
-/

namespace Track3.Isautom.Ex

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (CellsAt cell cellAddr)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

set_option maxRecDepth 100000

theorem Ent.call {t s : MachineData} {d : Nat} {R : Mem 64 → Prop} {ra : Int64} (he : Ent t s)
    (h : SysV.Call d R ra t) : SysV.Call d R ra s := by
  obtain ⟨ha, hdf, hm⟩ := h
  refine ⟨?_, he.df.trans hdf, ?_⟩
  · show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [he.rsp]; exact ha
  · rw [he.dmem, he.rsp]; exact hm

theorem Ent.done {t s : MachineData} {R : Mem 64 → Prop} {ra : Int64} {b : Bool}
    {st : MachineState} (he : Ent t s) (h : Done s R ra b st) : Done t R ra b st := by
  obtain ⟨hpc, ⟨h1, h2, ⟨a1, a2, a3, a4, a5, a6⟩, h4⟩, h5⟩ := h
  refine ⟨hpc, ⟨?_, h2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, h5⟩
  · rw [h1, he.rsp]
  · rw [a1, he.rbx]
  · rw [a2, he.rbp]
  · rw [a3, he.r12]
  · rw [a4, he.r13]
  · rw [a5, he.r14]
  · rw [a6, he.r15]
  · rw [he.rsp] at h4; exact h4

section
variable [WellFormedLayout iaexProg]

/-- **`t3_iaex`**: `runE`'s answer, or the fallback to `.Lia_orig` (`xA 17 + -4264`). -/
theorem iaex_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat} (M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (rws : Array (VSet n))
    (hcall : SysV.Call 96 (IRest R n M g gw pp perm) ra t)
    (hrdi : t.regs.rdi.toBitVec = g) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hrep : ∀ v < n, SetRep (fun k => gw (M * v + k)) M rws[v]!)
    (hperm : ∀ x < n, perm[x]! < n) (hb : Bnd n M) (b : Bool)
    (hrun : runE (par n M gw perm) = some b) :
    Eventually (step1 iaexProg.toExecutable)
      (fun st => Done t (IRest R n M g gw pp perm) ra b st ∨
        (st.pc = iaexProg.toExecutable.addrOf 17 + -4264 ∧ Ent t st.data))
      ⟨t, iaexProg.toExecutable.addrOf 0⟩ := by
  have hn : n < 2 ^ 31 := by unfold Bnd at hb; omega
  have hM : M < 2 ^ 32 := by unfold Bnd at hb; omega
  refine cnt_spec t ra R n M g gw pp perm hcall.2.2 hrsi hr8 hn hperm _ ⟨fun s' he => ?_⟩
    ⟨fun s' he => Or.inr ⟨rfl, he⟩⟩
  refine pro_spec t ra _ n M g pp _ hcall hrdi hrsi hrcx hr8 (by omega) hM s' he
    ⟨fun s1 hs1 => ?_⟩
  unfold runE at hrun
  cases h1 : rows1 (par n M gw perm) 0 ((par n M gw perm).n + 1) with
  | none => rw [h1] at hrun; simp at hrun
  | some b1 =>
    cases b1 with
    | false =>
      rw [h1] at hrun
      have hb' : b = false := by simp at hrun; first | exact hrun | exact hrun.symm
      subst hb'
      exact rows1_loop t ra R M g gw pp perm rws hb hperm hrep _ _ 0 s1 (Nat.zero_le _)
        (by rw [h1]; simp) ⟨fun h => by rw [h1] at h; simp at h⟩
        ⟨fun _ st hst => Or.inl hst⟩ hs1
    | true =>
      rw [h1] at hrun
      dsimp only at hrun
      exact rows1_loop t ra R M g gw pp perm rws hb hperm hrep _ _ 0 s1 (Nat.zero_le _)
        (by rw [h1]; simp)
        ⟨fun _ s2 hfx h2 h3 h4 h5 => p2_spec t ra _ n M g pp _ s2 hfx h2 h3 h4 h5
          ⟨fun s3 hs3 => words2_loop t ra R M g gw pp perm hb hperm _ _ 0 _ s3 (Nat.zero_le _)
            hs3 (by rw [hrun]; simp)
            ⟨fun h st hst => Or.inl (by rw [hrun] at h; cases h; exact hst)⟩
            ⟨fun h st hst => Or.inl (by rw [hrun] at h; cases h; exact hst)⟩⟩⟩
        ⟨fun h => by rw [h1] at h; simp at h⟩ hs1

end

end Track3.Isautom.Ex
