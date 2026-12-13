import Abi
import TrivRealize
import TrivAsm

/-!
# The bridge for `refine_trivial`

`triv_realizes`: the linked bytes of `refine_trivial` realize its footprint
semantics `Footprint.Sem RefineTrivial.spec` in the sense of `Abi.Realizes`. The
Kraken contract `TrivAsm.triv_native` gives the native run from the native
hypotheses, and `TrivRealize.triv_realize` supplies those hypotheses from the
ABI facts and turns the native exit into CompCert's post-call memory images.
It is `CellsBridge.cells_realizes` for `refine_trivial`.
-/

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls

/-- The linked `refine_trivial`. -/
abbrev trivExe [Kraken.WellFormedLayout trivProgram] : Executable := trivProgram.toExecutable

variable [Kraken.WellFormedLayout trivProgram]

/-- The linked bytes of `refine_trivial` realize its footprint semantics. -/
theorem triv_realizes : Realizes trivExe (Footprint.Sem RefineTrivial.spec) [.DI] (fun _ _ => True) := by
  intro ge rs m t v m' p s ra sem entry regs memory bytes pointers separated slot ret
  have rdi := regs .RDI (by decide)
  obtain ⟨rfl, run⟩ := TrivRealize.triv_realize TrivAsm.triv_native p.data sem s ra (rs (.IR .RDI)) rfl
    (fun b o h => by rw [h] at rdi; exact rdi) entry (fun b ofs w h => memory b ofs w h) bytes pointers
    separated slot ret
  refine ⟨rfl, eventually_weaken _ _ _ _ ?_ run⟩
  rintro u ⟨pc, ⟨n, rfl, rax⟩, sp, saved, df, words', bytes', ptrs'⟩
  exact ⟨⟨pc, rax, sp, saved, fun b ofs w h => words' b ofs w h, bytes', ptrs', df⟩, trivial⟩

end NautyVerified.Hybrid.Abi
