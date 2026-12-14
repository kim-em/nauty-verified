import Track4.Sp.Fn.TargetcellSg.JoinsMax

/-!
# `targetcell_sg`: from the joins' head (index 190) to the exit (index 260)

The joins (`joins_run`) and the final loop (`max_run`) from `S190` at cell 0; then `HITS`
and `COUNT` are closed back (`sj_sm`, `close_sm`) and `eax = bestcell` (`JP.best_arg`):
the exit at index 260 (`done260`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (TArgsS SgAt SgLoc SgBounds NausparseAt HeapS targetcellSgD NausparseF
  nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)
open NautyVerified.Proofs.Sparse.Bestcell (cells countAt)

/-- **`K190`**: what follows index 190 reaches `targetcell_sg`'s postcondition. -/
theorem k190 {n : Nat} {t : MachineData} {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64}
    {L : SgLoc} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level tcLevel : Nat} {hint : Int}
    {M : Nat} {R : Mem 64 → Prop} {vs : Nat → Int} {snSz sn : Int} {os : OS}
    (heq : Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint =
      Hex.GraphIso.Nauty.Sparse.bestcell (.ofGraph G) labv ptnv level) :
    K190 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os
      (TGoalS G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra os t) := by
  intro b bs k W1 W2 C s hs hs1 hs2
  have hf : JF (n := n) t labv ptnv level b bs vs k W1 W2 :=
    ⟨hs.hal, hs.bsLen, hs.saved, hs.w40, hs.w8, hs.w16, hs.w24, hs.wb, hs.w34, hs.k0, hs.mi, hs.nnt⟩
  have hkn : k ≤ n := by
    have := hs.mi.good.half; rw [hs.mi.size, hs.mi.first] at this; omega
  have hd : Hd t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 0 ⟨s, A 190⟩ :=
    ⟨rfl, hs.k0, ⟨hs.rsp, hs.df, hs.r13, hs.rbx, hs.rbp, hs.r15, hs.r12, hs.r9, hs.r14, hs.r8⟩,
      hs.r11, hs.r10, fun _ => 0, C, fun _ _ => rfl, hs.cnt, hs.mem⟩
  refine seg52 (joins_run t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 hf _ 0 _ rfl hd) ?_
  rintro ⟨d, pc⟩ hex
  have hpc := hex.1
  simp only at hpc
  subst hpc
  refine seg52 (max_run t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 hf d hex) ?_
  rintro ⟨d', pc'⟩ ⟨hpc', ⟨hrsp, hdf, H, C', hH, -, hm⟩, hrax⟩
  simp only at hpc' hrsp hdf hm hrax
  subst hpc'
  unfold JM at hm
  have hm' := close_sm hs.wb (xs_mono (fun _ h => sj_sm h hs.w34
    (fun i hi => by rw [hH i hi]; decide) hkn) hm)
  have hb := JP.best_arg G labv ptnv level (by rw [hs.mi.size]; exact hs.k0)
  rw [hs.mi.size] at hb
  exact done260 heq b bs d' hrsp hdf hs.bsLen hs.saved hm' hs1 hs2 (by rw [hb]; exact hrax)

end Track4.Sp.Fn.TargetcellSg
