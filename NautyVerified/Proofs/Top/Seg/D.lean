import NautyVerified.Proofs.Top.Seg.Tac

/-!
# Segment D: `nauty()` from `tPost` up to `tFree`

`segD`: the root call returned a level (0 or 1), so neither error branch is
taken; `updatecan` and the copy of `canonlab` into `lab` (`wp_tPostG`), from
`BndD` to `BndE`.

The three `inv*` globals `wp_tPostG` stores are outside the search's blocks and
were not written since `init`: none of them is a block of the graph (new in
`m₀`), of the store (`canong`'s block, or new after `m7`), of `D`'s globals or a
scratch block in use (`D`'s are new after `m7`; nautil.c's `workperm` pair is at
capacity 0 up to the root call, as in `m₀`).
-/

namespace NautyVerified.Proofs.Top

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search
open NautyVerified.Proofs.Alloc (DynAt Keep Zeros)
open NautyVerified.Proofs.Dispatch (Ops DispatchRep DispatchC)
open Hex.GraphIso.Nauty

open Seg

set_option linter.unusedSimpArgs false

section Generic

variable {ge : genv} [E : NautyEnv ge] [T : TopEnv ge] {O : Ops} {n : Nat}
variable [P : Generic.Policy (SearchState n (O.Canon n)) n (γ := O.Gr n)]
variable {xi : ExternalCalls}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem segD (I : TopIn ge O n) : SegD xi I := by
  intro hH Q m₀ mE m1 bI cb le7 m7 cl leR mR t leP mP hd hk
  have hc := hd.prev
  have hb := hc.prev
  have hC := hb.ctx
  have hB := hb.blocks
  have hF7 := hb.frame
  have hFR := hc.frame
  have hu0 := hC.u0
  have hu1 := hC.u1
  have hg7 := hb.grow
  have hgR := hc.grow
  have hgP := hd.frame.2
  -- nautil.c's `workperm` pair is still at capacity 0 at the root call
  have hWsz : Mem.load .Mint64 mR E.nautilWorkpermSz (zOfInt 0) = some (.Vlong (lr 0)) := by
    rw [hFR.load _ _ _ (by tgn), hF7.load _ _ _ (by tgn), hu1.load _ _ _ (by tgn),
      hu0.load _ _ _ (by tgn)]
    exact (hC.init.nauty.nautilWorkperm 4 E.nautilWorkperm).capLd
  -- the three `inv*` globals at the root call
  have hout : ∀ z ∈ [E.invarsuclevel, E.invapplics, E.invsuccesses],
      z ∉ (topS I cb).blocksG I.D.toDispatchRep I.a.gl cl ∧ Mem.valid_block mR z ∧
      ¬ IsWorkG I.D.toDispatchRep mR z ∧ z ≠ E.tcnode0 := by
    intro z hz
    have hzE : z ∈ E.blocks := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> simp [NautyEnv.blocks]
    have hv0 : Mem.valid_block m₀ z := hC.init.envValid z hzE
    have hv7 : Mem.valid_block m7 z := hg7 _ (hC.g1 _ (hC.grow0 _ hv0))
    have hvR : Mem.valid_block mR z := hgR _ hv7
    refine ⟨?_, hvR, ?_, ?_⟩
    · intro hm
      simp only [SLoc.blocksG, List.mem_append] at hm
      rcases hm with ((((hg | hl) | hcz) | hw) | hs) | hgl
      · exact (hC.fresh z (List.mem_append_left _ hg)).1 hv0
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, topS] at hl
        rcases hl with h | h | h | h <;> exact fresh_ne_env hB.fresh hC (by top_mem) hzE h.symm
      · by_cases h0 : I.D.init = Vnullptr
        · rw [hH.laws.null_blocks h0] at hcz
          simp only [List.mem_cons, List.mem_nil_iff, or_false, topS] at hcz
          exact fresh_ne_env hB.fresh hC (by top_mem) hzE hcz.symm
        · rcases hc.canonNew h0 z hcz with h | h
          · exact fresh_ne_env hB.fresh hC (by top_mem) hzE h.symm
          · exact h hv7
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, topS] at hw
        rcases hw with h | h | h | h | h | h | h | h | h | h <;>
          first
            | exact fresh_ne_env hB.fresh hC (by top_mem) hzE h.symm
            | exact TopCtx.ext_env hC (by top_mem) hzE h.symm
      · refine absurd hs ?_
        clear hs
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> (simp only [envSearch]; tgn)
      · exact env_globs' hzE hgl
    · rintro (hw | ⟨cap, hcap, hdy⟩)
      · exact hc.workNew z hw hv7
      · have := hWsz.symm.trans hdy.capLd
        simp only [Option.some.injEq, val.Vlong.injEq] at this
        have h0 : (0 : Nat) = cap := lr_nat_inj (by decide) hdy.capLt this
        omega
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> top_ne
  have hvU : Mem.valid_block mR I.a.bua := by top_valid
  have hvT : Mem.valid_block mR E.tcnode0 := by top_valid
  have hvm : SValidG I.D.toDispatchRep mP (topS I cb) I.a.gl cl := fun z hz =>
    hgP _ (hd.root.valid_all hvU hvT z hz)
  have hld : ∀ z ∈ [E.invarsuclevel, E.invapplics, E.invsuccesses], ∀ c o,
      Mem.load c mP z o = Mem.load c mR z o := by
    intro z hz c o
    obtain ⟨h1, h2, h3, h4⟩ := hout z hz
    refine hd.frame.1.load _ _ _ ?_
    rintro (h | h | h | h | ⟨i, p, hi, -⟩ | ⟨i, p, hi, -⟩)
    · exact h1 h.1
    · exact h h2
    · exact h3 h
    · exact h4 h
    · simp at hi
    · simp at hi
  obtain ⟨v, hv, hv1⟩ := exitValue_root hd.unwind
  have hret : PTree.get dense.id.«retval» leP = some (.Vint (ir v)) := by
    rw [hd.retval, hv]
  have hlab : PTree.get dense.id.«lab» leP = some (.Vptr (topS I cb).bl (topS I cb).lofs) := by
    rw [hd.temps _ (by decide) (by decide), hc.temps _ (by top_mem)]
    simp (config := {decide := true}) only [TopArgs.temps, nTempsG, temps_gso, temps_gss]
    rfl
  refine wp_tPostG I.D I.C hd.search hvm rfl hret hv1 hlab hH.cl hH.cs hH.fit
    (fun z hz => let ⟨h1, h2, h3, _⟩ := hout z hz
      ⟨h1, hgP _ h2, fun h => (hd.workMono z h).elim h3 (· h2)⟩)
    ⟨_, by rw [hld _ (by top_mem)]; exact hc.invarsuclevel.load⟩
    ⟨_, by rw [hld _ (by top_mem)]; exact hc.invapplics.load⟩
    ⟨_, by rw [hld _ (by top_mem)]; exact hc.invsuccesses.load⟩ ?_
  intro le m hS hCn hSt hle
  exact hk le m ⟨hd, hS, hCn, hSt, hle⟩

end Generic

end NautyVerified.Proofs.Top
