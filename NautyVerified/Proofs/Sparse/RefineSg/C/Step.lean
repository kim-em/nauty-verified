import NautyVerified.Proofs.Sparse.RefineSg.C.Hits
import NautyVerified.Proofs.Sparse.RefineSg.C.Shell
import NautyVerified.Proofs.Sparse.RefineSg.C.Divide

/-!
# One splitter

`wp_step`: the main loop's body `stepS` runs the model's `step`. `inv_step`: `step`
keeps `Inv`.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base)

variable {xi : ExternalCalls}

/-- `step` keeps `Inv` (from the phases' model facts). -/
theorem inv_step {P : Par} {s s' : St} (hD : Dims P) (hI : Inv P s)
    (hg : 0 < s.nactive ∧ s.numcells < P.n) (hs : Sparse.RefineSg.step P s = some s') :
    Inv P s' := by
  rw [step_eq] at hs
  obtain ⟨hsi, hIs, -⟩ := select_facts hD hI hg.1
  have hIp : Inv P (preHits P s) := reset1_inv hD (del_inv hD hIs _)
  cases hr : hitsSt P (selectSt P s).2.1 (selectSt P s).1 (preHits P s) with
  | none => rw [hr] at hs; cases hs
  | some r =>
    obtain ⟨r1, hc⟩ := r
    rw [hr] at hs
    obtain ⟨hI1, hcn, hcl⟩ := hits_facts hD hIp hsi hr
    obtain ⟨hI2, hcl2⟩ := shell_facts hD hI1 hcn hcl
    exact div_inv hD hI2 hcn hcl2 hs

theorem wp_step {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    (hg : 0 < s.nactive ∧ s.numcells < C.P.n) {s' : St} (hs : Sparse.RefineSg.step C.P s = some s')
    (hQ : ∀ le' m', Fix C le' → MemOk C m' s' → StT le' s' → Q.normal E0 empty_env le' m') :
    Wp xi sge f stepS Q empty_env le m := by
  rw [step_eq] at hs
  obtain ⟨hsi, hIs, -⟩ := select_facts hD hI hg.1
  have hIp : Inv C.P (preHits C.P s) := reset1_inv hD (del_inv hD hIs _)
  cases hr : hitsSt C.P (selectSt C.P s).2.1 (selectSt C.P s).1 (preHits C.P s) with
  | none => rw [hr] at hs; cases hs
  | some r =>
  obtain ⟨r1, hc⟩ := r
  rw [hr] at hs
  obtain ⟨hI1, hcn, hcl⟩ := hits_facts hD hIp hsi hr
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  -- the first trivial cell in the queue, and the selection
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_first hF hM hD hT hI ?_
  intro le1 hfr1 hit1
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_sel (hF.frame hfr1) hM hD (hT.frame hfr1) hI hg.1 hit1 ?_
  intro le2 m2 hF2 hT2 hip2 htv2 hM2
  simp only [E0_append]
  -- NV_SGDEL(isplit); MASH(isplit)
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_del hF2 hM2 hD hsi hip2 ?_
  intro m3 hM3
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  refine wp_mashI (i := ((selectSt C.P s).1 : Int)) hT2.longcode hIs.code
    (by simp only [Exec.evalExpr, hip2]) rfl ⟨by omega, by omega⟩ ?_
  simp only [E0_append]
  -- RESETMARKS(vm1)
  have hId := del_inv hD hIs (selectSt C.P s).1
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_reset1 (s := delSt (selectSt C.P s).1 (selectSt C.P s).2.2)
    (hF2.frame (xs := [sparse.id.«longcode»]) (by frm))
    (hM3.scal _ (Sparse.RefineSg.mash (selectSt C.P s).2.2.longcode (selectSt C.P s).1) _ _ _) hD hId.mv1
    (by tget; exact hT2.mv1) ?_
  intro le4 m4 hfr4 hmt4 hM4
  have g4 : ∀ z, z ∉ [idOf 709, sparse.id.«ij», sparse.id.«mv1»] → z ≠ sparse.id.«longcode» →
      PTree.get z le4 = PTree.get z le2 := fun z h1 h2 => by
    rw [hfr4 z h1]; exact temps_gso (h := h2) _ _
  have hl4 : PTree.get sparse.id.«longcode» le4 = some (.Vlong (lr (Sparse.RefineSg.mash
      (selectSt C.P s).2.2.longcode (selectSt C.P s).1 : Nat))) := by
    rw [hfr4 _ (by decide)]; tget
  -- hitcells = 0
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  -- the hit pass
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_hits (s := preHits C.P s)
    ((hF2.frame (xs := [sparse.id.«longcode»]) (by frm) |>.frame hfr4).frame
      (xs := [sparse.id.«hitcells»]) (by frm))
    (hM4.scal _ _ _ (Sparse.RefineSg.resetMarks C.P.vm1sz (selectSt C.P s).2.2.vm1 (selectSt C.P s).2.2.mv1 |>.2) _) hD
    ⟨by tget; exact (g4 _ (by decide) (by decide)).trans hT2.nactive,
     by tget; exact (g4 _ (by decide) (by decide)).trans hT2.numcells,
     by tget; exact hmt4,
     by tget; exact (g4 _ (by decide) (by decide)).trans hT2.mv2,
     by tget; exact hl4⟩ hIp hsi
    (by tget; exact (g4 _ (by decide) (by decide)).trans htv2)
    (by tget; exact (g4 _ (by decide) (by decide)).trans hip2)
    (by tget) hr ?_
  intro le5 m5 hF5 hT5 hhc5 htv5 hM5
  -- the shellsort, MASH(hitcells), the divisions
  obtain ⟨hI2, hcl2⟩ := shell_facts hD hI1 hcn hcl
  refine wp_shell hF5 hM5 hD hhc5 hcn hI1.hcl ?_
  intro le6 m6 hfr6 hM6
  have hT6 := hT5.frame hfr6
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  refine wp_mashI (i := (hc : Int)) hT6.longcode hI1.code
    (by simp only [Exec.evalExpr]; rw [hfr6 _ (by decide), hhc5]) rfl ⟨by omega, by omega⟩ ?_
  simp only [E0_append]
  refine wp_div (s := shellSt (r1, hc))
    ((hF5.frame hfr6).frame (xs := [sparse.id.«longcode»]) (by frm))
    (hM6.scal r1.nactive (Sparse.RefineSg.mash r1.longcode hc) r1.numcells r1.mv1 r1.mv2) hD
    ⟨by tget; exact hT6.nactive, by tget; exact hT6.numcells, by tget; exact hT6.mv1,
     by tget; exact hT6.mv2, by tget; rfl⟩ hI2
    (by tget; rw [hfr6 _ (by decide)]; exact htv5)
    (by tget; rw [hfr6 _ (by decide)]; exact hhc5) hcn hcl2 hs ?_
  intro le7 m7 hF7 hT7 hM7
  exact hQ le7 m7 hF7 hM7 hT7

end NautyVerified.Proofs.RefineSg
