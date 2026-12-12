import NautyVerified.Proofs.RefineCells.Members
import NautyVerified.Proofs.RefineCells.Scan
import NautyVerified.Proofs.RefineCells.Place
import NautyVerified.Proofs.RefineCells.Ends
import NautyVerified.Proofs.RefineCells.Mash

/-!
# One nontrivial cell

`wp_cellBody`: the body of the cells loop on a cell `[cell1, cell2]` with
`cell1 < cell2` is the model's `cell`, and keeps `Inv`.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.RefineCells (Par St Scan bit mash)

variable {xi : ExternalCalls}

/-- The temporaries a cell sets. -/
abbrev cellIds : List ident :=
  [dense.id.«i», dense.id.«bmin», dense.id.«bmax», dense.id.«set1», dense.id.«set2»,
   dense.id.«cnt», dense.id.«c1», dense.id.«x», dense.id.«nv_t», idOf 703, idOf 704, idOf 705,
   idOf 706, dense.id.«c2», dense.id.«maxcell», dense.id.«maxpos», dense.id.«hint», dense.id.«longcode»]

theorem MemOk.congr {C : Ctx} {m : mem} {s t : St} (h : MemOk C m s) (e1 : t.lab = s.lab)
    (e2 : t.ptn = s.ptn) (e3 : t.numcells = s.numcells) (e4 : t.count = s.count)
    (e5 : t.active = s.active) (e6 : t.bucket = s.bucket) (e7 : t.workperm = s.workperm) :
    MemOk C m t := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  exact ⟨a1, e1 ▸ a2, e2 ▸ a3, e3 ▸ a4, e4 ▸ a5, e5 ▸ a6, e5 ▸ a7, e6 ▸ a8, e7 ▸ a9, a10, a11⟩

/-- The temporaries set between the counts and the scan. -/
abbrev preIds : List ident := [dense.id.«i», dense.id.«c1», dense.id.«maxcell»]

/-- The temporaries set after the counts. -/
abbrev postIds : List ident :=
  [dense.id.«i», idOf 706, dense.id.«c1», dense.id.«c2», dense.id.«maxcell», dense.id.«maxpos»,
   dense.id.«hint», dense.id.«longcode»]

theorem MemOk.scalars {C : Ctx} {m : mem} {s : St} (h : MemOk C m s) (l : Nat) (hi mp : Int) :
    MemOk C m { s with longcode := l, hint := hi, maxpos := mp } :=
  ⟨h.agrees, h.lab, h.ptn, h.nc, h.count, h.act, h.actB, h.bucket, h.wp, h.g, h.ws⟩

/-- Enter sequences and skips. -/
macro "wpseq" : tactic => `(tactic| repeat (first
  | (apply wp_seq; try simp only [seqPost, Post.after])
  | (apply wp_skip; try simp only [seqPost, Post.after, E0_append, append_E0])))

/-- Read a temporary through `PTree.set`s. -/
macro "tget" : tactic => `(tactic| simp (disch := decide) only [temps_gso, temps_gss])

theorem wp_cellBody {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    (hlev : InInt C.P.level) {cell1 cell2 : Nat} (h12 : cell1 < cell2) (h2 : cell2 < C.P.n)
    (hc1 : PTree.get dense.id.«cell1» le = some (.Vint (ir cell1)))
    (hc2 : PTree.get dense.id.«cell2» le = some (.Vint (ir cell2)))
    {s' : St} (hcell : RefineCells.cell C.P cell1 cell2 s = some s')
    (hQ : ∀ le' m', Frame cellIds le le' → MemOk C m' s' → StT le' s' → Inv C.P s' →
      Q.normal E0 empty_env le' m' ∧ Q.cont E0 empty_env le' m') :
    Wp xi ge f cellBody Q empty_env le m := by
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ :=
    members_spec C.P s.lab (cell2 + 1 - cell1) cell1 s.count (C.P.n + 1) 0
  generalize hR : RefineCells.members C.P s.lab (cell2 + 1 - cell1) cell1 s.count (C.P.n + 1) 0 = R
    at hr1 hr2 hr3 hr4 hr5
  obtain ⟨cnt, bmin, bmax⟩ := R
  simp only at hr1 hr2 hr3 hr4 hr5
  have hn1 := hD.n_le
  have hn2 := hD.m_lt
  simp only [cellBody]
  wpseq
  apply wp_set_eval
  simp only [Exec.evalExpr, hF.n, typeof, cop, ir_add, E0_append]
  wpseq
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_members (C := C) (s := s) (cell1 := cell1) (cell2 := cell2) (Fix.frame hF (Frame.set' (Frame.set' (Frame.refl membersIds le)
    (by simp) _) (by simp) _)) hM hD hI.lab (by omega) h2 (by tget; exact hc1) (by tget; exact hc2)
    (by tget; push_cast; rfl) (by tget) ?_
  intro le1 m1 hf1 hbmin hbmax hM1
  replace hf1 : Frame membersIds le le1 :=
    (Frame.set' (Frame.set' (Frame.refl membersIds le) (by simp) _) (by simp) _).trans hf1
  rw [hR] at hbmin hbmax hM1
  simp only at hbmin hbmax hM1
  simp only [E0_append]
  simp only [RefineCells.cell, hR] at hcell
  have hbmx : bmax ≤ C.P.n + 1 := by
    rcases Nat.lt_or_ge (C.P.n + 1) bmax with hc | hc
    · by_cases hb : bmin = bmax
      · omega
      · rw [if_neg hb, if_pos hc] at hcell; cases hcell
    · exact hc
  have hbm1 : bmin ≤ bmax := by
    have := hr3 cell1 (by omega) (by omega); omega
  simp only [splitS]
  wpseq
  apply wp_if_eval
  simp only [Exec.evalExpr, hbmin, hbmax, typeof, cop]
  rw [ir_eq (a := (bmin : Int)) (b := (bmax : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases hb : bmin = bmax
  · subst hb
    rw [if_pos rfl] at hcell
    cases hcell
    simp only [decide_true, ite_true]
    wpseq
    have hl1 : PTree.get dense.id.«longcode» le1 = some (.Vlong (lr s.longcode)) :=
      (hf1.get (by decide)).trans hT.longcode
    have hc1' : PTree.get dense.id.«cell1» le1 = some (.Vint (ir cell1)) := (hf1.get (by decide)).trans hc1
    have hcb := hr3 cell1 (by omega) (by omega)
    have hrc := rowCount_le C.P (s.lab cell1).toNat
    have hwn := hD.window
    apply wp_mashU (l := s.longcode) (i := bmin + cell1) hl1 (by have := hI.code; omega)
      (by simp only [Exec.evalExpr, hbmin, hc1', typeof, cop, ir_add]; push_cast; rfl) rfl (by omega)
    apply wp_continue
    simp only [E0_append]
    have hf2 : Frame cellIds le (PTree.set dense.id.«longcode» (.Vlong (lr (mash s.longcode (bmin + cell1) : Nat))) le1) :=
      Frame.set' (hf1.mono (by decide)) (by decide) _
    refine (hQ _ m1 hf2 (hM1.scalars _ s.hint s.maxpos) ?_ ?_).2
    · exact ⟨by tget; exact (hf1.get (by decide)).trans hT.hint,
        by tget; exact (hf1.get (by decide)).trans hT.maxpos, by tget⟩
    · exact ⟨hI.ptn, hI.last, hI.lab, mash_lt _ _⟩
  · rw [if_neg hb, if_neg (show ¬ bmax > C.P.n + 1 by omega)] at hcell
    simp only [show ¬ ((bmin : Int) = bmax) by omega, decide_false, Bool.false_eq_true, ite_false]
    apply wp_skip
    simp only [E0_append]
    have hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ cnt j ∧ bmin ≤ (cnt j).toNat ∧ (cnt j).toNat ≤ bmax := by
      intro j h1 h2
      have e := hr2 j h1 (by omega)
      have := hr3 j h1 (by omega)
      rw [e, Int.toNat_natCast]; omega
    have hF1 : Fix C le1 := Fix.frame hF hf1
    -- zero
    apply wp_seq; simp only [seqPost, Post.after]
    refine wp_zero (C := C) (s := { s with count := cnt }) hF1 hM1 hD hbmx hbm1 hbmin hbmax ?_
    intro le2 m2 hf2 hM2
    simp only [E0_append]
    have hc1' : PTree.get dense.id.«cell1» le1 = some (.Vint (ir cell1)) := (hf1.get (by decide)).trans hc1
    have hc2' : PTree.get dense.id.«cell2» le1 = some (.Vint (ir cell2)) := (hf1.get (by decide)).trans hc2
    replace hf2 : Frame preIds le1 le2 := hf2.mono (by decide)
    -- fill
    apply wp_seq; simp only [seqPost, Post.after]
    refine wp_fill (C := C) (cell1 := cell1) (cell2 := cell2) (Fix.frame hF1 hf2) hM2 hD (Nat.le_of_lt h12) h2
      (fun j hj1 hj2 => by
        show 0 ≤ cnt j ∧ cnt j ≤ C.P.n + 1
        have hh := hcnt j hj1 hj2
        have := Int.toNat_of_nonneg hh.1
        omega)
      ((hf2.get (by decide)).trans hc1') ((hf2.get (by decide)).trans hc2') ?_
    intro le3 m3 hf3 hM3
    replace hf3 : Frame preIds le1 le3 := hf2.trans (hf3.mono (by decide))
    simp only [E0_append]
    -- c1 = cell1; maxcell = -1
    wpseq
    apply wp_set_eval
    simp only [Exec.evalExpr, (hf3.get (by decide)).trans hc1', E0_append]
    wpseq
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop, ir_neg, E0_append]
    apply wp_seq; simp only [seqPost, Post.after]
    have hf3' : Frame preIds le1 (PTree.set dense.id.«maxcell» (.Vint (Lib.Integers.Int.neg (ir 1)))
        (PTree.set dense.id.«c1» (.Vint (ir cell1)) le3)) :=
      Frame.set' (Frame.set' hf3 (by decide) _) (by decide) _
    have hbk : ∀ v, bmin ≤ v → v ≤ bmax →
        RefineCells.fill cnt (RefineCells.zero s.bucket (bmax + 1 - bmin) bmin) (cell2 + 1 - cell1) cell1 v =
          N cnt cell1 cell2 v := by
      intro v h1 h2
      rw [fill_eq, zero_eq, if_pos ⟨h1, by omega⟩]
      simp [N]
    have hinv := ScanInv.init (n := C.P.n) (level := C.P.level) (cnt := cnt) (cell1 := cell1) (cell2 := cell2)
      (bmin := bmin) (bmax := bmax)
      (scan0 { s with count := cnt, bucket := RefineCells.fill cnt (RefineCells.zero s.bucket (bmax + 1 - bmin) bmin) (cell2 + 1 - cell1) cell1 } cell1)
      rfl rfl hbk (fun j h1 h2 => (hcnt j h1 h2).2.1) hI.last hI.code (Nat.le_of_lt h12)
    refine wp_scan (C := C) (cell1 := cell1) (cell2 := cell2) (bmin := bmin) (bmax := bmax)
      (Fix.frame hF1 hf3') hM3 hD ⟨(hf3'.get (by decide)).trans ((hf1.get (by decide)).trans hT.hint),
        (hf3'.get (by decide)).trans ((hf1.get (by decide)).trans hT.maxpos),
        (hf3'.get (by decide)).trans ((hf1.get (by decide)).trans hT.longcode)⟩ hI.ptn hlev h12 h2 hbmx hbm1
      hcnt hinv ((hf3'.get (by decide)).trans hc1') ((hf3'.get (by decide)).trans hc2')
      ((hf3'.get (by decide)).trans hbmin) ((hf3'.get (by decide)).trans hbmax) (by tget) (by tget) ?_
    intro le4 m4 hf4 hsc hptn4 hT4 hM4
    simp only [E0_append]
    have hF4 : Fix C le4 := Fix.frame (Fix.frame hF1 hf3') hf4
    generalize hr : RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin
      (scan0 { s with count := cnt, bucket := RefineCells.fill cnt (RefineCells.zero s.bucket (bmax + 1 - bmin) bmin) (cell2 + 1 - cell1) cell1 } cell1) = r at hsc hptn4 hT4 hM4 hcell
    replace hM4 : MemOk C m4 (St.mk s.lab r.ptn cnt r.bucket s.workperm r.active r.numcells r.hint
        r.maxpos r.longcode) :=
      hM4.congr rfl rfl rfl rfl rfl rfl rfl
    have hfin := ScanInv.final hsc (Nat.le_of_lt h12) (fun j h1 h2 => (hcnt j h1 h2).2.2)
    have hc1'' : PTree.get dense.id.«cell1» le4 = some (.Vint (ir cell1)) :=
      (hf4.get (by decide)).trans ((hf3'.get (by decide)).trans hc1')
    have hc2'' : PTree.get dense.id.«cell2» le4 = some (.Vint (ir cell2)) :=
      (hf4.get (by decide)).trans ((hf3'.get (by decide)).trans hc2')
    apply wp_seq; simp only [seqPost, Post.after]
    refine wp_place (C := C) (cell1 := cell1) (cell2 := cell2) (bmin := bmin) (bmax := bmax) hF4 hM4 hD
      hI.lab h12 h2 hbmx hcnt (fun v h1 h2 h3 => hsc.start v h1 (by omega) h3) hc1'' hc2'' ?_
    intro le5 m5 hf5 hpl hout hM5
    simp only [E0_append]
    have hF5 : Fix C le5 := Fix.frame hF4 hf5
    apply wp_seq; simp only [seqPost, Post.after]
    refine wp_copy (C := C) (cell1 := cell1) (cell2 := cell2) hF5 hM5 hD (Nat.le_of_lt h12) h2
      ((hf5.get (by decide)).trans hc1'') ((hf5.get (by decide)).trans hc2'') ?_
    intro le6 m6 hf6 hM6
    simp only [E0_append]
    have hF6 : Fix C le6 := Fix.frame hF5 hf6
    refine wp_fix (C := C) (cell1 := cell1) hF6 hM6 hD (by omega) (by dsimp only; omega)
      ((hf6.get (by decide)).trans ((hf5.get (by decide)).trans hc1''))
      (by rw [hf6.get (by decide), hf5.get (by decide)]; exact hT4.maxpos) ?_
    intro m7 hM7
    simp only [E0_append]
    obtain rfl := (Option.some.inj hcell).symm
    have hfr : Frame cellIds le le6 := (hf1.mono (by decide)).trans ((hf3'.mono (by decide)).trans
      ((hf4.mono (by decide)).trans ((hf5.mono (by decide)).trans (hf6.mono (by decide)))))
    refine (hQ le6 m7 hfr (hM7.congr rfl rfl rfl rfl rfl rfl rfl) ⟨?_, ?_, ?_⟩ ⟨hptn4, hsc.last, ?_, hsc.code⟩).1
    · rw [hf6.get (by decide), hf5.get (by decide)]; exact hT4.hint
    · rw [hf6.get (by decide), hf5.get (by decide)]; exact hT4.maxpos
    · rw [hf6.get (by decide), hf5.get (by decide)]; exact hT4.longcode
    · intro i hi
      dsimp only
      rw [copy_eq]
      split
      · rename_i hin
        refine PlaceInv.final hpl ?_ i hin.1 (by omega)
        intro p hp1 hp2
        exact hsc.cover p hp1 (by omega)
      · exact hI.lab i hi
