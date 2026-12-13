import NautyVerified.Proofs.Harness.PartMain
import NautyVerified.Proofs.Harness.Graph

/-!
# The input phase of `main`

`wp_tInput`: with the cursor `st` before the colours `cs`, the edge count and
the edges `es` (`ConsumesL`), `nv_read_ints` and the input loops leave `cs`
in `colour` (their maximum in `maxc`), the adjacency words of `es` in `g`, and
the cursor after them (`RdAt`).
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk longs)
open NautyVerified.Proofs.IO (packSt lo32 ConsumesL)

/-- The temporaries the input phase sets. -/
abbrev InputTemp (x : ident) : Prop :=
  x ≠ dense.id.i ∧ x ≠ dense.id.maxc ∧ x ≠ idOf 711 ∧ x ≠ dense.id.st ∧ x ≠ idOf 712 ∧
    x ≠ dense.id.ne ∧ x ≠ dense.id.es_ ∧ x ≠ idOf 713 ∧ x ≠ dense.id.a ∧ x ≠ dense.id.b ∧
    x ≠ idOf 714 ∧ x ≠ idOf 715

theorem lo32_colour {cs : List Nat} {N j : Nat} (hlen : cs.length = N) (hcs : ∀ j < N, cs[j]! < 2147483648)
    (hj : j < N) : (lo32 ((cs.map (fun c : Nat => (c : Int)))[j]!) : Int) = (cs[j]! : Int) := by
  have h1 : (cs.map (fun c : Nat => (c : Int)))[j]! = (cs[j]! : Int) := by
    simp [List.getElem!_eq_getElem?_getD, hlen, hj]
  rw [h1, lo32_of (by have := hcs j hj; omega)]

theorem wp_tInput (hio : DenseReadOK) {Q : Post} {e : env} {le : temp_env} {m : mem} {bcol bg : block}
    {Mw N : Nat}
    (cs : List Nat) (hlen : cs.length = N) (hcs : ∀ j < N, cs[j]! < 2147483648)
    (es : List (Fin N × Fin N)) (hne : es.length < 2147483648)
    (hN0 : 0 < N) (hN : N < 2147483648) (hMN : Mw * N < 2147483648) (hNM : N ≤ 64 * Mw)
    (hMw : Mw < 2147483648)
    (her : PTree.get dense.id.nv_read e = none) (heri : PTree.get dense.id.nv_read_ints e = none)
    (heb : PTree.get dense.id.«dense_main:bit» e = none) (heg : PTree.get dense.id.g e = none)
    (hcol : PTree.get dense.id.colour le = some (.Vptr bcol Ptrofs.zero))
    (hg : PTree.get dense.id.g le = some (.Vptr bg Ptrofs.zero))
    (hn : PTree.get dense.id.n le = some (.Vint (ir N)))
    (hm : PTree.get dense.id.m le = some (.Vint (ir Mw)))
    (hcz : ArrayAt m .Mint32 bcol 0 (fun _ => .Vint (ir 0)) N)
    (hgz : ArrayAt m .Mint64 bg 0 (fun _ => .Vlong (lr 0)) (Mw * N))
    (hbit : Set.BitTable m Block.denseMainBit) (hb1 : bg ≠ Block.denseMainBit)
    (hb2 : bcol ≠ Block.denseMainBit) (hb3 : bcol ≠ bg)
    {σ₀ : Statement.InState} {t₀ : trace} {pos len lo : Nat} {rem remEnd : List Nat}
    (hst : PTree.get dense.id.st le = some (.Vlong (packSt pos len lo))) (hlo : lo < 2 ^ 32)
    (hR : RdAt dense.id.nv_inbuf σ₀ t₀ pos len rem)
    (hC : ConsumesL (cs.map (fun c : Nat => (c : Int)) ++ [(es.length : Int)] ++
      edgeIns es es.length) rem remEnd)
    (hQ : ∀ t le' m', (∃ pos len lo, PTree.get dense.id.st le' = some (.Vlong (packSt pos len lo)) ∧
        lo < 2 ^ 32 ∧ RdAt dense.id.nv_inbuf σ₀ (t₀ ++ t) pos len remEnd) →
      ArrayAt m' .Mint32 bcol 0 (ints (prefixArr cs N N)) N →
      ArrayAt m' .Mint64 bg 0 (longs (edgeWords Mw es es.length)) (Mw * N) →
      Unch m m' (fun z => z = bcol ∨ z = bg) → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      PTree.get dense.id.maxc le' = some (.Vint (ir (maxPrefix cs N))) →
      (∀ x, InputTemp x → PTree.get x le' = PTree.get x le) →
      Wp Statement.xi ge dense.fn.main tPart (Q.after t) e le' m') :
    Wp Statement.xi ge dense.fn.main tInput Q e le m := by
  obtain ⟨r1, hC1, hC2⟩ := consumesL_append.1 hC
  obtain ⟨r0, hC0, hCn⟩ := consumesL_append.1 hC1
  obtain ⟨r0', hCn', hCn''⟩ := hCn
  simp only [ConsumesL] at hCn''
  subst hCn''
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  apply wp_seq
  let le0 := PTree.set dense.id.maxc (.Vint (ir 0)) le
  have hxs : (cs.map (fun c : Nat => (c : Int))).length = N := by simp [hlen]
  refine wp_readIntsStG (ioDense hio) (idOf 711) dense.id.st (b := bcol) (ofs := Ptrofs.zero)
    (vals := fun _ => .Vint (ir 0)) heri
    (by rw [temps_gso _ _ (by decide)]; exact hst) hlo
    (by
      simp only [Exec.evalExprlist, Exec.evalExpr, typeof, cop]
      rw [temps_gso _ _ (by decide), hst, temps_gso _ _ (by decide), hcol, temps_gso _ _ (by decide),
        hn, hxs]
      simp only [cop, cast_int_long_ir (a := N) ⟨by omega, by omega⟩]
      rfl)
    hR hC0 (by omega) (by rw [hxs]; exact hcz) ?_
  intro t1 pos1 len1 m1 hR1 ha1 hu1 hv1
  have ha1' : ArrayAt m1 .Mint32 bcol 0 (ints (prefixArr cs N N)) N := by
    rw [hxs] at ha1
    refine ha1.congr fun j hj => ?_
    simp only [ints, prefixArr_full hj, lo32_colour hlen hcs hj]
  simp only [seqPost, Post.after]
  let le1 := PTree.set dense.id.st (.Vlong (packSt pos1 len1 0))
    (PTree.set (idOf 711) (.Vlong (packSt pos1 len1 0)) le0)
  have hle1 : ∀ x, x ≠ dense.id.maxc → x ≠ idOf 711 → x ≠ dense.id.st →
      PTree.get x le1 = PTree.get x le := fun x h1 h2 h3 => by
    simp only [le1, le0]; rw [temps_gso _ _ h3, temps_gso _ _ h2, temps_gso _ _ h1]
  apply wp_seq
  rw [colourLoop_eq]
  refine wp_colourMax cs hlen hN hcs
    (by rw [hle1 _ (by decide) (by decide) (by decide)]; exact hcol)
    (by rw [hle1 _ (by decide) (by decide) (by decide)]; exact hn)
    (by simp only [le1, le0]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss])
    ha1' fun le2 hmx2 ho2 => ?_
  simp only [seqPost, Post.after, append_E0]
  have hle2 : ∀ x, x ≠ dense.id.i → x ≠ dense.id.maxc → x ≠ idOf 711 → x ≠ dense.id.st →
      PTree.get x le2 = PTree.get x le := fun x h0 h1 h2 h3 => by rw [ho2 x h0 h1, hle1 x h1 h2 h3]
  have hst2 : PTree.get dense.id.st le2 = some (.Vlong (packSt pos1 len1 0)) := by
    rw [ho2 _ (by decide) (by decide)]; simp only [le1]; rw [temps_gss]
  apply wp_seq
  refine wp_rdstG (ioDense hio) (idOf 712) dense.id.st her hst2 (by decide) hR1 hCn' ?_
  intro t3 pos3 len3 hR3
  obtain ⟨hp3, hl3⟩ := hR3.bound
  simp only [seqPost, Post.after]
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, typeof, cop]
  rw [repr_unsigned_packSt _ hp3 hl3]
  simp only [seqPost, Post.after, E0_append]
  have hz0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := rfl
  have hnb1 : ¬ (bg = bcol) := fun h => hb3 h.symm
  let le3 := PTree.set dense.id.ne (.Vint (ir (es.length : Int)))
    (PTree.set dense.id.st (.Vlong (packSt pos3 len3 (lo32 (es.length : Int))))
      (PTree.set (idOf 712) (.Vlong (packSt pos3 len3 (lo32 (es.length : Int)))) le2))
  have hle3 : ∀ x, x ≠ dense.id.i → x ≠ dense.id.maxc → x ≠ idOf 711 → x ≠ dense.id.st →
      x ≠ idOf 712 → x ≠ dense.id.ne → PTree.get x le3 = PTree.get x le := fun x h0 h1 h2 h3 h4 h5 => by
    simp only [le3]; rw [temps_gso _ _ h5, temps_gso _ _ h3, temps_gso _ _ h4, hle2 x h0 h1 h2 h3]
  have hgz1 : ArrayAt m1 .Mint64 bg 0 (fun _ => .Vlong (lr 0)) (Mw * N) := hgz.unch hu1 hnb1
  apply wp_seq
  refine wp_emptyG (Mw := Mw) (N := N) (hz0 ▸ hgz1) (by
      have : 0 < Mw := by omega
      exact Nat.mul_pos this hN0) hMN hMw hN
    (by rw [hle3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hg)
    (by rw [hle3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hm)
    (by rw [hle3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hn)
    fun le4 m4 ha4 hu4 hg4 _ ho4 => ?_
  simp only [seqPost, Post.after, E0_append]
  rw [hz0] at ha4
  have hbit4 : Set.BitTable m4 Block.denseMainBit :=
    ((hbit.unch hu1 hb2.symm).unch hu4 hb1.symm)
  apply wp_seq
  rw [edgeLoop_eq]
  refine wp_edges hio es hne hMN hNM ha4
    (by rw [ho4 _ (by decide) (by decide), hle3 _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hg)
    (by rw [ho4 _ (by decide) (by decide), hle3 _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hm)
    (by rw [ho4 _ (by decide) (by decide)]; exact temps_gss _ _ _)
    hbit4 heb heg her hb1
    ⟨pos3, len3, lo32 (es.length : Int), r1,
      by rw [ho4 _ (by decide) (by decide)]; simp only [le3]; rw [temps_gso _ _ (by decide), temps_gss],
      lo32_lt _, by simpa only [List.append_nil, append_E0, trace_append_assoc] using hR3,
      by rw [edgeRest_zero]; exact hC2⟩
    fun t5 le5 m5 hR5 ha5 hu5 hg5 ho5 => ?_
  simp only [seqPost, Post.after]
  have h := hQ (t1 ++ (t3 ++ t5)) le5 m5
    (by
      obtain ⟨p5, l5, lo5, h1, h2, h3⟩ := hR5
      refine ⟨p5, l5, lo5, h1, h2, ?_⟩
      simpa only [List.append_nil, append_E0, trace_append_assoc] using h3)
    (ha1'.unch (hu4.trans hu5) hb3)
    ha5
    (hu1.mono (fun z hz => .inl hz) |>.trans ((hu4.trans hu5).mono fun z hz => .inr hz))
    (fun z hz => hg5 _ (hg4 _ ((hv1 z).1 hz)))
    (by rw [ho5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ho4 _ (by decide) (by decide)]
        simp only [le3]
        rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide)]
        exact hmx2)
    (fun x ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ => by
      rw [ho5 x h1 h9 h10 h11 h12 h4, ho4 x h7 h8, hle3 x h1 h2 h3 h4 h5 h6])
  simp only [Post.after, trace_append_assoc, append_E0] at h ⊢
  exact h

end NautyVerified.Proofs.Harness
