import NautyVerified.Proofs.Sparse.RefineSg.HexNt
import NautyVerified.Proofs.Sparse.Refine.Count.Inner
import NautyVerified.Proofs.Sparse.RefineSg.HexStack

/-!
# The extra fragments against `fragLit`

`fragRun_rep`: a later fragment's run loop is `iterF (runStep l w3)`. `frags_rep`: the
model's loop over the later fragments is `iterF (fragStep level last false)` step by step,
`bigpos = -1` standing for `none` (`bpInt`). The pushes have room because the queue only
grows along the loop (`frag_mono`) and the caller bounds the result.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty.Sparse (RefineSt Graph perm_bound)
open NautyVerified.Proofs.Sparse.Refine.Count (runStep fragStep fragNext fragNext_eq fragPre fragPost bpInt
  FragOk iterF_frag_done iterF_frag_next frag_mono fragNext_size iterF_runStep iterF_runStep_fields hashIf
  restRes big replace replace_some)
open NautyVerified.Spec.SortC (iterF)
open NautyVerified.Spec (SetRep)

variable {n : Nat}

/-- `HITS` holds `t`'s hits. -/
def HitsRep (s : St) (t : RefineSt n) : Prop := ∀ v < n, s.hits v = (t.hits[v]! : Int)

theorem fragRun_rep {lab hits : Nat → Int} {jm1 l w3 : Nat} (hj : jm1 < n) :
    ∀ (F k : Nat) (cst : Nat → Int) (t : RefineSt n), k + F = jm1 → LR n lab t.lab → (∀ i < n, t.lab[i]! < n) →
      (∀ v < n, hits v = (t.hits[v]! : Int)) → (∀ v < n, cst v = (t.cellstart[v]! : Int)) → t.cellstart.size = n →
      (fragRun lab hits jm1 l (w3 : Int) F k cst).1 = (iterF (runStep l w3) F (t, k)).2 ∧
      (iterF (runStep l w3) F (t, k)).1.cellstart.size = n ∧
      ∀ v < n, (fragRun lab hits jm1 l (w3 : Int) F k cst).2 v = ((iterF (runStep l w3) F (t, k)).1.cellstart[v]! : Int)
  | 0, _, _, _, _, _, _, _, hc, hs => ⟨rfl, hs, hc⟩
  | F + 1, k, cst, t, hk, hl, hlb, hh, hc, hs => by
    have hk1 : k + 1 < n := by omega
    have hkey : hits (lab (k + 1)).toNat = (t.hits[t.lab[k + 1]!]! : Int) := by
      rw [hl.get hk1, Int.toNat_natCast, hh _ (hlb _ hk1)]
    simp only [fragRun, iterF, runStep, hkey]
    by_cases he : t.hits[t.lab[k + 1]!]! = w3
    · rw [if_pos ⟨by omega, by rw [he]⟩, if_neg (by simp [he])]
      simp only
      rw [hl.get hk1, Int.toNat_natCast]
      exact fragRun_rep hj F (k + 1) _ { t with cellstart := t.cellstart.set! t.lab[k + 1]! l } (by omega) hl hlb hh
        (cst_set hc hs (hlb _ hk1) l) (by simp only; rw [size_set!, hs])
    · rw [if_neg (fun h => he (by exact_mod_cast h.2)), if_pos (by simpa using he)]
      exact ⟨rfl, hs, hc⟩

/-- The scratch a nontrivial division leaves alone. -/
structure Keep (s s' : St) : Prop where
  hits : s'.hits = s.hits
  vm1 : s'.vm1 = s.vm1
  mv1 : s'.mv1 = s.mv1
  vm2 : s'.vm2 = s.vm2
  mv2 : s'.mv2 = s.mv2
  hcl : s'.hcl = s.hcl

theorem Keep.refl (s : St) : Keep s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keep.trans {a b c : St} (h : Keep a b) (k : Keep b c) : Keep a c :=
  ⟨k.hits.trans h.hits, k.vm1.trans h.vm1, k.mv1.trans h.mv1, k.vm2.trans h.vm2, k.mv2.trans h.mv2,
    k.hcl.trans h.hcl⟩

/-- The model state holds `t` (the fields `Corr` keeps, `CELLSTART` and `HITS`). -/
structure NRep (P : Par) (s : St) (t : RefineSt n) : Prop where
  corr : Corr P s t
  cst : CstRep s t
  hits : HitsRep s t

theorem fragPost_eq (l : Nat) (bp : Option Nat) (bs : Nat) (R : RefineSt n × Nat) :
    fragPost l bp bs R =
      if R.2 - l + 1 = 1 then
        ({ R.1 with cellend := R.1.cellend.set! l R.2, cellstart := R.1.cellstart.set! R.1.lab[l]! n }, bp, bs, R.2)
      else if R.2 - l + 1 > bs then
        ({ R.1 with cellend := R.1.cellend.set! l R.2, cellstart := R.1.cellstart.set! R.1.lab[l]! l },
          some (R.1.queue.size - 1), R.2 - l + 1, R.2)
      else ({ R.1 with cellend := R.1.cellend.set! l R.2, cellstart := R.1.cellstart.set! R.1.lab[l]! l }, bp, bs, R.2) := by
  unfold fragPost
  by_cases h1 : R.2 - l + 1 = 1
  · simp only [h1, BEq.rfl, ↓reduceIte]
  · simp only [beq_iff_eq, h1, ↓reduceIte]

/-- The loop over the later fragments. -/
theorem frags_rep {P : Par} {level last : Nat} (hn : P.n = n) (hn30 : n < 2 ^ 30)
    (hlev : P.level = (level : Int)) (hlast : last ≤ n) (L0 H : Array Nat) (hL0 : ∀ i < n, L0[i]! < n) :
    ∀ (F : Nat) (s : St) (t : RefineSt n) (bp : Option Nat) (bs k : Nat),
      NRep P s t → FragOk n L0 H (t, bp, bs, k) → k < last →
      (iterF (fragStep level last false) F (t, bp, bs, k)).1.queue.size ≤ n →
      (iterF (fragStep level last false) F (t, bp, bs, k)).1.numcells ≤ 2 * n →
      ∃ s', frags P (last - 1) F (s, k, (bs : Int), bpInt bp) =
          some (s', (iterF (fragStep level last false) F (t, bp, bs, k)).2.2.2,
            ((iterF (fragStep level last false) F (t, bp, bs, k)).2.2.1 : Int),
            bpInt (iterF (fragStep level last false) F (t, bp, bs, k)).2.1) ∧
        NRep P s' (iterF (fragStep level last false) F (t, bp, bs, k)).1 ∧ Keep s s' ∧ s'.lab = s.lab ∧
        s'.stk = s.stk
  | 0, s, t, bp, bs, k, h, _, _, _, _ => ⟨s, by simp [frags, iterF], h, Keep.refl s, rfl, rfl⟩
  | F + 1, s, t, bp, bs, k, h, hok, hk, hQ, hN => by
    by_cases hd : (t, bp, bs, k).2.2.2 ≥ last - 1
    · rw [iterF_frag_done hd] at hQ hN ⊢
      simp only at hd
      refine ⟨s, ?_, h, Keep.refl s, rfl, rfl⟩
      simp only [frags]; rw [if_neg (by omega)]
    · rw [iterF_frag_next hd] at hQ hN ⊢
      simp only at hd
      have hsz := fragNext_size level last false (t, bp, bs, k)
      have hm := frag_mono level last false F (fragNext level last false (t, bp, bs, k))
      have hqt : t.queue.size < n := by simp only at hsz; omega
      have hnt : t.numcells + 1 ≤ 2 * n := by simp only at hsz; omega
      have hl : k + 1 < n := by omega
      have hlab : t.lab = L0 := hok.lab
      have hhit : t.hits = H := hok.hits
      have hcs : t.cellstart.size = n := hok.cs
      have hps : t.ptn.size = n := hok.ps
      have hlb : ∀ i < n, t.lab[i]! < n := by rw [hlab]; exact hL0
      -- the boundary and the count
      let t1 : RefineSt n := { t with ptn := t.ptn.set! k level, numcells := t.numcells + 1 }
      have hc1 : Corr P { s with ptn := upd s.ptn k P.level, numcells := i32 (s.numcells + 1) } t1 := by
        refine ⟨h.corr.lab, ?_, h.corr.active, h.corr.nactive, h.corr.queue, ?_, h.corr.longcode⟩
        · have := cst_set h.corr.ptn hps (x := k) (by omega) level
          rw [hlev]; exact this
        · show i32 (s.numcells + 1) = ((t.numcells + 1 : Nat) : Int)
          rw [h.corr.numcells, i32_of (by omega) (by omega)]; push_cast; rfl
      obtain ⟨e1, e2⟩ := enqueue_rep hc1 hn (x := k + 1) hl hqt
      simp only [frags]
      rw [if_pos (by omega), e1]
      simp only [enqSt]
      -- the key of the new fragment
      simp only [h.corr.lab (k + 1) hl, Int.toNat_natCast, h.hits _ (hlb _ hl)]
      generalize hWd : t.hits[t.lab[k + 1]!]! = W
      have hpre : fragPre level false t k = (t1.push (k + 1)).hash W := by
        show ((t1.push (k + 1)).hash t.hits[t.lab[k + 1]!]!) = _; rw [hWd]
      have hC3 : Corr P { s with ptn := upd s.ptn k P.level, numcells := i32 (s.numcells + 1), active := addElt s.active (k + 1), act := upd s.act s.nactive ((k + 1 : Nat) : Int), nactive := s.nactive + 1, longcode := mash s.longcode (W : Int) } (fragPre level false t k) := by
        rw [hpre]
        exact { e2 with longcode := (by simp only [RefineSt.hash]; rw [← e2.longcode, mash_nat]; rfl) }
      have hfr := fragRun_rep (lab := s.lab) (hits := s.hits) (w3 := W) (l := k + 1) (n := n) (jm1 := last - 1)
        (by omega) (last - 1 - (k + 1)) (k + 1) s.cst (fragPre level false t k) (by omega) h.corr.lab hlb h.hits
        h.cst hcs
      obtain ⟨r1, r2, r3⟩ := hfr
      have hR := iterF_runStep (n := n) (k + 1) W (last - 1 - (k + 1)) (fragPre level false t k) (k + 1)
      have hRf := iterF_runStep_fields (n := n) (k + 1) W (last - 1 - (k + 1)) (fragPre level false t k) (k + 1)
      have hfn : fragNext level last false (t, bp, bs, k) =
          fragPost (k + 1) bp bs (iterF (runStep (k + 1) W) (last - 1 - (k + 1)) (fragPre level false t k, k + 1)) := by
        rw [fragNext_eq, hWd]
      have hokn := hok.next (level := level) (d := false) (by omega) hlast
      have hkn := NautyVerified.Proofs.Sparse.Refine.Count.fragNext_k level last false t bp bs k (by omega)
      rw [hfn] at hQ hN hokn hkn ⊢
      rw [show last - 1 - (k + 1) = last - 1 - (k + 1) from rfl] at r1 r3
      generalize hRR : iterF (runStep (k + 1) W) (last - 1 - (k + 1)) (fragPre level false t k, k + 1) = R at r1 r2 r3 hR hRf hQ hN hokn hkn
      obtain ⟨cs, hR1, hcs2⟩ := hR
      obtain ⟨hRq, -, hR2a, hR2b⟩ := hRf
      generalize hFR : fragRun s.lab s.hits (last - 1) (k + 1) (W : Int) (last - 1 - (k + 1)) (k + 1) s.cst = FR at r1 r3
      obtain ⟨k', cst'⟩ := FR
      simp only at r1 r3
      subst r1
      -- the model state after the run, before the start of the new fragment
      have hRl : R.1.lab = t.lab := by rw [hR1]; rfl
      have hRqs : R.1.queue.size = t.queue.size + 1 := by rw [hRq, hpre]; simp [RefineSt.hash, RefineSt.push, t1]
      have hna : s.nactive = t.queue.size := h.corr.nactive
      have hC4 : ∀ (y : Nat), Corr P { s with ptn := upd s.ptn k P.level, numcells := i32 (s.numcells + 1), active := addElt s.active (k + 1), act := upd s.act s.nactive ((k + 1 : Nat) : Int), nactive := s.nactive + 1, longcode := mash s.longcode (W : Int), cst := upd cst' t.lab[k + 1]! (y : Int) }
          { R.1 with cellend := R.1.cellend.set! (k + 1) R.2, cellstart := R.1.cellstart.set! R.1.lab[k + 1]! y } := by
        intro y
        rw [hR1]
        exact { hC3 with }
      have hS4 : ∀ (y : Nat), CstRep { s with ptn := upd s.ptn k P.level, numcells := i32 (s.numcells + 1), active := addElt s.active (k + 1), act := upd s.act s.nactive ((k + 1 : Nat) : Int), nactive := s.nactive + 1, longcode := mash s.longcode (W : Int), cst := upd cst' t.lab[k + 1]! (y : Int) }
          { R.1 with cellend := R.1.cellend.set! (k + 1) R.2, cellstart := R.1.cellstart.set! R.1.lab[k + 1]! y } := by
        intro y
        have := cst_set r3 r2 (hlb _ hl) y
        rw [hRl]; exact this
      have hH4 : ∀ (y : Nat), HitsRep { s with ptn := upd s.ptn k P.level, numcells := i32 (s.numcells + 1), active := addElt s.active (k + 1), act := upd s.act s.nactive ((k + 1 : Nat) : Int), nactive := s.nactive + 1, longcode := mash s.longcode (W : Int), cst := upd cst' t.lab[k + 1]! (y : Int) }
          { R.1 with cellend := R.1.cellend.set! (k + 1) R.2, cellstart := R.1.cellstart.set! R.1.lab[k + 1]! y } := by
        intro y v hv
        show s.hits v = _
        rw [hR1]; exact h.hits v hv
      have hsize : ((R.2 : Int) - ((k + 1 : Nat) : Int) + 1) = ((R.2 - (k + 1) + 1 : Nat) : Int) := by omega
      simp only [hsize]
      rw [fragPost_eq] at hQ hN hokn hkn ⊢
      by_cases h1 : R.2 - (k + 1) + 1 = 1
      · have e : ((R.2 - (k + 1) + 1 : Nat) : Int) = 1 := by rw [h1]; rfl
        rw [if_pos h1] at hQ hN hokn hkn ⊢
        have hPn : ((P.n : Nat) : Int) = ((n : Nat) : Int) := by rw [hn]
        simp only [e, ↓reduceIte, ne_eq, not_true_eq_false, false_and, hPn]
        obtain ⟨s', g1, g2, g3, g4, g5⟩ := frags_rep hn hn30 hlev hlast L0 H hL0 F _ _ bp bs R.2
          ⟨hC4 n, hS4 n, hH4 n⟩ hokn (by simp only at hkn; omega)
          hQ hN
        exact ⟨s', g1, g2, ⟨g3.hits, g3.vm1, g3.mv1, g3.vm2, g3.mv2, g3.hcl⟩, g4, g5⟩
      · have e : ((R.2 - (k + 1) + 1 : Nat) : Int) ≠ 1 := by intro e; exact h1 (by exact_mod_cast e)
        rw [if_neg h1] at hQ hN hokn hkn ⊢
        simp only [e, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        by_cases h2 : R.2 - (k + 1) + 1 > bs
        · rw [if_pos h2] at hQ hN hokn hkn ⊢
          rw [if_pos (show ((R.2 - (k + 1) + 1 : Nat) : Int) > (bs : Int) by exact_mod_cast h2)]
          have hbp : ((s.nactive + 1 : Nat) : Int) - 1 = bpInt (some (R.1.queue.size - 1)) := by
            simp only [bpInt, hRqs, hna]; omega
          rw [hbp]
          obtain ⟨s', g1, g2, g3, g4, g5⟩ := frags_rep hn hn30 hlev hlast L0 H hL0 F _ _ _ _ R.2
            ⟨hC4 (k + 1), hS4 (k + 1), hH4 (k + 1)⟩ hokn (by simp only at hkn; omega)
            hQ hN
          exact ⟨s', g1, g2, ⟨g3.hits, g3.vm1, g3.mv1, g3.vm2, g3.mv2, g3.hcl⟩, g4, g5⟩
        · rw [if_neg h2] at hQ hN hokn hkn ⊢
          rw [if_neg (show ¬ ((R.2 - (k + 1) + 1 : Nat) : Int) > (bs : Int) by exact_mod_cast h2)]
          obtain ⟨s', g1, g2, g3, g4, g5⟩ := frags_rep hn hn30 hlev hlast L0 H hL0 F _ _ bp bs R.2
            ⟨hC4 (k + 1), hS4 (k + 1), hH4 (k + 1)⟩ hokn (by simp only at hkn; omega)
            hQ hN
          exact ⟨s', g1, g2, ⟨g3.hits, g3.vm1, g3.mv1, g3.vm2, g3.mv2, g3.hcl⟩, g4, g5⟩

theorem queue_set {act : Nat → Int} {q : Array Nat} (h : ∀ i < q.size, act i = (q[i]! : Int)) {pos : Nat}
    (hp : pos < q.size) (x : Nat) : ∀ i < (q.set! pos x).size, upd act pos (x : Int) i = ((q.set! pos x)[i]! : Int) := by
  intro i hi
  rw [size_set!] at hi
  rw [upd_apply]
  by_cases e : i = pos
  · subst e; rw [if_pos rfl, getElem!_set!_eq _ _ hp]
  · rw [if_neg e, getElem!_set!_ne _ _ e, h i hi]

theorem replace_nc (first : Nat) (s : RefineSt n) (bp : Option Nat) :
    (replace first false s bp).numcells = s.numcells ∧ (replace first false s bp).queue.size = s.queue.size := by
  cases bp with
  | none => exact ⟨rfl, rfl⟩
  | some pos => rw [replace_some]; split <;> simp [hashIf]

/-- The extra fragments: the sort of the rest, the second fragment's push, the later
fragments and the replacement of the largest fragment's queue entry. -/
theorem extra_rep {P : Par} {level first v2 v3 last : Nat} (hn : P.n = n) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m)
    (hlev : P.level = (level : Int)) (h12 : first < v2) (h23 : v2 ≤ v3) (h3l : v3 < last) (hl : last ≤ n)
    {s : St} {u : RefineSt n} (h : NRep P s u) (hls : u.lab.size = n) (hlb : ∀ i < n, u.lab[i]! < n)
    (hcs : u.cellstart.size = n) (hps : u.ptn.size = n) (hqe : ∀ i < u.queue.size, u.queue[i]! < n)
    (hQ : (restRes level first last false u v2 v3).queue.size ≤ n)
    (hN : (restRes level first last false u v2 v3).numcells ≤ 2 * n) :
    ∃ s', extra P first v2 v3 last s = some s' ∧ NRep P s' (restRes level first last false u v2 v3) ∧ Keep s s' := by
  -- the sort
  obtain ⟨lab', stk', e1, e2, e3, e4⟩ := SortRep.sortIndirect_rep (y := s.hits) (lab := s.lab) (stk := s.stk)
    (x := u.lab) (Y := u.hits) (x0 := v3) (len := last - v3) (n := n) h.hits
    (fun i hi => h.corr.lab i (by omega)) (fun i hi => hlb i (by omega)) (by omega) (by omega)
  unfold extra
  simp only
  rw [e1]
  simp only
  generalize hL0 : Hex.GraphIso.Nauty.Sparse.Sort.indirect u.lab u.hits v3 (last - v3) = L0 at e2 e3 e4
  let S2 : RefineSt n := ({ u.hash v3 with lab := L0 }).push v2
  have hrr : restRes level first last false u v2 v3 =
      replace first false (iterF (fragStep level last false) (last - v3)
        ((big first false S2 v2 v3).1, (big first false S2 v2 v3).2.1, (big first false S2 v2 v3).2.2, v3 - 1)).1
        (iterF (fragStep level last false) (last - v3)
        ((big first false S2 v2 v3).1, (big first false S2 v2 v3).2.1, (big first false S2 v2 v3).2.2, v3 - 1)).2.1 := by
    unfold restRes; subst hL0; rfl
  rw [hrr] at hQ hN ⊢
  -- the push of the second fragment
  have hC1 : Corr P { s with longcode := mash s.longcode (v3 : Int), lab := lab', stk := stk' }
      { u.hash v3 with lab := L0 } :=
    ⟨fun i hi => e2 i (by omega), h.corr.ptn, h.corr.active, h.corr.nactive, h.corr.queue, h.corr.numcells,
      by simp only [RefineSt.hash]; rw [h.corr.longcode, mash_nat]⟩
  have hF := frag_mono level last false (last - v3)
    ((big first false S2 v2 v3).1, (big first false S2 v2 v3).2.1, (big first false S2 v2 v3).2.2, v3 - 1)
  have hbf := NautyVerified.Proofs.Sparse.Refine.Count.big_fields first false S2 v2 v3
  have hrf := NautyVerified.Proofs.Sparse.Refine.Count.replace_fields first false
    (iterF (fragStep level last false) (last - v3)
        ((big first false S2 v2 v3).1, (big first false S2 v2 v3).2.1, (big first false S2 v2 v3).2.2, v3 - 1)).1
    (iterF (fragStep level last false) (last - v3)
        ((big first false S2 v2 v3).1, (big first false S2 v2 v3).2.1, (big first false S2 v2 v3).2.2, v3 - 1)).2.1
  have hS2q : S2.queue.size = u.queue.size + 1 := by simp [S2, RefineSt.push, RefineSt.hash]
  have hq : u.queue.size < n := by
    have := hF.1; rw [hbf.1, hS2q] at this; rw [hrf.1] at hQ; omega
  obtain ⟨e5, e6⟩ := enqueue_rep hC1 hn (x := v2) (by omega) (by simpa [RefineSt.hash] using hq)
  rw [e5]
  simp only
  -- `big`
  have hFok : ∀ (bp : Option Nat) (bs : Nat), bs ≤ n → (∀ p, bp = some p → p < S2.queue.size) →
      ∀ (T : RefineSt n), T.lab = L0 → T.hits = u.hits → T.cellstart = S2.cellstart → T.ptn = S2.ptn →
        T.queue = S2.queue → T.longcode < 2 ^ 31 → FragOk n L0 u.hits (T, bp, bs, v3 - 1) := by
    intro bp bs hbs hbp T t1 t2 t3 t4 t5 t6
    refine ⟨t1, t2, by rw [t3]; simpa [S2, RefineSt.push, RefineSt.hash] using hcs,
      by rw [t4]; simpa [S2, RefineSt.push, RefineSt.hash] using hps, t6, fun p hp => by rw [t5]; exact hbp p hp, hbs, ?_⟩
    intro i hi
    rw [t5] at hi ⊢
    simp only [S2, RefineSt.push, RefineSt.hash, Array.size_push] at hi ⊢
    by_cases e : i = u.queue.size
    · subst e; rw [getElem!_push_eq]; omega
    · rw [getElem!_push_lt _ _ (by omega)]; exact hqe i (by omega)
  have hL0b : ∀ i < n, L0[i]! < n := fun i hi => e3 i (by omega)
  have hmash : ∀ (l i : Nat), Hex.GraphIso.Nauty.mash l i < 2 ^ 31 := fun l i => by
    rw [← mash_nat]; exact Nat.lt_of_lt_of_le (mash_lt l i) (by decide)
  -- the later fragments, then the replacement
  have hfin : ∀ (s2 : St) (bp : Option Nat) (bs : Nat) (T : RefineSt n), NRep P s2 T → Keep s s2 →
      FragOk n L0 u.hits (T, bp, bs, v3 - 1) →
      (replace first false (iterF (fragStep level last false) (last - v3) (T, bp, bs, v3 - 1)).1
          (iterF (fragStep level last false) (last - v3) (T, bp, bs, v3 - 1)).2.1).queue.size ≤ n →
      (replace first false (iterF (fragStep level last false) (last - v3) (T, bp, bs, v3 - 1)).1
          (iterF (fragStep level last false) (last - v3) (T, bp, bs, v3 - 1)).2.1).numcells ≤ 2 * n →
      ∃ s', (match frags P (last - 1) (last - v3) (s2, v3 - 1, (bs : Int), bpInt bp) with
        | none => none
        | some (s, _, _, bigpos) =>
          if bigpos ≥ 0 ∧ !isElt s.active first then
            some { s with active := addElt (delElt s.active (s.act bigpos.toNat).toNat) first,
                          act := upd s.act bigpos.toNat first }
          else some s) = some s' ∧
        NRep P s' (replace first false (iterF (fragStep level last false) (last - v3) (T, bp, bs, v3 - 1)).1
          (iterF (fragStep level last false) (last - v3) (T, bp, bs, v3 - 1)).2.1) ∧ Keep s s' := by
    intro s2 bp bs T hR hK hok hQ' hN'
    rw [(replace_nc _ _ _).1] at hN'
    rw [(replace_nc _ _ _).2] at hQ'
    obtain ⟨s3, g1, g2, g3, -, -⟩ := frags_rep hn hn30 hlev hl L0 u.hits hL0b (last - v3) s2 T bp bs (v3 - 1)
      hR hok (by omega) hQ' hN'
    rw [g1]
    simp only
    have hokF := FragOk.iter (level := level) (d := false) hl (last - v3) _ hok (by simp only; omega)
    generalize iterF (fragStep level last false) (last - v3) (T, bp, bs, v3 - 1) = Z at g2 hokF ⊢
    obtain ⟨Z1, Zbp, Zbs, Zk⟩ := Z
    simp only at g2 hokF ⊢
    cases Zbp with
    | none =>
      refine ⟨s3, ?_, g2, hK.trans g3⟩
      simp [bpInt]
    | some pos =>
      have hpos : pos < Z1.queue.size := hokF.bp pos rfl
      have hact : isElt s3.active first = Z1.active.mem first := isElt_eq g2.corr.active (by omega)
      rw [replace_some]
      simp only [bpInt, hact]
      by_cases hm : Z1.active.mem first = true
      · simp only [hm, Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte]
        exact ⟨s3, rfl, g2, hK.trans g3⟩
      · have hm' : Z1.active.mem first = false := by simpa using hm
        simp only [hm', Bool.not_false, and_true, Int.toNat_natCast, ↓reduceIte,
          show (0 : Int) ≤ (pos : Int) from Int.natCast_nonneg _]
        refine ⟨_, rfl, ⟨⟨g2.corr.lab, g2.corr.ptn, ?_, by simpa using g2.corr.nactive, ?_, g2.corr.numcells,
          g2.corr.longcode⟩, g2.cst, g2.hits⟩, ⟨g3.hits.trans hK.hits, g3.vm1.trans hK.vm1, g3.mv1.trans hK.mv1,
          g3.vm2.trans hK.vm2, g3.mv2.trans hK.mv2, g3.hcl.trans hK.hcl⟩⟩
        · show SetRep _ P.m ((Z1.active.erase Z1.queue[pos]!).insert first)
          rw [g2.corr.queue pos hpos, Int.toNat_natCast]
          exact setRep_addElt (setRep_delElt g2.corr.active _) (by omega)
        · exact queue_set g2.corr.queue hpos first
  unfold big at hQ hN ⊢
  by_cases hb : v2 - first < v3 - v2
  · rw [if_neg (by omega)]
    simp only [hb, ↓reduceIte, Bool.not_false] at hQ hN ⊢
    have hna : ((({ s with longcode := mash s.longcode (v3 : Int), lab := lab', stk := stk' } : St).nactive + 1 : Nat) : Int) - 1 =
        bpInt (some (S2.queue.size - 1)) := by
      simp only [bpInt, hS2q, h.corr.nactive]; omega
    have := hfin { enqSt { s with longcode := mash s.longcode (v3 : Int), lab := lab', stk := stk' } v2 with
        longcode := mash (enqSt { s with longcode := mash s.longcode (v3 : Int), lab := lab', stk := stk' } v2).longcode
          ((v3 - v2 : Nat) : Int) } (some (S2.queue.size - 1)) (v3 - v2) (S2.hash (v3 - v2))
      ⟨{ e6 with longcode := (by simp only [RefineSt.hash]; rw [e6.longcode, mash_nat]) },
        h.cst, h.hits⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (hFok _ _ (by omega) (fun p hp => by cases hp; omega) _ rfl rfl rfl rfl rfl (hmash _ _)) hQ hN
    simp only [enqSt] at this hna ⊢
    rw [← hna] at this
    exact this
  · rw [if_pos (by omega)]
    simp only [hb, ↓reduceIte] at hQ hN ⊢
    have := hfin (enqSt { s with longcode := mash s.longcode (v3 : Int), lab := lab', stk := stk' } v2) none (v2 - first) S2
      ⟨e6, h.cst, h.hits⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (hFok _ _ (by omega) (fun p hp => by cases hp) _ rfl rfl rfl rfl rfl (by
        simp only [S2, RefineSt.push, RefineSt.hash]; exact hmash _ _)) hQ hN
    simp only [bpInt] at this
    exact this

end NautyVerified.Sparse.RefineSg
