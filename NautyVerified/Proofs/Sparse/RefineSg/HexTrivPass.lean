import NautyVerified.Proofs.Sparse.RefineSg.HexTriv
import HexGraphIso.Nauty.Sparse.BinaryStep
import HexGraphIso.Nauty.Sparse.BinaryProps

/-!
# The trivial pass's division loop against the fold of `cellT`

`divide_triv`: `divide P true` over `hcl[i..hc-1]` computes track 1's fold of `cellT` over
the same list of touched cells, keeping the state invariant `TInv`.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty (IsCell bcount)
open Hex.GraphIso.Nauty.Sparse (RefineSt CellQueue perm_bound)
open NautyVerified.Proofs.Sparse.Refine.Trivial (cellT)

variable {n : Nat}

/-- The facts carried between the touched cells of the trivial pass. -/
structure TInv (P : Par) (s : St) (level stamp : Nat) (b : RefineSt n) : Prop where
  corr : Corr P s b
  cst : CstRep s b
  vm : ∀ v < n, (s.vm2 v = s.mv2 ↔ b.vmarks[v]! = stamp)
  perm : b.lab.toList.Perm (List.range n)
  ss : b.cellstart.size = n
  ps : b.ptn.size = n
  idx : Hex.GraphIso.Nauty.Sparse.Index.Valid n b.lab b.ptn level b.cellstart b.cellend
  q : CellQueue b.ptn level b.active b.queue
  bud : b.numcells + n ≤ 2 * n + bcount b.ptn level n

/-- The touched cells still to be processed are cells of the current partition. -/
def Pending (level : Nat) (b : RefineSt n) (l : List Nat) : Prop :=
  ∀ a ∈ l, IsCell b.ptn level a (b.cellend[a]! + 1 - a) ∧ a < b.cellend[a]! ∧ b.cellend[a]! < n

/-- One `cellT` step keeps the invariant and the pending cells. -/
theorem cellT_step {P : Par} {s : St} {level stamp : Nat} {b : RefineSt n} {a : Nat} {l : List Nat}
    (hn : P.n = n) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m) (hlev : P.level = (level : Int))
    (h : TInv P s level stamp b) (hnd : (a :: l).Nodup) (hpend : Pending level b (a :: l)) :
    ∃ s', trivCell P a s = some s' ∧ TInv P s' level stamp (cellT level stamp a b) ∧
      Pending level (cellT level stamp a b) l ∧
      s'.vm1 = s.vm1 ∧ s'.mv1 = s.mv1 ∧ s'.vm2 = s.vm2 ∧ s'.mv2 = s.mv2 ∧ s'.hcl = s.hcl ∧
      s'.stk = s.stk ∧ (∀ i, s'.hits i = s.hits i ∨ (0 ≤ s'.hits i ∧ s'.hits i < n)) := by
  obtain ⟨hcell, hf, hb⟩ := hpend a (List.mem_cons_self ..)
  have hbl := Hex.GraphIso.Nauty.bcount_le b.ptn level n
  have hbud := h.bud
  obtain ⟨s', e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    trivCell_rep (stamp := stamp) hn hn30 hM hlev h.corr h.cst h.vm h.perm h.ss h.ps hcell hf hb h.q (by omega)
  have hls : b.lab.size = n := by simpa using h.perm.length_eq
  have hC : Hex.GraphIso.Nauty.Sparse.Binary.Cell level a (b.cellend[a]! + 1)
      (fun v => b.vmarks[v]! == stamp) b (cellT level stamp a b) := by
    rw [← NautyVerified.Proofs.Sparse.Refine.Trivial.cellT_eq]
    exact Hex.GraphIso.Nauty.Sparse.binary_step level a stamp b (by omega) (by omega) h.ss
      (fun v hv => by simpa using h.perm.mem_iff.mp hv)
  obtain ⟨v1, v2, v3⟩ := hC.valid h.perm h.ps h.idx hcell (by omega)
  have hvm : (cellT level stamp a b).vmarks = b.vmarks := hC.frame.vmarks
  refine ⟨s', e1, ⟨e2, e3, ?_, v1, ?_, v2, v3, e11, ?_⟩, ?_, e4, e5, e6, e7, e8, e9, e10⟩
  · intro v hv; rw [e6, e7, hvm]; exact h.vm v hv
  · rw [hC.frame.starts_size]; exact h.ss
  · have := h.bud; omega
  · intro a' ha'
    obtain ⟨hc', hf', hb'⟩ := hpend a' (List.mem_cons_of_mem _ ha')
    have hne : a' ≠ a := fun e => (List.nodup_cons.mp hnd).1 (e ▸ ha')
    have hc2 := hC.preserve hcell hc' hne
    have he := v3.ends_eq a' _ hc2 (by omega) (by omega)
    have he' : (cellT level stamp a b).cellend[a']! = b.cellend[a']! := by omega
    rw [he']
    exact ⟨hc2, hf', hb'⟩

/-- `divide P true` over `hcl[i..hc-1]` is the fold of `cellT` over those touched cells. -/
theorem divide_triv {P : Par} {level stamp : Nat}
    (hn : P.n = n) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m) (hlev : P.level = (level : Int)) :
    ∀ (l : List Nat) (f i hc : Nat) (s : St) (b : RefineSt n), TInv P s level stamp b → l.Nodup →
      Pending level b l → (∀ j < l.length, s.hcl (i + j) = (l[j]! : Int)) → i + l.length = hc →
      l.length ≤ f →
      ∃ s', divide P true f i hc s = some s' ∧
        TInv P s' level stamp (l.foldl (fun t a => cellT level stamp a t) b) ∧
        s'.vm1 = s.vm1 ∧ s'.mv1 = s.mv1 ∧ s'.vm2 = s.vm2 ∧ s'.mv2 = s.mv2 ∧ s'.hcl = s.hcl ∧
        s'.stk = s.stk ∧ (∀ i, s'.hits i = s.hits i ∨ (0 ≤ s'.hits i ∧ s'.hits i < n))
  | [], f, i, hc, s, b, h, _, _, _, hl, _ => by
    simp only [List.length_nil, Nat.add_zero] at hl
    subst hl
    refine ⟨s, ?_, h, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .inl rfl⟩
    cases f <;> simp [divide]
  | a :: l, f, i, hc, s, b, h, hnd, hpend, hhcl, hl, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have ha : (s.hcl i).toNat = a := by
      have := hhcl 0 (by simp); simp at this; rw [this]; simp
    obtain ⟨s1, e1, h1, p1, f1, f2, f3, f4, f5, f6, f7⟩ := cellT_step hn hn30 hM hlev h hnd hpend
    obtain ⟨s2, e2, h2, g1, g2, g3, g4, g5, g6, g7⟩ := divide_triv hn hn30 hM hlev l f (i + 1) hc s1
      (cellT level stamp a b) h1 (List.nodup_cons.mp hnd).2 p1
      (fun j hj => by rw [f5, show i + 1 + j = i + (j + 1) by omega]; simpa using hhcl (j + 1) (by simp; omega))
      (by simp at hl; omega) (by simp at hf; omega)
    refine ⟨s2, ?_, h2, g1.trans f1, g2.trans f2, g3.trans f3, g4.trans f4, g5.trans f5, g6.trans f6,
      fun i => ?_⟩
    · simp only [divide]
      rw [if_pos (by simp at hl; omega), ha, e1]
      exact e2
    · rcases g7 i with g | g
      · rw [g]; exact f7 i
      · exact .inr g

end NautyVerified.Sparse.RefineSg
