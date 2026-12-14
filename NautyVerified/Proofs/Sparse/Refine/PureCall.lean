import NautyVerified.Proofs.Sparse.Refine.DistPass
import NautyVerified.Proofs.Sparse.Refine.Code
import NautyVerified.Proofs.Sparse.RefineSg.FunSpec
import NautyVerified.Proofs.Sparse.RefineSg.Corr
import NautyVerified.Proofs.Sparse.Refine.SgFinish

/-!
# The call of `refine_sg_pure`

`wp_tail`: from the main loop's entry state `t` (memory holding it as `Mem`
and `RepD` say, `nv_sg_arg.init` set by the distance pass), `tail` (the stores
of the arguments into `nv_sg_arg`, `nv_sg_arg.e = nv_sg_e0` for a graph without
edges, `active` stored back to itself, the call of `refine_sg_pure`, the copy back
of `*numcells` and the two mark stamps, and the final code) leaves HexGraphIso's
main-loop result `iterF (loopStep g level) n t` in memory with the code
`CLEANUP(MASH(longcode, numcells))`.

It takes `refine_sg_pure`'s contract (`funSpecB`, `refineSgPure_satisfies`) and the
model's correspondence with HexGraphIso's loop (`RunHex`) as hypotheses, and two
facts about the work arrays and the graph that `Mem` and `Ok` do not record: the
first `n` entries of `work1`, `work2` and `work4` are `int`s (`hi1`, `hi2`, `hi4`),
and the graph's `v`, `d` and `e` arrays are in distinct blocks (`hgd`).
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs.Sparse
open NautyVerified.Spec.SortC (iterF)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls} {n : Nat} {L : Loc} {G : Hex.SparseGraph n}

/-- `refine_sg_pure` meets `funSpecB`. -/
abbrev PureOk (xi : ExternalCalls) : Prop :=
  Satisfies xi sge (.Internal sparse.fn.refine_sg_pure) (NautyVerified.Sparse.RefineSg.funSpecB sge)

/-- The main loop's result from `t`. -/
abbrev loopRes (G : Hex.SparseGraph n) (level : Nat) (t : RefineSt n) : RefineSt n :=
  iterF (loopStep (.ofGraph G) level) n t

/-- An `int` value's integer. -/
def vint : val → Lib.Integers.int
  | .Vint x => x
  | _ => ir 0

theorem vint_eq {v : val} (h : ∃ x, v = .Vint x) : v = .Vint (vint v) := by
  obtain ⟨x, rfl⟩ := h; rfl

local notation "N" => Block.nvSgArg

/-- The first `n` entries of a work array, as `int`s. -/
theorem work_ints {m : mem} {b : block} {w : Nat → val} {c : Nat} (h : ArrayAt m .Mint32 b 0 w c)
    (hn : n ≤ c) (hi : ∀ i < n, ∃ x, w i = .Vint x) :
    ArrayAt m .Mint32 b 0 (fun i => .Vint (vint (w i))) n := by
  have hs := h.slice 0 n (by omega)
  simp only [Int.mul_zero, Nat.zero_add] at hs
  exact hs.congr fun i hi' => vint_eq (hi i hi')

theorem wp_tail (hP : PureOk xi) (hR : NautyVerified.Sparse.RefineSg.RunHex) {Q : Post}
    {le : temp_env} {m : mem} {t : RefineSt n} {S : Scr} {d : Bool}
    (hok : Ok n L) (hm : Mem m L G t S) (hr : RepD d L t S) (ht : Tmp le L t)
    (hv : t.Valid L.level) (hb : Budget L.level t) (hc : t.longcode < 2 ^ 31)
    (hsat : (loopRes G L.level t).queue.isEmpty = true ∨ n ≤ (loopRes G L.level t).numcells)
    (hsg : SgArgOk m)
    (hinit : Mem.load .Mint32 m Block.nvSgArg (zOfInt 144) = some (.Vint (ir (if d then 0 else 1))))
    (hgd : [L.bv, L.bd, L.be].Pairwise (· ≠ ·))
    (hi1 : ∀ i < n, ∃ x, S.w1 i = .Vint x) (hi2 : ∀ i < n, ∃ x, S.w2 i = .Vint x)
    (hi4 : ∀ i < n, ∃ x, S.w4 i = .Vint x)
    (hQ : ∀ le' m' S', Mem m' L G (loopRes G L.level t) S' → (∀ i < n, S'.w3[i]! < 2147483648) →
      ArrayAt m' .Mint32 L.bk L.kb (fun _ => .Vint (ir (Hex.GraphIso.Nauty.cleanup
        (Hex.GraphIso.Nauty.mash (loopRes G L.level t).longcode (loopRes G L.level t).numcells)))) 1 →
      WFrame L m m' → SgArgOk m' → Q.normal E0 empty_env le' m') :
    Wp xi sge F tail Q empty_env le m := by
  have hn0 := hok.n0
  refine wp_tailStores hok hm ht hsg hinit ?_
  intro m1 hf1 hc1 hu1 hk1 hv1
  have hm1 : Mem m1 L G t S := hm.sgArg hok hu1
  have hfit := hm.graph.earr.fits
  have hbase := hm.graph.earr.base_nonneg
  have c4 : csize .Mint32 = 4 := rfl
  rw [c4] at hfit
  wp_step; wp_step; wp_step
  refine wp_e0Fix (b := L.be) (o := L.eo) (nde := G.neighbors.size) hf1 hc1
    (hf1 (112, .Mint64, .Vlong (lr G.neighbors.size)) (by simp [sgFields]))
    (hf1 (40, .Mint64, .Vptr L.be L.eo) (by simp [sgFields])) (by omega) ?_
  intro m2 hf2 hc2 hu2 hk2 hv2
  simp only [E0_append]
  have hm2 : Mem m2 L G t S := hm1.sgArg hok hu2
  wp_step
  refine wp_activeLoopS hm2.act (by have := hok.Mlt; omega) ht.active ht.m ?_
  intro le3 m3 hle3 harr3 hpl3 hu3 hk3 hv3
  have hbaN : L.ba ≠ N := hok.sgw _ (by simp [Loc.wblocks])
  have hbaE : L.ba ≠ Block.nvSgE0 := hok.e0w _ (by simp [Loc.wblocks])
  have hm3 : Mem m3 L G t S := hm2.setAct hok hu3 t S.aw harr3 hm2.actRep rfl rfl rfl
  have hc3 : SgArgOk m3 := hc2.unch hu3 (fun e => hbaN e.symm) (fun e => hbaE e.symm)
  have ht3 : Tmp le3 L t := ht.frame (ws := [id.«i»]) (fun x hx => hle3 x (by simpa using hx))
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide)
  obtain ⟨x0, hx0⟩ := hc3.2.2.1
  have hE : ∃ ev : Nat → Lib.Integers.int,
      ArrayAt m3 .Mint32 (eLoc L.be L.eo G.neighbors.size).b
        (intOfZ (Ptrofs.unsigned (eLoc L.be L.eo G.neighbors.size).ofs)) (fun j => .Vint (ev j))
        (eLoc L.be L.eo G.neighbors.size).len ∧
      0 < (eLoc L.be L.eo G.neighbors.size).len ∧
      G.neighbors.size ≤ (eLoc L.be L.eo G.neighbors.size).len ∧
      (eLoc L.be L.eo G.neighbors.size).len < 2 ^ 62 ∧
      (∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int)) ∧
      ((eLoc L.be L.eo G.neighbors.size).b = Block.nvSgE0 ∨ (eLoc L.be L.eo G.neighbors.size).b = L.be) := by
    by_cases h0 : G.neighbors.size = 0
    · simp only [eLoc, h0, ite_true]
      exact ⟨fun _ => x0, hx0.rebase (by simp), by decide, by decide, by decide,
        fun j hj => absurd hj (by omega), by simp⟩
    · simp only [eLoc, h0, ite_false]
      exact ⟨fun j => ir ((Graph.ofGraph G).neighbor j : Int), hm3.graph.earr, by omega, Nat.le_refl _,
        by omega, fun _ _ => rfl, by simp⟩
  obtain ⟨ev, he3, he0, hel, helt, hev, hEb⟩ := hE
  have hf3 : SgFieldsAt m3 (callFields L t S (eLoc L.be L.eo G.neighbors.size) d) := by
    have s8 : Common.Memdata.size_chunk_nat .Mint64 = 8 := rfl
    have s4 : Common.Memdata.size_chunk_nat .Mint32 = 4 := rfl
    intro x hx
    rw [hu3.load _ _ _ (fun e => hbaN e.symm)]
    apply hf2
    simp only [callFields, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [sgFields, notEL, SgApart, s8, s4]
  -- the regions' blocks are distinct
  have hsub : [L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2].Sublist L.wblocks :=
    .cons₂ _ (.cons₂ _ (.cons _ (.cons₂ _ (.cons _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _
      (.cons₂ _ (.cons₂ _ (.cons _ (.cons _ .slnil))))))))))))
  have hR' : ([L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2] ++ [N]).Pairwise (· ≠ ·) :=
    List.pairwise_append.2 ⟨hok.wdistinct.sublist hsub, List.pairwise_singleton _ _,
      fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; exact hok.sgw a (hsub.subset ha)⟩
  have hrd : ∀ z ∈ [L.bv, L.bd, L.be], z ∈ L.rblocks := by
    intro z hz; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp [Loc.rblocks]
  have hEne : ∀ a ∈ [L.bv, L.bd], a ≠ (eLoc L.be L.eo G.neighbors.size).b := by
    intro a ha e
    rcases hEb with h | h <;> rw [h] at e
    · exact hok.e0r a (hrd a (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha ⊢
        rcases ha with rfl | rfl <;> simp)) e
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · exact (List.pairwise_cons.1 hgd).1 L.be (by simp) e
      · exact (List.pairwise_cons.1 (List.pairwise_cons.1 hgd).2).1 L.be (by simp) e
  have hL' : [L.bv, L.bd, (eLoc L.be L.eo G.neighbors.size).b].Pairwise (· ≠ ·) := by
    refine List.pairwise_cons.2 ⟨fun b hb => ?_, List.pairwise_cons.2 ⟨fun b hb => ?_,
      List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl
      · exact (List.pairwise_cons.1 hgd).1 L.bd (by simp)
      · exact hEne L.bv (by simp)
    · simp only [List.mem_singleton] at hb; subst hb; exact hEne L.bd (by simp)
  have hX : ∀ a ∈ [L.bv, L.bd, (eLoc L.be L.eo G.neighbors.size).b],
      ∀ b ∈ [L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2] ++ [N], a ≠ b := by
    intro a ha b hb e
    subst e
    have hb' : a ∈ L.wblocks ∨ a = N := by
      rcases List.mem_append.1 hb with h | h
      · exact .inl (hsub.subset h)
      · exact .inr (List.mem_singleton.1 h)
    have ha' : a ∈ L.rblocks ∨ a = Block.nvSgE0 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl | h
      · exact .inl (by simp [Loc.rblocks])
      · exact .inl (by simp [Loc.rblocks])
      · rcases hEb with h' | h' <;> rw [h'] at h
        · exact .inr h
        · exact .inl (by rw [h]; simp [Loc.rblocks])
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact hok.rw a ha' hb'
    · exact hok.sgr a ha' hb'
    · exact hok.e0w a hb' ha'
    · rw [ha'] at hb'; exact absurd hb' (by decide)
  have hdist : [L.bl, L.bp, L.ba, L.bv, L.bd, (eLoc L.be L.eo G.neighbors.size).b, L.b1, L.b2, L.b3,
      L.b4, L.mb1, L.mb2, N].Pairwise (· ≠ ·) := by
    have h := List.pairwise_append.2 ⟨hL', hR', hX⟩
    have hp : ([L.bv, L.bd, (eLoc L.be L.eo G.neighbors.size).b] ++
        ([L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2] ++ [N])).Perm
        ([L.bl, L.bp, L.ba] ++ [L.bv, L.bd, (eLoc L.be L.eo G.neighbors.size).b] ++
          [L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2, N]) := by
      rw [show [L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2] ++ [N] =
        [L.bl, L.bp, L.ba] ++ [L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2, N] from rfl, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    exact h.perm hp fun h => Ne.symm h
  refine wp_callCopy hP hR hok hm3 hr hv hb hc hsat hf3 hc3 he3 he0 hel helt hev
    (work_ints hm3.w1 hok.c1 hi1) (work_ints hm3.w2 hok.c2 hi2) (work_ints hm3.w4 hok.c4 hi4)
    (fun hd v hv => by rw [hr.starts hd v hv]; rfl) (fun i hi => by rw [hr.queue i hi]; rfl)
    hdist hpl3 ht3 ?_
  intro le' m' S' hm' hw3 hcode hU hK hV hsg'
  have hN : N ∈ scrGlobals := by simp [scrGlobals]
  refine hQ le' m' S' hm' hw3 hcode ⟨?_, fun z _ => ((((hk1.trans hk2).trans hk3).trans hK) z),
    fun z h => hV _ (hv3 _ (hv2 _ (hv1 _ h)))⟩ hsg'
  refine (((hu1.mono fun z hz => ?_).trans (hu2.mono fun z hz => ?_)).trans
    (hu3.mono fun z hz => ?_)).trans (hU.mono fun z hz => ?_)
  · exact .inl (.inr (hz ▸ hN))
  · exact .inl (.inr (hz ▸ hN))
  · exact .inl (.inl (by rw [hz]; simp [Loc.writes, Loc.wblocks]))
  · rcases hz with hz | hz
    · exact .inl (.inl hz)
    · exact .inl (.inr (hz ▸ hN))

end NautyVerified.Proofs.Sparse.Refine
