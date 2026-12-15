import NautyVerified.Proofs.Bestcell.CoreFoot
import NautyVerified.Proofs.Refine.TrivFoot
import NautyVerified.Proofs.Bestcell.ZeroLong

/-!
# `bestcell_core` meets its specification, certificate included

`bestcellCore_satisfies`: the C function meets `coreSpec`. Its nine loads (`wp_coreLoads`) set
up `Frame`, then the scan runs as `bestcell`'s body did, writing only inside `coreWr`: the
first `2 K` ints of `workperm`, `workset` and the first `K` ints of `bucket`, for `K` the
number of nontrivial cells. `cert_fin` turns the exit arrays into `BestcellCore.Cert`: the
model's final state (`BestcellCore.run_final`) is what the walk left, and every byte the walk did
not write is the entry memory's (`Agrees.load_eq`).
-/

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Spec.Bestcell NautyVerified.Source
open NautyVerified.Proofs.Refine NautyVerified.RefineCells.CB
open NautyVerified.RefineCells (byteNat natByte ints words leBytes intBytes intAt wordAt)
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Alloc (Keep)
open NautyVerified.Proofs.Graph (GraphAt)
open NautyVerified.Proofs.Updatecan (tv)
open NautyVerified.Proofs.Set (sk)
open Hex.GraphIso.Nauty (VSet cells)

local notation "N" => Block.nvCellsArg

set_option linter.unusedSimpArgs false

/-! ## What the walk writes -/

/-- The regions the walk writes, for `K` nontrivial cells. -/
def coreWr (K M : Nat) (bP bS bB : block) : List Hybrid.Footprint.Loc :=
  [⟨bP, Ptrofs.zero, 4 * (2 * K), true, false⟩, ⟨bS, Ptrofs.zero, 8 * M, true, true⟩,
   ⟨bB, Ptrofs.zero, 4 * K, true, false⟩]

theorem memP (K M : Nat) (bP bS bB : block) :
    (⟨bP, Ptrofs.zero, 4 * (2 * K), true, false⟩ : Hybrid.Footprint.Loc) ∈ coreWr K M bP bS bB := by
  simp [coreWr]

theorem memS (K M : Nat) (bP bS bB : block) :
    (⟨bS, Ptrofs.zero, 8 * M, true, true⟩ : Hybrid.Footprint.Loc) ∈ coreWr K M bP bS bB := by
  simp [coreWr]

theorem memB (K M : Nat) (bP bS bB : block) :
    (⟨bB, Ptrofs.zero, 4 * K, true, false⟩ : Hybrid.Footprint.Loc) ∈ coreWr K M bP bS bB := by
  simp [coreWr]

theorem unsigned_zero' : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := rfl

theorem coreWr_sub {n M K : Nat} {bg : block} {gofs : ptrofs} {bl : block} {lofs : ptrofs}
    {bp : block} {pofs : ptrofs} {bP bS bB : block} (hK : 2 * K ≤ n) :
    ∀ b z, Hybrid.Footprint.InWritten (coreWr K M bP bS bB) b z →
      Hybrid.Footprint.InWritten (coreLocs n M bg gofs bl lofs bp pofs bP bS bB) b z := by
  rintro b z ⟨l, hl, hw, hb, h1, h2⟩
  simp only [coreWr, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨⟨bP, Ptrofs.zero, 4 * n, true, false⟩, by simp [coreLocs], rfl, hb, h1,
      by simp only [unsigned_zero'] at h2 ⊢; omega⟩
  · exact ⟨_, by simp [coreLocs], rfl, hb, h1, h2⟩
  · exact ⟨⟨bB, Ptrofs.zero, 4 * n, true, false⟩, by simp [coreLocs], rfl, hb, h1,
      by simp only [unsigned_zero'] at h2 ⊢; omega⟩

theorem coreWr_out {n M K : Nat} {bP bS bB : block} (hK : 2 * K ≤ n) :
    ∀ b z, Hybrid.Footprint.InWritten (coreWr K M bP bS bB) b z →
      Hybrid.Footprint.InWritten (coreOut n M bP bS bB) b z := by
  rintro b z ⟨l, hl, hw, hb, h1, h2⟩
  simp only [coreWr, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨⟨bP, Ptrofs.zero, 4 * n, true, false⟩, by simp [coreOut], rfl, hb, h1,
      by simp only [unsigned_zero'] at h2 ⊢; omega⟩
  · exact ⟨_, by simp [coreOut], rfl, hb, h1, h2⟩
  · exact ⟨⟨bB, Ptrofs.zero, 4 * n, true, false⟩, by simp [coreOut], rfl, hb, h1,
      by simp only [unsigned_zero'] at h2 ⊢; omega⟩

theorem coreOut_sub {n M : Nat} {bg : block} {gofs : ptrofs} {bl : block} {lofs : ptrofs}
    {bp : block} {pofs : ptrofs} {bP bS bB : block} :
    ∀ b z, Hybrid.Footprint.InWritten (coreOut n M bP bS bB) b z →
      Hybrid.Footprint.InWritten (coreLocs n M bg gofs bl lofs bp pofs bP bS bB) b z := by
  rintro b z ⟨l, hl, hw, hb, h1, h2⟩
  simp only [coreOut, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨_, by simp [coreLocs], rfl, hb, h1, h2⟩
  · exact ⟨_, by simp [coreLocs], rfl, hb, h1, h2⟩
  · exact ⟨_, by simp [coreLocs], rfl, hb, h1, h2⟩

/-- No byte of `b` from `lo` on is written, if every region of `b` ends by `lo`. -/
theorem not_written {ls : List Hybrid.Footprint.Loc} {b : block} {lo : Int}
    (h : ∀ l ∈ ls, l.writes = true → l.b = b → intOfZ (Ptrofs.unsigned l.ofs) + l.len ≤ lo) :
    ∀ z : Z, lo ≤ intOfZ z → ¬ Hybrid.Footprint.InWritten ls b z := by
  rintro z hz ⟨l, hl, hw, hb, -, h2⟩
  have := h l hl hw hb
  omega

/-- An element no written region reaches is the entry memory's. -/
theorem agrees_arr_eq {m m' : mem} {ls : List Hybrid.Footprint.Loc} (h : Hybrid.Footprint.Agrees m ls m') {chunk : memory_chunk}
    {b : block} {base : Int} {v v' : Nat → val} {n j : Nat} (h1 : ArrayAt m chunk b base v n)
    (h2 : ArrayAt m' chunk b base v' n) (hj : j < n)
    (hout : ∀ z : Z, intOfZ (elemOfs chunk base j) ≤ intOfZ z → ¬ Hybrid.Footprint.InWritten ls b z) :
    v' j = v j := by
  have e := h.load_eq (chunk := chunk) (b := b) (o := elemOfs chunk base j)
    fun z hz _ => hout z hz
  rw [h2.load j hj, h1.load j hj] at e
  exact Option.some.inj e

/-- The blocks are pairwise distinct. -/
theorem pairwise_core {m : mem} {n : Nat} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {grows : Array (VSet n)} {bl : block} {lofs : ptrofs}
    {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level M : Nat}
    {bP bS bB : block} (h : CorePre m bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB) :
    [N, bg, bl, bp, bP, bS, bB].Pairwise (· ≠ ·) := by
  have oP := h.owned bP (.inl rfl)
  have oS := h.owned bS (.inr (.inl rfl))
  have oB := h.owned bB (.inr (.inr rfl))
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, ne_eq]
  refine ⟨⟨fun e => h.nN bg (.inl rfl) e.symm, fun e => h.nN bl (.inr (.inl rfl)) e.symm,
    fun e => h.nN bp (.inr (.inr (.inl rfl))) e.symm,
    fun e => h.nN bP (.inr (.inr (.inr (.inl rfl)))) e.symm,
    fun e => h.nN bS (.inr (.inr (.inr (.inr (.inl rfl))))) e.symm,
    fun e => h.nN bB (.inr (.inr (.inr (.inr (.inr rfl))))) e.symm⟩,
    ⟨h.dGL, h.dGP, fun e => oP.1 e.symm, fun e => oS.1 e.symm, fun e => oB.1 e.symm⟩,
    ⟨h.dLP, fun e => oP.2.1 e.symm, fun e => oS.2.1 e.symm, fun e => oB.2.1 e.symm⟩,
    ⟨fun e => oP.2.2 e.symm, fun e => oS.2.2 e.symm, fun e => oB.2.2 e.symm⟩,
    ⟨h.dPS, h.dPB⟩, h.dSB, fun _ h => h.elim⟩

open NautyVerified.BestcellCore (St) in
/-- The certificate, from the exit arrays of the walk: `workperm` holds the starts and their
representatives below `2 K`, `workset` the last winning cell's set (or its entry words) and
`bucket` the joined-cell counts below `K`; all else is as on entry. -/
theorem cert_fin {m mF : mem} {n : Nat} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {grows : Array (VSet n)} {bl : block} {lofs : ptrofs}
    {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level M : Nat}
    {bP bS bB : block} {sg : Senv.t}
    (hf : FieldsAt m (bcFields n bg gofs bl lofs bp pofs level M bP bS bB))
    (hpre : CorePre m bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB)
    {wpi : Nat → Lib.Integers.int} (hw : ArrayAt m .Mint32 bP 0 (fun i => .Vint (wpi i)) n)
    {wsw : Nat → Lib.Integers.int64} (hs : ArrayAt m .Mint64 bS 0 (longs wsw) M)
    {bv0 : Nat → val} {bi : Nat → Lib.Integers.int} (hb0 : ArrayAt m .Mint32 bB 0 bv0 (n + 2))
    (hbi : ∀ i < n, bv0 i = .Vint (bi i))
    {m1 : mem} (hz : Hybrid.Footprint.AgreesB m (coreOut n M bP bS bB) m1)
    (hw1 : ArrayAt m1 .Mint32 bP 0 (fun _ => .Vint (ir 0)) n)
    {bv1 : Nat → val} (hb1 : ArrayAt m1 .Mint32 bB 0 bv1 (n + 2))
    (hbz : ∀ i < n, bv1 i = .Vint (ir 0))
    (hag : Hybrid.Footprint.AgreesB m1 (coreWr (starts' ptn level n).length M bP bS bB) mF)
    {wvF : Nat → val} (hwF : ArrayAt mF .Mint32 bP 0 wvF n)
    (hwF1 : ∀ k < (starts' ptn level n).length,
      wvF k = .Vint (ir ((starts' ptn level n)[k]! : Int)))
    (hwF2 : ∀ k < (starts' ptn level n).length,
      wvF ((starts' ptn level n).length + k) = .Vint (ir (lab[(starts' ptn level n)[k]!]! : Int)))
    {valsF : Nat → val} (hsF : ArrayAt mF .Mint64 bS 0 valsF M)
    (hsW : WsIs n M lab ptn level (starts' ptn level n) (longs wsw)
      (lastWin ptn level (starts' ptn level n) (starts' ptn level n).length) valsF)
    {bvF : Nat → val} (hbF : ArrayAt mF .Mint32 bB 0 bvF (n + 2))
    (hbF1 : ∀ x < (starts' ptn level n).length, bvF x = .Vint (ir
      (((List.range' 1 ((starts' ptn level n).length - 1)).foldl
        (rowsStep ⟨grows⟩ lab ptn level (starts' ptn level n).toArray)
        (Array.replicate (starts' ptn level n).length 0))[x]! : Int))) :
    BestcellCore.Cert sg [.Vptr N Ptrofs.zero] m
      (.Vlong (lr (Hex.GraphIso.Nauty.bestcell ⟨grows⟩ lab ptn level : Int))) mF := by
  have hn0 := hpre.n0
  have hnlt := hpre.nlt
  have hMlt := hpre.Mlt
  have hM1 := hpre.M1
  have hd := pairwise_core hpre
  have hS2 : 2 * (starts' ptn level n).length ≤ n := by
    have := starts_len2 hpre.psize hpre.plast n 0 (by omega); omega
  generalize hSd : starts' ptn level n = S at hag hwF1 hwF2 hsW hbF1 hS2
  have hb : ArrayAt m .Mint32 bB 0 (fun i => .Vint (bi i)) n :=
    (hb0.shrink (by omega)).congr hbi
  obtain ⟨ins, hread, hins⟩ := readAll_core (bg := bg) (gofs := gofs) (bl := bl) (lofs := lofs)
    (bp := bp) (pofs := pofs) hn0 hM1 hpre.graph hpre.larr hpre.parr hw hs hb
  have hinp := inputs_core (level := level) (lab := lab) (ptn := ptn) hpre.graph hn0 hnlt hMlt
    hpre.nM hpre.lsmall hpre.psize hpre.psmall hpre.plast
  obtain ⟨sF, hrun, hwp, hbk1, hbk2, hmw⟩ :=
    BestcellCore.run_final hinp (BestcellCore.zeroWB n (coreSt n M wpi wsw bi))
  have eS : startsOf (cells.go ptn level n (n - 0) 0) = S := hSd
  rw [eS] at hwp hbk1 hbk2 hmw
  have hran := run_core (bg := bg) (gofs := gofs) (bl := bl) (lofs := lofs) (bp := bp)
    (pofs := pofs) (bP := bP) (bS := bS) (bB := bB) hnlt hMlt hpre.levlt hins hrun
  have dPS := hpre.dPS
  have dPB := hpre.dPB
  have dSB := hpre.dSB
  have hagT : Hybrid.Footprint.AgreesB m (coreOut n M bP bS bB) mF :=
    hz.trans (hag.widen (coreWr_out hS2))
  refine cert_core hn0 hnlt hM1 hMlt hd hf hw hs hb hread hran
    (hagT.1.widen coreOut_sub) ?_ ?_ ?_
  · -- `workperm`
    refine hwF.congr fun j hj => ?_
    rw [hwp j]
    by_cases h1 : j < S.length
    · rw [ite_eq_left h1]; exact hwF1 j h1
    rw [if_neg h1]
    by_cases h2 : j < 2 * S.length
    · rw [if_pos h2]
      have := hwF2 (j - S.length) (by omega)
      rwa [show S.length + (j - S.length) = j by omega] at this
    rw [if_neg h2]
    have e := agrees_arr_eq hag.1 hw1 hwF hj fun z hz => not_written (lo := 4 * j) (fun l hl _ hb => by
      simp only [coreWr, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp only [unsigned_zero']; push_cast; omega
      · exact absurd hb (Ne.symm dPS)
      · exact absurd hb (Ne.symm dPB)) z (by
        simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl] at hz; omega)
    rw [e]
    simp only [BestcellCore.zeroWB, ite_eq_left hj]
  · -- `workset`
    have hpl : PlainAt mF bS (Ptrofs.unsigned Ptrofs.zero) (8 * M) := PlainAt.agreesB hpre.wsP hagT
    generalize hlw : lastWin ptn level S S.length = o at hsW hmw
    cases o with
    | none =>
      refine act_after (aw := wsw) (hsF.congr fun w hw => hsW w hw) hpl fun k hk => ?_
      rw [hmw k hk]
      show _ = wordAt (words (fun i => bv64 (wsw i)) M) k
      rw [wordAt_words hk]
    | some v =>
      obtain ⟨ws, h1, h2⟩ := hsW
      exact act_after (aw := ws) (hsF.congr h1) hpl fun k hk => setRep_words' h2 hmw k hk
  · -- `bucket`
    refine (hbF.shrink (by omega)).congr fun j hj => ?_
    by_cases h1 : j < S.length
    · rw [hbF1 j h1, hbk1 j h1]
    rw [hbk2 j (by omega)]
    have e := agrees_arr_eq hag.1 hb1 hbF (by omega : j < n + 2) fun z hz => not_written (lo := 4 * j) (fun l hl _ hb => by
      simp only [coreWr, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact absurd hb dPB
      · exact absurd hb dSB
      · simp only [unsigned_zero']; push_cast; omega) z (by
        simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl] at hz; omega)
    rw [e, hbz j hj]
    simp only [BestcellCore.zeroWB, ite_eq_left hj]

/-! ## The function -/

theorem eq_and_cert {v w : val} {P : Prop} {D : val → Prop} (hv : v = w) (hp : P) (hd : D w) :
    v = w ∧ P ∧ D v :=
  ⟨hv, hp, hv ▸ hd⟩

variable {xi : ExternalCalls}

theorem bestcellCore_satisfies {n : Nat} (bg : block) (gofs : ptrofs)
    (gw : Nat → Lib.Integers.int64) (grows : Array (VSet n)) (bl : block) (lofs : ptrofs)
    (lab : Array Nat) (bp : block) (pofs : ptrofs) (ptn : Array Nat) (level M : Nat)
    (bP bS bB : block) :
    Satisfies xi ge (.Internal Source.dense.fn.bestcell_core)
      (coreSpec bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB) := by
  -- `bestcell_core` is recorded: its post carries the certificate
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = coreEntry ∧ m = m₀) ?_ ?_ (record := by
      intro R hR eq
      simp only [recordedFunctions, List.mem_cons, List.mem_nil_iff, or_false] at hR
      rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · intro args m t v m' _ hpost
        exact ⟨hpost.1, hpost.2.2.2⟩
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, coreEntry, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hfl, hpre⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [Source.dense.fn.bestcell_core.fn_body_eq, coreBody_eq]
    simp only [coreBody]
    refine wp_coreLoads hfl ?_
    have hn0 := hpre.n0
    have hnlt := hpre.nlt
    have hMlt := hpre.Mlt
    have hM1 := hpre.M1
    have hnM := hpre.nM
    let le0 := coreLoaded n bg gofs bl lofs bp pofs level M bP bS bB
    have hf0 : Frame m le0 bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB :=
      { hg := by simp (config := {decide := true}) only [le0, coreLoaded, temps_gso, temps_gss]
        hlab := by simp (config := {decide := true}) only [le0, coreLoaded, temps_gso, temps_gss]
        hptn := by simp (config := {decide := true}) only [le0, coreLoaded, temps_gso, temps_gss]
        hlev := by simp (config := {decide := true}) only [le0, coreLoaded, temps_gso, temps_gss]
        hm := by simp (config := {decide := true}) only [le0, coreLoaded, temps_gso, temps_gss]
        hn := by simp (config := {decide := true}) only [le0, coreLoaded, temps_gss]
        wpP := by simp (config := {decide := true}) only [le0, coreLoaded, temps_gso, temps_gss]
        wsP := by simp (config := {decide := true}) only [le0, coreLoaded, temps_gso, temps_gss]
        bkP := by simp (config := {decide := true}) only [le0, coreLoaded, temps_gso, temps_gss]
        graph := hpre.graph, larr := hpre.larr, lsmall := hpre.lsmall, parr := hpre.parr
        psize := hpre.psize, psmall := hpre.psmall, plast := hpre.plast, levlt := hpre.levlt
        dPS := hpre.dPS, dPB := hpre.dPB, dSB := hpre.dSB, owned := hpre.owned
        n0 := hn0, nlt := hnlt, M1 := hM1, Mlt := hMlt, nM := hnM }
    obtain ⟨wpi0, hw0⟩ := hpre.wpA
    obtain ⟨wsw, hws0⟩ := hpre.wsA
    obtain ⟨bv0, bi0, hb0, hbi0⟩ := hpre.bkA
    -- zero `workperm[0..n)` and `bucket[0..n)`
    show Wp xi ge _ (zeroLoop coreScan) _ empty_env le0 m
    refine wp_zeroLoop (ls := coreOut n M bP bS bB) (KP := n) (KB := n) (by simp [coreOut])
      (Nat.le_refl _) (by simp [coreOut]) (Nat.le_refl _) hf0.hn (Nat.le_refl _) (by omega)
      (by omega) (by omega) hf0.wpP hf0.bkP hw0 hb0 hf0.dPB ?_
    intro le1 m1 wv1 bv hw1 hwz1 hb hbz1 hu1 kP1 kB1 hag1 ho1
    have nS : ¬ (bS = bP ∨ bS = bB) := by
      rintro (h | h); exact hf0.dPS h.symm; exact hf0.dSB h
    have hmod1 : Mod m m1 bP bS bB :=
      ⟨hu1.mono fun _ h => h.elim .inl fun h => .inr (.inr h), kP1, Keep.unch hu1 nS, kB1⟩
    have hf : Frame m1 le1 bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB :=
      (hf0.unch (hu1.mono fun _ h => h.elim .inl fun h => .inr (.inr h))).temps fun x hx =>
        ho1 x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hw : ArrayAt m1 .Mint32 bP 0 (fun _ => .Vint (ir 0)) n := hw1.congr hwz1
    have hws := hws0.unch hu1 nS
    show Wp xi ge _ coreScan _ empty_env le1 m1
    simp only [coreScan]
    -- `i = nnt = 0;`
    wp_step; wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gso _ _ (show id.t9 ≠ id.nnt by decide), temps_gss, E0_append]
    let le2 := PTree.set id.i (.Vint (ir 0)) (PTree.set id.nnt (.Vint (ir 0))
      (PTree.set id.t9 (.Vint (ir 0)) le1))
    show Wp xi ge _ _ _ empty_env le2 m1
    have hf2 := hf.temps (le' := le2) fun x hx => by
      simp only [le2]
      rw [temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    -- the starts of the nontrivial cells
    wp_step
    refine wp_starts hf2 hw (temps_gss _ _ _) (by simp only [le2]; rw [temps_gso _ _ (by decide),
      temps_gss]) (ls := coreWr (starts' ptn level n).length M bP bS bB)
      (KP := 2 * (starts' ptn level n).length) (memP _ _ _ _ _) (by omega) ?_
    intro le3 m3 wv3 hw3 hwS hnnt3 hu3 hk3 hag3 ho3 hSlen
    generalize hSd : starts' ptn level n = S at hwS hnnt3 hSlen hag3
    have hSn : ∀ k < S.length, S[k]! < n := fun k hk => by
      subst hSd
      rw [getElem!_pos _ k hk]
      exact (mem_starts hpre.psize hpre.plast _ _ _ (List.getElem_mem hk)).2.1
    have hSp : ∀ k < S.length, level < ptn[S[k]!]! := fun k hk => by
      subst hSd
      rw [getElem!_pos _ k hk]
      exact (mem_starts hpre.psize hpre.plast _ _ _ (List.getElem_mem hk)).2.2
    have hf3 := (hf2.unch (m' := m3) (hu3.mono fun _ hz => .inl hz)).temps ho3
    have hmod3 : Mod m m3 bP bS bB := hmod1.trans (hf.modP hu3 hk3)
    -- `if (nnt == 0) return n;`
    simp only [E0_append]
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hnnt3, typeof, cop]
    rw [ir_eq (a := (S.length : Int)) (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
    by_cases hS0 : S.length = 0
    · rw [ite_eq_left (by simp [hS0])]
      wp_step; wp_step
      apply wp_return_some_eval
      simp only [Exec.evalExpr, hf3.hn, typeof, cop, Source.dense.fn.bestcell_core.fn_return_eq,
        Nextelement.free_empty]
      have hv : (.Vlong (Cfrontend.Cop.cast_int_long .Signed (ir (n : Int))) : val) =
          .Vlong (lr (Hex.GraphIso.Nauty.bestcell ⟨grows⟩ lab ptn level : Int)) := by
        rw [bestcell_nil _ _ _ _ (by rw [← hSd] at hS0; exact hS0),
          cast_int_long_ir ⟨by omega, by omega⟩]
      refine ⟨rfl, hv, ⟨hmod3, hag1.trans (hag3.widen (coreWr_out (by omega)))⟩, ?_⟩
      rw [hv]
      have hws3 := hws.unch hu3 hf.dPS.symm
      have hb3 := hb.unch hu3 hf.dPB.symm
      subst hSd
      exact cert_fin hfl hpre hw0 hws0 hb0 hbi0 hag1 hw hb hbz1 hag3 hw3 hwS (fun k hk => absurd hk (by omega)) hws3
        (by rw [hS0]; intro w _; rfl) hb3 (fun k hk => absurd hk (by omega))
    · rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
      apply wp_skip
      have hS1 : 1 ≤ S.length := by omega
      -- clear `bucket`
      have hb3 := hb.unch hu3 hf.dPB.symm
      wp_step
      refine wp_clear hf3.bkP hb3 (by omega) (K := S.length) (by omega) hnnt3
        (ls := coreWr S.length M bP bS bB) (KB := S.length) (memB _ _ _ _ _) (Nat.le_refl _) ?_
      intro le4 m4 bv4 hb4 hbv4 hu4 hk4 hag4 ho4
      have hf4 := (hf3.unch (m' := m4) (hu4.mono fun _ hz => .inr (.inr hz))).temps (le' := le4)
        fun x hx => ho4 x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hmod4 : Mod m m4 bP bS bB := hmod3.trans (hf3.modB hu4 hk4)
      have hnnt4 : PTree.get id.nnt le4 = some (.Vint (ir (S.length : Int))) := by
        rw [ho4 _ (by decide) (by decide)]; exact hnnt3
      -- the representatives above the starts
      have hS2 : 2 * S.length ≤ n := by
        have h2 : 2 * (starts' ptn level n).length ≤ n - 0 :=
          starts_len2 hpre.psize hpre.plast n 0 (by omega)
        rw [hSd] at h2; omega
      wp_step
      refine wp_reps hf4 (hw3.unch hu4 hf.dPB) hwS hSn hS2 hnnt4
        (ls := coreWr S.length M bP bS bB) (KP := 2 * S.length) (memP _ _ _ _ _) (Nat.le_refl _) ?_
      intro le4' m4' hw4 hu4' hk4' hag4' ho4'
      have hf4' := (hf4.unch (m' := m4') (hu4'.mono fun _ hz => .inl hz)).temps (le' := le4')
        fun x hx => ho4' x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hmod4' : Mod m m4' bP bS bB := hmod4.trans (hf4.modP hu4' hk4')
      have hnnt4' : PTree.get id.nnt le4' = some (.Vint (ir (S.length : Int))) := by
        rw [ho4' _ (by decide)]; exact hnnt4
      have hwS4 : ∀ k < S.length, repW wv3 lab S S.length k = .Vint (ir (S[k]! : Int)) :=
        fun k hk => by rw [repW_lo _ _ _ _ hk]; exact hwS k hk
      have hwR4 : ∀ k < S.length, repW wv3 lab S S.length (S.length + k) =
          .Vint (ir (lab[S[k]!]! : Int)) := fun k hk => repW_hi _ _ _ hk
      simp only [E0_append]
      -- the joined-cell counts
      wp_step
      refine wp_rows hf4' hw4 hwS4 hSn hwR4 hS2
        (((hws.unch hu3 hf.dPS.symm).unch hu4 hf.dSB).unch hu4' hf.dPS.symm)
        (hb4.unch hu4' hf.dPB.symm) hbv4 hSlen hS1 hSp hnnt4'
        (ls := coreWr S.length M bP bS bB) (memS _ _ _ _ _) (KB := S.length) (memB _ _ _ _ _)
        (Nat.le_refl _) ?_
      intro le5 m5 vals5 bv5 hws5 hW5 hb5 hbv5 hu5 hk5S hk5B hag5 ho5
      have hf5 := (hf4'.unch (m' := m5) (hu5.mono fun _ hz => .inr hz)).temps (le' := le5)
        fun x hx => ho5 x (by
          unfold RowT PairT; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hmod5 : Mod m m5 bP bS bB := hmod4'.trans
        ⟨hu5.mono fun _ hz => .inr hz,
          Keep.unch hu5 (by rintro (h | h); exact hf.dPS h; exact hf.dPB h), hk5S, hk5B⟩
      have hnnt5 : PTree.get id.nnt le5 = some (.Vint (ir (S.length : Int))) := by
        rw [ho5 _ (by unfold RowT PairT; decide) (by decide)]; exact hnnt4'
      -- the argmax
      simp only [E0_append]
      have hbnd := rows_bound (n := n) ⟨grows⟩ lab ptn level S.toArray S.length S.length hS1
      refine wp_argmax hf5 (hw4.unch hu5 (by
          rintro (h | h); exact hf.dPS h; exact hf.dPB h)) hwS4 hSlen hS1 hb5 hbv5
        (fun x => by have := hbnd x; split at this <;> omega) hnnt5 ?_
      have hag := ((hag3.trans hag4).trans hag4').trans hag5
      have hw5 := hw4.unch hu5 (by rintro (h | h); exact hf.dPS h; exact hf.dPB h)
      subst hSd
      refine ⟨rfl, eq_and_cert (D := fun v => BestcellCore.Cert _ [.Vptr N Ptrofs.zero] m v m5) ?_
        ⟨hmod5, hag1.trans (hag.widen (coreWr_out hS2))⟩
        (cert_fin hfl hpre hw0 hws0 hb0 hbi0 hag1 hw hb hbz1 hag hw5 hwS4 hwR4 hws5 hW5 hb5 hbv5)⟩
      generalize hSd : starts' ptn level n = S at *
      have hS0' : (startsOf (cells.go ptn level n (n - 0) 0)).length ≠ 0 := by
        rw [← hSd] at hS0; exact hS0
      rw [bestcell_eq _ _ _ _ hS0']
      rw [show startsOf (cells.go ptn level n (n - 0) 0) = S from hSd]
      have hSall : ∀ x, S[x]! < n := fun x => by
        by_cases hx : x < S.length
        · exact hSn x hx
        · rw [getElem!_neg S x hx]; exact hn0
      congr 1
      refine cast_int_long_ir ⟨?_, ?_⟩
      all_goals
        generalize Hex.GraphIso.Nauty.argmaxLoop _ _ _ _ = r
        have := hSall r
        omega


end NautyVerified.Proofs.Bestcell
