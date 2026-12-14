import NautyVerified.Proofs.RefineCore.C.BodyLink
import NautyVerified.Proofs.RefineCore.C.BodyScan
import NautyVerified.Proofs.Refine.Scan

/-!
# `refine_core`'s entry walk is the model's cell scan

`wp_entryWalk`: `buildList` (`count[0] = n; prev = 0;` and the walk over the cells that
records each cell's end in `posp` and links the nonsingleton cells), from zeroed `count`
and `bucket`, leaves `count` holding the model's scanned `count` exactly and `posp` the
model's scanned `posp` (`RefineCore.scan` from the model's init contents `c0`, `p0`), with
the byte-level frame. It is `wp_linkLoopGC` with the scan invariant `ScanAt`.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source NautyVerified.Proofs NautyVerified.Proofs.Alloc
open NautyVerified.Hybrid.Footprint (AgreesB InWritten PlainV)
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Spec Hex.GraphIso.Nauty
open NautyVerified.RefineCore (ScanAt pospCF scanAt_init scanAt_done scanAt_skip scanAt_link)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- A prefix of an array. -/
theorem arr_prefix {m : mem} {chunk : memory_chunk} {b : block} {base : Int} {vals : Nat → val}
    {n k : Nat} (h : ArrayAt m chunk b base vals n) (hk : k ≤ n) : ArrayAt m chunk b base vals k :=
  ⟨h.base_nonneg, by
    have := h.fits
    have : csize chunk * (k : Int) ≤ csize chunk * n :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by have := csize_pos chunk; omega)
    omega, fun i hi => h.load i (by omega), fun i hi => h.writable i (by omega)⟩

/-- The walk's record of `ptn` and `bucket`: `ptn` unchanged, `bucket`'s count part zero and
its upper half `posp` the ends of the cells below `p` over `p0`. -/
def WalkX (n : Nat) (L : Loc) (ptn : Array Nat) (p0 : Nat → Int) (mm : mem) (p : Nat) : Prop :=
  ArrayAt mm .Mint32 L.bp L.pb (ints ptn) n ∧
  ∃ bv, ArrayAt mm .Mint32 L.bB 0 bv (2 * n + 2) ∧ (∀ i < n + 2, bv i = .Vint (ir 0)) ∧
    ∀ j < n, bv (n + 2 + j) = .Vint (ir (pospCF ptn L.level p0 p j))

/-- The walk's invariant on `count`: its values are the model's `cnt` below `n`, and the
scan from `p` with `cnt` ends in the whole scan's result `R`. -/
def WalkC (n : Nat) (P : RefineCore.Par) (fm : Nat → Int) (ptn : Array Nat) (level : Nat)
    (p0 : Nat → Int) (R : Option ((Nat → Int) × (Nat → Int))) (v : Nat → val) (prev p : Nat) :
    Prop :=
  ∃ cnt : Nat → Int, (∀ j < n, v j = .Vint (ir (cnt j))) ∧ ScanAt P fm ptn level p0 R cnt prev p

theorem wp_entryWalk {f : function} {Q : Post} {le : temp_env} {m m₀ : mem} {rest : statement}
    {ls : List Hybrid.Footprint.Loc} {n : Nat} {L : Loc} {ptn : Array Nat} {P : RefineCore.Par}
    {fm c0 p0 : Nat → Int}
    (hok : Ok n L) (hpsz : ptn.size = n) (hlast : ptn[n - 1]! ≤ L.level)
    (hps : ∀ i < n, ptn[i]! < 2147483648) (hN2 : 2 * n + 2 < 2147483648)
    (hPn : P.n = n) (hPl : P.level = (L.level : Int)) (hf : ∀ i < n, fm i = (ptn[i]! : Int))
    (hc0 : ∀ j < n, c0 j = if j = 0 then (n : Int) else 0) (hp0 : ∀ j < n, p0 j = 0)
    (hcnt : PTree.get dense.id.count le = some (.Vptr L.bc L.cofs))
    (hn : PTree.get dense.id.n le = some (.Vint (ir n)))
    (hptn : PTree.get dense.id.ptn le = some (.Vptr L.bp L.pofs))
    (hlev : PTree.get dense.id.level le = some (.Vint (ir L.level)))
    (hposp : PTree.get dense.id.posp le = some (.Vptr L.bB (pospOfs n)))
    (hcv : ArrayAt m .Mint32 L.bc L.cb (fun _ => .Vint (ir 0)) n)
    (hbv : ArrayAt m .Mint32 L.bB 0 (fun _ => .Vint (ir 0)) (2 * n + 2))
    (hpt : ArrayAt m .Mint32 L.bp L.pb (ints ptn) n)
    (hag : AgreesB m₀ ls m)
    (hcc : Covers ls L.bc (intOfZ (Ptrofs.unsigned L.cofs)) (intOfZ (Ptrofs.unsigned L.cofs) + 4 * n))
    (hcB : Covers ls L.bB 0 (4 * (2 * n + 2)))
    (hQ : ∀ le' m' (v' : Nat → val) (cnt : Nat → Int), Away dense.id.cell1 dense.id.cell2 le' le →
      ArrayAt m' .Mint32 L.bc L.cb v' n → IntArr v' → (∀ j < n, v' j = .Vint (ir (cnt j))) →
      CellList.ListOk (fun j => dec (v' j)) ptn L.level n →
      RefineCore.scan P fm P.n 0 0 c0 p0 = some (cnt, pospCF ptn L.level p0 n) →
      WalkX n L ptn p0 m' n →
      Unch m m' (fun z => z = L.bc ∨ z = L.bB) → Alloc.KeepA m m' → AgreesB m₀ ls m' →
      Wp xi ge f rest Q empty_env le' m') :
    Wp xi ge f (buildList rest) Q empty_env le m := by
  have hnl := hok.nlt
  have hn0 := hok.n0
  have hBc : ¬ (L.bc = L.bB) := fun h => (hok.ne 4 9 (by omega)) h
  have hBp : ¬ (L.bp = L.bB) := fun h => (hok.ne 2 9 (by omega)) h
  have hcp : ¬ (L.bp = L.bc) := fun h => (hok.ne 2 4 (by omega)) h
  wp_step; wp_step; wp_step
  refine wp_storeVF hcv (by omega) dense.id.count hcnt (ci 0 tint) 0 hn0 rfl rfl
    (tv dense.id.n) n hn rfl hag hcc ?_
  intro m1 hcv1 hu1 hk1 hg1
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  wp_step; wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  generalize hleL : PTree.set dense.id.cell1 (.Vint (Lib.Integers.Int.repr (zOfInt 0)))
    (PTree.set dense.id.prev (.Vint (Lib.Integers.Int.repr (zOfInt 0))) le) = leL
  have hoL : ∀ z, z ≠ dense.id.cell1 → z ≠ dense.id.prev → PTree.get z leL = PTree.get z le :=
    fun z h1 h2 => by rw [← hleL, temps_gso _ _ h1, temps_gso _ _ h2]
  have hbv1 := hbv.unch hu1 (Ne.symm hBc)
  have hpt1 := hpt.unch hu1 hcp
  let R := RefineCore.scan P fm P.n 0 0 c0 p0
  refine wp_linkLoopGC (x := dense.id.cell1) (y := dense.id.cell2) (c := 0) (e := n - 1)
    (W := (· = L.bB)) (Xm := WalkX n L ptn p0)
    (Cm := WalkC n P fm ptn L.level p0 R)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩ hok hpsz hlast
    (by rw [hoL _ (by decide) (by decide)]; exact hcnt) (Nat.zero_le _) (by omega) hlast
    (Nat.le_refl _) (.inl rfl) hBc ?_
    (fun _ _ _ ⟨h1, bv, h2, h3, h4⟩ hu => ⟨h1.unch hu hcp, bv, h2.unch hu (Ne.symm hBc), h3, h4⟩)
    ⟨hpt1, _, hbv1, fun _ _ => rfl, fun j hj => by rw [RefineCore.pospCF_zero, hp0 j hj]⟩
    ?_ (fun _ _ _ => rfl) rfl ?_ rfl (by rw [← hleL, temps_gss]; rfl)
    (by rw [← hleL, temps_gso _ _ (by decide), temps_gss]; rfl) hcv1
    ((IntArr.ints (fun _ => ir 0)).upd _ _)
    (by rw [dec_upd (by omega)]; exact CellList.SpliceInv.init _ _ _ _ _) hg1
    ⟨c0, fun j hj => by
      rw [hc0 j hj]
      by_cases h0 : j = 0
      · subst h0; rw [upd_same, if_pos rfl]
      · rw [upd_ne _ _ h0, if_neg h0], scanAt_init c0⟩
    (fun v' prev' p _ hpe hst ⟨cnt, hv, hs⟩ hno =>
      ⟨cnt, hv, scanAt_skip hPl (by rw [hPn]; exact hpsz) (by rw [hPn]; exact hlast)
        (by rw [hPn]; exact hf) hs (by omega) hst (by simpa using hno)⟩)
    (fun v' prev' p _ hpe hst ⟨cnt, hv, hs⟩ h1 h2 =>
      ⟨_, fun j hj => by
        simp only [NautyVerified.Logic.upd, RefineCells.upd]
        by_cases e1 : j = prev'
        · rw [if_pos e1, if_pos e1]
        · rw [if_neg e1, if_neg e1]
          by_cases e2 : j = p
          · rw [if_pos e2, if_pos e2, hPn]
          · rw [if_neg e2, if_neg e2]; exact hv j hj,
        scanAt_link hPl (by rw [hPn]; exact hpsz) (by rw [hPn]; exact hlast)
          (by rw [hPn]; exact hf) hs (by omega) hst h1 h2⟩)
    hcc ?_
  · -- the head: the cell's end, recorded in `posp`
    intro r Q' le' m'' p _ hpe hst hxp ho ⟨hparr, bv, hba, hb0, hpo⟩ hg hk
    have hpn : p < n := by omega
    obtain ⟨hq1, hq2, hq3, hq4⟩ := Spec.cellEnd_spec hpsz hpn hlast
    wp_step
    refine wp_scanEnd (x := dense.id.cell2) (y := dense.id.cell1) (by decide) (by decide) hparr
      (by omega)
      (by rw [ho _ (by decide) (by decide) (by decide), hoL _ (by decide) (by decide)]; exact hptn)
      (by rw [ho _ (by decide) (by decide) (by decide), hoL _ (by decide) (by decide)]; exact hlev)
      hok.levlt hps hxp hq1 hq2 hq3 hq4 ?_
    intro le1 hy1 ho1
    wp_step; wp_step; wp_step
    refine wp_storeWA (k := n + 2) (N := 2 * n + 2) hba hN2 (pospOfs_base (n := n) hok.nlt) dense.id.posp
      (by rw [ho1 _ (by decide), ho _ (by decide) (by decide) (by decide), hoL _ (by decide) (by decide)]
          exact hposp)
      (tv dense.id.cell1) p (by omega)
      (by show PTree.get _ _ = _; rw [ho1 _ (by decide)]; exact hxp) rfl
      (tv dense.id.cell2) (cellEnd ptn L.level p : Nat) hy1 rfl hg hcB ?_
    intro m1 hba1 hu1 hk1 hg1
    refine hk le1 m1 hy1 ho1 hu1 hk1 ⟨hparr.unch hu1 hBp, _, hba1, fun i hi => ?_, fun j hj => ?_⟩ hg1
    · rw [NautyVerified.Logic.upd_ne _ _ (by omega)]; exact hb0 i hi
    · rw [← RefineCore.pospCF_step p0 hpsz hlast hpn hst]
      by_cases hjp : j = p
      · subst hjp
        rw [NautyVerified.Logic.upd_same]
        simp [RefineCells.upd]
      · rw [NautyVerified.Logic.upd_ne _ _ (by omega), hpo j hj]
        simp [RefineCells.upd, hjp]
  · intro s1 s2 Q' le' m' p hx ho hp hW
    have h2 := ho dense.id.n (by decide) (by decide) (by decide)
    rw [hoL _ (by decide) (by decide)] at h2
    apply wp_if_eval
    simp only [Exec.evalExpr, hx, h2, hn, typeof, cop]
    rw [ir_lt (a := (p : Int)) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases h : p < n - 1 + 1
    · rw [if_pos h] at hW; rw [if_pos (by simp; omega)]; exact hW
    · rw [if_neg h] at hW; rw [if_neg (by simp; omega)]; exact hW
  · intro le' m' ho
    show PTree.get _ _ = _
    rw [ho _ (by decide) (by decide) (by decide), hoL _ (by decide) (by decide)]; exact hn
  · rintro le' m' prev' v' - hv' hvi hu hk ho hS - hX hg ⟨cnt, hvc, hsc⟩
    have he : n - 1 + 1 = n := by omega
    rw [he] at hS hX hsc
    rw [← hPn] at hsc
    have hR := scanAt_done hsc
    rw [hPn] at hR
    exact hQ le' m' v' cnt (fun z h1 h2 h3 => by rw [ho z h1 h2 h3, hoL z h1 h3]) hv' hvi hvc
      (CellList.SpliceInv.built hn0 hS) hR hX
      ((hu1.mono fun _ h => .inl h).trans (hu.mono fun z h => h.elim .inl .inr))
      (hk1.trans hk) hg

end NautyVerified.Proofs.Refine
