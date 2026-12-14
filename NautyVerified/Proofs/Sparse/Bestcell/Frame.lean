import NautyVerified.Proofs.Sparse.Bestcell.Spec
import NautyVerified.Proofs.Sparse.Bestcell.Syntax
import NautyVerified.Proofs.Sparse.Bestcell.Cells
import NautyVerified.Proofs.Sparse.Testcanlab.Satisfies
import NautyVerified.Proofs.Alloc.Dyn3

/-!
# What `bestcell_sg`'s loops read

`wp_dynW`: one of the four `DYNALLOC1`s, as a change of `Works` at one pair
(`fset` replaces one entry), with `Orig` recording that the new block is the
old one or new. `Frame`: after the allocations, the arguments and `SG_VDE`'s
pointers in temporaries, `work1b` pointing `n/2` entries into `work1` and
`stack` as far into `work3`, the graph, `lab` and `ptn` in memory, and the
four temporaries `work1` to `work4` holding blocks `w k`, distinct from each other and from
everything read. `Mod m m' w`: only
those blocks changed, each keeping its `malloc` header.
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs NautyVerified.Source
open NautyVerified.Proofs.Sparse NautyVerified.Program
open NautyVerified.Proofs.Sparse.Isautom (sk tv tl iat lat)
open NautyVerified.Proofs.Alloc (DynAt Keep dynalloc1)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls}

/-- `bestcell_sg_core`, whose loops the frame describes. -/
abbrev F := sparse.fn.bestcell_sg_core

/-- `bestcell_sg`, which allocates the work arrays. -/
abbrev FW := sparse.fn.«nausparse:bestcell_sg»

/-- `bestcell_sg_core`'s temporaries `work1` to `work4`. -/
def wid : Fin 4 → ident
  | 0 => id.work1 | 1 => id.work2 | 2 => id.work3 | 3 => id.work4

/-- `f` with entry `k` replaced by `x`. -/
def fset {α : Type} (f : Fin 4 → α) (k : Fin 4) (x : α) : Fin 4 → α :=
  fun j => if j = k then x else f j

theorem wp_ne_ws : ∀ j k : Fin 4, wp j ≠ ws k := by decide
theorem wp_ne : ∀ j k : Fin 4, j ≠ k → wp j ≠ wp k := by decide
theorem ws_ne : ∀ j k : Fin 4, j ≠ k → ws j ≠ ws k := by decide
theorem wglobs_cases : ∀ z ∈ wglobs, ∃ k, z = wp k ∨ z = ws k := by decide

/-- Each pair's block is the old one (with the old capacity) or was not valid in `m`. -/
def Orig (m : mem) (c : Fin 4 → Nat) (b : Fin 4 → block) (c' : Fin 4 → Nat)
    (b' : Fin 4 → block) : Prop :=
  ∀ k, (c' k = c k ∧ b' k = b k) ∨ ¬ Mem.valid_block m (b' k)

theorem Orig.refl (m : mem) (c : Fin 4 → Nat) (b : Fin 4 → block) : Orig m c b c b :=
  fun _ => .inl ⟨rfl, rfl⟩

theorem Orig.trans {m m1 : mem} {c c1 c2 : Fin 4 → Nat} {b b1 b2 : Fin 4 → block}
    (h1 : Orig m c b c1 b1) (h2 : Orig m1 c1 b1 c2 b2)
    (hg : ∀ z, Mem.valid_block m z → Mem.valid_block m1 z) : Orig m c b c2 b2 := fun k => by
  rcases h2 k with ⟨e1, e2⟩ | hnv
  · rw [e1, e2]; exact h1 k
  · exact .inr fun hv => hnv (hg _ hv)

section
variable {m : mem} {c : Fin 4 → Nat} {b : Fin 4 → block}

theorem Works.glob_valid (h : Works m c b) : ∀ z ∈ wglobs, Mem.valid_block m z := fun z hz => by
  obtain ⟨k, rfl | rfl⟩ := wglobs_cases z hz
  · exact Alloc.valid_of_access (h.dyn k).bpW
  · exact Alloc.valid_of_access (h.dyn k).bsW

theorem Works.valid (h : Works m c b) (k : Fin 4) (hc : 0 < c k) : Mem.valid_block m (b k) :=
  Alloc.Malloced.valid ((h.dyn k).mal hc)

theorem worksSet_mono {m1 : mem} {c1 : Fin 4 → Nat} {b1 : Fin 4 → block} (ho : Orig m c b c1 b1)
    (hg : ∀ z, Mem.valid_block m z → Mem.valid_block m1 z) :
    ∀ z, worksSet m1 c1 b1 z → worksSet m c b z := by
  rintro z (h | ⟨k, hk, rfl⟩ | h)
  · exact .inl h
  · rcases ho k with ⟨e1, e2⟩ | hnv
    · exact .inr (.inl ⟨k, e1 ▸ hk, e2⟩)
    · exact .inr (.inr hnv)
  · exact .inr (.inr fun hv => h (hg _ hv))

/-- After the run, every block that changed is one `worksSet` allows. -/
theorem worksSet_of {c1 : Fin 4 → Nat} {b1 : Fin 4 → block} (ho : Orig m c b c1 b1)
    (hc : ∀ k, 0 < c1 k) : ∀ z, (∃ k, z = b1 k) → worksSet m c b z := by
  rintro z ⟨k, rfl⟩
  rcases ho k with ⟨e1, e2⟩ | hnv
  · exact .inr (.inl ⟨k, e1 ▸ hc k, e2⟩)
  · exact .inr (.inr hnv)

end

/-- `DYNALLOC1` of an `int` array to `n` held in an `int` temporary: either
nothing happens, or the array moves to a zero-filled block new to memory. -/
theorem wp_dynZ {f : function} {Q : Logic.Post} {le : temp_env} {m : mem}
    {gs gp x t1 t2 msg : ident} {msgLen : Int} {bs bp b : block} {cap k : Nat}
    (hgs : Genv.find_symbol sge.genv_genv gs = some bs)
    (hgp : Genv.find_symbol sge.genv_genv gp = some bp)
    (hD : DynAt m bp bs 4 cap b) (hx : PTree.get x le = some (.Vint (ir k)))
    (hk : k < 2147483648) (hck : 4 * k < 2 ^ 62)
    (hQ : ∀ le' m' cap' b', DynAt m' bp bs 4 cap' b' → k ≤ cap' →
      Unch m m' (fun z => z = bs ∨ z = bp ∨ (0 < cap ∧ z = b) ∨ (¬ Mem.valid_block m b' ∧ z = b')) →
      ((cap' = cap ∧ b' = b ∧ m' = m) ∨ (¬ Mem.valid_block m b' ∧ Alloc.Zeros m' b' (4 * cap'))) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ y, y ≠ t1 → y ≠ t2 → PTree.get y le' = PTree.get y le) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f (dynalloc1 gs gp tint (.Etempvar x tint) t1 t2 msg msgLen) Q empty_env le m := by
  by_cases hc : k ≤ cap
  · have hnil1 := NautyVerified.Proofs.Alloc.noShadow_empty _ _ hgs
    have hcap := hD.capLt
    wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hx]
    simp only [Exec.lvalOfVar, hnil1, hgs, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode, typeof, cop, Mem.loadv,
      show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hD.capLd,
      cast_int_long_ir (a := k) ⟨by omega, by omega⟩]
    rw [Alloc.ltu_lr (a := cap) (b := k) (by omega) (by omega)]
    rw [ite_eq_right (by simpa using hc)]
    apply wp_skip
    exact hQ le m cap b hD hc (Unch.refl _ _) (.inl ⟨rfl, rfl, rfl⟩) (fun _ h => h) (fun _ _ _ => rfl)
  · refine Alloc.wp_dynalloc1Z hgs hgp rfl hD (fun _ _ => hx) rfl hk hck ?_
    intro le' m' cap' b' hD' hk' hu hor hg ho
    rcases hor with ⟨rfl, rfl⟩ | hz
    · omega
    · exact hQ le' m' cap' b' hD' hk' hu (.inr hz) hg ho

/-- One `DYNALLOC1(int, work<k>, work<k>_sz, n, "bestcell_sg")`. -/
theorem wp_dynW {Q : Logic.Post} {le : temp_env} {m : mem} {c : Fin 4 → Nat} {b : Fin 4 → block}
    {n : Nat} (k : Fin 4) {x y t1 t2 : ident}
    (hgs : Genv.find_symbol sge.genv_genv x = some (ws k))
    (hgp : Genv.find_symbol sge.genv_genv y = some (wp k))
    (hW : Works m c b) (hx : PTree.get id.n le = some (.Vint (ir n))) (hn : n < 1073741824)
    (hQ : ∀ le' m' cap' b', Works m' (fset c k cap') (fset b k b') → n ≤ cap' →
      Orig m c b (fset c k cap') (fset b k b') → Unch m m' (worksSet m c b) →
      Unch m m' (fun z => z = ws k ∨ z = wp k ∨ (0 < c k ∧ z = b k) ∨ ¬ Mem.valid_block m z) →
      ((cap' = c k ∧ b' = b k ∧ m' = m) ∨ (¬ Mem.valid_block m b' ∧ Alloc.Zeros m' b' (4 * cap'))) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ z, z ≠ t1 → z ≠ t2 → PTree.get z le' = PTree.get z le) → Q.normal E0 empty_env le' m') :
    Wp xi sge FW (dyn x y t1 t2) Q empty_env le m := by
  refine wp_dynZ hgs hgp (hW.dyn k) hx (by omega) (show 4 * n < 2 ^ 62 by omega) ?_
  intro le' m' cap' b' hD' hle hu horZ hg ho
  have hor : (cap' = c k ∧ b' = b k) ∨ ¬ Mem.valid_block m b' :=
    horZ.imp (fun h => ⟨h.1, h.2.1⟩) (·.1)
  have hS : ∀ z, Mem.valid_block m z → z ≠ ws k → z ≠ wp k → (0 < c k → z ≠ b k) →
      ¬ (z = ws k ∨ z = wp k ∨ (0 < c k ∧ z = b k) ∨ (¬ Mem.valid_block m b' ∧ z = b')) :=
    fun z hv h1 h2 h3 => Alloc.not_dynSet hv h1 h2 h3
  have hvp : ∀ j, Mem.valid_block m (wp j) := fun j => Alloc.valid_of_access (hW.dyn j).bpW
  have hvs : ∀ j, Mem.valid_block m (ws j) := fun j => Alloc.valid_of_access (hW.dyn j).bsW
  have hap : ∀ j, 0 < c j → ∀ z ∈ wglobs, b j ≠ z := fun j hc z hz h => hW.apart j hc (h ▸ hz)
  refine hQ le' m' cap' b' ⟨fun j => ?_, fun j hc => ?_, fun j j' hjj hc hc' => ?_⟩ hle
    (fun j => ?_) (hu.mono fun z hz => ?_)
    (hu.mono fun z hz => by
      rcases hz with h | h | h | ⟨hnv, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr hnv))) horZ hg ho
  · by_cases hj : j = k
    · subst hj; simp only [fset, ite_true]; exact hD'
    · simp only [fset, ite_eq_right hj]
      refine (hW.dyn j).keep hu
        (hS _ (hvp j) (wp_ne_ws j k) (wp_ne j k hj) fun hc h => hap k hc _ (wp_mem j) h.symm)
        (hS _ (hvs j) (ws_ne j k hj) (fun h => wp_ne_ws k j h.symm)
          fun hc h => hap k hc _ (ws_mem j) h.symm)
        fun hc => Keep.unch hu (hS _ (hW.valid j hc) (hap j hc _ (ws_mem k)) (hap j hc _ (wp_mem k))
          fun hck => hW.distinct j k hj hc hck)
  · by_cases hj : j = k
    · subst hj
      simp only [fset, ite_true] at hc ⊢
      rcases hor with ⟨rfl, rfl⟩ | hnv
      · exact hW.apart j hc
      · exact fun hm => hnv (hW.glob_valid _ hm)
    · simp only [fset, ite_eq_right hj] at hc ⊢
      exact hW.apart j hc
  · by_cases hj : j = k
    · subst hj
      have hj' : j' ≠ j := fun h => hjj h.symm
      simp only [fset, ite_true, ite_eq_right hj'] at hc hc' ⊢
      rcases hor with ⟨rfl, rfl⟩ | hnv
      · exact hW.distinct j j' hjj hc hc'
      · exact fun h => hnv (h ▸ hW.valid j' hc')
    · by_cases hj' : j' = k
      · subst hj'
        simp only [fset, ite_true, ite_eq_right hj] at hc hc' ⊢
        rcases hor with ⟨rfl, rfl⟩ | hnv
        · exact hW.distinct j j' hjj hc hc'
        · exact fun h => hnv (h ▸ hW.valid j hc)
      · simp only [fset, ite_eq_right hj, ite_eq_right hj'] at hc hc' ⊢
        exact hW.distinct j j' hjj hc hc'
  · by_cases hj : j = k
    · subst hj; simp only [fset, ite_true]; exact hor
    · exact .inl ⟨by simp [fset, hj], by simp [fset, hj]⟩
  · rcases hz with rfl | rfl | ⟨hc, rfl⟩ | ⟨hnv, rfl⟩
    · exact .inl (ws_mem k)
    · exact .inl (wp_mem k)
    · exact .inr (.inl ⟨k, hc, rfl⟩)
    · exact .inr (.inr hnv)

/-- `HITS` through the `DYNALLOC1` of another pair. -/
theorem hits_other {m m' : mem} {c : Fin 4 → Nat} {b : Fin 4 → block} (hW : Works m c b)
    {k : Fin 4} (hk : k ≠ 2)
    (hu : Unch m m' (fun z => z = ws k ∨ z = wp k ∨ (0 < c k ∧ z = b k) ∨ ¬ Mem.valid_block m z))
    (h : HitsOk m (c 2) (b 2)) : HitsOk m' (c 2) (b 2) := by
  by_cases hc : 0 < c 2
  · refine h.unch hu ?_
    rintro (e | e | ⟨hck, e⟩ | e)
    · exact hW.apart 2 hc (e ▸ ws_mem k)
    · exact hW.apart 2 hc (e ▸ wp_mem k)
    · exact hW.distinct 2 k (Ne.symm hk) hc hck e
    · exact e (hW.valid 2 hc)
  · rw [show c 2 = 0 by omega]; exact HitsOk.zero _ _

/-- `HITS` through its own `DYNALLOC1`: kept, or a zero-filled block. -/
theorem hits_new {m m' : mem} {c : Fin 4 → Nat} {b : Fin 4 → block} {cap' : Nat} {b' : block}
    (hW : Works m' (fset c 2 cap') (fset b 2 b')) (hn : 0 < cap') (h : HitsOk m (c 2) (b 2))
    (hz : (cap' = c 2 ∧ b' = b 2 ∧ m' = m) ∨ (¬ Mem.valid_block m b' ∧ Alloc.Zeros m' b' (4 * cap'))) :
    HitsOk m' cap' b' := by
  rcases hz with ⟨rfl, rfl, rfl⟩ | ⟨-, hz⟩
  · exact h
  · have hmal := (hW.dyn 2).mal (by simp [fset]; exact hn)
    simp only [fset, ite_true] at hmal
    exact HitsOk.zeros hz hmal

/-- An `int` array through the `DYNALLOC1` of another pair. -/
theorem ints_other {m m' : mem} {c : Fin 4 → Nat} {b : Fin 4 → block} (hW : Works m c b)
    {j k : Fin 4} (hk : j ≠ k)
    (hu : Unch m m' (fun z => z = ws j ∨ z = wp j ∨ (0 < c j ∧ z = b j) ∨ ¬ Mem.valid_block m z))
    (h : IntsOk m (c k) (b k)) : IntsOk m' (c k) (b k) := by
  by_cases hc : 0 < c k
  · refine h.unch hu ?_
    rintro (e | e | ⟨hcj, e⟩ | e)
    · exact hW.apart k hc (e ▸ ws_mem j)
    · exact hW.apart k hc (e ▸ wp_mem j)
    · exact hW.distinct k j (Ne.symm hk) hc hcj e
    · exact e (hW.valid k hc)
  · rw [show c k = 0 by omega]; exact IntsOk.zero _ _

/-- An `int` array through its own `DYNALLOC1`: kept, or a zero-filled block. -/
theorem ints_new {m m' : mem} {c : Fin 4 → Nat} {b : Fin 4 → block} {k : Fin 4} {cap' : Nat}
    {b' : block} (hW : Works m' (fset c k cap') (fset b k b')) (hn : 0 < cap')
    (h : IntsOk m (c k) (b k))
    (hz : (cap' = c k ∧ b' = b k ∧ m' = m) ∨ (¬ Mem.valid_block m b' ∧ Alloc.Zeros m' b' (4 * cap'))) :
    IntsOk m' cap' b' := by
  rcases hz with ⟨rfl, rfl, rfl⟩ | ⟨-, hz⟩
  · exact h
  · have hmal := (hW.dyn k).mal (by simp [fset]; exact hn)
    simp only [fset, ite_true] at hmal
    exact IntsOk.zeros hz hmal

/-! ## `int` arrays kept `int` -/

/-- Every prefix of block `b` holding `int`s still does. -/
def IKeep (m m' : mem) (b : block) : Prop := ∀ c, IntsOk m c b → IntsOk m' c b

theorem IKeep.refl (m : mem) (b : block) : IKeep m m b := fun _ h => h

theorem IKeep.trans {m₁ m₂ m₃ : mem} {b : block} (h₁ : IKeep m₁ m₂ b) (h₂ : IKeep m₂ m₃ b) :
    IKeep m₁ m₃ b := fun c h => h₂ c (h₁ c h)

theorem IKeep.unch {m m' : mem} {S : block → Prop} {b : block} (hu : Unch m m' S) (hb : ¬ S b) :
    IKeep m m' b := fun _ h => h.unch hu hb

/-- Storing an `int` into one element of an array at offset 0. -/
theorem IKeep.store {m m' : mem} {b : block} {base : Int} (hb : base = 0) {W : Nat → val}
    {N j : Nat} {x : Lib.Integers.int} (ha : ArrayAt m' .Mint32 b base (upd W j (.Vint x)) N)
    (hj : j < N)
    (ho : Outside m m' b (base + csize .Mint32 * j) (base + csize .Mint32 * ((j : Int) + 1))) :
    IKeep m m' b := by
  subst hb
  rintro c ⟨v, hv⟩
  refine ⟨fun i => if i = j then x else v i, hv.base_nonneg, hv.fits, fun i hi => ?_,
    fun i hi => ho.access _ _ _ (hv.writable i hi)⟩
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have := ha.load i hj
    rwa [upd_same] at this
  · simp only [hij, ite_false]
    rw [elemOfs, ho.load _ _ ?_]
    · exact hv.load i hi
    · have : csize .Mint32 = 4 := rfl
      rw [this]
      rcases Nat.lt_or_gt_of_ne hij with h' | h'
      · left; omega
      · right; omega

/-- `w 0`, `w 1` and `w 3` (`work1`, `work2`, `work4`) kept `int`. -/
def IKeeps (m m' : mem) (w : Fin 4 → block) : Prop := ∀ k : Fin 4, k ≠ 2 → IKeep m m' (w k)

theorem IKeeps.refl (m : mem) (w : Fin 4 → block) : IKeeps m m w := fun _ _ => IKeep.refl _ _

theorem IKeeps.trans {m₁ m₂ m₃ : mem} {w : Fin 4 → block} (h₁ : IKeeps m₁ m₂ w)
    (h₂ : IKeeps m₂ m₃ w) : IKeeps m₁ m₃ w := fun k hk => (h₁ k hk).trans (h₂ k hk)

/-! ## The frame of the loops -/

structure Frame {n : Nat} (m : mem) (le : temp_env) (G : Hex.SparseGraph n) (bv : block)
    (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs) (bl : block)
    (lofs : ptrofs) (lab : Array Nat) (bp : block) (pofs : ptrofs) (ptn : Array Nat) (level : Nat)
    (w : Fin 4 → block) (o1b : ptrofs) : Prop where
  hlab : PTree.get id.lab le = some (.Vptr bl lofs)
  hptn : PTree.get id.ptn le = some (.Vptr bp pofs)
  hlev : PTree.get id.level le = some (.Vint (ir level))
  hn : PTree.get id.n le = some (.Vint (ir n))
  hv : PTree.get id.v le = some (.Vptr bv vo)
  hd : PTree.get id.d le = some (.Vptr bd dofs)
  he : PTree.get id.e le = some (.Vptr be eo)
  h1b : PTree.get id.work1b le = some (.Vptr (w 0) o1b)
  hst : PTree.get id.stack le = some (.Vptr (w 2) o1b)
  o1b : intOfZ (Ptrofs.unsigned o1b) = 0 + csize .Mint32 * ((n / 2 : Nat) : Int)
  varr : ArrayAt m .Mint64 bv (intOfZ (Ptrofs.unsigned vo)) (vVals G) n
  darr : ArrayAt m .Mint32 bd (intOfZ (Ptrofs.unsigned dofs)) (dVals G) n
  earr : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (eVals G) G.neighbors.size
  larr : ArrayAt m .Mint32 bl (intOfZ (Ptrofs.unsigned lofs)) (ints lab) n
  lsmall : ∀ j < n, lab[j]! < n
  linj : ∀ a b, a < n → b < n → lab[a]! = lab[b]! → a = b
  lonto : ∀ p < n, ∃ j < n, lab[j]! = p
  parr : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints ptn) n
  psize : ptn.size = n
  psmall : ∀ x < n, ptn[x]! < 2147483648
  plast : ptn[n - 1]! ≤ level
  levlt : level < 2147483648
  hw : ∀ k, PTree.get (wid k) le = some (.Vptr (w k) Ptrofs.zero)
  wdist : ∀ k k', k ≠ k' → w k ≠ w k'
  wapart : ∀ k, ∀ z ∈ [bv, bd, be, bl, bp], w k ≠ z
  n0 : 0 < n
  nlt : n < 1073741824

/-- The temporaries the loops read but never set. -/
def Args (x : ident) : Prop :=
  x = id.lab ∨ x = id.ptn ∨ x = id.level ∨ x = id.n ∨ x = id.v ∨ x = id.d ∨ x = id.e ∨
    x = id.work1b ∨ x = id.stack ∨ x = id.work1 ∨ x = id.work2 ∨ x = id.work3 ∨ x = id.work4

instance (x : ident) : Decidable (Args x) := by unfold Args; infer_instance

/-- Only the four blocks changed, each keeping its header. -/
def Mod (m m' : mem) (w : Fin 4 → block) : Prop :=
  Unch m m' (fun z => ∃ k, z = w k) ∧ ∀ k, Keep m m' (w k)

theorem Mod.refl (m : mem) (w : Fin 4 → block) : Mod m m w :=
  ⟨Unch.refl _ _, fun _ => Keep.refl _ _⟩

theorem Mod.trans {m₁ m₂ m₃ : mem} {w : Fin 4 → block} (h₁ : Mod m₁ m₂ w) (h₂ : Mod m₂ m₃ w) :
    Mod m₁ m₃ w :=
  ⟨h₁.1.trans h₂.1, fun k => (h₁.2 k).trans (h₂.2 k)⟩

section
variable {n : Nat} {m : mem} {le : temp_env} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs}
  {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {bl : block} {lofs : ptrofs}
  {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level : Nat}
  {w : Fin 4 → block} {o1b : ptrofs}

theorem Frame.temps (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    {le' : temp_env} (hle : ∀ x, Args x → PTree.get x le' = PTree.get x le) :
    Frame m le' G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b :=
  { h with
    hlab := by rw [hle _ (by decide)]; exact h.hlab
    hptn := by rw [hle _ (by decide)]; exact h.hptn
    hlev := by rw [hle _ (by decide)]; exact h.hlev
    hn := by rw [hle _ (by decide)]; exact h.hn
    hv := by rw [hle _ (by decide)]; exact h.hv
    hd := by rw [hle _ (by decide)]; exact h.hd
    he := by rw [hle _ (by decide)]; exact h.he
    h1b := by rw [hle _ (by decide)]; exact h.h1b
    hst := by rw [hle _ (by decide)]; exact h.hst
    hw := fun k => by
      match k with
      | 0 => rw [hle _ (by decide)]; exact h.hw 0
      | 1 => rw [hle _ (by decide)]; exact h.hw 1
      | 2 => rw [hle _ (by decide)]; exact h.hw 2
      | 3 => rw [hle _ (by decide)]; exact h.hw 3 }

theorem Frame.t1 (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b) :
    PTree.get id.work1 le = some (.Vptr (w 0) Ptrofs.zero) := h.hw 0
theorem Frame.t2 (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b) :
    PTree.get id.work2 le = some (.Vptr (w 1) Ptrofs.zero) := h.hw 1
theorem Frame.t3 (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b) :
    PTree.get id.work3 le = some (.Vptr (w 2) Ptrofs.zero) := h.hw 2
theorem Frame.t4 (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b) :
    PTree.get id.work4 le = some (.Vptr (w 3) Ptrofs.zero) := h.hw 3

/-- A store to `w k` and a change of a block `w k` changes nothing else. -/
theorem Frame.not_w (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    {z : block} (hz : z ∈ [bv, bd, be, bl, bp]) : ¬ ∃ k, z = w k := by
  rintro ⟨k, rfl⟩
  exact h.wapart k _ hz rfl

theorem Frame.unch (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    {m' : mem} (hu : Unch m m' (fun z => ∃ k, z = w k)) :
    Frame m' le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b :=
  { h with
    varr := h.varr.unch hu (h.not_w (by simp))
    darr := h.darr.unch hu (h.not_w (by simp))
    earr := h.earr.unch hu (h.not_w (by simp))
    larr := h.larr.unch hu (h.not_w (by simp))
    parr := h.parr.unch hu (h.not_w (by simp)) }

/-- A change of block `w k` alone. -/
theorem Frame.mod (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    {m' : mem} (k : Fin 4) (hu : Unch m m' (· = w k)) (hk : Keep m m' (w k)) : Mod m m' w :=
  ⟨hu.mono fun _ hz => ⟨k, hz⟩, fun j => by
    by_cases hj : j = k
    · subst hj; exact hk
    · exact Keep.unch hu (h.wdist j k hj)⟩

/-- A change of `w 2` and `w 3` alone. -/
theorem Frame.mod23 (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    {m' : mem} (hu : Unch m m' (fun z => z = w 2 ∨ z = w 3)) (hk2 : Keep m m' (w 2))
    (hk3 : Keep m m' (w 3)) : Mod m m' w :=
  ⟨hu.mono fun _ hz => hz.elim (fun e => ⟨2, e⟩) (fun e => ⟨3, e⟩), fun k => by
    match k with
    | 0 => exact Keep.unch hu (by
        rintro (e | e)
        · exact h.wdist 0 2 (by decide) e
        · exact h.wdist 0 3 (by decide) e)
    | 1 => exact Keep.unch hu (by
        rintro (e | e)
        · exact h.wdist 1 2 (by decide) e
        · exact h.wdist 1 3 (by decide) e)
    | 2 => exact hk2
    | 3 => exact hk3⟩

theorem Frame.not23 (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    (k : Fin 4) (hk : k = 0 ∨ k = 1) : ¬ (w k = w 2 ∨ w k = w 3) := by
  rcases hk with rfl | rfl <;> rintro (e | e)
  · exact h.wdist 0 2 (by decide) e
  · exact h.wdist 0 3 (by decide) e
  · exact h.wdist 1 2 (by decide) e
  · exact h.wdist 1 3 (by decide) e

/-- A change of block `w k` alone, keeping it `int`. -/
theorem Frame.ikeeps (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    {m' : mem} (k : Fin 4) (hu : Unch m m' (· = w k)) (hk : IKeep m m' (w k)) : IKeeps m m' w :=
  fun j _ => by
    by_cases hj : j = k
    · subst hj; exact hk
    · exact IKeep.unch hu (h.wdist j k hj)

/-- A change of `w 2` (`work3`) alone. -/
theorem Frame.ikeeps2 (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    {m' : mem} (hu : Unch m m' (· = w 2)) : IKeeps m m' w :=
  fun j hj => IKeep.unch hu (h.wdist j 2 hj)

end

/-! ## Reading and writing the work arrays -/

theorem eval_gvar {le : temp_env} {m : mem} {x : ident} {k : Fin 4} {bw : block}
    (hx : Genv.find_symbol sge.genv_genv x = some (wp k))
    (h : Mem.load .Mint64 m (wp k) (zOfInt 0) = some (.Vptr bw Ptrofs.zero)) :
    Exec.evalExpr sge empty_env le m (.Evar x (tptr tint)) = some (.Vptr bw Ptrofs.zero) := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, show PTree.get x (empty_env : env) = none from rfl,
    hx, Exec.derefLoc, Cfrontend.Ctypes.access_mode, Mem.loadv, Alloc.Mptr_eq]
  exact h

/-- A pointer temporary of `bestcell_sg_core`, such as `work<k+1>`. -/
theorem eval_wt {le : temp_env} {m : mem} {x : ident} {v : val}
    (h : PTree.get x le = some v) :
    Exec.evalExpr sge empty_env le m (.Etempvar x (tptr tint)) = some v := by
  simp only [Exec.evalExpr, h]

/-- Writing `p[a] = x` where `p` points `off` elements into an array of `N`. -/
theorem wp_store_off {f : function} {Q : Logic.Post} {e : env} {le : temp_env} {m : mem} {pe : expr}
    {bo : block} {ofs : ptrofs} {vals : Nat → val} {N off : Nat} {base : Int}
    (harr : ArrayAt m .Mint32 bo base vals N) (hN : N < 2147483648)
    (hp : Exec.evalExpr sge e le m pe = some (.Vptr bo ofs)) (hpty : typeof pe = tptr tint)
    (hofs : intOfZ (Ptrofs.unsigned ofs) = base + csize .Mint32 * (off : Int))
    (a : expr) (c : Nat) (hc : off + c < N)
    (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (rty : Cfrontend.Ctypes.type) (hrty : typeof rhs = rty) (v wv : val)
    (hrhs : Exec.evalExpr sge e le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v rty tint m = some wv)
    (hw : Val.load_result .Mint32 wv = wv)
    (hQ : ∀ m', ArrayAt m' .Mint32 bo base (upd vals (off + c) wv) N →
      Unch m m' (· = bo) → Alloc.Keep m m' bo → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      Q.normal E0 e le m') :
    Wp xi sge f (.Sassign (.Ederef (.Ebinop .Oadd pe a (tptr tint)) tint) rhs) Q e le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc wv hw
  have hf := harr.fits
  have hb := harr.base_nonneg
  have haddr : Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof sge.genv_cenv tint)) (Ptrofs.of_ints (ir c)))) =
      elemOfs .Mint32 base (off + c) := by
    rw [← elemOfs_slice]
    apply addr_elem ofs _ .Mint32 rfl hofs (by omega)
    simp only [show csize .Mint32 = 4 from rfl] at hf ⊢
    omega
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hpty, hrhs, hrty]
  simp only [typeof, cop, hcast, Exec.assignLoc, Cfrontend.Ctypes.access_mode, Mem.storev]
  rw [haddr, hst]
  exact hQ m' harr' (Unch.store hst rfl) (Alloc.Keep.store hst (by
    simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl]
    omega))
    (fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ hz)

/-- `wp_store_off`, recording that the block changed only inside the element. -/
theorem wp_store_off_el {f : function} {Q : Logic.Post} {e : env} {le : temp_env} {m : mem}
    {pe : expr} {bo : block} {ofs : ptrofs} {vals : Nat → val} {N off : Nat} {base : Int}
    (harr : ArrayAt m .Mint32 bo base vals N) (hN : N < 2147483648)
    (hp : Exec.evalExpr sge e le m pe = some (.Vptr bo ofs)) (hpty : typeof pe = tptr tint)
    (hofs : intOfZ (Ptrofs.unsigned ofs) = base + csize .Mint32 * (off : Int))
    (a : expr) (c : Nat) (hc : off + c < N)
    (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (rty : Cfrontend.Ctypes.type) (hrty : typeof rhs = rty) (v wv : val)
    (hrhs : Exec.evalExpr sge e le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v rty tint m = some wv)
    (hw : Val.load_result .Mint32 wv = wv)
    (hQ : ∀ m', ArrayAt m' .Mint32 bo base (upd vals (off + c) wv) N →
      Outside m m' bo (base + csize .Mint32 * ((off + c : Nat) : Int))
        (base + csize .Mint32 * (((off + c : Nat) : Int) + 1)) →
      Unch m m' (· = bo) → Alloc.Keep m m' bo → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      Q.normal E0 e le m') :
    Wp xi sge f (.Sassign (.Ederef (.Ebinop .Oadd pe a (tptr tint)) tint) rhs) Q e le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc wv hw
  have hf := harr.fits
  have hb := harr.base_nonneg
  have haddr : Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof sge.genv_cenv tint)) (Ptrofs.of_ints (ir c)))) =
      elemOfs .Mint32 base (off + c) := by
    rw [← elemOfs_slice]
    apply addr_elem ofs _ .Mint32 rfl hofs (by omega)
    simp only [show csize .Mint32 = 4 from rfl] at hf ⊢
    omega
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hpty, hrhs, hrty]
  simp only [typeof, cop, hcast, Exec.assignLoc, Cfrontend.Ctypes.access_mode, Mem.storev]
  rw [haddr, hst]
  exact hQ m' harr' (Outside.store_at harr hc hst (Int.le_refl _) (Int.le_refl _))
    (Unch.store hst rfl) (Alloc.Keep.store hst (by
      simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl]
      omega))
    (fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ hz)

/-- Reading `p[a]` where `p` points `off` elements into an array of `N`. -/
theorem eval_off {e : env} {le : temp_env} {m : mem} {pe : expr}
    {bo : block} {ofs : ptrofs} {vals : Nat → val} {N off : Nat} {base : Int}
    (harr : ArrayAt m .Mint32 bo base vals N) (hN : N < 2147483648)
    (hp : Exec.evalExpr sge e le m pe = some (.Vptr bo ofs)) (hpty : typeof pe = tptr tint)
    (hofs : intOfZ (Ptrofs.unsigned ofs) = base + csize .Mint32 * (off : Int))
    (a : expr) (c : Nat) (hc : off + c < N)
    (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr sge e le m (.Ederef (.Ebinop .Oadd pe a (tptr tint)) tint) = some (vals (off + c)) := by
  have hs := harr.slice off (N - off) (by omega)
  rw [← hofs] at hs
  exact eval_idx hs (by omega) hp hpty rfl rfl a c (by omega) ha hty

end NautyVerified.Proofs.Sparse.Bestcell
