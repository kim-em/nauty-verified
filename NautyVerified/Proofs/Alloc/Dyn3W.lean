import NautyVerified.Proofs.Alloc.Dyn3
import NautyVerified.Proofs.Alloc.DynWords

/-!
# naugraph.c's three `DYNALLOC1`s, keeping the arrays' `int`s and `long`s

`wp_dyn3W` is `wp_dyn3G` for pairs whose arrays hold `int`s (`workperm`, `bucket`) and
`long`s (`workset`) up to their capacities (`IntsOk`, `LongsOk`): so do the pairs after.
-/

namespace NautyVerified.Proofs.Alloc

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Proofs
open NautyVerified.Source

variable {xi : ExternalCalls}

local notation "WP" => Block.naugraphWorkperm
local notation "WPS" => Block.naugraphWorkpermSz
local notation "WS" => Block.naugraphWorkset
local notation "WSS" => Block.naugraphWorksetSz
local notation "BK" => Block.naugraphBucket
local notation "BKS" => Block.naugraphBucketSz

theorem wp_dyn3W {f : function} {Q : Post} {le : temp_env} {m : mem} {rest : statement}
    {xn xm t1 t2 t3 t4 t5 t6 msg : ident} {msgLen : Int} {n M capP capS capB : Nat}
    {bP bS bB : block} {szB : expr} {kB : Nat}
    (hDP : DynAt m WP WPS 4 capP bP) (hDS : DynAt m WS WSS 8 capS bS)
    (hDB : DynAt m BK BKS 4 capB bB)
    (hIP : IntsOk m capP bP) (hLS : LongsOk m capS bS) (hIB : IntsOk m capB bB)
    (hxn : PTree.get xn le = some (.Vint (ir n))) (hxm : PTree.get xm le = some (.Vint (ir M)))
    (hn : n + 2 < 2147483648) (hM : M < 2147483648)
    (hszB : ∀ le' m', PTree.get xn le' = some (.Vint (ir n)) →
      Exec.evalExpr ge empty_env le' m' szB = some (.Vint (ir kB)))
    (htyB : typeof szB = tint) (hkB : kB < 2147483648)
    (hm1 : xm ≠ t1 ∧ xm ≠ t2) (hn1 : xn ≠ t1 ∧ xn ≠ t2 ∧ xn ≠ t3 ∧ xn ≠ t4)
    (hP : 0 < capP → bP ≠ WS ∧ bP ≠ WSS ∧ bP ≠ BK ∧ bP ≠ BKS ∧ (0 < capS → bP ≠ bS) ∧
      (0 < capB → bP ≠ bB))
    (hS : 0 < capS → bS ≠ WP ∧ bS ≠ WPS ∧ bS ≠ BK ∧ bS ≠ BKS ∧ (0 < capB → bS ≠ bB))
    (hB : 0 < capB → bB ≠ WP ∧ bB ≠ WPS ∧ bB ≠ WS ∧ bB ≠ WSS)
    (hQ : ∀ le' m' capP' bP' capS' bS' capB' bB',
      DynAt m' WP WPS 4 capP' bP' → DynAt m' WS WSS 8 capS' bS' → DynAt m' BK BKS 4 capB' bB' →
      n ≤ capP' → M ≤ capS' → kB ≤ capB' →
      ((capP' = capP ∧ bP' = bP) ∨ ¬ Mem.valid_block m bP') →
      ((capS' = capS ∧ bS' = bS) ∨ ¬ Mem.valid_block m bS') →
      ((capB' = capB ∧ bB' = bB) ∨ ¬ Mem.valid_block m bB') →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ k, k ≠ t1 → k ≠ t2 → k ≠ t3 → k ≠ t4 → k ≠ t5 → k ≠ t6 →
        PTree.get k le' = PTree.get k le) →
      Unch m m' (dyn3Set m capP bP capS bS capB bB) →
      (0 < capP' → 0 < capS' → bP' ≠ bS') → (0 < capP' → 0 < capB' → bP' ≠ bB') →
      (0 < capS' → 0 < capB' → bS' ≠ bB') →
      IntsOk m' capP' bP' → LongsOk m' capS' bS' → IntsOk m' capB' bB' →
      Wp xi ge f rest Q empty_env le' m') :
    Wp xi ge f
      (.Ssequence (dynalloc1 dense.id.«naugraph:workperm_sz» dense.id.«naugraph:workperm» tint
          (.Etempvar xn tint) t1 t2 msg msgLen)
        (.Ssequence (dynalloc1 dense.id.«naugraph:workset_sz» dense.id.«naugraph:workset» tulong
            (.Etempvar xm tint) t3 t4 msg msgLen)
          (.Ssequence (dynalloc1 dense.id.«naugraph:bucket_sz» dense.id.«naugraph:bucket» tint
            szB t5 t6 msg msgLen) rest)))
      Q empty_env le m := by
  have hvWP : Mem.valid_block m WP := valid_of_access hDP.bpW
  have hvWPS : Mem.valid_block m WPS := valid_of_access hDP.bsW
  have hvWS : Mem.valid_block m WS := valid_of_access hDS.bpW
  have hvWSS : Mem.valid_block m WSS := valid_of_access hDS.bsW
  have hvBK : Mem.valid_block m BK := valid_of_access hDB.bpW
  have hvBKS : Mem.valid_block m BKS := valid_of_access hDB.bsW
  -- workperm
  wp_step
  refine wp_dynalloc1I (n := n) find_naugraphWorkpermSz find_naugraphWorkperm rfl hDP hIP
    (fun _ _ => by simp only [Exec.evalExpr, hxn]) rfl (by omega) (by omega) ?_
  intro le1 m1 capP' bP' hDP1 hcP huP hbP' hIP1 hgP ho1
  have hDS1 : DynAt m1 WS WSS 8 capS bS :=
    hDS.keep huP (not_dynSet hvWS (by decide) (by decide) fun hc h => (hP hc).1 h.symm)
      (not_dynSet hvWSS (by decide) (by decide) fun hc h => (hP hc).2.1 h.symm)
      fun hc => Keep.unch huP (not_dynSet (Malloced.valid (hDS.mal hc)) (hS hc).2.1 (hS hc).1
        fun hcP h => (hP hcP).2.2.2.2.1 hc h.symm)
  have hDB1 : DynAt m1 BK BKS 4 capB bB :=
    hDB.keep huP (not_dynSet hvBK (by decide) (by decide) fun hc h => (hP hc).2.2.1 h.symm)
      (not_dynSet hvBKS (by decide) (by decide) fun hc h => (hP hc).2.2.2.1 h.symm)
      fun hc => Keep.unch huP (not_dynSet (Malloced.valid (hDB.mal hc)) (hB hc).2.1 (hB hc).1
        fun hcP h => (hP hcP).2.2.2.2.2 hc h.symm)
  have hLS1 : LongsOk m1 capS bS := by
    by_cases hc : 0 < capS
    · exact hLS.unch huP (not_dynSet (Malloced.valid (hDS.mal hc)) (hS hc).2.1 (hS hc).1
        fun hcP h => (hP hcP).2.2.2.2.1 hc h.symm)
    · rw [show capS = 0 by omega]; exact LongsOk.zero _ _
  have hIB1 : IntsOk m1 capB bB := by
    by_cases hc : 0 < capB
    · exact hIB.unch huP (not_dynSet (Malloced.valid (hDB.mal hc)) (hB hc).2.1 (hB hc).1
        fun hcP h => (hP hcP).2.2.2.2.2 hc h.symm)
    · rw [show capB = 0 by omega]; exact IntsOk.zero _ _
  -- workset
  wp_step
  refine wp_dynalloc1LongsOk (n := M) find_naugraphWorksetSz find_naugraphWorkset rfl hDS1 hLS1
    (fun _ _ => by simp only [Exec.evalExpr]; rw [ho1 _ hm1.1 hm1.2]; exact hxm) rfl hM (by omega) ?_
  intro le2 m2 capS' bS' hDS2 hcS huS hbS' hLS2 hgS ho2
  have hP'v : 0 < capP' → Mem.valid_block m1 bP' := fun hc => Malloced.valid (hDP1.mal hc)
  have nPS : ∀ z, z = WS ∨ z = WSS ∨ (0 < capS ∧ z = bS) → 0 < capP' → bP' ≠ z := by
    rintro z (rfl | rfl | ⟨hcs, rfl⟩) hc
    · exact Ne.symm (ne_new hbP' hvWS (fun hc h => (hP hc).1 h.symm) hc)
    · exact Ne.symm (ne_new hbP' hvWSS (fun hc h => (hP hc).2.1 h.symm) hc)
    · exact Ne.symm (ne_new hbP' (Malloced.valid (hDS.mal hcs)) (fun hc h => (hP hc).2.2.2.2.1 hcs
        h.symm) hc)
  have hDP2 : DynAt m2 WP WPS 4 capP' bP' :=
    hDP1.keep huS (not_dynSet (hgP _ hvWP) (by decide) (by decide) fun hc h => (hS hc).1 h.symm)
      (not_dynSet (hgP _ hvWPS) (by decide) (by decide) fun hc h => (hS hc).2.1 h.symm)
      fun hc => Keep.unch huS (not_dynSet (hP'v hc) (nPS _ (.inr (.inl rfl)) hc)
        (nPS _ (.inl rfl) hc) fun hcs => nPS _ (.inr (.inr ⟨hcs, rfl⟩)) hc)
  have hDB2 : DynAt m2 BK BKS 4 capB bB :=
    hDB1.keep huS (not_dynSet (hgP _ hvBK) (by decide) (by decide) fun hc h => (hS hc).2.2.1 h.symm)
      (not_dynSet (hgP _ hvBKS) (by decide) (by decide) fun hc h => (hS hc).2.2.2.1 h.symm)
      fun hc => Keep.unch huS (not_dynSet (hgP _ (Malloced.valid (hDB.mal hc))) (hB hc).2.2.2
        (hB hc).2.2.1 fun hcs h => (hS hcs).2.2.2.2 hc h.symm)
  have hIP2 : IntsOk m2 capP' bP' := by
    by_cases hc : 0 < capP'
    · exact hIP1.unch huS (not_dynSet (hP'v hc) (nPS _ (.inr (.inl rfl)) hc)
        (nPS _ (.inl rfl) hc) fun hcs => nPS _ (.inr (.inr ⟨hcs, rfl⟩)) hc)
    · rw [show capP' = 0 by omega]; exact IntsOk.zero _ _
  have hIB2 : IntsOk m2 capB bB := by
    by_cases hc : 0 < capB
    · exact hIB1.unch huS (not_dynSet (hgP _ (Malloced.valid (hDB.mal hc))) (hB hc).2.2.2
        (hB hc).2.2.1 fun hcs h => (hS hcs).2.2.2.2 hc h.symm)
    · rw [show capB = 0 by omega]; exact IntsOk.zero _ _
  -- bucket
  wp_step
  refine wp_dynalloc1I (n := kB)
    (le := le2) (elt := tint) (msg := msg) (msgLen := msgLen) (t1 := t5) (t2 := t6) (szE := szB)
    find_naugraphBucketSz find_naugraphBucket rfl hDB2 hIB2
    (fun _ _ => hszB _ _ (by rw [ho2 _ hn1.2.2.1 hn1.2.2.2, ho1 _ hn1.1 hn1.2.1]; exact hxn)) htyB hkB
    (by omega) ?_
  intro le3 m3 capB' bB' hDB3 hcB huB hbB' hIB3 hgB ho3
  have hS'v : 0 < capS' → Mem.valid_block m2 bS' := fun hc => Malloced.valid (hDS2.mal hc)
  have hbS'm : (capS' = capS ∧ bS' = bS) ∨ ¬ Mem.valid_block m bS' :=
    hbS'.imp_right fun h hv => h (hgP _ hv)
  have hbB'm : (capB' = capB ∧ bB' = bB) ∨ ¬ Mem.valid_block m bB' :=
    hbB'.imp_right fun h hv => h (hgS _ (hgP _ hv))
  -- the new workperm and workset blocks are not the bucket globals or the old bucket
  have nB : ∀ {cap cap' : Nat} {b b' : block}, ((cap' = cap ∧ b' = b) ∨ ¬ Mem.valid_block m b') →
      (0 < cap → b ≠ BK ∧ b ≠ BKS ∧ (0 < capB → b ≠ bB)) → 0 < cap' →
      Mem.valid_block m2 b' → ¬ (b' = BKS ∨ b' = BK ∨ (0 < capB ∧ b' = bB) ∨
        (¬ Mem.valid_block m2 bB' ∧ b' = bB')) := by
    intro cap cap' b b' hb' hb hc hv
    refine not_dynSet hv ?_ ?_ ?_
    · exact Ne.symm (ne_new hb' hvBKS (fun hc h => (hb hc).2.1 h.symm) hc)
    · exact Ne.symm (ne_new hb' hvBK (fun hc h => (hb hc).1 h.symm) hc)
    · exact fun hcb => Ne.symm (ne_new hb' (Malloced.valid (hDB.mal hcb))
        (fun hc h => (hb hc).2.2 hcb h.symm) hc)
  have hDP3 : DynAt m3 WP WPS 4 capP' bP' :=
    hDP2.keep huB (not_dynSet (hgS _ (hgP _ hvWP)) (by decide) (by decide)
        fun hc h => (hB hc).1 h.symm)
      (not_dynSet (hgS _ (hgP _ hvWPS)) (by decide) (by decide) fun hc h => (hB hc).2.1 h.symm)
      fun hc => Keep.unch huB (nB hbP' (fun hc => ⟨(hP hc).2.2.1, (hP hc).2.2.2.1,
        (hP hc).2.2.2.2.2⟩) hc (hgS _ (hP'v hc)))
  have hDS3 : DynAt m3 WS WSS 8 capS' bS' :=
    hDS2.keep huB (not_dynSet (hgS _ (hgP _ hvWS)) (by decide) (by decide)
        fun hc h => (hB hc).2.2.1 h.symm)
      (not_dynSet (hgS _ (hgP _ hvWSS)) (by decide) (by decide) fun hc h => (hB hc).2.2.2 h.symm)
      fun hc => Keep.unch huB (nB hbS'm (fun hc => ⟨(hS hc).2.2.1, (hS hc).2.2.2.1,
        (hS hc).2.2.2.2⟩) hc (hS'v hc))
  have hIP3 : IntsOk m3 capP' bP' := by
    by_cases hc : 0 < capP'
    · exact hIP2.unch huB (nB hbP' (fun hc => ⟨(hP hc).2.2.1, (hP hc).2.2.2.1,
        (hP hc).2.2.2.2.2⟩) hc (hgS _ (hP'v hc)))
    · rw [show capP' = 0 by omega]; exact IntsOk.zero _ _
  have hLS3 : LongsOk m3 capS' bS' := by
    by_cases hc : 0 < capS'
    · exact hLS2.unch huB (nB hbS'm (fun hc => ⟨(hS hc).2.2.1, (hS hc).2.2.2.1,
        (hS hc).2.2.2.2⟩) hc (hS'v hc))
    · rw [show capS' = 0 by omega]; exact LongsOk.zero _ _
  simp only [seqPost, Post.after, E0_append]
  refine hQ le3 m3 capP' bP' capS' bS' capB' bB' hDP3 hDS3 hDB3 hcP hcS hcB hbP' hbS'm hbB'm
    (fun z hz => hgB _ (hgS _ (hgP _ hz))) (fun k h1 h2 h3 h4 h5 h6 => by
      rw [ho3 k h5 h6, ho2 k h3 h4, ho1 k h1 h2]) ?_ ?_ ?_ ?_ hIP3 hLS3 hIB3
  · refine ((huP.mono fun z hz => ?_).trans (huS.mono fun z hz => ?_)).trans (huB.mono fun z hz => ?_)
    · rcases hz with h | h | h | ⟨hv, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hv))))))))
    · rcases hz with h | h | h | ⟨hv, rfl⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr fun h => hv (hgP _ h)))))))))
    · rcases hz with h | h | h | ⟨hv, rfl⟩
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          fun h => hv (hgS _ (hgP _ h))))))))))
  · intro hc hcs h
    rcases hbS' with ⟨rfl, rfl⟩ | hnv
    · exact (nPS _ (.inr (.inr ⟨hcs, rfl⟩)) hc) h
    · exact hnv (h ▸ hP'v hc)
  · intro hc hcb h
    rcases hbB' with ⟨rfl, rfl⟩ | hnv
    · exact (nB hbP' (fun hc => ⟨(hP hc).2.2.1, (hP hc).2.2.2.1, (hP hc).2.2.2.2.2⟩) hc
        (hgS _ (hP'v hc))) (.inr (.inr (.inl ⟨hcb, h⟩)))
    · exact hnv (h ▸ hgS _ (hP'v hc))
  · intro hc hcb h
    rcases hbB' with ⟨rfl, rfl⟩ | hnv
    · exact (nB hbS'm (fun hc => ⟨(hS hc).2.2.1, (hS hc).2.2.2.1, (hS hc).2.2.2.2⟩) hc
        (hS'v hc)) (.inr (.inr (.inl ⟨hcb, h⟩)))
    · exact hnv (h ▸ hS'v hc)

theorem wp_dyn3W' {f : function} {Q : Post} {le : temp_env} {m : mem} {rest : statement}
    {xn xm t1 t2 t3 t4 t5 t6 msg : ident} {msgLen : Int} {n M capP capS capB : Nat}
    {bP bS bB : block}
    (hDP : DynAt m WP WPS 4 capP bP) (hDS : DynAt m WS WSS 8 capS bS)
    (hDB : DynAt m BK BKS 4 capB bB)
    (hIP : IntsOk m capP bP) (hLS : LongsOk m capS bS) (hIB : IntsOk m capB bB)
    (hxn : PTree.get xn le = some (.Vint (ir n))) (hxm : PTree.get xm le = some (.Vint (ir M)))
    (hn : n + 2 < 2147483648) (hM : M < 2147483648)
    (hm1 : xm ≠ t1 ∧ xm ≠ t2) (hn1 : xn ≠ t1 ∧ xn ≠ t2 ∧ xn ≠ t3 ∧ xn ≠ t4)
    (hP : 0 < capP → bP ≠ WS ∧ bP ≠ WSS ∧ bP ≠ BK ∧ bP ≠ BKS ∧ (0 < capS → bP ≠ bS) ∧
      (0 < capB → bP ≠ bB))
    (hS : 0 < capS → bS ≠ WP ∧ bS ≠ WPS ∧ bS ≠ BK ∧ bS ≠ BKS ∧ (0 < capB → bS ≠ bB))
    (hB : 0 < capB → bB ≠ WP ∧ bB ≠ WPS ∧ bB ≠ WS ∧ bB ≠ WSS)
    (hQ : ∀ le' m' capP' bP' capS' bS' capB' bB',
      DynAt m' WP WPS 4 capP' bP' → DynAt m' WS WSS 8 capS' bS' → DynAt m' BK BKS 4 capB' bB' →
      n ≤ capP' → M ≤ capS' → n + 2 ≤ capB' →
      ((capP' = capP ∧ bP' = bP) ∨ ¬ Mem.valid_block m bP') →
      ((capS' = capS ∧ bS' = bS) ∨ ¬ Mem.valid_block m bS') →
      ((capB' = capB ∧ bB' = bB) ∨ ¬ Mem.valid_block m bB') →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ k, k ≠ t1 → k ≠ t2 → k ≠ t3 → k ≠ t4 → k ≠ t5 → k ≠ t6 →
        PTree.get k le' = PTree.get k le) →
      Unch m m' (dyn3Set m capP bP capS bS capB bB) →
      (0 < capP' → 0 < capS' → bP' ≠ bS') → (0 < capP' → 0 < capB' → bP' ≠ bB') →
      (0 < capS' → 0 < capB' → bS' ≠ bB') →
      IntsOk m' capP' bP' → LongsOk m' capS' bS' → IntsOk m' capB' bB' →
      Wp xi ge f rest Q empty_env le' m') :
    Wp xi ge f
      (.Ssequence (dynalloc1 dense.id.«naugraph:workperm_sz» dense.id.«naugraph:workperm» tint
          (.Etempvar xn tint) t1 t2 msg msgLen)
        (.Ssequence (dynalloc1 dense.id.«naugraph:workset_sz» dense.id.«naugraph:workset» tulong
            (.Etempvar xm tint) t3 t4 msg msgLen)
          (.Ssequence (dynalloc1 dense.id.«naugraph:bucket_sz» dense.id.«naugraph:bucket» tint
            (.Ebinop .Oadd (.Etempvar xn tint) (ci 2 tint) tint) t5 t6 msg msgLen) rest)))
      Q empty_env le m :=
  wp_dyn3W hDP hDS hDB hIP hLS hIB hxn hxm hn hM
    (fun le' _ h => by simp only [Exec.evalExpr, h, typeof, cop, ir_add]; push_cast; rfl)
    rfl hn hm1 hn1 hP hS hB hQ

end NautyVerified.Proofs.Alloc
