import NautyVerified.Proofs.Isautom.Bits

/-!
# The row scan of `isautom`

`wp_scan`: for row `i` of the graph (at `pg`) and row `perm[i]` (at `pgp`),
the walk over the setwords of row `i` from the word of `i` (masked above `i`)
returns `FALSE` if a member above `i` is not mapped into row `perm[i]`, and
otherwise ends normally. Within a word the members are visited from the
last: `low` finds the last member still in `setwd` and `rest` clears it and checks it.
-/

namespace NautyVerified.Proofs.Isautom

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Proofs.Set (longs BitTable sk pv isElement)
open NautyVerified.Proofs.Graph (GraphAt)
open Hex.GraphIso.Nauty (VSet)

variable {xi : ExternalCalls}

/-- Row `v` maps into row `perm[v]` at every member above `v`. -/
def RowOK {n : Nat} (rows : Array (VSet n)) (perm : Array Nat) (v : Nat) : Prop :=
  ∀ pos, rows[v]!.mem pos = true → v < pos → rows[perm[v]!]!.mem perm[pos]! = true

/-- Row `v` maps into row `perm[v]` at every member above `v` and below `p`. -/
def Checked {n : Nat} (rows : Array (VSet n)) (perm : Array Nat) (v p : Nat) : Prop :=
  ∀ q, v < q → q < p → rows[v]!.mem q = true → rows[perm[v]!]!.mem perm[q]! = true

/-- `le'` agrees with `le` outside the temps `l`. -/
def Keep (l : List Common.AST.ident) (le le' : temp_env) : Prop :=
  ∀ y, y ∉ l → PTree.get y le' = PTree.get y le

theorem Keep.refl (l : List Common.AST.ident) (le : temp_env) : Keep l le le := fun _ _ => rfl

theorem Keep.set {l : List Common.AST.ident} {le le' : temp_env} {x : Common.AST.ident} {v : val}
    (hx : x ∈ l) (h : Keep l le le') : Keep l le (PTree.set x v le') := fun y hy => by
  rw [temps_gso _ _ (fun e => hy (by rw [e]; exact hx)), h y hy]

theorem Keep.trans {l : List Common.AST.ident} {a b c : temp_env} (h1 : Keep l a b)
    (h2 : Keep l b c) : Keep l a c := fun y hy => by rw [h2 y hy, h1 y hy]

theorem Keep.mono {l l' : List Common.AST.ident} {a b : temp_env} (hs : ∀ y, y ∈ l → y ∈ l')
    (h : Keep l a b) : Keep l' a b := fun y hy => h y (fun hm => hy (hs y hm))

/-- The temps `isautom` writes. -/
abbrev isTemps : List Common.AST.ident :=
  [id.pg, id.pos, id.pgp, id.posp, id.i, id.t1, id.t2, id.w, id.b, id.x, id.setwd]

/-- The temps the row scan writes. -/
abbrev scanTemps : List Common.AST.ident := [id.posp, id.t2, id.w, id.b, id.x, id.setwd]

theorem scan_sub : ∀ y, y ∈ scanTemps → y ∈ isTemps := by decide

/-- What `isautom` reads. -/
structure Frame {n : Nat} (m : mem) (le : temp_env) (bg : block) (gofs : ptrofs)
    (gw : Nat → Lib.Integers.int64) (rows : Array (VSet n)) (bpm : block) (pofs : ptrofs)
    (perm : Array Nat) (M : Nat) : Prop where
  hg : PTree.get id.g le = some (.Vptr bg gofs)
  hperm : PTree.get id.perm le = some (.Vptr bpm pofs)
  hm : PTree.get id.m le = some (.Vint (ir M))
  hn : PTree.get id.n le = some (.Vint (ir n))
  hdig : PTree.get id.digraph le = some (.Vint (ir 0))
  graph : GraphAt m bg gofs gw rows M
  parr : ArrayAt m .Mint32 bpm (intOfZ (Ptrofs.unsigned pofs)) (ints perm) n
  psmall : ∀ x, x < n → perm[x]! < n
  bit : BitTable m Block.naugraphBit
  lb : Nextelement.LeftbitTable m
  M1 : 1 ≤ M
  M64 : 64 * M < 2147483648
  nM : n ≤ 64 * M

theorem Frame.temps {n : Nat} {m : mem} {le le' : temp_env} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {rows : Array (VSet n)} {bpm : block} {pofs : ptrofs}
    {perm : Array Nat} {M : Nat} (h : Frame m le bg gofs gw rows bpm pofs perm M)
    (hle : Keep isTemps le le') :
    Frame m le' bg gofs gw rows bpm pofs perm M :=
  { h with
    hg := by rw [hle _ (by decide)]; exact h.hg
    hperm := by rw [hle _ (by decide)]; exact h.hperm
    hm := by rw [hle _ (by decide)]; exact h.hm
    hn := by rw [hle _ (by decide)]; exact h.hn
    hdig := by rw [hle _ (by decide)]; exact h.hdig }

theorem type_nextelement :
    type_of_fundef (.Internal Source.dense.fn.nextelement) =
      tfun [tptr tulong, tint, tint] tint := rfl

theorem inSet_iff {n M v : Nat} {ws : Nat → Lib.Integers.int64} {s : VSet n}
    (hs : SetRep (fun w => bv64 (ws w)) M s) :
    Nextelement.InSet (fun w => bv64 (ws w)) M v ↔ s.mem v = true := by
  constructor
  · rintro ⟨hv, hb⟩
    rw [← hs.2 v hv]; exact hb
  · intro hm
    have hvn := VSet.mem_lt hm
    have hv : v < 64 * M := Nat.lt_of_lt_of_le hvn hs.1
    exact ⟨hv, by rw [← hs.2 v hv] at hm; exact hm⟩

/-- A member of a represented set, by word and bit. -/
theorem mem_word {n M : Nat} {ws : Nat → BitVec 64} {s : VSet n} (hs : SetRep ws M s) {W j : Nat}
    (hW : W < M) (hj : j < 64) : s.mem (64 * W + j) = (ws W).getMsbD j := by
  rw [← hs.2 _ (by omega), SetwordsMem, show (64 * W + j) / 64 = W by omega,
    show (64 * W + j) % 64 = j by omega]

/-- `pg[i]`. -/
theorem eval_pgw {e : env} {le : temp_env} {m : mem} {bo : block} {ofs : ptrofs}
    {ws : Nat → Lib.Integers.int64} {M : Nat} (hp : PTree.get id.pg le = some (.Vptr bo ofs))
    (hw : Nextelement.WordsAt m bo ofs ws M) (i : Nat) (hi : i < M) (hM : M < 2147483648) (idx : expr)
    (hidx : Exec.evalExpr ge e le m idx = some (.Vint (ir i))) (hty : typeof idx = tint) :
    Exec.evalExpr ge e le m (.Ederef (.Ebinop .Oadd (pv id.pg) idx (tptr tulong)) tulong) =
      some (.Vlong (ws i)) := by
  simp only [pv, Exec.evalExpr, hp, hidx, hty]
  simp only [typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  rw [ofs_word8 ofs _ rfl ⟨by omega, by omega⟩]
  exact hw i hi

/-- `rest`: clear the last element of `setwd` and check `perm[64 W + B]`. -/
theorem wp_rest {Q : Post} {le : temp_env} {m : mem} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {n : Nat} {rows : Array (VSet n)} {bpm : block} {pofs : ptrofs}
    {perm : Array Nat} {M v : Nat} (h : Frame m le bg gofs gw rows bpm pofs perm M) (hv : v < n)
    (hpgp : PTree.get id.pgp le =
      some (.Vptr bg (ptrTo (intOfZ (Ptrofs.unsigned gofs)) 8 (M * perm[v]!))))
    {S : Lib.Integers.int64} {W B : Nat} (hS : PTree.get id.setwd le = some (.Vlong S))
    (hw : PTree.get id.w le = some (.Vint (ir W))) (hb : PTree.get id.b le = some (.Vint (ir B)))
    (hB : B < 64) (hq : 64 * W + B < n)
    (hQn : rows[perm[v]!]!.mem perm[64 * W + B]! = true → ∀ S',
      bv64 S' = bv64 S &&& (bv64 S - 1#64) → ∀ le',
      PTree.get id.setwd le' = some (.Vlong S') → Keep [id.setwd, id.posp] le le' →
      Q.normal E0 empty_env le' m)
    (hQr : rows[perm[v]!]!.mem perm[64 * W + B]! = false → Q.ret E0 (.Vint (ir 0)) m) :
    Wp xi ge Source.dense.fn.isautom rest Q empty_env le m := by
  have hM64 := h.M64
  have hnM := h.nM
  have hpv := h.psmall v hv
  have hrowp := h.graph.row hpv
  have hrepp := h.graph.rep _ hpv
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hS, typeof, sem_sub_l1, sem_and_ll]
  let xm := Lib.Integers.Int64.sub S (lr 1)
  let le1 := PTree.set id.setwd (.Vlong (Lib.Integers.Int64.and S xm)) le
  have h6 : Lib.Integers.Int.ltu (ir 6) Lib.Integers.Int.iwordsize = true := by decide
  have hidx : Exec.evalExpr ge empty_env le1 m
      (.Ebinop .Oadd (.Ebinop .Oshl (tv id.w) (ci 6 tint) tint) (tv id.b) tint) =
        some (.Vint (ir ((64 * W + B : Nat) : Int))) := by
    simp only [le1, Exec.evalExpr, temps_gso _ _ (show id.w ≠ id.setwd by decide),
      temps_gso _ _ (show id.b ≠ id.setwd by decide), hw, hb, typeof, cop, h6, ite_true,
      ir_shl6 (a := (W : Int)) (by omega) (by omega), ir_add]
    congr 3; push_cast; omega
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_at h.parr (by omega) id.perm (by simp only [le1]; rw [temps_gso _ _ (by decide)]; exact h.hperm)
    _ (64 * W + B) hq hidx rfl]
  simp only [ints]
  have hpq := h.psmall _ hq
  let le2 := PTree.set id.posp (.Vint (ir (perm[64 * W + B]! : Int))) le1
  have hmemp : SetwordsMem (fun x => bv64 (gw (M * perm[v]! + x))) perm[64 * W + B]! =
      rows[perm[v]!]!.mem perm[64 * W + B]! := hrepp.2 _ (by omega)
  have hel := Set.eval_isElement (e := empty_env) (le := le2) (s := id.pgp) (bitId := id.bit)
    (a := tv id.posp) hrowp (by omega)
    (by simp only [le2, le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hpgp)
    (by simp only [Exec.evalExpr, le2]; rw [temps_gss]) rfl (by omega) (by omega) h.bit rfl
    find_naugraphBit
  rw [hmemp] at hel
  wp_step; wp_step
  apply wp_if_eval
  rw [Exec.evalExpr, hel]
  by_cases hok : rows[perm[v]!]!.mem perm[64 * W + B]! = true
  · rw [hok]
    simp only [Val.of_bool, ite_true, Vtrue, typeof, cop]
    simp (config := {decide := true}) only [ite_false, Vfalse, cop]
    apply wp_skip
    refine hQn hok (Lib.Integers.Int64.and S xm) (by simp only [xm, bv64_and, bv64_sub, bv64_lr1]) le2
      (by simp only [le2, le1]; rw [temps_gso _ _ (by decide), temps_gss])
      (Keep.set (by decide) (Keep.set (by decide) (Keep.refl _ _)))
  · have hf' : rows[perm[v]!]!.mem perm[64 * W + B]! = false := by simpa using hok
    rw [hf']
    simp (config := {decide := true}) only [Val.of_bool, ite_false, Vfalse,
      typeof, cop, ite_true]
    wp_step; wp_step
    apply wp_return_some_eval
    simp only [Exec.evalExpr, typeof, cop, Source.dense.fn.isautom.fn_return_eq,
      Nextelement.free_empty]
    exact hQr hf'

/-- The bits of `setwd` in word `W` of row `v`: the members of the row word `y` above `v`
and before `hi`. -/
def WordInv (S y : BitVec 64) (W v hi : Nat) : Prop :=
  ∀ i < 64, S.getMsbD i = (y.getMsbD i && decide (v < 64 * W + i) && decide (i < hi))

/-- The members of row `v` in word `W` from `hi` on (and above `v`) are checked. -/
def DoneFrom {n : Nat} (rows : Array (VSet n)) (perm : Array Nat) (v W hi : Nat) : Prop :=
  ∀ j, hi ≤ j → j < 64 → v < 64 * W + j → rows[v]!.mem (64 * W + j) = true →
    rows[perm[v]!]!.mem perm[64 * W + j]! = true

/-- The loop over the members of one word, from the last. -/
theorem wp_bits {Q : Post} {le : temp_env} {m : mem} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {n : Nat} {rows : Array (VSet n)} {bpm : block} {pofs : ptrofs}
    {perm : Array Nat} {M v : Nat} (h : Frame m le bg gofs gw rows bpm pofs perm M) (hv : v < n)
    (hpgp : PTree.get id.pgp le =
      some (.Vptr bg (ptrTo (intOfZ (Ptrofs.unsigned gofs)) 8 (M * perm[v]!))))
    {W : Nat} (hW : W < M)
    (hQn : Checked rows perm v (64 * W + 64) → ∀ le', PTree.get id.w le' = some (.Vint (ir W)) →
      Keep scanTemps le le' → Q.normal E0 empty_env le' m)
    (hQr : ¬ RowOK rows perm v → Q.ret E0 (.Vint (ir 0)) m)
    {S : Lib.Integers.int64} (hS : PTree.get id.setwd le = some (.Vlong S))
    (hSinv : WordInv (bv64 S) (bv64 (gw (M * v + W))) W v 64)
    (hw : PTree.get id.w le = some (.Vint (ir W))) (hchk : Checked rows perm v (64 * W)) :
    Wp xi ge Source.dense.fn.isautom bits Q empty_env le m := by
  have hrep : SetRep (fun w => bv64 (gw (M * v + w))) M rows[v]! := h.graph.rep v hv
  let I := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ (hi : Nat) (S : Lib.Integers.int64), hi ≤ 64 ∧ k = hi ∧
      PTree.get id.setwd le' = some (.Vlong S) ∧
      WordInv (bv64 S) (bv64 (gw (M * v + W))) W v hi ∧ PTree.get id.w le' = some (.Vint (ir W)) ∧
      DoneFrom rows perm v W hi ∧ Keep scanTemps le le'
  refine wp_loop (I := I) (J := fun k t e' le' m' => ∃ k', k' < k ∧ I k' t e' le' m') ?_ ?_
    (n := 64) ⟨rfl, rfl, rfl, 64, S, by omega, rfl, hS, hSinv, hw,
      fun j h1 h2 => absurd h2 (by omega), Keep.refl _ _⟩
  · rintro k t e' le' m' ⟨rfl, rfl, rfl, hi, S, hhi, hkh, hS, hSinv, hw, hdone, hk⟩
    have hf := h.temps (hk.mono scan_sub)
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hS, typeof, cop, bv64_eq, bv64_zero]
    by_cases hS0 : bv64 S = 0
    · simp only [hS0, decide_true, Bool.not_true, ite_false]
      apply wp_break
      refine hQn (fun q h1 h2 hq => ?_) le' hw hk
      rcases Nat.lt_or_ge q (64 * W) with h3 | h3
      · exact hchk q h1 h3 hq
      · have hj : q - 64 * W < 64 := by omega
        have hq' : rows[v]!.mem (64 * W + (q - 64 * W)) = true := by
          rw [show 64 * W + (q - 64 * W) = q by omega]; exact hq
        rcases Nat.lt_or_ge (q - 64 * W) hi with h4 | h4
        · exfalso
          have hz : (bv64 S).getMsbD (q - 64 * W) = false := by rw [hS0]; simp
          rw [hSinv _ hj, decide_eq_true (by omega : v < 64 * W + (q - 64 * W)),
            decide_eq_true h4, Bool.and_true, Bool.and_true] at hz
          rw [mem_word hrep hW hj, hz] at hq'
          exact absurd hq' (by decide)
        · have := hdone (q - 64 * W) h4 hj (by omega) hq'
          rwa [show 64 * W + (q - 64 * W) = q by omega] at this
    · simp only [hS0, decide_false, Bool.not_false, ite_true]
      apply wp_skip
      obtain ⟨c, hc⟩ := exists_last hS0
      have hcS := hSinv c hc.1
      rw [hc.2.1] at hcS
      have hcv : v < 64 * W + c := by
        cases hd : decide (v < 64 * W + c)
        · rw [hd] at hcS; simp at hcS
        · exact of_decide_eq_true hd
      have hchi : c < hi := by
        cases hd : decide (c < hi)
        · rw [hd] at hcS; simp at hcS
        · exact of_decide_eq_true hd
      have hwc : (bv64 (gw (M * v + W))).getMsbD c = true := by
        rw [decide_eq_true hcv, decide_eq_true hchi, Bool.and_true, Bool.and_true] at hcS
        exact hcS.symm
      have hmemq : rows[v]!.mem (64 * W + c) = true := by
        rw [mem_word hrep hW hc.1]; exact hwc
      have hq := VSet.mem_lt hmemq
      apply wp_low hS hc
      intro le1 hb1 ho1
      have hk1 : Keep [id.x, id.b] le' le1 := fun y hy => ho1 y
        (fun e => hy (by rw [e]; decide)) (fun e => hy (by rw [e]; decide))
      refine wp_rest (hf.temps (Keep.mono (by decide) hk1)) hv
        (by rw [hk1 _ (by decide), hk _ (by decide)]; exact hpgp)
        (by rw [hk1 _ (by decide)]; exact hS) (by rw [hk1 _ (by decide)]; exact hw) hb1 hc.1 hq ?_ ?_
      · intro hok S' hS' le2 hS2 hk2
        refine ⟨c, by omega, rfl, rfl, rfl, c, S', by omega, rfl, hS2, ?_,
          by rw [hk2 _ (by decide), hk1 _ (by decide)]; exact hw, ?_,
          hk.trans ((hk1.mono (by decide)).trans (hk2.mono (by decide)))⟩
        · intro i hi'
          rw [hS', and_sub_one_getMsbD hc hi', hSinv i hi']
          rcases Nat.lt_trichotomy i c with h1 | h1 | h1
          · rw [decide_eq_true (by omega : i < hi), decide_eq_true (by omega : i ≠ c),
              decide_eq_true h1, Bool.and_true, Bool.and_true]
          · subst h1; simp
          · rw [decide_eq_false (by omega : ¬ i < c)]
            have := hc.2.2 i h1 hi'
            rw [hSinv i hi'] at this
            rw [this]; simp
        · intro j h1 h2 h3 hm
          rcases Nat.lt_or_ge c j with h4 | h4
          · rcases Nat.lt_or_ge j hi with h5 | h5
            · exfalso
              have := hc.2.2 j h4 h2
              rw [hSinv j h2, decide_eq_true h3, decide_eq_true h5, Bool.and_true,
                Bool.and_true] at this
              rw [mem_word hrep hW h2, this] at hm
              exact absurd hm (by decide)
            · exact hdone j h5 h2 h3 hm
          · rw [show j = c by omega]; exact hok
      · intro hbad
        exact hQr fun hrow => absurd (hrow _ hmemq hcv) (by rw [hbad]; decide)
  · rintro k t e' le' m' hJ
    apply wp_skip
    simpa using hJ

theorem wp_scan {Q : Post} {le : temp_env} {m : mem} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {n : Nat} {rows : Array (VSet n)} {bpm : block} {pofs : ptrofs}
    {perm : Array Nat} {M v : Nat} (h : Frame m le bg gofs gw rows bpm pofs perm M) (hv : v < n)
    (hpg : PTree.get id.pg le =
      some (.Vptr bg (ptrTo (intOfZ (Ptrofs.unsigned gofs)) 8 (M * v))))
    (hpgp : PTree.get id.pgp le =
      some (.Vptr bg (ptrTo (intOfZ (Ptrofs.unsigned gofs)) 8 (M * perm[v]!))))
    (hpos : PTree.get id.pos le = some (.Vint (ir v)))
    (hQn : RowOK rows perm v → ∀ le', Keep scanTemps le le' → Q.normal E0 empty_env le' m)
    (hQr : ¬ RowOK rows perm v → Q.ret E0 (.Vint (ir 0)) m) :
    Wp xi ge Source.dense.fn.isautom scan Q empty_env le m := by
  have hM1 := h.M1
  have hM64 := h.M64
  have hnM := h.nM
  let base := intOfZ (Ptrofs.unsigned gofs)
  let ws : Nat → Lib.Integers.int64 := fun w => gw (M * v + w)
  have hrow := h.graph.row hv
  have hwords := Graph.wordsAt_of hrow
  have hpi : InInt (v : Int) := ⟨by omega, by omega⟩
  have h6 : Lib.Integers.Int.ltu (ir 6) Lib.Integers.Int.iwordsize = true := by decide
  wp_step; wp_step; wp_step
  apply wp_if_eval
  simp only [Exec.evalExpr, hpos, typeof, cop]
  rw [ir_lt (a := (v : Int)) (b := 0) hpi ⟨by decide, by decide⟩]
  try simp only [cop]
  rw [ite_eq_right (by simp)]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hpos, typeof, cop, h6, ite_true, ir_shr6 hpi]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step
  apply wp_set_eval
  let le0 := PTree.set id.w (.Vint (ir ((v : Int) / 64))) le
  have hidx : Exec.evalExpr ge empty_env le0 m (tv id.w) = some (.Vint (ir ((v / 64 : Nat) : Int))) := by
    simp only [le0, Exec.evalExpr, temps_gss]
    congr 3
  have hmask : Exec.evalExpr ge empty_env le0 m
      (.Ebinop .Oand (tv id.pos) (ci 63 tint) tint) = some (.Vint (ir ((v % 64 : Nat) : Int))) := by
    simp (config := {decide := true}) only [le0, Exec.evalExpr, temps_gso, hpos, typeof, cop,
      ir_and63 (a := (v : Int)) (by omega) (by omega)]
    congr 3
  obtain ⟨xm, hxm, hbv⟩ := Nextelement.eval_bitmask _ (v % 64) (by omega) hmask rfl
  rw [Exec.evalExpr, eval_pgw (by simp only [le0]; rw [temps_gso _ _ (by decide)]; exact hpg)
    hwords (v / 64) (by omega) (by omega) _ hidx rfl, hxm]
  simp only [typeof, cop]
  let le1 := PTree.set id.setwd (.Vlong (Lib.Integers.Int64.and (ws (v / 64)) xm)) le0
  have hk1 : Keep scanTemps le le1 := Keep.set (by decide) (Keep.set (by decide) (Keep.refl _ _))
  let I := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ (W : Nat) (S : Lib.Integers.int64), W < M ∧ k = M - W ∧
      v < 64 * W + 64 ∧ PTree.get id.setwd le' = some (.Vlong S) ∧
      WordInv (bv64 S) (bv64 (ws W)) W v 64 ∧ PTree.get id.w le' = some (.Vint (ir W)) ∧
      Checked rows perm v (64 * W) ∧ Keep scanTemps le le'
  refine wp_loop (I := I) (J := fun k t e' le' m' => ∃ k', k' < k ∧ I k' t e' le' m') ?_ ?_
    (n := M - v / 64)
    ⟨rfl, rfl, rfl, v / 64, _, by omega, rfl, by omega, temps_gss _ _ _, ?_,
      by rw [temps_gso _ _ (by decide), temps_gss]; congr 3,
      fun q h1 h2 _ => absurd h2 (by omega), hk1⟩
  · rintro k t e' le' m' ⟨rfl, rfl, rfl, W, S, hW, rfl, hvW, hS, hSinv, hw, hchk, hk⟩
    have hf := h.temps (hk.mono scan_sub)
    wp_step; wp_step; wp_step; wp_step
    apply wp_seq; try simp only [seqPost, Post.after, E0_append]
    refine wp_bits hf hv (by rw [hk _ (by decide)]; exact hpgp) hW ?_ ?_ hS hSinv hw hchk
    · intro hchk' le2 hw2 hk2
      have hk2' := hk.trans hk2
      wp_step; wp_step; wp_step; wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, hw2, typeof, cop, ir_add]
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, temps_gso _ _ (show id.t2 ≠ id.w by decide),
        temps_gso _ _ (show id.m ≠ id.w by decide), temps_gso _ _ (show id.m ≠ id.t2 by decide),
        hk2' _ (show id.m ∉ scanTemps by decide), h.hm, typeof, cop]
      rw [ir_eq (a := (W : Int) + 1) (b := (M : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases hWM : W + 1 = M
      · rw [if_pos (by simp only [decide_eq_true_eq]; omega)]
        try simp only [cop]
        apply wp_break
        refine hQn (fun pos hm hlt => hchk' pos hlt ?_ hm) _
          (Keep.set (by decide) (Keep.set (by decide) hk2'))
        have := VSet.mem_lt hm
        omega
      · rw [if_neg (by simp only [decide_eq_true_eq]; omega)]
        try simp only [cop]
        apply wp_skip
        wp_step; wp_step
        apply wp_set_eval
        let le3 := PTree.set id.w (.Vint (ir ((W : Int) + 1))) (PTree.set id.t2 (.Vint (ir ((W : Int) + 1))) le2)
        rw [eval_pgw (le := le3) (by simp only [le3]; rw [temps_gso _ _ (by decide),
            temps_gso _ _ (by decide), hk2' _ (by decide)]; exact hpg)
          hwords (W + 1) (by omega) (by omega) _
          (by simp only [le3, Exec.evalExpr, temps_gss]; push_cast; rfl) rfl]
        refine ⟨M - (W + 1), by omega, rfl, rfl, rfl, W + 1, _, by omega, rfl, by omega,
          temps_gss _ _ _, fun i hi => ?_, ?_,
          by rw [show 64 * (W + 1) = 64 * W + 64 by omega]; exact hchk',
          Keep.set (by decide) (Keep.set (by decide) (Keep.set (by decide) hk2'))⟩
        · rw [decide_eq_true (by omega : v < 64 * (W + 1) + i), decide_eq_true hi]; simp [ws]
        · rw [temps_gso _ _ (by decide), temps_gss]; push_cast; rfl
    · intro hbad
      exact hQr hbad
  · rintro k t e' le' m' hJ
    apply wp_skip
    simpa using hJ
  · intro i hi
    rw [bv64_and, hbv, Nextelement.bitmask_getMsbD _ _ _ (by omega) hi,
      decide_eq_true hi, Bool.and_true]
    congr 1
    simp only [decide_eq_decide]
    omega

end NautyVerified.Proofs.Isautom
