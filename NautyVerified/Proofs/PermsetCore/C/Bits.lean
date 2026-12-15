import NautyVerified.Proofs.PermsetCore.C.Syntax
import NautyVerified.Proofs.PermsetCore.Model
import NautyVerified.Proofs.Isautom.Scan
import NautyVerified.Proofs.RefineCells.Mem
import NautyVerified.Proofs.Refine.DialectT

/-!
# The bit loop of `permset_core`, in Clight

`Frame`: what the loops read (the argument temps, `set1`'s words as `RO`, `perm`'s entries
below `n` as loads, the model's domain). `wp_clz`: from `setw` holding a nonzero word, the
halving search sets `b` to its first element and runs `rest`. `wp_rest` clears that bit
and adds its image to `set2` (`NV_ADD`). `wp_bits`: the loop `while (setw)` over a word of
`set1` follows the model's `bits`.
-/

namespace NautyVerified.Proofs.PermsetCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Proofs.Set (sk pv longs addW)
open NautyVerified.Proofs.Isautom (clzOf clzOf_spec hstep clzRun K1 K16 K8 K4 K2 Keep
  wp_cstep wp_cstep0 wp_cstepLast)
open NautyVerified.Proofs.RefineCells (RO base)
open NautyVerified.PermsetCore (Par Dom bits words)

variable {xi : ExternalCalls}

/-- The temps `permset_core` writes. -/
abbrev psTemps : List Common.AST.ident := [id.w, id.b, id.pos, id.setw, id.x]

/-- What the loops read: the argument temps, `set1`'s `m` words, `perm`'s first `n` entries,
and the model's domain. -/
structure Frame (m : mem) (le : temp_env) (P : Par) (b1 : block) (o1 : ptrofs) (b2 : block)
    (o2 : ptrofs) (bp : block) (op : ptrofs) : Prop where
  h1 : PTree.get id.set1 le = some (.Vptr b1 o1)
  h2 : PTree.get id.set2 le = some (.Vptr b2 o2)
  hm : PTree.get id.m le = some (.Vint (ir P.m))
  hperm : PTree.get id.perm le = some (.Vptr bp op)
  s1 : RO m b1 (base o1) P.set1 P.m
  pfit : base op + 4 * P.n < 2 ^ 64
  pl : ∀ i < P.n, Mem.load .Mint32 m bp (elemOfs .Mint32 (base op) i) = some (.Vint (ir (P.perm i)))
  dom : Dom P
  d12 : b1 ≠ b2
  dp2 : bp ≠ b2

theorem Frame.temps {m : mem} {le le' : temp_env} {P : Par} {b1 : block} {o1 : ptrofs}
    {b2 : block} {o2 : ptrofs} {bp : block} {op : ptrofs} (h : Frame m le P b1 o1 b2 o2 bp op)
    (hk : Keep psTemps le le') : Frame m le' P b1 o1 b2 o2 bp op :=
  { h with
    h1 := by rw [hk _ (by decide)]; exact h.h1
    h2 := by rw [hk _ (by decide)]; exact h.h2
    hm := by rw [hk _ (by decide)]; exact h.hm
    hperm := by rw [hk _ (by decide)]; exact h.hperm }

theorem Frame.unch {m m' : mem} {le : temp_env} {P : Par} {b1 : block} {o1 : ptrofs}
    {b2 : block} {o2 : ptrofs} {bp : block} {op : ptrofs} (h : Frame m le P b1 o1 b2 o2 bp op)
    (hu : Unch m m' (· = b2)) : Frame m' le P b1 o1 b2 o2 bp op :=
  { h with
    s1 := ⟨h.s1.base_nonneg, h.s1.fits, fun k hk => by rw [hu.load _ _ _ h.d12]; exact h.s1.load k hk⟩
    pl := fun i hi => by rw [hu.load _ _ _ h.dp2]; exact h.pl i hi }

/-- `perm[a]` for an index `a` holding `c < n`. -/
theorem eval_permAt {e : env} {le : temp_env} {m : mem} {P : Par} {b1 : block} {o1 : ptrofs}
    {b2 : block} {o2 : ptrofs} {bp : block} {op : ptrofs} (h : Frame m le P b1 o1 b2 o2 bp op)
    (a : expr) (c : Nat) (hc : c < P.n)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (permAt a) = some (.Vint (ir (P.perm c))) := by
  have hn := h.dom.n_le
  have hm := h.dom.m_lt
  simp only [Exec.evalExpr, h.hperm, ha, hty]
  simp only [typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  show Mem.load _ _ _ _ = _
  rw [addr_elem op (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) .Mint32 rfl rfl (by omega) (by
    have hf := h.pfit
    have h4 : csize .Mint32 = 4 := rfl
    rw [h4]; unfold base at hf; omega)]
  exact h.pl c hc

/-- `set1[a]` for an index `a` holding `k < m`. -/
theorem eval_set1At {e : env} {le : temp_env} {m : mem} {P : Par} {b1 : block} {o1 : ptrofs}
    {b2 : block} {o2 : ptrofs} {bp : block} {op : ptrofs} (h : Frame m le P b1 o1 b2 o2 bp op)
    (a : expr) (k : Nat) (hk : k < P.m)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir k))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (.Ederef (.Ebinop .Oadd (pv id.set1) a (tptr tulong)) tulong) =
      some (.Vlong (RefineCells.w2l (P.set1 k))) := by
  have hm := h.dom.m_lt
  simp only [pv, Exec.evalExpr, h.h1, ha, hty]
  simp only [typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  show Mem.load _ _ _ _ = _
  rw [addr_elem o1 (Cfrontend.Ctypes.sizeof ge.genv_cenv tulong) .Mint64 rfl rfl (by omega) (by
    have hf := h.s1.fits
    have h8 : csize .Mint64 = 8 := rfl
    rw [h8]; unfold base at hf; omega)]
  exact h.s1.load k hk

/-- `clz`: `b` becomes the first element of the nonzero word in `setw`. -/
theorem wp_clz {f : function} {Q : Post} {le : temp_env} {m : mem} {Y : Lib.Integers.int64}
    (hY : PTree.get id.setw le = some (.Vlong Y))
    (hQ : ∀ le', PTree.get id.b le' = some (.Vint (ir (clzOf (bv64 Y)))) →
      (∀ y, y ≠ id.x → y ≠ id.b → PTree.get y le' = PTree.get y le) →
      Wp xi ge f rest Q empty_env le' m) :
    Wp xi ge f clz Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hY]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  let le0 := PTree.set id.b (.Vint (ir 0)) (PTree.set id.x (.Vlong Y) le)
  have ho0 : ∀ y, y ≠ id.x → y ≠ id.b → PTree.get y le0 = PTree.get y le := fun y h1 h2 => by
    simp only [le0]; rw [temps_gso _ _ h2, temps_gso _ _ h1]
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_cstep0 (le := le0) (X := Y) (by simp only [le0]; rw [temps_gso _ _ (by decide), temps_gss])
    (temps_gss _ _ _) ?_
  intro X1 B1 le1 h1 hx1 hb1 ho1
  apply wp_seq; simp only [seqPost, Post.after, E0_append]
  refine wp_cstep 18446462598732840960 16 hx1 hb1 (by decide) ?_
  intro X2 B2 le2 h2 hx2 hb2 ho2
  apply wp_seq; simp only [seqPost, Post.after, E0_append]
  refine wp_cstep 18374686479671623680 8 hx2 hb2 (by decide) ?_
  intro X3 B3 le3 h3 hx3 hb3 ho3
  apply wp_seq; simp only [seqPost, Post.after, E0_append]
  refine wp_cstep 17293822569102704640 4 hx3 hb3 (by decide) ?_
  intro X4 B4 le4 h4 hx4 hb4 ho4
  apply wp_seq; simp only [seqPost, Post.after, E0_append]
  refine wp_cstep 13835058055282163712 2 hx4 hb4 (by decide) ?_
  intro X5 B5 le5 h5 hx5 hb5 ho5
  apply wp_seq; simp only [seqPost, Post.after, E0_append]
  refine wp_cstepLast hx5 hb5 ?_
  intro le6 hb6 ho6
  apply hQ le6
  · rw [hb6]
    have : clzRun (bv64 Y) = hstep K1 1 (bv64 X5, B5) := by
      simp only [clzRun, K16, K8, K4, K2]; rw [← h1, ← h2, ← h3, ← h4, ← h5]
    rw [clzOf, this]
  · intro y hy1 hy2
    rw [ho6 y hy2, ho5 y hy1 hy2, ho4 y hy1 hy2, ho3 y hy1 hy2, ho2 y hy1 hy2, ho1 y hy1 hy2,
      ho0 y hy1 hy2]

/-- The word `addW` leaves, as `RefineCells.addElt`. -/
theorem addW_addElt (ws : Nat → Lib.Integers.int64) (c : Nat) :
    (fun j => bv64 (addW ws c j)) = RefineCells.addElt (fun j => bv64 (ws j)) c := by
  funext j
  simp only [addW, Logic.upd, RefineCells.addElt, RefineCells.upd]
  split
  · rw [bv64_or]
    congr 1
    rw [bv64_repr, intOfZ_zOfInt, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [Refine.bit_toNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · rfl

/-- `rest`: clear bit `B` of `setw` and add `perm[64 W + B]` to `set2`. -/
theorem wp_rest {f : function} {Q : Post} {le : temp_env} {m : mem} {P : Par} {b1 : block}
    {o1 : ptrofs} {b2 : block} {o2 : ptrofs} {bp : block} {op : ptrofs}
    (h : Frame m le P b1 o1 b2 o2 bp op) {ws : Nat → Lib.Integers.int64}
    (hA : ArrayAt m .Mint64 b2 (base o2) (longs ws) P.m)
    {S : Lib.Integers.int64} {W B : Nat} (hS : PTree.get id.setw le = some (.Vlong S))
    (hw : PTree.get id.w le = some (.Vint (ir W))) (hb : PTree.get id.b le = some (.Vint (ir B)))
    (hB : B < 64) (hq : 64 * W + B < P.n)
    (hQ : ∀ S', bv64 S' = bv64 S &&& IsautomCore.bitmask B → ∀ le' m',
      PTree.get id.setw le' = some (.Vlong S') → Keep [id.setw, id.pos] le le' →
      ArrayAt m' .Mint64 b2 (base o2) (longs (addW ws (P.perm (64 * W + B)).toNat)) P.m →
      Unch m m' (· = b2) →
      Hybrid.Footprint.AgreesB m [⟨b2, o2, 8 * P.m, true, true⟩] m' → Q.normal E0 empty_env le' m') :
    Wp xi ge f rest Q empty_env le m := by
  have hM64 := h.dom.m_lt
  have hnM := h.dom.n_le
  wp_step; wp_step; wp_step
  apply wp_set_eval
  obtain ⟨xm, hxm, hbv⟩ := Nextelement.eval_bitmask (e := empty_env) (le := le) (m := m)
    (tv id.b) B hB (by simp only [Exec.evalExpr, hb]) rfl
  rw [Exec.evalExpr, show Exec.evalExpr ge empty_env le m (tul id.setw) = _ from hS, hxm]
  simp only [typeof, cop]
  let le1 := PTree.set id.setw (.Vlong (Lib.Integers.Int64.and S xm)) le
  have h6 : Lib.Integers.Int.ltu (ir 6) Lib.Integers.Int.iwordsize = true := by decide
  have hidx : Exec.evalExpr ge empty_env le1 m
      (.Ebinop .Oadd (.Ebinop .Oshl (tv id.w) (ci 6 tint) tint) (tv id.b) tint) =
        some (.Vint (ir ((64 * W + B : Nat) : Int))) := by
    simp only [le1, Exec.evalExpr, temps_gso _ _ (show id.w ≠ id.setw by decide),
      temps_gso _ _ (show id.b ≠ id.setw by decide), hw, hb, typeof, cop, h6, ite_true,
      ir_shl6 (a := (W : Int)) (by omega) (by omega), ir_add]
    congr 3; push_cast; omega
  have hf1 : Frame m le1 P b1 o1 b2 o2 bp op := h.temps (Keep.set (by decide) (Keep.refl _ _))
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_permAt hf1 _ (64 * W + B) hq hidx rfl]
  obtain ⟨hp0, hpn⟩ := h.dom.perm _ hq
  let c := (P.perm (64 * W + B)).toNat
  have hc : (c : Int) = P.perm (64 * W + B) := Int.toNat_of_nonneg hp0
  let le2 := PTree.set id.pos (.Vint (ir (P.perm (64 * W + B)))) le1
  have hf2 : Frame m le2 P b1 o1 b2 o2 bp op := hf1.temps (Keep.set (by decide) (Keep.refl _ _))
  refine Refine.wp_nvAdd (c := c) hA (by omega) hf2.h2
    (by simp only [Exec.evalExpr, le2]; rw [temps_gss, hc]) rfl (by omega) (by omega) ?_
  intro m' hA' hu _ hag
  refine hQ (Lib.Integers.Int64.and S xm) (by rw [bv64_and, hbv]; rfl) le2 m'
    (by simp only [le2, le1]; rw [temps_gso _ _ (by decide), temps_gss])
    (Keep.set (by decide) (Keep.set (by decide) (Keep.refl _ _))) hA' hu hag

end NautyVerified.Proofs.PermsetCore
