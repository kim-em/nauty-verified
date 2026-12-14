import Track4.Sp.Fn.Search.Firstpath.Entry

/-!
# `firstpathnode0`: the stack below the frame at a call

A call made after `k` bytes of pushes below the body's `rsp` `a` stores its return address at
`a - (k + 8)`; its callee reserves `d` bytes below that. `body_call` cuts the stack outside the
frame (`Outer`) into the callee's view: the return-address slot, the reservation, the `k`
pushed bytes, the frame, and `Low E k d` (the rest of the caller's reservation and its return
address). It is an equation, so the same lemma restores `Body` after the return.

* `owned_pull`: an owned block as some bytes.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse

theorem owned_pull {k : Nat} {a : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Owned k a ⋆ F) : ∃ bs : List UInt8, bs.length = k ∧ m =⋆ Eq (bs.At a) ⋆ F := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hl, rfl⟩, h2⟩ := h
  exact ⟨bs, hl, _, _, hu, hd, rfl, h2⟩

/-- The caller's stack outside the frame and the call area. -/
def Low (E : Env) (k d : Nat) : Mem 64 → Prop :=
  Owned (E.D - 144 - k - d) (E.r - BitVec.ofNat 64 E.D) ⋆ RetCell E.ra E.r

theorem owned_cut' (i j : Nat) {n : Nat} (a b : BitVec 64) (hn : i + j = n)
    (hb : b = a + BitVec.ofNat 64 i) (h : n ≤ 2 ^ 64) : Owned n a = Owned i a ⋆ Owned j b := by
  subst hn hb; exact Owned.split i j a h

theorem addr_sub_add (r : BitVec 64) (x y z : Nat) (h : x + y = z) :
    r - BitVec.ofNat 64 z + BitVec.ofNat 64 x = r - BitVec.ofNat 64 y := by
  subst h; rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 x = X; generalize BitVec.ofNat 64 y = Y; bv_omega

theorem addr_sub_sub (r : BitVec 64) (u w : Nat) :
    r - BitVec.ofNat 64 u - BitVec.ofNat 64 w = r - BitVec.ofNat 64 (u + w) := by
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 u = U; generalize BitVec.ofNat 64 w = W; bv_omega

theorem a_sub (E : Env) (w : Nat) : E.a - BitVec.ofNat 64 w = E.r - BitVec.ofNat 64 (136 + w) :=
  addr_sub_sub E.r 136 w

theorem outer_cut (E : Env) (k d : Nat) (h : 144 + k + d ≤ E.D) (hD : E.D < 2 ^ 64) :
    Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) =
      Owned (E.D - 144 - k - d) (E.r - BitVec.ofNat 64 E.D) ⋆
        (Owned d (E.a - BitVec.ofNat 64 (k + 8 + d)) ⋆
          (Owned 8 (E.a - BitVec.ofNat 64 (k + 8)) ⋆ Owned k (E.a - BitVec.ofNat 64 k))) := by
  have e1 : Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) =
      Owned (E.D - 144 - k - d) (E.r - BitVec.ofNat 64 E.D) ⋆
        Owned (d + 8 + k) (E.a - BitVec.ofNat 64 (k + 8 + d)) :=
    owned_cut' _ _ _ _ (by omega)
      (by rw [a_sub, addr_sub_add E.r (E.D - 144 - k - d) (136 + (k + 8 + d)) E.D (by omega)])
      (by omega)
  have e2 : Owned (d + 8 + k) (E.a - BitVec.ofNat 64 (k + 8 + d)) =
      Owned d (E.a - BitVec.ofNat 64 (k + 8 + d)) ⋆ Owned (8 + k) (E.a - BitVec.ofNat 64 (k + 8)) :=
    owned_cut' _ _ _ _ (by omega)
      (by rw [a_sub, a_sub, addr_sub_add E.r d (136 + (k + 8)) (136 + (k + 8 + d)) (by omega)])
      (by omega)
  have e3 : Owned (8 + k) (E.a - BitVec.ofNat 64 (k + 8)) =
      Owned 8 (E.a - BitVec.ofNat 64 (k + 8)) ⋆ Owned k (E.a - BitVec.ofNat 64 k) :=
    owned_cut' _ _ _ _ rfl
      (by rw [a_sub, a_sub, addr_sub_add E.r 8 (136 + k) (136 + (k + 8)) (by omega)])
      (by omega)
  rw [e1, e2, e3]

theorem low_reserve (E : Env) (k d : Nat) (h : 144 + k + d ≤ E.D) (hD : E.D < 2 ^ 64) :
    Reserve d (E.a - BitVec.ofNat 64 (k + 8)) = Owned d (E.a - BitVec.ofNat 64 (k + 8 + d)) := by
  rw [Reserve, a_sub, a_sub, addr_sub_sub, Nat.add_assoc]

/-- **The callee's view of the body's stack.** -/
theorem body_call (E : Env) (k d : Nat) (h : 144 + k + d ≤ E.D) (hD : E.D < 2 ^ 64)
    (b : FP → Int) (X : Mem 64 → Prop) :
    ((frameR E.a).At b ⋆ (Outer E ⋆ X)) =
      (Owned 8 (E.a - BitVec.ofNat 64 (k + 8)) ⋆ (Reserve d (E.a - BitVec.ofNat 64 (k + 8)) ⋆
        (Owned k (E.a - BitVec.ofNat 64 k) ⋆ ((frameR E.a).At b ⋆ (Low E k d ⋆ X))))) := by
  rw [Outer, outer_cut E k d h hD, low_reserve E k d h hD, Low]
  ac_rfl

end Track4.Sp.Search.Firstpath
