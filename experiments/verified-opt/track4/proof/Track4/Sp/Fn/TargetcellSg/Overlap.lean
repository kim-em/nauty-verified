import Track4.Sp.Fn.TargetcellSg.ScanSetup

/-!
# `targetcell_sg`: the memsets' overlap test (chunk 52 indices 152–162)

gcc's loop distribution turned `bestcell_sg`'s zeroing of `COUNT` (`work4`) and `HITS` (`work3`)
into two `memset`s guarded by an overlap test (`jb L409a58`, index 162, to a scalar loop). Two
separated blocks of at least `k` bytes, below `2^47`, do not overlap in their first `k` bytes:
`blocks_apart`. This discharges the scalar loop at `0x409a58` (indices 323–332).
-/

open Kraken.X64 Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.TargetcellSg

open Track4.NautyState (sep_disjoint)

/-- Two separated byte blocks' first `k` bytes are apart (no wrap below `2^47`). -/
theorem blocks_apart {bs cs : List UInt8} {a c : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ Eq (cs.At c) ⋆ R) (k : Nat) (hk0 : 0 < k) (hkb : k ≤ bs.length)
    (hkc : k ≤ cs.length) (ha : a.toNat + bs.length ≤ 2 ^ 47)
    (hc : c.toNat + cs.length ≤ 2 ^ 47) :
    a.toNat + k ≤ c.toNat ∨ c.toNat + k ≤ a.toNat := by
  by_cases h1 : a.toNat + k ≤ c.toNat
  · exact .inl h1
  by_cases h2 : c.toNat + k ≤ a.toNat
  · exact .inr h2
  exfalso
  rcases Nat.le_total a.toNat c.toNat with hac | hca
  · have := sep_disjoint (i := c.toNat - a.toNat) (j := 0) h (by omega) (by omega)
    apply this
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have := sep_disjoint (i := 0) (j := a.toNat - c.toNat) h (by omega) (by omega)
    apply this
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The same for two `Owned` blocks. -/
theorem owned_apart {p q : Nat} {a c : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Owned p a ⋆ Owned q c ⋆ R) (k : Nat) (hk0 : 0 < k) (hkb : k ≤ p) (hkc : k ≤ q)
    (ha : a.toNat + p ≤ 2 ^ 47) (hc : c.toNat + q ≤ 2 ^ 47) :
    a.toNat + k ≤ c.toNat ∨ c.toNat + k ≤ a.toNat := by
  obtain ⟨m1, m2, hu, hd, ⟨x, y, hu', hd', ⟨bs, hbl, hb⟩, ⟨cs, hcl, hc'⟩⟩, hr⟩ := h
  subst hb hc'
  exact blocks_apart ⟨m1, m2, hu, hd, ⟨_, _, hu', hd', rfl, rfl⟩, hr⟩ k hk0 (hbl ▸ hkb)
    (hcl ▸ hkc) (hbl ▸ ha) (hcl ▸ hc)

theorem sep_r {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) : ∃ m', B m' := by
  obtain ⟨_, m2, _, _, _, hB⟩ := h; exact ⟨m2, hB⟩

/-- **The overlap test's guard**: `HITS` (`work3`) and `COUNT` (`work4`), both of at least `n`
entries, are apart in their first `k ≤ n` entries; so `jb L409a58` (index 162) is not taken and
the scalar zeroing loop at `0x409a58` (indices 323–332) is not reached. -/
theorem w34_apart {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : Track4.SparseDispatch.SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {F : Mem 64 → Prop} {b : Track4.SparseDispatch.NausparseF → Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SnOpen b) F))
    (h3 : (n : Int) ≤ b .work3Sz) (h4 : (n : Int) ≤ b .work4Sz) (k : Nat) (hk0 : 0 < k)
    (hk : k ≤ n) :
    (BitVec.ofInt 64 (b .work3)).toNat + 4 * k ≤ (BitVec.ofInt 64 (b .work4)).toNat ∨
      (BitVec.ofInt 64 (b .work4)).toNat + 4 * k ≤ (BitVec.ofInt 64 (b .work3)).toNat := by
  rw [TFr.pull (xargs_pullS ..)] at h
  obtain ⟨m1, -, -, -, hS, -⟩ := h
  unfold SnOpen at hS
  obtain ⟨_, hS⟩ := sep_r hS
  obtain ⟨_, hS⟩ := sep_r hS
  obtain ⟨_, hS⟩ := sep_r hS
  obtain ⟨_, hS⟩ := sep_r hS
  obtain ⟨_, hS⟩ := sep_r hS
  obtain ⟨x, y, hu, hd, ⟨T, -, hc0, hb3, hcells⟩, ⟨-, hc4, hb4, hown⟩⟩ := hS
  have hn3 : (b .work3Sz).toNat ≠ 0 := by omega
  have hn4 : (b .work4Sz).toNat ≠ 0 := by omega
  obtain ⟨hp3, hp3'⟩ := hb3.resolve_left hn3
  obtain ⟨hp4, hp4'⟩ := hb4.resolve_left hn4
  have hown3 := Track4.CellsAt.owned 4 _ T _ x (by omega) hcells
  have e3 : (BitVec.ofInt 64 (b .work3)).toNat = (b .work3).toNat := by
    rw [← Int.toNat_of_nonneg hp3, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Int.toNat_natCast,
      Nat.mod_eq_of_lt (by omega)]
  have e4 : (BitVec.ofInt 64 (b .work4)).toNat = (b .work4).toNat := by
    rw [← Int.toNat_of_nonneg hp4, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Int.toNat_natCast,
      Nat.mod_eq_of_lt (by omega)]
  have hm : (Owned (4 * (b .work3Sz).toNat) (BitVec.ofInt 64 (b .work3)) ⋆
      Owned (4 * (b .work4Sz).toNat) (BitVec.ofInt 64 (b .work4)) ⋆ emp) (x ∪ y) := by
    rw [sep_emp]; exact ⟨x, y, rfl, hd, hown3, hown⟩
  exact owned_apart hm (4 * k) (by omega) (by omega) (by omega) (by rw [e3]; omega)
    (by rw [e4]; omega)

end Track4.Sp.Fn.TargetcellSg
