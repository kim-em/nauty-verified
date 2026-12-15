import NautyVerified.Proofs.Bestcell.Frame
import NautyVerified.Proofs.Alloc.Global

/-!
# `bestcell`'s clear of `workperm[0..n)` and `bucket[0..n)`

`bestcell` copies the globals into the temporaries `wp` and `b`, then zeroes four `int`s of
each array per pass by two 8-byte stores through `long *` (`zeroQuad`), and the remaining
`int`s one at a time (`zeroTail`). An 8-byte store of zero at an even element is the two
4-byte stores of zero (`store64_zero`: the encodings concatenate, and the offset `4 * c` is
8-aligned since the arrays start at offset 0 of their blocks). `wp_zeroLoop` gives the arrays
zeroed below `n`.
-/

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Proofs.Alloc (Keep)
open NautyVerified.Proofs.Updatecan (tv)

variable {xi : ExternalCalls}

/-- An 8-byte zero store at an even element `c` of an `int` array is the two 4-byte zero
stores at `c` and `c + 1`. -/
theorem store64_zero {m : mem} {b : block} {vals : Nat → val} {n c : Nat}
    (harr : ArrayAt m .Mint32 b 0 vals n) (hc : c + 1 < n) (h2 : 2 ∣ c) :
    ∃ m', Mem.store .Mint64 m b (elemOfs .Mint32 0 c) (.Vlong (Int64.repr (zOfInt 0))) = some m' ∧
      ArrayAt m' .Mint32 b 0 (upd (upd vals c (.Vint (ir 0))) (c + 1) (.Vint (ir 0))) n ∧
      Unch m m' (· = b) ∧ Keep m m' b := by
  obtain ⟨m1, hs1, harr1, -⟩ := store_array harr (by omega : c < n) (.Vint (ir 0)) rfl
  obtain ⟨m2, hs2, harr2, -⟩ := store_array harr1 hc (.Vint (ir 0)) rfl
  refine ⟨m2, ?_, harr2, (Unch.store hs1 (S := (· = b)) rfl).trans (Unch.store hs2 rfl),
    (Keep.store hs1 ?_).trans (Keep.store hs2 ?_)⟩
  · have b1 := Mem.store_storebytes _ _ _ _ _ _ hs1
    have b2 := Mem.store_storebytes _ _ _ _ _ _ hs2
    have hofs : elemOfs .Mint32 0 (c + 1) =
        ZArith.BinInt.Z.add (elemOfs .Mint32 0 c)
          (ZArith.BinInt.Z.of_nat (encode_val .Mint32 (.Vint (ir 0))).length) := by
      apply intOfZ_injective
      simp only [elemOfs, intOfZ_zOfInt, intOfZ_add, show csize .Mint32 = 4 from rfl,
        intOfZ_of_nat, show (encode_val .Mint32 (.Vint (ir 0))).length = 4 from rfl]
      omega
    rw [hofs] at b2
    have hcat := Mem.storebytes_concat _ _ _ _ _ _ _ b1 b2
    have henc : encode_val .Mint32 (.Vint (ir 0)) ++ encode_val .Mint32 (.Vint (ir 0)) =
        encode_val .Mint64 (.Vlong (Int64.repr (zOfInt 0))) := rfl
    rw [henc] at hcat
    apply Mem.storebytes_store _ _ _ _ _ _ hcat
    obtain ⟨q, rfl⟩ := h2
    refine ⟨zOfInt q, ?_⟩
    apply intOfZ_injective
    have h8 : intOfZ (align_chunk .Mint64) = 8 := rfl
    simp only [elemOfs, intOfZ_zOfInt, ZArith.BinInt.Z.mul, h8,
      show csize .Mint32 = 4 from rfl]
    omega
  · simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl]; omega
  · simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl]; omega

/-- `*(long *)(addr) = 0;` at an even element `c` of an `int` array. -/
theorem wp_lzero {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}
    {b : block} {vals : Nat → val} {n : Nat} (addr : expr) (o : ptrofs) (c : Nat)
    (harr : ArrayAt m .Mint32 b 0 vals n) (hc : c + 1 < n) (h2 : 2 ∣ c)
    (ha : Exec.evalExpr ge e le m addr = some (.Vptr b o)) (hty : typeof addr = tptr tint)
    (ho : Ptrofs.unsigned o = elemOfs .Mint32 0 c)
    (hQ : ∀ m', ArrayAt m' .Mint32 b 0 (upd (upd vals c (.Vint (ir 0))) (c + 1) (.Vint (ir 0))) n →
      Unch m m' (· = b) → Keep m m' b → Q.normal E0 e le m') :
    Wp xi ge f (lzero addr) Q e le m := by
  obtain ⟨m', hst, harr', hu, hk⟩ := store64_zero harr hc h2
  wp_step; wp_step
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, ha, hty]
  show match Mem.store .Mint64 m b (Ptrofs.unsigned o) (.Vlong (Int64.repr (zOfInt 0))) with
    | some m' => Q.normal E0 e le m' | none => False
  rw [ho, hst]
  exact hQ m' harr' hu hk

/-- The byte offset of `p + k` for an `int *` `p` at offset 0. -/
abbrev intOfs (k : Nat) : ptrofs :=
  Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (Cfrontend.Ctypes.sizeof ge.genv_cenv tint))
    (Ptrofs.of_ints (ir k)))

theorem eval_padd {e : env} {le : temp_env} {m : mem} {p : Common.AST.ident} {b : block} {k : Nat}
    (hp : PTree.get p le = some (.Vptr b Ptrofs.zero))
    (hi : PTree.get id.i le = some (.Vint (ir k))) :
    Exec.evalExpr ge e le m (padd p (tv id.i)) = some (.Vptr b (intOfs k)) := by
  simp only [Exec.evalExpr, hp, hi, typeof, cop]

theorem eval_padd2 {e : env} {le : temp_env} {m : mem} {p : Common.AST.ident} {b : block} {k : Nat}
    (hp : PTree.get p le = some (.Vptr b Ptrofs.zero))
    (hi : PTree.get id.i le = some (.Vint (ir k))) :
    Exec.evalExpr ge e le m (padd2 p) = some (.Vptr b (Ptrofs.add (intOfs k)
      (Ptrofs.mul (Ptrofs.repr (Cfrontend.Ctypes.sizeof ge.genv_cenv tint)) (Ptrofs.of_ints (ir 2))))) := by
  simp only [Exec.evalExpr, hp, hi, typeof, cop]

theorem intOfs_unsigned {k : Nat} (hk : k < 2147483648) :
    Ptrofs.unsigned (intOfs k) = elemOfs .Mint32 0 k :=
  Alloc.addr_int k hk

theorem intOfs2_unsigned {k : Nat} (hk : k + 2 < 2147483648) :
    Ptrofs.unsigned (Ptrofs.add (intOfs k)
      (Ptrofs.mul (Ptrofs.repr (Cfrontend.Ctypes.sizeof ge.genv_cenv tint)) (Ptrofs.of_ints (ir 2)))) =
      elemOfs .Mint32 0 (k + 2) := by
  have h0 : intOfZ (Ptrofs.unsigned (intOfs k)) = 4 * k := by
    rw [intOfs_unsigned (by omega)]
    simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl]; omega
  have h := addr_elem (intOfs k) (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) .Mint32 rfl h0
    (i := 2) (by omega) (by simp only [show csize .Mint32 = 4 from rfl]; omega)
  rw [show (((2 : Nat) : Int)) = 2 from rfl] at h
  rw [h]
  simp only [elemOfs, show csize .Mint32 = 4 from rfl]
  congr 1; push_cast; omega


/-- During the clear: `workperm` (block `bP`, `NP` ints) and `bucket` (`bB`, `NB` ints) hold
`int`s, zero below `k`, and only those blocks changed since `m0`. -/
abbrev ZInv (m0 : mem) (bP bB : block) (NP NB k : Nat) (m : mem) : Prop :=
  ∃ wv bv, ArrayAt m .Mint32 bP 0 wv NP ∧ (∀ i < k, wv i = .Vint (ir 0)) ∧
    (∀ i, ∃ x, wv i = .Vint x) ∧
    ArrayAt m .Mint32 bB 0 bv NB ∧ (∀ i < k, bv i = .Vint (ir 0)) ∧
    (∀ i, ∃ x, bv i = .Vint x) ∧
    Unch m0 m (fun z => z = bP ∨ z = bB) ∧ Keep m0 m bP ∧ Keep m0 m bB

theorem upd_zero_lt {vals : Nat → val} {c k : Nat} (hz : ∀ i < k, vals i = .Vint (ir 0))
    (hc : c ≤ k) : ∀ i < max k (c + 1), upd vals c (.Vint (ir 0)) i = .Vint (ir 0) := by
  intro i hi
  simp only [upd]
  split
  · rfl
  · exact hz i (by omega)

theorem upd_ints {vals : Nat → val} {c : Nat} {x : Lib.Integers.int}
    (h : ∀ i, ∃ y, vals i = .Vint y) : ∀ i, ∃ y, upd vals c (.Vint x) i = .Vint y := by
  intro i
  simp only [upd]
  split
  · exact ⟨_, rfl⟩
  · exact h i

/-- The body of `zeroQuad`'s loop. -/
abbrev quadBody : statement :=
  .Ssequence (lzero (padd id.zwp (tv id.i)))
    (.Ssequence (lzero (padd2 id.zwp))
      (.Ssequence (lzero (padd id.zb (tv id.i))) (lzero (padd2 id.zb))))

theorem wp_quadBody {f : function} {Q : Post} {le : temp_env} {m0 m : mem}
    {bP bB : block} {NP NB n k : Nat}
    (hpw : PTree.get id.zwp le = some (.Vptr bP Ptrofs.zero))
    (hpb : PTree.get id.zb le = some (.Vptr bB Ptrofs.zero))
    (hi : PTree.get id.i le = some (.Vint (ir k)))
    (h4 : 4 ∣ k) (hkn : k + 4 ≤ n) (hNP : n ≤ NP) (hNB : n ≤ NB) (hPlt : NP < 2147483648)
    (hPB : bP ≠ bB) (hZ : ZInv m0 bP bB NP NB k m)
    (hQ : ∀ m', ZInv m0 bP bB NP NB (k + 4) m' → Q.normal E0 empty_env le m') :
    Wp xi ge f quadBody Q empty_env le m := by
  obtain ⟨wv, bv, hw, hwz, hwi, hb, hbz, hbi, hu, kP, kB⟩ := hZ
  have h2 : 2 ∣ k := Nat.dvd_trans ⟨2, rfl⟩ h4
  have h2' : 2 ∣ k + 2 := Nat.dvd_add h2 ⟨1, rfl⟩
  wp_step
  refine wp_lzero _ _ k hw (by omega) h2 (eval_padd hpw hi) rfl (intOfs_unsigned (by omega)) ?_
  intro m1 hw1 hu1 k1
  simp only [E0_append]
  wp_step
  refine wp_lzero _ _ (k + 2) hw1 (by omega) h2' (eval_padd2 hpw hi) rfl
    (intOfs2_unsigned (by omega)) ?_
  intro m2 hw2 hu2 k2
  simp only [E0_append]
  have hu12 : Unch m m2 (· = bP) := hu1.trans hu2
  wp_step
  refine wp_lzero _ _ k (hb.unch hu12 hPB.symm) (by omega) h2 (eval_padd hpb hi) rfl
    (intOfs_unsigned (by omega)) ?_
  intro m3 hb3 hu3 k3
  simp only [E0_append]
  refine wp_lzero _ _ (k + 2) hb3 (by omega) h2' (eval_padd2 hpb hi) rfl
    (intOfs2_unsigned (by omega)) ?_
  intro m4 hb4 hu4 k4
  have hu34 : Unch m2 m4 (· = bB) := hu3.trans hu4
  refine hQ m4 ⟨_, _, hw2.unch hu34 hPB, ?_, ?_, hb4, ?_, ?_,
    (hu.trans (hu12.mono fun _ h => .inl h)).trans (hu34.mono fun _ h => .inr h),
    (kP.trans (k1.trans k2)).trans (Keep.unch hu34 hPB),
    (kB.trans (Keep.unch hu12 hPB.symm)).trans (k3.trans k4)⟩
  · intro i hi'
    simp only [upd]
    split; · rfl
    split; · rfl
    split; · rfl
    split; · rfl
    exact hwz i (by omega)
  · exact upd_ints (upd_ints (upd_ints (upd_ints hwi)))
  · intro i hi'
    simp only [upd]
    split; · rfl
    split; · rfl
    split; · rfl
    split; · rfl
    exact hbz i (by omega)
  · exact upd_ints (upd_ints (upd_ints (upd_ints hbi)))


/-- `zeroQuad`: on exit `i = k` with `n ≤ k + 3`, the arrays zero below `k`. -/
theorem wp_zeroQuad {f : function} {Q : Post} {le : temp_env} {m : mem}
    {bP bB : block} {NP NB n : Nat}
    (hn : PTree.get id.n le = some (.Vint (ir n)))
    (hpw : PTree.get id.zwp le = some (.Vptr bP Ptrofs.zero))
    (hpb : PTree.get id.zb le = some (.Vptr bB Ptrofs.zero))
    (hNP : n ≤ NP) (hNB : n ≤ NB) (hPlt : NP < 2147483648) (hPB : bP ≠ bB)
    (hZ : ZInv m bP bB NP NB 0 m)
    (hQ : ∀ k le' m', k ≤ n → n ≤ k + 3 → PTree.get id.i le' = some (.Vint (ir k)) →
      (∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le) → ZInv m bP bB NP NB k m' →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f zeroQuad Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k, v = n - k ∧ k ≤ n ∧ 4 ∣ k ∧ PTree.get id.i le' = some (.Vint (ir k)) ∧
    (∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le) ∧ ZInv m bP bB NP NB k m'
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k, v = n - k ∧ k + 4 ≤ n ∧ 4 ∣ k ∧
    PTree.get id.i le' = some (.Vint (ir k)) ∧
    (∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le) ∧ ZInv m bP bB NP NB (k + 4) m'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := n)
    ⟨rfl, rfl, 0, rfl, Nat.zero_le _, Nat.dvd_zero _, temps_gss _ _ _,
      fun x hx => temps_gso _ _ hx, hZ⟩
  · rintro v t e' le' m' ⟨rfl, rfl, k, rfl, hk, h4, hi, ho, hZ'⟩
    have hn' : PTree.get id.n le' = some (.Vint (ir n)) := by rw [ho _ (by decide)]; exact hn
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hi, hn', typeof, cop, ir_sub,
      ir_lt (a := (k : Int)) (b := (n : Int) - 3) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hlt : (k : Int) < (n : Int) - 3
    · rw [ite_eq_left (by simpa using hlt)]
      apply wp_skip
      simp only [E0_append]
      exact wp_quadBody (by rw [ho _ (by decide)]; exact hpw) (by rw [ho _ (by decide)]; exact hpb)
        hi h4 (by omega) hNP hNB hPlt hPB hZ' fun m'' hZ'' =>
          ⟨by simp, rfl, k, rfl, by omega, h4, hi, ho, hZ''⟩
    · rw [ite_eq_right (by simpa using hlt)]
      apply wp_break
      exact hQ k le' m' hk (by omega) hi ho hZ'
  · rintro v t e' le' m' ⟨rfl, rfl, k, rfl, hk, h4, hi, ho, hZ'⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hi, typeof, cop, ir_add]
    refine ⟨n - (k + 4), by omega, by simp, rfl, k + 4, rfl, by omega,
      Nat.dvd_add h4 (Nat.dvd_refl 4), ?_, fun x hx => by rw [temps_gso _ _ hx, ho x hx], hZ'⟩
    rw [temps_gss]; push_cast; rfl

/-- `zeroTail`: from `i = k0` to `n`, the arrays zero below `n`. -/
theorem wp_zeroTail {f : function} {Q : Post} {le : temp_env} {m0 m : mem}
    {bP bB : block} {NP NB n k0 : Nat}
    (hn : PTree.get id.n le = some (.Vint (ir n)))
    (hpw : PTree.get id.zwp le = some (.Vptr bP Ptrofs.zero))
    (hpb : PTree.get id.zb le = some (.Vptr bB Ptrofs.zero))
    (hi0 : PTree.get id.i le = some (.Vint (ir k0))) (hk0 : k0 ≤ n)
    (hNP : n ≤ NP) (hNB : n ≤ NB) (hPlt : NP < 2147483648) (hBlt : NB < 2147483648)
    (hPB : bP ≠ bB) (hZ : ZInv m0 bP bB NP NB k0 m)
    (hQ : ∀ le' m', (∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le) →
      ZInv m0 bP bB NP NB n m' → Q.normal E0 empty_env le' m') :
    Wp xi ge f zeroTail Q empty_env le m := by
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k, v = n - k ∧ k ≤ n ∧ PTree.get id.i le' = some (.Vint (ir k)) ∧
    (∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le) ∧ ZInv m0 bP bB NP NB k m'
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k, v = n - k ∧ k < n ∧ PTree.get id.i le' = some (.Vint (ir k)) ∧
    (∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le) ∧ ZInv m0 bP bB NP NB (k + 1) m'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := n - k0)
    ⟨rfl, rfl, k0, rfl, hk0, hi0, fun _ _ => rfl, hZ⟩
  · rintro v t e' le' m' ⟨rfl, rfl, k, rfl, hk, hi, ho, hZ'⟩
    have hn' : PTree.get id.n le' = some (.Vint (ir n)) := by rw [ho _ (by decide)]; exact hn
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hi, hn', typeof, cop,
      ir_lt (a := (k : Int)) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hlt : k < n
    · rw [ite_eq_left (by simpa using hlt)]
      apply wp_skip
      simp only [E0_append]
      obtain ⟨wv, bv, hw, hwz, hwi, hb, hbz, hbi, hu, kP, kB⟩ := hZ'
      wp_step; wp_step; wp_step
      refine wp_tstore (p := id.zwp) (by rw [ho _ (by decide)]; exact hpw) hw hPlt (tv id.i) k (by omega) hi rfl
        (ci 0 tint) 0 rfl rfl ?_
      intro m1 hw1 hu1 k1
      wp_step; wp_step
      refine wp_tstore (p := id.zb) (by rw [ho _ (by decide)]; exact hpb) (hb.unch hu1 hPB.symm) hBlt (tv id.i)
        k (by omega) hi rfl (ci 0 tint) 0 rfl rfl ?_
      intro m2 hb2 hu2 k2
      refine ⟨by simp, rfl, k, rfl, hlt, hi, ho, _, _, hw1.unch hu2 hPB,
        fun i hi' => upd_zero_lt hwz (Nat.le_refl _) i (by omega), upd_ints hwi, hb2,
        fun i hi' => upd_zero_lt hbz (Nat.le_refl _) i (by omega), upd_ints hbi,
        (hu.trans (hu1.mono fun _ h => .inl h)).trans (hu2.mono fun _ h => .inr h),
        (kP.trans k1).trans (Keep.unch hu2 hPB), (kB.trans (Keep.unch hu1 hPB.symm)).trans k2⟩
    · rw [ite_eq_right (by simpa using hlt)]
      apply wp_break
      exact hQ le' m' ho (by rw [show n = k by omega]; exact hZ')
  · rintro v t e' le' m' ⟨rfl, rfl, k, rfl, hk, hi, ho, hZ'⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hi, typeof, cop, ir_add]
    refine ⟨n - (k + 1), by omega, by simp, rfl, k + 1, rfl, by omega, ?_,
      fun x hx => by rw [temps_gso _ _ hx, ho x hx], hZ'⟩
    rw [temps_gss]; push_cast; rfl


/-- The value of an `int *` global. -/
theorem eval_gptr {e : env} {le : temp_env} {m : mem} {g : Common.AST.ident} {bg b : block}
    (hge : PTree.get g e = none) (hg : Genv.find_symbol ge.genv_genv g = some bg)
    (hp : Mem.load .Mint64 m bg (zOfInt 0) = some (.Vptr b Ptrofs.zero)) :
    Exec.evalExpr ge e le m (.Evar g (tptr tint)) = some (.Vptr b Ptrofs.zero) := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, hge, hg]
  simp only [Exec.derefLoc, Cfrontend.Ctypes.access_mode, Mem.loadv, Alloc.Mptr_eq,
    show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hp]

/-- `wp = workperm; b = bucket;`, `zeroQuad`, `zeroTail`: `workperm[0..n)` and
`bucket[0..n)` zeroed, then `rest`. -/
theorem wp_zeroLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {n : Nat}
    {rest : statement} {bP bB : block} {wv bv : Nat → val} {NP NB : Nat}
    (hn : PTree.get id.n le = some (.Vint (ir n))) (hNP : n ≤ NP) (hNB : n ≤ NB)
    (hPlt : NP < 2147483648) (hBlt : NB < 2147483648)
    (hpP : Mem.load .Mint64 m WP (zOfInt 0) = some (.Vptr bP Ptrofs.zero))
    (hpB : Mem.load .Mint64 m BK (zOfInt 0) = some (.Vptr bB Ptrofs.zero))
    (hw : ArrayAt m .Mint32 bP 0 wv NP) (hb : ArrayAt m .Mint32 bB 0 bv NB)
    (hwi : ∀ i, ∃ x, wv i = .Vint x) (hbi : ∀ i, ∃ x, bv i = .Vint x) (hPB : bP ≠ bB)
    (hQ : ∀ le' m' wv' bv', ArrayAt m' .Mint32 bP 0 wv' NP → (∀ i < n, wv' i = .Vint (ir 0)) →
      (∀ i, ∃ x, wv' i = .Vint x) →
      ArrayAt m' .Mint32 bB 0 bv' NB → (∀ i < n, bv' i = .Vint (ir 0)) →
      (∀ i, ∃ x, bv' i = .Vint x) →
      Unch m m' (fun z => z = bP ∨ z = bB) → Keep m m' bP → Keep m m' bB →
      (∀ x, x ≠ id.i → x ≠ id.zwp → x ≠ id.zb → PTree.get x le' = PTree.get x le) →
      Wp xi ge f rest Q empty_env le' m') :
    Wp xi ge f (zeroLoop rest) Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_gptr rfl find_naugraphWorkperm hpP]
  simp only [E0_append]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_gptr rfl find_naugraphBucket hpB]
  simp only [E0_append]
  let le1 := PTree.set id.zb (.Vptr bB Ptrofs.zero) (PTree.set id.zwp (.Vptr bP Ptrofs.zero) le)
  have h1 : ∀ x, x ≠ id.zwp → x ≠ id.zb → PTree.get x le1 = PTree.get x le := fun x h1 h2 => by
    simp only [le1]; rw [temps_gso _ _ h2, temps_gso _ _ h1]
  have hpw1 : PTree.get id.zwp le1 = some (.Vptr bP Ptrofs.zero) := by
    simp only [le1]; rw [temps_gso _ _ (by decide), temps_gss]
  have hpb1 : PTree.get id.zb le1 = some (.Vptr bB Ptrofs.zero) := by
    simp only [le1]; rw [temps_gss]
  have hn1 : PTree.get id.n le1 = some (.Vint (ir n)) := by
    rw [h1 _ (by decide) (by decide)]; exact hn
  wp_step
  refine wp_zeroQuad hn1 hpw1 hpb1 hNP hNB hPlt hPB
    ⟨wv, bv, hw, fun i hi => absurd hi (by omega), hwi, hb, fun i hi => absurd hi (by omega), hbi,
      Unch.refl _ _, Keep.refl _ _, Keep.refl _ _⟩ ?_
  intro k le2 m2 hk hk3 hi2 ho2 hZ2
  simp only [E0_append]
  wp_step
  refine wp_zeroTail (le := le2) (by rw [ho2 _ (by decide)]; exact hn1)
    (by rw [ho2 _ (by decide)]; exact hpw1) (by rw [ho2 _ (by decide)]; exact hpb1) hi2 hk
    hNP hNB hPlt hBlt hPB hZ2 ?_
  intro le3 m3 ho3 hZ3
  simp only [E0_append]
  obtain ⟨wv', bv', hw3, hwz3, hwi3, hb3, hbz3, hbi3, hu3, kP3, kB3⟩ := hZ3
  exact hQ le3 m3 wv' bv' hw3 hwz3 hwi3 hb3 hbz3 hbi3 hu3 kP3 kB3 fun x hx hx1 hx2 => by
    rw [ho3 x hx, ho2 x hx, h1 x hx1 hx2]

end NautyVerified.Proofs.Bestcell
