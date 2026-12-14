import NautyVerified.Proofs.Refine.Zero
import NautyVerified.Proofs.Refine.NontrivialN
import NautyVerified.Proofs.Refine.ActiveCopy
import NautyVerified.Proofs.Set.Global
import NautyVerified.Proofs.Bestcell.Agree
import NautyVerified.Proofs.RefineCore.C.Plain
import NautyVerified.Proofs.Refine.LinkLoop
import NautyVerified.Proofs.Refine.Posp

/-!
# Byte-level frames for `refine_core`'s own stores

`refine_core`'s certificate (`Footprint.sem_of_agrees`) needs `Footprint.Agrees m₀ locs m` from
the entry memory: outside its eleven regions every byte (not only every load) is the entry's.
The lemmas here are the store loops of the body with that frame threaded through:
`AgreesB m₀ ls m` before, `AgreesB m₀ ls m'` after, for any `ls` that covers the bytes each
loop stores (`Covers ls b lo hi`). They are copies of the load-level lemmas
(`wp_gstore`, `wp_zeroThen`, `wp_emptySetG`, `wp_addElementG`, `wp_fillWS`) with the frame
added, and the combined self-copy loop of `active` and `workset` (`wp_copyLoopCA`).
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source NautyVerified.Proofs NautyVerified.Proofs.Alloc
open NautyVerified.Hybrid.Footprint (AgreesB InWritten PlainV)

set_option linter.unusedSimpArgs false

/-- The written regions `ls` cover the bytes `[lo, hi)` of block `b`. -/
def Covers (ls : List Hybrid.Footprint.Loc) (b : block) (lo hi : Int) : Prop :=
  ∀ z : Z, lo ≤ intOfZ z → intOfZ z < hi → InWritten ls b z

theorem Covers.mono {ls : List Hybrid.Footprint.Loc} {b : block} {lo hi lo' hi' : Int}
    (h : Covers ls b lo hi) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : Covers ls b lo' hi' :=
  fun z a c => h z (by omega) (by omega)

/-- A written region covers its bytes. -/
theorem covers_mem {ls : List Hybrid.Footprint.Loc} {b : block} {ofs : ptrofs} {len : Nat}
    {w : Bool} (hl : (⟨b, ofs, len, true, w⟩ : Hybrid.Footprint.Loc) ∈ ls) :
    Covers ls b (intOfZ (Ptrofs.unsigned ofs)) (intOfZ (Ptrofs.unsigned ofs) + len) :=
  fun _ h1 h2 => ⟨_, hl, rfl, rfl, h1, h2⟩

/-- A singleton region inside covered bytes. -/
theorem Covers.single {ls : List Hybrid.Footprint.Loc} {b : block} {ofs : ptrofs} {len : Nat}
    {w : Bool} (h : Covers ls b (intOfZ (Ptrofs.unsigned ofs)) (intOfZ (Ptrofs.unsigned ofs) + len)) :
    ∀ b' z, InWritten [⟨b, ofs, len, true, w⟩] b' z → InWritten ls b' z := by
  rintro b' z ⟨l, hm, -, rfl, hlo, hhi⟩
  rw [List.mem_singleton] at hm
  subst hm
  exact h z hlo hhi

/-- A store of a plain value into element `i` of an array whose bytes `ls` covers. -/
theorem agreesB_storeCov {m₀ m m' : mem} {ls : List Hybrid.Footprint.Loc} {chunk : memory_chunk}
    {b : block} {base : Int} {vals : Nat → val} {n i : Nat} {v : val}
    (h : AgreesB m₀ ls m) (harr : ArrayAt m chunk b base vals n) (hi : i < n)
    (hst : Mem.store chunk m b (elemOfs chunk base i) v = some m') (hv : PlainV chunk v)
    (hc : Covers ls b base (base + csize chunk * n)) : AgreesB m₀ ls m' := by
  have hcs : csize chunk = (size_chunk_nat chunk : Int) := by cases chunk <;> rfl
  have hcn : csize chunk * ((i : Int) + 1) ≤ csize chunk * n :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by have := csize_pos chunk; omega)
  have hci : 0 ≤ csize chunk * (i : Int) :=
    Int.mul_nonneg (by have := csize_pos chunk; omega) (by omega)
  refine ⟨h.1.store hst fun z h1 h2 => hc z ?_ ?_, h.2.trans (Hybrid.Footprint.byteW_store hst hv)⟩
  · simp only [elemOfs, intOfZ_zOfInt] at h1; omega
  · simp only [elemOfs, intOfZ_zOfInt] at h2
    rw [Int.mul_add, Int.mul_one] at hcn
    omega

variable {xi : ExternalCalls}

/-- `wp_gstore` with the byte-level frame. -/
theorem wp_gstoreA {f : function} {Q : Post} {e : env} {le : temp_env} {m m₀ : mem}
    {ls : List Hybrid.Footprint.Loc}
    {g : Common.AST.ident} {bg b : block} {vals : Nat → val} {n : Nat}
    (hge : PTree.get g e = none) (hg : Genv.find_symbol ge.genv_genv g = some bg)
    (hp : Mem.load .Mint64 m bg (zOfInt 0) = some (.Vptr b Ptrofs.zero))
    (harr : ArrayAt m .Mint32 b 0 vals n) (hn : n < 2147483648)
    (a : expr) (c : Nat) (hc : c < n)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (x : Int) (hrhs : Exec.evalExpr ge e le m rhs = some (.Vint (ir x)))
    (hrty : typeof rhs = tint) (hag : AgreesB m₀ ls m) (hcv : Covers ls b 0 (4 * n))
    (hQ : ∀ m', ArrayAt m' .Mint32 b 0 (upd vals c (.Vint (ir x))) n → Unch m m' (· = b) →
      Keep m m' b → AgreesB m₀ ls m' → Q.normal E0 e le m') :
    Wp xi ge f (.Sassign (gat g a) rhs) Q e le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vint (ir x)) rfl
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, Exec.lvalOfVar, hge, hg, ha, hty, hrhs, hrty]
  simp only [typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode, Mem.loadv, Mptr_eq,
    show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hp, Exec.assignLoc, Mem.storev]
  show match Mem.store .Mint32 m b (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 e le m' | none => False
  rw [addr_int c (by omega), hst]
  exact hQ m' harr' (Unch.store hst rfl) (Keep.store hst (by
    simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl]; omega))
    (agreesB_storeCov hag harr hc hst (Hybrid.Footprint.plainV_int _)
      (hcv.mono (by omega) (by rw [show csize .Mint32 = 4 from rfl]; omega)))

/-- `wp_storeV` with the byte-level frame. -/
theorem wp_storeVF {f : function} {Q : Post} {e : env} {le : temp_env} {m m₀ : mem} {bo : block}
    {ls : List Hybrid.Footprint.Loc}
    {ofs : ptrofs} {vals : Nat → val} {n : Nat}
    (harr : ArrayAt m .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) vals n)
    (hn : n < 2147483648) (p : Common.AST.ident) (hp : PTree.get p le = some (.Vptr bo ofs))
    (a : expr) (c : Nat) (hc : c < n)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (x : Int) (hrhs : Exec.evalExpr ge e le m rhs = some (.Vint (ir x)))
    (hrty : typeof rhs = tint) (hag : AgreesB m₀ ls m)
    (hcv : Covers ls bo (intOfZ (Ptrofs.unsigned ofs)) (intOfZ (Ptrofs.unsigned ofs) + 4 * n))
    (hQ : ∀ m', ArrayAt m' .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) (upd vals c (.Vint (ir x))) n →
      Unch m m' (· = bo) → Alloc.KeepA m m' → AgreesB m₀ ls m' → Q.normal E0 e le m') :
    Wp xi ge f (.Sassign (.Ederef (.Ebinop .Oadd (.Etempvar p (tptr tint)) a (tptr tint)) tint) rhs)
      Q e le m :=
  wp_storeVA harr hn p hp a c hc ha hty rhs x hrhs hrty fun m' h1 h2 h3 h4 =>
    hQ m' h1 h2 h3 (hag.then h4 (Covers.single (by simpa using hcv)))

/-- `wp_zeroThen` with the byte-level frame. -/
theorem wp_zeroThenA {f : function} {Q : Post} {le : temp_env} {m m₀ : mem} {rest : statement}
    {ls : List Hybrid.Footprint.Loc}
    {n : Nat} {bc bW bB : block} {cofs : ptrofs} {vc vw vb : Nat → val}
    (hnl : 2 * n + 2 < 2147483648)
    (hcp : PTree.get dense.id.count le = some (.Vptr bc cofs))
    (hn : PTree.get dense.id.n le = some (.Vint (ir n)))
    (hc : ArrayAt m .Mint32 bc (intOfZ (Ptrofs.unsigned cofs)) vc n)
    (hW : ArrayAt m .Mint32 bW 0 vw n)
    (hWp : Mem.load .Mint64 m Block.naugraphWorkperm (zOfInt 0) = some (.Vptr bW Ptrofs.zero))
    (hB : ArrayAt m .Mint32 bB 0 vb (2 * n + 2))
    (hBp : Mem.load .Mint64 m Block.naugraphBucket (zOfInt 0) = some (.Vptr bB Ptrofs.zero))
    (dcW : bc ≠ bW) (dcB : bc ≠ bB) (dWB : bW ≠ bB)
    (dPc : Block.naugraphWorkperm ≠ bc) (dPW : Block.naugraphWorkperm ≠ bW)
    (dPB : Block.naugraphWorkperm ≠ bB)
    (dKc : Block.naugraphBucket ≠ bc) (dKW : Block.naugraphBucket ≠ bW)
    (dKB : Block.naugraphBucket ≠ bB) (hag : AgreesB m₀ ls m)
    (hcc : Covers ls bc (intOfZ (Ptrofs.unsigned cofs)) (intOfZ (Ptrofs.unsigned cofs) + 4 * n))
    (hcW : Covers ls bW 0 (4 * n)) (hcB : Covers ls bB 0 (4 * (2 * n + 2)))
    (hQ : ∀ le' m', (∀ x, x ≠ dense.id.i → PTree.get x le' = PTree.get x le) →
      ArrayAt m' .Mint32 bc (intOfZ (Ptrofs.unsigned cofs)) (fun _ => .Vint (ir 0)) n →
      ArrayAt m' .Mint32 bW 0 (fun _ => .Vint (ir 0)) n →
      ArrayAt m' .Mint32 bB 0 (fun _ => .Vint (ir 0)) (2 * n + 2) →
      Unch m m' (fun z => z = bc ∨ z = bW ∨ z = bB) → Alloc.KeepA m m' → AgreesB m₀ ls m' →
      Wp xi ge f rest Q empty_env le' m') :
    Wp xi ge f (zeroThen rest) Q empty_env le m := by
  let S3 : block → Prop := fun z => z = bc ∨ z = bW ∨ z = bB
  let A (k : Nat) (le' : temp_env) (m' : mem) : Prop :=
    (∀ x, x ≠ dense.id.i → PTree.get x le' = PTree.get x le) ∧
    (∃ v, ArrayAt m' .Mint32 bc (intOfZ (Ptrofs.unsigned cofs)) v n ∧ ∀ j < k, v j = .Vint (ir 0)) ∧
    (∃ v, ArrayAt m' .Mint32 bW 0 v n ∧ ∀ j < k, v j = .Vint (ir 0)) ∧
    (∃ v, ArrayAt m' .Mint32 bB 0 v (2 * n + 2) ∧ ∀ j < k, v j = .Vint (ir 0) ∧ v (n + 2 + j) = .Vint (ir 0)) ∧
    Unch m m' S3 ∧ Alloc.KeepA m m' ∧ AgreesB m₀ ls m'
  have nW : ¬ S3 Block.naugraphWorkperm := by rintro (h | h | h) <;> simp_all
  have nK : ¬ S3 Block.naugraphBucket := by rintro (h | h | h) <;> simp_all
  have hupd : ∀ {v : Nat → val} {k : Nat}, (∀ j < k, v j = .Vint (ir 0)) →
      ∀ j < k + 1, upd v k (.Vint (ir 0)) j = .Vint (ir 0) := by
    intro v k h j hj
    by_cases e : j = k
    · subst e; exact upd_same _ _ _
    · rw [upd_ne _ _ e]; exact h j (by omega)
  simp only [zeroThen]
  wp_step
  rw [zeroLoop_eq]
  refine wp_forLoop dense.id.i dense.id.n _ n (by omega)
    (fun k le' m' => k ≤ n ∧ PTree.get dense.id.i le' = some (.Vint (ir k)) ∧ A k le' m')
    (fun k le' m' => k < n ∧ PTree.get dense.id.i le' = some (.Vint (ir k)) ∧ A (k + 1) le' m')
    ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, ho, -⟩
    exact ⟨hk, hi, by rw [ho _ (by decide)]; exact hn⟩
  · refine ⟨Nat.zero_le _, temps_gss _ _ _, fun x hx => temps_gso _ _ hx,
      ⟨vc, hc, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨vw, hW, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      ⟨vb, hB, fun _ h => absurd h (Nat.not_lt_zero _)⟩, Unch.refl _ _, Alloc.KeepA.refl _, hag⟩
  · rintro k le' m' hk ⟨-, hi, ho, ⟨c1, hc1, ec1⟩, ⟨w1, hw1, ew1⟩, ⟨b1, hb1, eb1⟩, hu1, hk1, hg1⟩
    have hcp' : PTree.get dense.id.count le' = some (.Vptr bc cofs) := by
      rw [ho _ (by decide)]; exact hcp
    have hik : Exec.evalExpr ge empty_env le' m' (tv dense.id.i) = some (.Vint (ir k)) := hi
    wp_step; wp_step; wp_step
    refine wp_storeVF hc1 (by omega) dense.id.count hcp' (tv dense.id.i) k hk hi rfl (ci 0 tint) 0
      rfl rfl hg1 hcc ?_
    intro m2 hc2 hu2 hk2 hg2
    wp_step; wp_step; wp_step
    have hWp2 : Mem.load .Mint64 m2 Block.naugraphWorkperm (zOfInt 0) =
        some (.Vptr bW Ptrofs.zero) := by
      rw [hu2.load _ _ _ dPc, hu1.load _ _ _ nW]; exact hWp
    refine wp_gstoreA rfl find_naugraphWorkperm hWp2 (hw1.unch hu2 (Ne.symm dcW)) (by omega)
      (tv dense.id.i) k hk hi rfl (ci 0 tint) 0 rfl rfl hg2 hcW ?_
    intro m3 hw3 hu3 hk3 hg3
    wp_step; wp_step; wp_step
    have hBp3 : Mem.load .Mint64 m3 Block.naugraphBucket (zOfInt 0) =
        some (.Vptr bB Ptrofs.zero) := by
      rw [hu3.load _ _ _ dKW, hu2.load _ _ _ dKc, hu1.load _ _ _ nK]; exact hBp
    refine wp_gstoreA rfl find_naugraphBucket hBp3
      ((hb1.unch hu2 (Ne.symm dcB)).unch hu3 (Ne.symm dWB)) (by omega)
      (tv dense.id.i) k (by omega) hi rfl (ci 0 tint) 0 rfl rfl hg3 hcB ?_
    intro m4 hb4 hu4 hk4 hg4
    wp_step; wp_step
    have hn4 : PTree.get dense.id.n le' = some (.Vint (ir n)) := by rw [ho _ (by decide)]; exact hn
    refine wp_gstoreA rfl find_naugraphBucket (by rw [hu4.load _ _ _ dKB]; exact hBp3) hb4 (by omega)
      (.Ebinop .Oadd (.Ebinop .Oadd (tv dense.id.n) (ci 2 tint) tint) (tv dense.id.i) tint) (n + 2 + k)
      (by omega) (by simp only [Exec.evalExpr, hn4, hi, typeof, cop, ir_add]; push_cast; rfl) rfl
      (ci 0 tint) 0 rfl rfl hg4 hcB ?_
    intro m5 hb5 hu5 hk5 hg5
    refine ⟨rfl, hk, hi, ho, ⟨_, ((hc2.unch hu3 dcW).unch hu4 dcB).unch hu5 dcB, hupd ec1⟩,
      ⟨_, (hw3.unch hu4 dWB).unch hu5 dWB, hupd ew1⟩, ⟨_, hb5, fun j hj => ⟨?_, ?_⟩⟩, ?_, ?_, hg5⟩
    · rw [upd_ne _ _ (show j ≠ n + 2 + k by omega)]
      by_cases e : j = k
      · subst e; exact upd_same _ _ _
      · rw [upd_ne _ _ e]; exact (eb1 j (by omega)).1
    · by_cases e : j = k
      · subst e; exact upd_same _ _ _
      · rw [upd_ne _ _ (show n + 2 + j ≠ n + 2 + k by omega), upd_ne _ _ (show n + 2 + j ≠ k by omega)]
        exact (eb1 j (by omega)).2
    · exact hu1.trans ((((hu2.mono fun _ h => .inl h).trans (hu3.mono fun _ h => .inr (.inl h))).trans
        (hu4.mono fun _ h => .inr (.inr h))).trans (hu5.mono fun _ h => .inr (.inr h)))
    · exact hk1.trans (((hk2.trans (Alloc.KeepA.of_keep hu3 hk3)).trans (Alloc.KeepA.of_keep hu4 hk4)).trans
        (Alloc.KeepA.of_keep hu5 hk5))
  · rintro k le' m' ⟨hkn, hi, ho, hc', hw', hb', hu', hk', hg'⟩
    exact ⟨hi, hkn, temps_gss _ _ _, fun x hx => by
      rw [temps_gso _ _ hx, ho x hx], hc', hw', hb', hu', hk', hg'⟩
  · rintro le' m' ⟨-, hi, ho, ⟨c1, hc1, ec1⟩, ⟨w1, hw1, ew1⟩, ⟨b1, hb1, eb1⟩, hu1, hk1, hg1⟩
    have hn' : PTree.get dense.id.n le' = some (.Vint (ir n)) := by rw [ho _ (by decide)]; exact hn
    have hBp1 : Mem.load .Mint64 m' Block.naugraphBucket (zOfInt 0) =
        some (.Vptr bB Ptrofs.zero) := by rw [hu1.load _ _ _ nK]; exact hBp
    simp only [seqPost, Post.after, E0_append]
    wp_step; wp_step; wp_step
    refine wp_gstoreA rfl find_naugraphBucket hBp1 hb1 (by omega) (tv dense.id.n) n (by omega)
      hn' rfl (ci 0 tint) 0 rfl rfl hg1 hcB ?_
    intro m2 hb2 hu2 hk2 hg2
    wp_step; wp_step; wp_step
    refine wp_gstoreA rfl find_naugraphBucket (by rw [hu2.load _ _ _ dKB]; exact hBp1) hb2 (by omega)
      (.Ebinop .Oadd (tv dense.id.n) (ci 1 tint) tint) (n + 1) (by omega)
      (by simp only [Exec.evalExpr, hn', typeof, cop, ir_add]; rfl) rfl (ci 0 tint) 0 rfl rfl hg2 hcB ?_
    intro m3 hb3 hu3 hk3 hg3
    simp only [E0_append]
    refine hQ le' m3 ho ((hc1.unch hu2 dcB).unch hu3 dcB |>.congr fun j hj => ec1 j hj)
      ((hw1.unch hu2 dWB).unch hu3 dWB |>.congr fun j hj => ew1 j hj)
      (hb3.congr fun j hj => ?_)
      (hu1.trans ((hu2.mono fun _ h => .inr (.inr h)).trans (hu3.mono fun _ h => .inr (.inr h))))
      (hk1.trans ((Alloc.KeepA.of_keep hu2 hk2).trans (Alloc.KeepA.of_keep hu3 hk3))) hg3
    simp only [upd]
    split
    · rfl
    · split
      · rfl
      · by_cases hjn : j < n
        · exact (eb1 j hjn).1
        · have := (eb1 (j - (n + 2)) (by omega)).2
          rwa [show n + 2 + (j - (n + 2)) = j by omega] at this

end NautyVerified.Proofs.Refine

namespace NautyVerified.Proofs.Set

variable {ge : CompCert4Lean.Cfrontend.Clight.genv} [E : NautyVerified.Program.NautyEnv ge]
set_option linter.unusedSectionVars false

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Proofs.Alloc (Keep)
open NautyVerified.Hybrid.Footprint (AgreesB InWritten PlainV)
open NautyVerified.Proofs.Refine (Covers agreesB_storeCov)

variable {xi : ExternalCalls}

/-- `wp_emptySetG` with the byte-level frame. -/
theorem wp_emptySetGA {g mv es tmp : Common.AST.ident} (het : es ≠ tmp) {f : function} {Q : Post}
    {e : env} {le : temp_env} {m m₀ : mem} {bg ba : block} {ofs : ptrofs} {vals : Nat → val} {M : Nat}
    {ls : List Hybrid.Footprint.Loc}
    (hge : PTree.get g e = none) (hg : Genv.find_symbol ge.genv_genv g = some bg)
    (hp : Mem.load .Mint64 m bg (zOfInt 0) = some (.Vptr ba ofs)) (hbg : bg ≠ ba)
    (harr : ArrayAt m .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) vals M) (hM : 0 < M)
    (hM2 : M < 2147483648) (hm : PTree.get mv le = some (.Vint (ir M))) (hag : AgreesB m₀ ls m)
    (hcv : Covers ls ba (intOfZ (Ptrofs.unsigned ofs)) (intOfZ (Ptrofs.unsigned ofs) + 8 * M))
    (hQ : ∀ le' m', ArrayAt m' .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs fun _ => lr 0) M →
      Unch m m' (· = ba) →
      Outside m m' ba (intOfZ (Ptrofs.unsigned ofs)) (intOfZ (Ptrofs.unsigned ofs) + 8 * M) →
      Keep m m' ba →
      (∃ ys : List byte, Mem.loadbytes m' ba (Ptrofs.unsigned ofs)
        (ZArith.BinInt.Z.of_nat (8 * M)) = some (ys.map memval.Byte)) →
      AgreesB m₀ ls m' →
      (∀ k, k ≠ es → k ≠ tmp → PTree.get k le' = PTree.get k le) → Q.normal E0 e le' m') :
    Wp xi ge f (emptySetG g mv es tmp) Q e le m := by
  have hf := harr.fits
  have hb := harr.base_nonneg
  have h8 : csize .Mint64 = 8 := rfl
  rw [h8] at hf
  simp only [emptySetG, sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, Exec.lvalOfVar, hge, hg, Exec.derefLoc, Cfrontend.Ctypes.access_mode,
    Mem.loadv, Alloc.Mptr_eq, show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hp, hm,
    typeof, cop]
  rw [add_ptrTo ofs _ M (by omega), sizeof_tulong]
  simp only [E0_append]
  let base := intOfZ (Ptrofs.unsigned ofs)
  refine wp_loop (I := fun k t e' le' m' => t = E0 ∧ e = e' ∧ k ≤ M ∧
      PTree.get es le' = some (.Vptr ba (ptrTo base 8 k)) ∧
      ArrayAt m' .Mint64 ba base (clearedFromV vals k) M ∧ Unch m m' (· = ba) ∧
      Outside m m' ba base (base + 8 * M) ∧ Keep m m' ba ∧
      (∃ ys : List byte, Mem.loadbytes m' ba (zOfInt (base + 8 * k))
        (ZArith.BinInt.Z.of_nat (8 * (M - k))) = some (ys.map memval.Byte)) ∧ AgreesB m₀ ls m' ∧
      ∀ k', k' ≠ es → k' ≠ tmp → PTree.get k' le' = PTree.get k' le)
    (J := fun k t e' le' m' => ∃ k' < k, t = E0 ∧ e = e' ∧ k' ≤ M ∧
      PTree.get es le' = some (.Vptr ba (ptrTo base 8 k')) ∧
      ArrayAt m' .Mint64 ba base (clearedFromV vals k') M ∧ Unch m m' (· = ba) ∧
      Outside m m' ba base (base + 8 * M) ∧ Keep m m' ba ∧
      (∃ ys : List byte, Mem.loadbytes m' ba (zOfInt (base + 8 * k'))
        (ZArith.BinInt.Z.of_nat (8 * (M - k'))) = some (ys.map memval.Byte)) ∧ AgreesB m₀ ls m' ∧
      ∀ k'', k'' ≠ es → k'' ≠ tmp → PTree.get k'' le' = PTree.get k'' le) ?_ ?_ (n := M)
    ⟨rfl, rfl, Nat.le_refl _, temps_gss _ _ _, by
      refine ⟨hb, by rw [h8]; omega, fun i hi => ?_, fun i hi => harr.writable i hi⟩
      simp only [clearedFromV, ite_eq_left hi]; exact harr.load i hi,
      Unch.refl _ _, Outside.refl _ _ _ _, Alloc.Keep.refl _ _,
      ⟨[], Mem.loadbytes_empty _ _ _ _ (by rw [Nat.sub_self]; decide)⟩, hag, fun k' hk _ => temps_gso _ _ hk⟩
  · rintro k t e' le' m' ⟨rfl, rfl, hk, hes, harr', hu, hout, hkp, hpl, hgA, hother⟩
    have hp' : Mem.load .Mint64 m' bg (zOfInt 0) = some (.Vptr ba ofs) := by
      rw [hu.load _ _ _ hbg]; exact hp
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, Exec.lvalOfVar, hge, hg, Exec.derefLoc, Cfrontend.Ctypes.access_mode,
      Mem.loadv, Alloc.Mptr_eq, show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hp', hes,
      typeof, cop]
    rw [cmplu_ptrTo harr' hM hk rfl]
    simp only [Option.map, cop]
    rcases k with _ | j
    · rw [ite_eq_right (by decide)]
      apply wp_break
      have h0 : clearedFromV vals 0 = longs fun _ => lr 0 := by funext w; simp [clearedFromV, longs]
      rw [h0] at harr'
      refine hQ le' m' harr' hu hout hkp ?_ hgA hother
      rw [show base + 8 * ((0 : Nat) : Int) = base by omega, Nat.sub_zero] at hpl
      rw [← zOfInt_intOfZ (Ptrofs.unsigned ofs)]
      exact hpl
    · rw [ite_eq_left (by simp)]
      apply wp_skip
      simp only [E0_append]
      wp_step; wp_step; wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, hes, typeof, cop, sub_ptrTo8]
      simp only [E0_append]
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss, E0_append]
      have hj : j < M := by omega
      have hu8 : intOfZ (Ptrofs.unsigned (ptrTo base 8 j)) = base + 8 * j := by
        apply unsigned_ptrTo <;> omega
      obtain ⟨m'', hst, harr'', -⟩ := store_array harr' hj (.Vlong (lr 0)) rfl
      apply wp_assign_eval
      simp only [Exec.evalLvalue, Exec.evalExpr, temps_gss, temps_gso _ _ het.symm, typeof, cop,
        Exec.assignLoc, Cfrontend.Ctypes.access_mode,
        cast_int_long_ir (a := 0) ⟨by decide, by decide⟩]
      show match Mem.store .Mint64 m' ba (Ptrofs.unsigned _) _ with
        | some m' => _ | none => False
      rw [show Ptrofs.unsigned (ptrTo base 8 j) = elemOfs .Mint64 base j by
        rw [← zOfInt_intOfZ (Ptrofs.unsigned _), hu8]; rfl, hst]
      refine ⟨j, by omega, trivial, trivial, by omega, ?_, ?_, hu.trans (Unch.store hst rfl),
        hout.trans (Outside.store harr' hj hst (Int.le_refl _) (by rw [h8]; exact Int.le_refl _)),
        hkp.trans (Alloc.Keep.store hst (by simp only [elemOfs, intOfZ_zOfInt, h8]; omega)), ?_, ?_, ?_⟩
      · rfl
      · rw [← clearedFromV_succ]; exact harr''
      · have := plain_store_below (r := M - (j + 1)) hst hpl
        rw [show M - (j + 1) + 1 = M - j by omega] at this
        exact this
      · exact agreesB_storeCov hgA harr' hj hst (Hybrid.Footprint.plainV_long _)
          (hcv.mono (by omega) (by rw [h8]; omega))
      · intro k'' h1 h2
        rw [temps_gso _ _ h1, temps_gso _ _ h2, hother _ h1 h2]
  · rintro k t e' le' m' ⟨k', hk', h⟩
    apply wp_skip
    exact ⟨k', hk', by simpa using h⟩

/-- `ADDELEMENT(g, a)`: word `c / 64` of the set at `g` gets bit `c % 64`. -/
theorem wp_addElementGA {g bitId : Common.AST.ident} {a : expr} {f : function} {Q : Post} {e : env}
    {le : temp_env} {m m₀ : mem} {bg ba bitB : block} {ofs : ptrofs} {ws : Nat → Lib.Integers.int64}
    {M c : Nat} {ls : List Hybrid.Footprint.Loc}
    (hge : PTree.get g e = none) (hg : Genv.find_symbol ge.genv_genv g = some bg)
    (hp : Mem.load .Mint64 m bg (zOfInt 0) = some (.Vptr ba ofs))
    (harr : ArrayAt m .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs ws) M)
    (hM : M < 2147483648)
    (htc : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hc : c < 64 * M) (hc2 : c < 2147483648)
    (hbe : PTree.get bitId e = none) (hbg : Genv.find_symbol ge.genv_genv bitId = some bitB)
    (hbit : BitTable m bitB) (hag : AgreesB m₀ ls m)
    (hcv : Covers ls ba (intOfZ (Ptrofs.unsigned ofs)) (intOfZ (Ptrofs.unsigned ofs) + 8 * M))
    (hQ : ∀ m', ArrayAt m' .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs (addW ws c)) M →
      Unch m m' (· = ba) →
      Outside m m' ba (intOfZ (Ptrofs.unsigned ofs)) (intOfZ (Ptrofs.unsigned ofs) + 8 * M) →
      Keep m m' ba → AgreesB m₀ ls m' → Q.normal E0 e le m') :
    Wp xi ge f (addElementG g bitId a) Q e le m := by
  have hw : c / 64 < M := by omega
  have hb : c % 64 < 64 := Nat.mod_lt _ (by decide)
  have h6 : Lib.Integers.Int.ltu (ir 6) Lib.Integers.Int.iwordsize = true := by decide
  have hshr : Lib.Integers.Int.shr (ir c) (ir 6) = ir ((c / 64 : Nat) : Int) := by
    rw [ir_shr6 ⟨by omega, by omega⟩]; congr 1
  have hand : Lib.Integers.Int.and (ir c) (ir 63) = ir ((c % 64 : Nat) : Int) := by
    rw [ir_and63 (by omega) (by omega)]; congr 1
  have hbaddr : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof ge.genv_cenv tulong)) (Ptrofs.of_ints (ir ((c % 64 : Nat) : Int))))) =
      elemOfs .Mint64 0 (c % 64) := by
    apply addr_elem _ _ .Mint64 rfl (base := 0) (by decide) (by omega)
    have h8 : csize .Mint64 = 8 := rfl
    rw [h8]; omega
  obtain ⟨m', hst, harr', -⟩ := store_array harr hw
    (.Vlong (Int64.or (ws (c / 64)) (lr ((2 ^ (63 - c % 64) : Nat) : Int)))) rfl
  simp only [addElementG, setWordG, sk]
  wp_step; wp_step
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, Exec.lvalOfVar, hge, hg, hbe, hbg, htc, hty]
  simp only [Exec.derefLoc, Cfrontend.Ctypes.access_mode, Mem.loadv, Alloc.Mptr_eq,
    show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hp]
  simp only [typeof, cop, h6, hshr, hand, ite_true]
  simp only [Exec.assignLoc, cop]
  have hl1 := load_array harr hw (addr_word harr hw hM)
  have hl2 : Mem.loadv .Mint64 m (.Vptr bitB (Ptrofs.add Ptrofs.zero (Ptrofs.mul
      (Ptrofs.repr (Cfrontend.Ctypes.sizeof ge.genv_cenv tulong))
      (Ptrofs.of_ints (ir ((c % 64 : Nat) : Int)))))) =
      some (.Vlong (lr ((2 ^ (63 - c % 64) : Nat) : Int))) := by
    show Mem.load _ _ _ _ = _
    rw [hbaddr]; exact hbit _ hb
  rw [hbaddr, hbit _ hb, addr_word harr hw hM, harr.load _ hw]
  simp only [longs, cop, Cfrontend.Ctypes.access_mode]
  simp only [Mem.storev]
  rw [addr_word harr hw hM, hst]
  rw [longs_upd] at harr'
  have hb0 := harr.base_nonneg
  exact hQ m' harr' (Unch.store hst rfl) (Outside.store harr hw hst (Int.le_refl _)
    (by rw [show csize .Mint64 = 8 from rfl]; exact Int.le_refl _))
    (Alloc.Keep.store hst (by simp only [elemOfs, intOfZ_zOfInt, show csize .Mint64 = 8 from rfl]; omega))
    (agreesB_storeCov hag harr hw hst (Hybrid.Footprint.plainV_long _)
      (hcv.mono (by omega) (by rw [show csize .Mint64 = 8 from rfl]; omega)))

end NautyVerified.Proofs.Set

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs NautyVerified.Proofs.Alloc
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Hybrid.Footprint (AgreesB InWritten PlainV)
open Hex.GraphIso.Nauty

variable {xi : ExternalCalls}

/-- `wp_fillWS` with the byte-level frame. -/
theorem wp_fillWSA {f : function} {Q : Post} {le : temp_env} {m m₀ : mem}
    {ls : List Hybrid.Footprint.Loc} {n : Nat} {L : Loc} {lab : Array Nat}
    {split1 split2 : Nat} {w0 : Nat → Lib.Integers.int64}
    (hok : Ok n L) (hs1 : PTree.get dense.id.split1 le = some (.Vint (ir split1)))
    (hs2 : PTree.get dense.id.split2 le = some (.Vint (ir split2)))
    (hlabp : PTree.get dense.id.lab le = some (.Vptr L.bl L.lofs))
    (hlarr : ArrayAt m .Mint32 L.bl L.lb (ints lab) n) (hlabs : ∀ i < n, lab[i]! < n)
    (h12 : split1 ≤ split2) (h2n : split2 < n)
    (hwsA : ArrayAt m .Mint64 L.bS 0 (longs w0) L.M)
    (hwsR : SetRep (fun w => bv64 (w0 w)) L.M (VSet.empty : VSet n))
    (hwsp : Mem.load .Mint64 m Block.naugraphWorkset (zOfInt 0) = some (.Vptr L.bS Ptrofs.zero))
    (hbit : Set.BitTable m Block.naugraphBit) (hag : AgreesB m₀ ls m)
    (hcv : Covers ls L.bS 0 (8 * L.M))
    (hQ : ∀ le' m' w', ArrayAt m' .Mint64 L.bS 0 (longs w') L.M →
      SetRep (fun w => bv64 (w' w)) L.M (worksetOf n lab split1 split2) →
      Unch m m' (· = L.bS) → Alloc.KeepA m m' → AgreesB m₀ ls m' →
      (∀ z, z ≠ dense.id.i → PTree.get z le' = PTree.get z le) → Q.normal E0 empty_env le' m') :
    Wp xi ge f fillWS Q empty_env le m := by
  have hn := hok.nlt
  have hnM := hok.nM
  have hMl := hok.Mlt
  have d := hok.wd
  let len := split2 + 1 - split1
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k w, k ≤ len ∧ v = len - k ∧
      PTree.get dense.id.i le' = some (.Vint (ir (split1 + k : Nat))) ∧
      ArrayAt m' .Mint64 L.bS 0 (longs w) L.M ∧
      SetRep (fun x => bv64 (w x)) L.M (wsPre lab split1 k : VSet n) ∧
      Unch m m' (· = L.bS) ∧ Alloc.KeepA m m' ∧ AgreesB m₀ ls m' ∧
      (∀ z, z ≠ dense.id.i → PTree.get z le' = PTree.get z le)
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k w, k < len ∧ v = len - k ∧
      PTree.get dense.id.i le' = some (.Vint (ir (split1 + k : Nat))) ∧
      ArrayAt m' .Mint64 L.bS 0 (longs w) L.M ∧
      SetRep (fun x => bv64 (w x)) L.M (wsPre lab split1 (k + 1) : VSet n) ∧
      Unch m m' (· = L.bS) ∧ Alloc.KeepA m m' ∧ AgreesB m₀ ls m' ∧
      (∀ z, z ≠ dense.id.i → PTree.get z le' = PTree.get z le)
  simp only [fillWS, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hs1, E0_append]
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := len) ⟨rfl, rfl, 0, w0, Nat.zero_le _, rfl,
    by simp, hwsA, by simpa [wsPre] using hwsR, Unch.refl _ _, Alloc.KeepA.refl _, hag,
    fun z hz => temps_gso _ _ hz⟩
  · rintro v t e' le' m' ⟨rfl, rfl, k, w, hk, rfl, hik, hwk, hrk, hu, hkp, hgA, ho⟩
    have hs2' : PTree.get dense.id.split2 le' = some (.Vint (ir split2)) := by
      rw [ho _ (by decide)]; exact hs2
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hik, hs2', typeof, cop]
    rw [ir_lt (a := (split2 : Int)) (b := ((split1 + k : Nat) : Int)) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩]
    by_cases hkl : k = len
    · rw [ite_eq_right (by simp; omega)]
      apply wp_break
      subst hkl
      refine hQ le' m' w hwk ?_ hu hkp hgA ho
      have : (wsPre lab split1 (split2 + 1 - split1) : VSet n) = worksetOf n lab split1 split2 := rfl
      rw [← this]; exact hrk
    · rw [ite_eq_left (by simp; omega)]
      apply wp_skip
      have hlarr' := hlarr.unch hu d.bl_bS
      have hlabp' : PTree.get dense.id.lab le' = some (.Vptr L.bl L.lofs) := by
        rw [ho _ (by decide)]; exact hlabp
      have hle := eval_at (ge := ge) (e := empty_env) hlarr' (by omega) dense.id.lab hlabp'
        (tv dense.id.i) (split1 + k) (by omega) hik rfl
      have hlk := hlabs (split1 + k) (by omega)
      have hwsp' : Mem.load .Mint64 m' Block.naugraphWorkset (zOfInt 0) =
          some (.Vptr L.bS Ptrofs.zero) := by rw [hu.load _ _ _ (Ne.symm d.bS_g2)]; exact hwsp
      refine Set.wp_addElementGA rfl find_naugraphWorkset hwsp' (by exact hwk) (by omega) hle rfl
        (by omega) (by omega) rfl find_naugraphBit (hbit.unch hu (Ne.symm d.bS_g6)) hgA (by simpa using hcv) ?_
      intro m1 hw1 hu1 _ hk1 hg1
      refine ⟨by simp, rfl, k, Set.addW w lab[split1 + k]!, by omega, rfl, hik, hw1, ?_,
        hu.trans hu1, hkp.trans (Alloc.KeepA.of_keep hu1 hk1), hg1, ho⟩
      rw [wsPre_succ]
      exact Set.setRep_add hrk hlk
  · rintro v t e' le' m' ⟨rfl, rfl, k, w, hk, rfl, hik, hwk, hrk, hu, hkp, hgA, ho⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hik, typeof, cop, ir_add]
    refine ⟨len - (k + 1), by omega, by simp, rfl, k + 1, w, by omega, rfl, ?_, hwk, hrk, hu, hkp, hgA,
      fun z hz => by rw [temps_gso _ _ hz, ho z hz]⟩
    rw [temps_gss]; push_cast; rw [Int.add_assoc]

/-- A Mint64 store of a `long` just above plain bytes extends them. -/
theorem plainAt_storeNext {m m' : mem} {b : block} {ofs : ptrofs} {k : Nat}
    {x : Lib.Integers.int64} (hp : PlainAt m b (Ptrofs.unsigned ofs) (8 * k))
    (hst : Mem.store .Mint64 m b (elemOfs .Mint64 (intOfZ (Ptrofs.unsigned ofs)) k) (.Vlong x) =
      some m') :
    PlainAt m' b (Ptrofs.unsigned ofs) (8 * (k + 1)) := by
  obtain ⟨ys, hys⟩ := hp
  have he : elemOfs .Mint64 (intOfZ (Ptrofs.unsigned ofs)) k =
      ZArith.BinInt.Z.add (Ptrofs.unsigned ofs) (ZArith.BinInt.Z.of_nat (8 * k)) := by
    apply intOfZ_injective
    simp only [elemOfs, intOfZ_zOfInt, intOfZ_add, intOfZ_of_nat]
    rw [show csize .Mint64 = 8 from rfl]; push_cast; omega
  rw [he] at hst
  have h1 : Mem.loadbytes m' b (Ptrofs.unsigned ofs) (ZArith.BinInt.Z.of_nat (8 * k)) =
      some (ys.map memval.Byte) := by
    rw [Mem.loadbytes_store_other _ _ _ _ _ _ hst _ _ _ (.inr (.inr (.inl ?_)))]
    · exact hys
    · show intOfZ _ ≤ intOfZ _
      simp only [intOfZ_add]; exact Int.le_refl _
  have h2 := Mem.loadbytes_store_same _ _ _ _ _ _ hst
  rw [encode_long] at h2
  refine ⟨ys ++ encode_int 8 (Int64.unsigned x), ?_⟩
  rw [zofNat_8k, List.map_append]
  exact Mem.loadbytes_concat _ _ _ _ _ _ _ h1 h2
    (by show intOfZ _ ≤ intOfZ _; simp only [intOfZ_of_nat]; exact Int.natCast_nonneg _)
    (by decide)

/-- `workset[i] = workset[i];` through the pointer global, for a word holding a `long`. -/
theorem wp_selfStoreW {f : function} {Q : Post} {le : temp_env} {m : mem} {b : block}
    {ws : Nat → Lib.Integers.int64} {n c : Nat}
    (harr : ArrayAt m .Mint64 b (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (longs ws) n)
    (hn : n < 2147483648)
    (hp : Mem.load .Mint64 m Block.naugraphWorkset (zOfInt 0) = some (.Vptr b Ptrofs.zero))
    (hc : c < n) (hi : PTree.get dense.id.«i» le = some (.Vint (ir c)))
    (hQ : ∀ m', Mem.store .Mint64 m b (elemOfs .Mint64 (intOfZ (Ptrofs.unsigned Ptrofs.zero)) c)
      (.Vlong (ws c)) = some m' → Q.normal E0 empty_env le m') :
    Wp xi ge f (.Sassign (wix (tv dense.id.«i»)) (wix (tv dense.id.«i»))) Q empty_env le m := by
  obtain ⟨m', hst, -, -⟩ := store_array harr hc (.Vlong (ws c)) rfl
  have hl := load_array harr hc (addr_long_at Ptrofs.zero harr hc hn)
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, Exec.lvalOfVar,
    show PTree.get dense.id.«naugraph:workset» (empty_env : env) = none from rfl,
    find_naugraphWorkset, Exec.derefLoc, Cfrontend.Ctypes.access_mode, Mem.loadv, Mptr_eq,
    show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hp, hi, typeof, cop, Exec.assignLoc]
  rw [show Mem.load .Mint64 m b _ = _ from hl]
  simp only [longs]
  show match Mem.store .Mint64 m b (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 empty_env le m' | none => False
  rw [addr_long_at Ptrofs.zero harr hc hn, hst]
  exact hQ m' hst

/-- `for (i = 0; i < M; ++i) { active[i] = active[i]; workset[i] = workset[i]; }` keeps both
sets' values, leaves their `8 * M` bytes plain, and stays inside regions `ls` covers. -/
theorem wp_copyLoopCA {f : function} {Q : Post} {le : temp_env} {m m₀ : mem}
    {ls : List Hybrid.Footprint.Loc} {ba bS : block}
    {ofs : ptrofs} {aw ws : Nat → Lib.Integers.int64} {M : Nat}
    (harr : ArrayAt m .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs aw) M)
    (hsarr : ArrayAt m .Mint64 bS (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (longs ws) M)
    (hM : M < 2147483648) (hp : PTree.get dense.id.«active» le = some (.Vptr ba ofs))
    (hm : PTree.get dense.id.«m» le = some (.Vint (ir M)))
    (hwsp : Mem.load .Mint64 m Block.naugraphWorkset (zOfInt 0) = some (.Vptr bS Ptrofs.zero))
    (haS : ba ≠ bS) (hga : Block.naugraphWorkset ≠ ba) (hgS : Block.naugraphWorkset ≠ bS)
    (hag : AgreesB m₀ ls m)
    (hca : Covers ls ba (intOfZ (Ptrofs.unsigned ofs)) (intOfZ (Ptrofs.unsigned ofs) + 8 * M))
    (hcS : Covers ls bS 0 (8 * M))
    (hQ : ∀ le' m', (∀ x, x ≠ dense.id.«i» → PTree.get x le' = PTree.get x le) →
      ArrayAt m' .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs aw) M →
      ArrayAt m' .Mint64 bS (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (longs ws) M →
      PlainAt m' ba (Ptrofs.unsigned ofs) (8 * M) →
      PlainAt m' bS (Ptrofs.unsigned Ptrofs.zero) (8 * M) →
      Unch m m' (fun z => z = ba ∨ z = bS) → Alloc.KeepA m m' → AgreesB m₀ ls m' →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f copyLoopC Q empty_env le m := by
  let A (k : Nat) (le' : temp_env) (m' : mem) : Prop :=
    (∀ x, x ≠ dense.id.«i» → PTree.get x le' = PTree.get x le) ∧
    ArrayAt m' .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs aw) M ∧
    ArrayAt m' .Mint64 bS (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (longs ws) M ∧
    PlainAt m' ba (Ptrofs.unsigned ofs) (8 * k) ∧
    PlainAt m' bS (Ptrofs.unsigned Ptrofs.zero) (8 * k) ∧
    Unch m m' (fun z => z = ba ∨ z = bS) ∧ Alloc.KeepA m m' ∧ AgreesB m₀ ls m'
  have hS0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := rfl
  have keepArr : ∀ {mm mm' : mem} {b : block} {base : Int} {w : Nat → Lib.Integers.int64} {c : Nat},
      ArrayAt mm .Mint64 b base (longs w) M → c < M →
      Mem.store .Mint64 mm b (elemOfs .Mint64 base c) (.Vlong (w c)) = some mm' →
      ArrayAt mm' .Mint64 b base (longs w) M := by
    intro mm mm' b base w c ha hc hst
    obtain ⟨m3, hst3, harr3, -⟩ := store_array ha hc (.Vlong (w c)) rfl
    rw [hst] at hst3
    cases hst3
    refine ArrayAt.congr harr3 ?_
    intro j _
    by_cases e : j = c
    · subst e; simp [upd_same, longs]
    · simp [upd_ne _ _ e]
  refine wp_forLoop dense.id.«i» dense.id.«m» _ M hM
    (fun k le' m' => k ≤ M ∧ PTree.get dense.id.«i» le' = some (.Vint (ir k)) ∧ A k le' m')
    (fun k le' m' => k < M ∧ PTree.get dense.id.«i» le' = some (.Vint (ir k)) ∧ A (k + 1) le' m')
    ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, ho, -⟩
    exact ⟨hk, hi, by rw [ho _ (by decide)]; exact hm⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, fun x hx => temps_gso _ _ hx, harr, hsarr,
      ⟨[], Mem.loadbytes_empty _ _ _ _ (by decide)⟩, ⟨[], Mem.loadbytes_empty _ _ _ _ (by decide)⟩,
      Unch.refl _ _, Alloc.KeepA.refl _, hag⟩
  · rintro k le' m' hk ⟨-, hi, ho, ha, hs, hpa, hps, hu, hka, hg⟩
    have hp' : PTree.get dense.id.«active» le' = some (.Vptr ba ofs) := by
      rw [ho _ (by decide)]; exact hp
    wp_step; wp_step; wp_step
    refine wp_selfStore ha hM hp' hk hi ?_
    intro m2 hst
    have hu2 : Unch m' m2 (· = ba) := Unch.store hst rfl
    have hwsp2 : Mem.load .Mint64 m2 Block.naugraphWorkset (zOfInt 0) =
        some (.Vptr bS Ptrofs.zero) := by
      rw [hu2.load _ _ _ hga, hu.load _ _ _ (by rintro (h | h) <;> contradiction)]; exact hwsp
    have hs2 := hs.unch hu2 (Ne.symm haS)
    simp only [seqPost, Post.after, E0_append]
    wp_step; wp_step
    refine wp_selfStoreW hs2 hM hwsp2 hk hi ?_
    intro m3 hst3
    have hu3 : Unch m2 m3 (· = bS) := Unch.store hst3 rfl
    refine ⟨rfl, hk, hi, ho, (keepArr ha hk hst).unch hu3 haS, keepArr hs2 hk hst3,
      PlainAt.unch hu3 haS _ _ (plainAt_storeNext hpa hst),
      plainAt_storeNext (PlainAt.unch hu2 (Ne.symm haS) _ _ hps) hst3,
      (hu.trans (hu2.mono fun _ h => .inl h)).trans (hu3.mono fun _ h => .inr h),
      (hka.trans (Alloc.KeepA.storeArr ha hst)).trans (Alloc.KeepA.storeArr hs2 hst3), ?_⟩
    exact agreesB_storeCov (agreesB_storeCov hg ha hk hst (Hybrid.Footprint.plainV_long _)
        (by rw [show csize .Mint64 = 8 from rfl]; exact hca)) hs2 hk hst3
      (Hybrid.Footprint.plainV_long _) (by rw [show csize .Mint64 = 8 from rfl, hS0]; simpa using hcS)
  · rintro k le' m' ⟨hkn, hi, ho, rest⟩
    exact ⟨hi, hkn, temps_gss _ _ _, fun x hx => by rw [temps_gso _ _ hx, ho x hx], rest⟩
  · rintro le' m' ⟨-, -, ho, ha, hs, hpa, hps, hu, hka, hg⟩
    exact hQ le' m' ho ha hs hpa hps hu hka hg


open NautyVerified.Proofs.Set (sk)

/-- `LinkHead` with the byte-level frame from `m₀` through regions `ls`. -/
def LinkHeadA (m₀ : mem) (ls : List Hybrid.Footprint.Loc) (xi : ExternalCalls) (f : function) (x y : Common.AST.ident)
    (hd : statement → statement) (L : Loc) (ptn : Array Nat) (c e : Nat) (le : temp_env)
    (W : block → Prop) (Xm : mem → Nat → Prop) : Prop :=
  ∀ (r : statement) (Q' : Post) le' m' (p : Nat), c ≤ p → p ≤ e →
    CellList.Start ptn L.level p → PTree.get x le' = some (.Vint (ir (p : Int))) →
    Away x y le' le → Xm m' p → AgreesB m₀ ls m' →
    (∀ le1 m1, PTree.get y le1 = some (.Vint (ir (cellEnd ptn L.level p : Int))) →
      (∀ z, z ≠ y → PTree.get z le1 = PTree.get z le') → Unch m' m1 W →
      Alloc.KeepA m' m1 → Xm m1 (cellEnd ptn L.level p + 1) → AgreesB m₀ ls m1 → Wp xi ge f r Q' empty_env le1 m1) →
    Wp xi ge f (hd r) Q' empty_env le' m'

/-- `wp_linkLoopG` with the byte-level frame. -/
theorem wp_linkLoopGA {x y : Common.AST.ident} (hid : LinkIds x y) {hd : statement → statement}
    {cond base nxt : expr}
    {f : function} {Q : Post} {le : temp_env} {m m₀ : mem} {ls : List Hybrid.Footprint.Loc} {n : Nat} {L : Loc} {ptn : Array Nat}
    {v : Nat → val} {c e nx : Nat} {W : block → Prop} {Xm : mem → Nat → Prop}
    (hok : Ok n L) (hpsz : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ L.level)
    (hcnt : PTree.get dense.id.count le = some (.Vptr L.bc L.cofs))
    (hce : c ≤ e) (hen : e < n) (hstop : ptn[e]! ≤ L.level) (hnx : nx ≤ n)
    (hcs : CellList.Start ptn L.level c)
    (hW : ¬ W L.bc) (hhd : LinkHeadA m₀ ls xi f x y hd L ptn c e le W Xm)
    (hXu : ∀ m1 m2 p, Xm m1 p → Unch m1 m2 (· = L.bc) → Xm m2 p) (hX0 : Xm m c)
    (hcond : ∀ (s1 s2 : statement) (Q' : Post) le' m' (p : Nat),
      PTree.get x le' = some (.Vint (ir p)) → Away x y le' le → p ≤ e + 1 →
      (if p < e + 1 then Wp xi ge f s1 Q' empty_env le' m' else Wp xi ge f s2 Q' empty_env le' m') →
      Wp xi ge f (.Sifthenelse cond s1 s2) Q' empty_env le' m')
    (hbase : ∀ le' m', Away x y le' le →
      Exec.evalExpr ge empty_env le' m' base = some (.Vint (ir (c : Int))))
    (htb : typeof base = tint)
    (hnxt : ∀ le' m', Away x y le' le →
      Exec.evalExpr ge empty_env le' m' nxt = some (.Vint (ir (nx : Int))))
    (htn : typeof nxt = tint)
    (hx0 : PTree.get x le = some (.Vint (ir (c : Int))))
    (hprev : PTree.get dense.id.prev le = some (.Vint (ir (c : Int))))
    (hv : ArrayAt m .Mint32 L.bc L.cb v n) (hvi : IntArr v)
    (hinit : CellList.SpliceInv (fun j => dec (v j)) ptn L.level c nx c c)
    (hag : AgreesB m₀ ls m)
    (hcv : Covers ls L.bc (intOfZ (Ptrofs.unsigned L.cofs)) (intOfZ (Ptrofs.unsigned L.cofs) + 4 * n))
    (hQ : ∀ le' m' (prev' : Nat) v', PTree.get dense.id.prev le' = some (.Vint (ir (prev' : Int))) →
      ArrayAt m' .Mint32 L.bc L.cb v' n → IntArr v' → Unch m m' (fun z => z = L.bc ∨ W z) →
      Alloc.KeepA m m' → Away x y le' le →
      CellList.SpliceInv (fun j => dec (v' j)) ptn L.level c nx prev' (e + 1) →
      (∀ j, j < c ∨ e < j → v' j = v j) → Xm m' (e + 1) → AgreesB m₀ ls m' →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f (linkLoopG x y hd cond base nxt) Q empty_env le m := by
  have hn := hok.nlt
  let U : block → Prop := fun z => z = L.bc ∨ W z
  let I := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (p prev' : Nat) (v' : Nat → val), k = e + 1 - p ∧ c ≤ p ∧ p ≤ e + 1 ∧
      PTree.get x le' = some (.Vint (ir (p : Int))) ∧
      PTree.get dense.id.prev le' = some (.Vint (ir (prev' : Int))) ∧ Away x y le' le ∧
      ArrayAt m' .Mint32 L.bc L.cb v' n ∧ IntArr v' ∧ Unch m m' U ∧ Alloc.KeepA m m' ∧
      CellList.SpliceInv (fun j => dec (v' j)) ptn L.level c nx prev' p ∧
      (∀ j, j < c ∨ e < j → v' j = v j) ∧ CellList.Start ptn L.level p ∧ Xm m' p ∧ AgreesB m₀ ls m'
  let J := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (p q prev' : Nat) (v' : Nat → val), k = e + 1 - p ∧ c ≤ p ∧ p ≤ q ∧ q ≤ e ∧
      PTree.get y le' = some (.Vint (ir (q : Int))) ∧
      PTree.get dense.id.prev le' = some (.Vint (ir (prev' : Int))) ∧
      (∀ z, z ≠ x → z ≠ y → z ≠ dense.id.prev → PTree.get z le' = PTree.get z le) ∧
      ArrayAt m' .Mint32 L.bc L.cb v' n ∧ IntArr v' ∧ Unch m m' U ∧ Alloc.KeepA m m' ∧
      CellList.SpliceInv (fun j => dec (v' j)) ptn L.level c nx prev' (q + 1) ∧
      (∀ j, j < c ∨ e < j → v' j = v j) ∧ ptn[q]! ≤ L.level ∧ Xm m' (q + 1) ∧ AgreesB m₀ ls m'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := e + 1 - c)
    ⟨rfl, rfl, c, c, v, rfl, Nat.le_refl _, by omega, hx0, hprev, fun _ _ _ _ => rfl, hv, hvi,
      Unch.refl _ _, Alloc.KeepA.refl _, hinit, fun _ _ => rfl, hcs, hX0, hag⟩
  · rintro k t e' le' m'0 ⟨rfl, rfl, p, prev', v', rfl, hcp, hpe, hxp, hpv, ho, hv'0, hvi', hu0, hk0, hS,
      hfr, hst, hX, hgA⟩
    wp_step; wp_step; wp_step
    refine hcond _ _ _ le' m'0 p hxp ho hpe ?_
    by_cases hpe' : p < e + 1
    · rw [if_pos hpe']
      apply wp_skip
      have hpn : p < n := by omega
      obtain ⟨hq1, hq2, hq3, hq4⟩ := Spec.cellEnd_spec hpsz hpn hlast
      generalize hq : cellEnd ptn L.level p = q at hq1 hq2 hq3 hq4
      have hqe : q ≤ e := by
        by_cases h : q ≤ e
        · exact h
        · have := hq4 e (by omega) (by omega); omega
      refine hhd _ _ le' m'0 p hcp (by omega) hst hxp ho hX hgA ?_
      intro le1 m' hy1 ho1 hub hkb hX1 hg1
      rw [hq] at hy1 hX1
      have hv' := hv'0.unch hub hW
      have hu : Unch m m' U := hu0.trans (hub.mono fun z h => .inr h)
      have hk := hk0.trans hkb
      have hx1 : PTree.get x le1 = some (.Vint (ir (p : Int))) := by rw [ho1 _ hid.xy]; exact hxp
      have ho1' : Away x y le1 le := fun z h1 h2 h3 => by rw [ho1 z h2]; exact ho z h1 h2 h3
      have hpv1 : PTree.get dense.id.prev le1 = some (.Vint (ir (prev' : Int))) := by
        rw [ho1 _ (Ne.symm hid.yv)]; exact hpv
      have hc1 : PTree.get dense.id.count le1 = some (.Vptr L.bc L.cofs) := by
        rw [ho1' _ (Ne.symm hid.xc) (Ne.symm hid.yc) (by decide)]; exact hcnt
      have hpe2 := hS.prev_le
      -- the J state
      have hJ : ∀ le2 m2 prev2 v2, PTree.get y le2 = some (.Vint (ir (q : Int))) →
          PTree.get dense.id.prev le2 = some (.Vint (ir (prev2 : Int))) → Away x y le2 le →
          ArrayAt m2 .Mint32 L.bc L.cb v2 n → IntArr v2 → Unch m m2 U → Alloc.KeepA m m2 →
          CellList.SpliceInv (fun j => dec (v2 j)) ptn L.level c nx prev2 (q + 1) →
          (∀ j, j < c ∨ e < j → v2 j = v j) → Xm m2 (q + 1) → AgreesB m₀ ls m2 →
          J (e + 1 - p) E0 empty_env le2 m2 :=
        fun le2 m2 prev2 v2 h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 h10 =>
          ⟨rfl, rfl, p, q, prev2, v2, rfl, hcp, hq1, hqe, h1, h2, h3, h4, h4', h5, h6, h7, h8, hq3, h9, h10⟩
      wp_step; wp_step
      apply wp_if_eval
      simp only [Exec.evalExpr, hx1, hy1, typeof, cop]
      rw [ir_eq (a := (p : Int)) (b := (q : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases hpq : p = q
      · -- a singleton
        subst hpq
        rw [if_neg (by simp)]
        apply wp_skip
        refine hJ le1 m' prev' v' hy1 hpv1 ho1' hv' hvi' hu hk ?_ hfr hX1 hg1
        by_cases hpc' : p = c
        · subst hpc'; exact hS.first (Nat.le_refl _) (fun i h1 h2 => by omega) hq3
        · exact hS.single hpc' hq3
      · rw [if_pos (by simp; omega)]
        wp_step; wp_step
        apply wp_if_eval
        simp only [Exec.evalExpr, hx1, hbase le1 m' ho1', htb]
        simp only [typeof, cop]
        rw [ir_eq (a := (p : Int)) (b := (c : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
        by_cases hpc' : p = c
        · subst hpc'
          rw [if_neg (by simp)]
          apply wp_skip
          exact hJ le1 m' prev' v' hy1 hpv1 ho1' hv' hvi' hu hk (hS.first hq1 hq4 hq3) hfr hX1 hg1
        · rw [if_pos (by simp; omega)]
          have ex : ∀ mm, Exec.evalExpr ge empty_env le1 mm (tv x) = some (.Vint (ir (p : Int))) :=
            fun _ => by show PTree.get _ _ = _; exact hx1
          have ep : ∀ mm, Exec.evalExpr ge empty_env le1 mm (tv dense.id.prev) =
              some (.Vint (ir (prev' : Int))) := fun _ => by show PTree.get _ _ = _; exact hpv1
          have hpvp : prev' < p := by rcases hpe2.2 with h | ⟨-, h⟩ <;> omega
          wp_step; wp_step; wp_step
          refine wp_storeVF hv' (by omega) dense.id.count hc1 (tv x) p hpn (ex _) rfl
            nxt nx (hnxt le1 _ ho1') htn hg1 hcv ?_
          intro m1 hv1 hu1 hk1 hg2
          wp_step; wp_step; wp_step
          refine wp_storeVF hv1 (by omega) dense.id.count hc1 (tv dense.id.prev) prev' (by omega)
            (ep _) rfl (tv x) p (ex _) rfl hg2 hcv ?_
          intro m2 hv2 hu2 hk2 hg3
          wp_step; wp_step
          apply wp_set_eval
          simp only [Exec.evalExpr, hx1]
          refine hJ _ m2 p _ (by rw [temps_gso _ _ hid.yv]; exact hy1) (temps_gss _ _ _)
            (fun z h1 h2 h3 => by rw [temps_gso _ _ h3]; exact ho1' z h1 h2 h3) hv2
            ((hvi'.upd _ _).upd _ _) (hu.trans ((hu1.trans hu2).mono fun z h => .inl h)) (hk.trans (hk1.trans hk2)) ?_ ?_
            (hXu _ _ _ (hXu _ _ _ hX1 hu1) hu2) hg3
          · rw [dec_upd (by omega), dec_upd (by omega)]
            exact hS.link_in hpc' hq1 hq4 hq3
          · intro j hj
            have h1 : j ≠ prev' := by have := hpe2.1; omega
            have h2 : j ≠ p := by omega
            simp only [upd, h1, h2, if_false]
            exact hfr j hj
    · rw [if_neg hpe']
      apply wp_break
      have hpe1 : p = e + 1 := by omega
      subst hpe1
      exact hQ le' m'0 prev' v' hpv hv'0 hvi' hu0 hk0 ho hS hfr hX hgA
  · rintro k t e' le' m' ⟨rfl, rfl, p, q, prev', v', rfl, hcp, hpq, hqe, hy, hpv, ho, hv', hvi', hu, hk,
      hS, hfr, hq2, hX, hgA⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hy, typeof, cop, ir_add]
    refine ⟨e + 1 - (q + 1), by omega, by simp, rfl, q + 1, prev', v', rfl, by omega, by omega,
      ?_, by rw [temps_gso _ _ (Ne.symm hid.xv)]; exact hpv,
      fun z h1 h2 h3 => by rw [temps_gso _ _ h1]; exact ho z h1 h2 h3, hv', hvi', hu, hk, hS, hfr,
      .inr (by simpa using hq2), hX, hgA⟩
    rw [temps_gss]; push_cast; rfl


/-- `wp_storeW` with the byte-level frame. -/
theorem wp_storeWA {f : function} {Q : Post} {e : env} {le : temp_env}
    {m m₀ : mem} {ls : List Hybrid.Footprint.Loc} {bo : block} {ofs : ptrofs} {vals : Nat → val} {N k : Nat}
    (harr : ArrayAt m .Mint32 bo 0 vals N) (hN : N < 2147483648)
    (hofs : intOfZ (Ptrofs.unsigned ofs) = 4 * (k : Int))
    (p : Common.AST.ident) (hp : PTree.get p le = some (.Vptr bo ofs))
    (a : expr) (c : Nat) (hc : k + c < N)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (x : Int) (hrhs : Exec.evalExpr ge e le m rhs = some (.Vint (ir x)))
    (hrty : typeof rhs = tint) (hag : AgreesB m₀ ls m) (hcv : Covers ls bo 0 (4 * N))
    (hQ : ∀ m', ArrayAt m' .Mint32 bo 0 (upd vals (k + c) (.Vint (ir x))) N →
      Unch m m' (· = bo) → Alloc.KeepA m m' → AgreesB m₀ ls m' → Q.normal E0 e le m') :
    Wp xi ge f (.Sassign (.Ederef (.Ebinop .Oadd (.Etempvar p (tptr tint)) a (tptr tint)) tint) rhs)
      Q e le m := by
  have hup := harr.upper (k := k) (n := N - k) (by omega)
  rw [← hofs] at hup
  have h4 : csize .Mint32 = 4 := rfl
  have hel : elemOfs .Mint32 (intOfZ (Ptrofs.unsigned ofs)) c = elemOfs .Mint32 0 (k + c) := by
    simp only [elemOfs, h4, hofs]; congr 1; push_cast; omega
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vint (ir x)) rfl
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hrhs, hrty]
  simp only [typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode]
  show match Mem.store .Mint32 m bo (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 e le m' | none => False
  rw [addr_int_at ofs hup (c := c) (by omega) (by omega), hel, hst]
  exact hQ m' harr' (Unch.store hst rfl) (Alloc.KeepA.storeArr harr hst)
    (agreesB_storeCov hag harr hc hst (Hybrid.Footprint.plainV_int _)
      (hcv.mono (by omega) (by rw [show csize .Mint32 = 4 from rfl]; omega)))

end NautyVerified.Proofs.Refine
