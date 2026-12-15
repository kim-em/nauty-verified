import NautyVerified.Proofs.Sparsenauty.Spec

/-!
# nausparse.c's statics in the sparse program's initial memory

`statics_init`: in `Genv.init_mem sparseProg`, nausparse.c's scratch state
holds (`sparseRep.Work`: the six `DYNALLSTAT` pairs `vmark1`, `vmark2`,
`work1` to `work4` at capacity 0, both mark stamps at their initial 32000),
no block is a scratch block in use, the `bit` table holds the single-bit
words (`sparseRep.Tables`), and the `snwork` pair is at capacity 0.
`valid_init`: every block below 371 is valid there (the program has 370
globals). `dispatchSparse_vp`: `&dispatch_sparse` is a valid pointer while the
block is unchanged.

The stamps are `short`s initialised to 32000 (`Init_int16`), which the memory
model reads back as an unsigned 16-bit load; `load16s` turns it into the
signed load the mark invariants state.
-/

namespace NautyVerified.Proofs.Sparsenauty

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Proofs
open NautyVerified.Proofs.Alloc (DynAt InUse SlotsOk)
open NautyVerified.Proofs.Dispatch (sparseRep sparseSlots sparseL sparseGlobs sparseWGlobs)
open NautyVerified.Proofs.Top (sparseProg infoG sparse_ge_eq)

attribute [local instance] NautyEnv.sparse

local notation "VM1" => Sparse.Block.vmark1
local notation "VM1S" => Sparse.Block.vmark1Sz
local notation "VM1V" => Sparse.Block.vmark1Val
local notation "VM2" => Sparse.Refine.Block.vmark2
local notation "VM2S" => Sparse.Refine.Block.vmark2Sz
local notation "VM2V" => Sparse.Refine.Block.vmark2Val
local notation "W1" => Sparse.Block.work1
local notation "W1S" => Sparse.Block.work1Sz
local notation "W2" => Sparse.Refine.Block.work2
local notation "W2S" => Sparse.Refine.Block.work2Sz
local notation "W3" => Sparse.Refine.Block.work3
local notation "W3S" => Sparse.Refine.Block.work3Sz
local notation "W4" => Sparse.Refine.Block.work4
local notation "W4S" => Sparse.Refine.Block.work4Sz
local notation "BIT" => Sparse.Refine.Block.bit
local notation "SN" => Sparse.Block.snwork
local notation "SNS" => Sparse.Block.snworkSz

kernel_rfl genv_next_eq : (Genv.globalenv sparseProg).genv_next = PArith.BinPos.Pos.of_nat 371

theorem valid_init {m : mem} (hm : Genv.init_mem sparseProg = some m) {b : block}
    (hb : posToNat b < 371) : Mem.valid_block m b := by
  show PArith.BinPos.Pos.lt b m.nextblock
  rw [← Genv.init_mem_genv_next _ _ _ _ hm, genv_next_eq]
  exact hb

/-- The pointer globals of nausparse.c's pairs. -/
abbrev ptrGlobs : List block := [VM1, VM2, W1, W2, W3, W4, SN]
/-- The size globals of nausparse.c's pairs. -/
abbrev szGlobs : List block := [VM1S, VM2S, W1S, W2S, W3S, W4S, SNS]

kernel_rfl info_ptrs :
  ptrGlobs.map (infoG sparseGe) = ptrGlobs.map fun _ => some ([.Init_space (zOfInt 8)], false, false)
kernel_rfl info_szs :
  szGlobs.map (infoG sparseGe) = szGlobs.map fun _ => some ([.Init_int64 (lr 0)], false, false)
kernel_rfl info_vm1v : infoG sparseGe VM1V = some ([.Init_int16 (ir 32000)], false, false)
kernel_rfl info_vm2v : infoG sparseGe VM2V = some ([.Init_int16 (ir 32000)], false, false)
kernel_rfl info_nsg :
  infoG sparseGe Sparse.Refine.Block.nvSgArg = some ([.Init_space (zOfInt 992)], false, false)
kernel_rfl info_e0 :
  infoG sparseGe Sparse.Refine.Block.nvSgE0 = some ([.Init_space (zOfInt 4)], false, false)
kernel_rfl info_nbc :
  infoG sparseGe Sparse.Refine.Block.nvBcsgArg = some ([.Init_space (zOfInt 88)], false, false)
kernel_rfl info_nia :
  infoG sparseGe Sparse.Isautom.Block.nvIasgArg = some ([.Init_space (zOfInt 72)], false, false)
kernel_rfl info_bit : infoG sparseGe BIT = some (Init.bitWords.map .Init_int64, true, false)
kernel_rfl info_dispatchSparse :
  (infoG sparseGe Block.dispatchSparse).map (fun x => (init_data_list_size x.1, x.2)) =
    some (zOfInt 88, false, false)
kernel_rfl small_dec : decide (∀ z ∈ sparseL ++ ptrGlobs ++ szGlobs ++ [VM1V, VM2V], posToNat z < 371) = true

theorem info_of {l : List block} {x : Option (List init_data × Bool × Bool)}
    (h : l.map (infoG sparseGe) = l.map fun _ => x) {b : block} (hb : b ∈ l) : infoG sparseGe b = x := by
  induction l with
  | nil => cases hb
  | cons a l ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact ih h.2 hb

theorem sext16_of_zext {x : Z} (h0 : 0 ≤ intOfZ x) (h1 : intOfZ x < 65536)
    (h : Lib.Integers.Int.zero_ext (ZArith.BinInt.Z.of_nat 16) (Lib.Integers.Int.repr x) = ir 32000) :
    Lib.Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 16) (Lib.Integers.Int.repr x) = ir 32000 := by
  have hu := congrArg Lib.Integers.Int.unsigned h
  rw [Lib.Integers.Int.zero_ext_mod_proof_api _ _ ⟨by change (0:_root_.Int) ≤ 16; omega,
    by change (16:_root_.Int) < 32; omega⟩, Lib.Integers.Int.unsigned_repr_eq_proof] at hu
  have e1 : CompCert4Lean.Lib.Integers.Int.unsigned (Lib.Integers.Int.repr x) = x :=
    Lib.Integers.Int.unsigned_repr_proof_api x ⟨h0, by change intOfZ x ≤ 4294967295; omega⟩
  rw [Lib.Integers.Int.unsigned_repr_eq_proof] at e1
  rw [e1] at hu
  rw [ZArith.BinInt.Z.mod_small x _ ⟨h0, by change intOfZ x < 65536; omega⟩] at hu
  have hx : x = zOfInt 32000 := by rw [hu]; decide
  subst hx
  decide

set_option maxRecDepth 100000 in
/-- A `short` holding 32000, read unsigned, reads the same signed. -/
theorem load16s {m : mem} {b : block} {ofs : Z}
    (h : Mem.load .Mint16unsigned m b ofs = some (.Vint (ir 32000))) :
    Mem.load .Mint16signed m b ofs = some (.Vint (ir 32000)) := by
  obtain ⟨bytes, hlb, hv⟩ := Mem.load_loadbytes _ _ _ _ _ h
  obtain ⟨-, hal⟩ := Mem.load_valid_access _ _ _ _ _ h
  rw [Mem.loadbytes_load .Mint16signed m b ofs bytes hlb hal]
  have hlen := Mem.loadbytes_length _ _ _ _ _ hlb
  change bytes.length = 2 at hlen
  rcases bytes with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · cases x0 with
    | Byte a =>
      cases x1 with
      | Byte c =>
        simp only [decode_val, proj_bytes] at hv ⊢
        injection hv with hv
        have hr := int_of_bytes_range (rev_if_be [a, c])
        rw [rev_if_be_length] at hr
        exact congrArg (fun x => some (Vint x)) <| sext16_of_zext hr.1 (by have := hr.2; change _ < intOfZ (two_p _) at this; exact Int.lt_of_lt_of_le this (by simp only [List.length_cons, List.length_nil]; decide))
          hv.symm
      | _ => simp [decode_val, proj_bytes] at hv
    | _ => simp [decode_val, proj_bytes] at hv
  · simp at hlen

theorem stamp_init {m : mem} (hm : Genv.init_mem sparseProg = some m) {b : block}
    (h : infoG sparseGe b = some ([.Init_int16 (ir 32000)], false, false)) :
    Mem.load .Mint16signed m b (zOfInt 0) = some (.Vint (ir 32000)) ∧
      Mem.valid_access m .Mint16signed b (zOfInt 0) .Writable := by
  obtain ⟨v, hv, hi, -, hvol⟩ := Top.var_of_mapG h
  have h2 := (Top.var_initG sparse_ge_eq hm hv hvol).2
  rw [hi] at h2
  refine ⟨load16s ?_, ⟨fun o ho => Top.globWritableG sparse_ge_eq hm h o ho, ⟨zOfInt 0, rfl⟩⟩⟩
  have := h2.1
  exact this.trans rfl

theorem dyn_init {m : mem} (hm : Genv.init_mem sparseProg = some m) {bp bs : block} (c : Nat)
    (b : block) (hne : bs ≠ bp) (hp : bp ∈ ptrGlobs) (hs : bs ∈ szGlobs) : DynAt m bp bs c 0 b :=
  Top.dynAt_zeroG sparse_ge_eq hm c b hne (info_of info_szs hs) (info_of info_ptrs hp)

/-- A pair at capacity 0 has no block in use. -/
theorem dyn_zero_ne {m : mem} {bp bs : block} {c cap : Nat} {b₀ b : block}
    (h0 : DynAt m bp bs c 0 b₀) (h : DynAt m bp bs c cap b) (hc : 0 < cap) : False := by
  have := h0.capLd.symm.trans h.capLd
  simp only [Option.some.injEq, val.Vlong.injEq] at this
  have := Search.lr_nat_inj h0.capLt h.capLt this
  omega

/-- `nv_sg_arg` is writable in the initial memory. -/
theorem e0_init {m : mem} (hm : Genv.init_mem sparseProg = some m) : Sparse.Refine.SgE0 m := by
  obtain ⟨v, hv, hi, -, hvol⟩ := Top.var_of_mapG info_e0
  have h := (Top.var_initG sparse_ge_eq hm hv hvol).2
  rw [hi] at h
  have hw := Top.globWritableG sparse_ge_eq hm info_e0
  have e0 : NautyVerified.Logic.elemOfs .Mint32 0 0 = zOfInt 0 := rfl
  refine ⟨Lib.Integers.Int.zero, by decide, by decide, fun i hi => ?_, fun i hi => ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [e0]
    refine h.1 .Mint32 (zOfInt 0) ?_ ?_ ⟨zOfInt 0, rfl⟩
    · show intOfZ _ ≤ intOfZ _
      simp only [intOfZ_zOfInt, intOfZ_Z0]; omega
    · decide
  · obtain rfl : i = 0 := by omega
    rw [e0]
    exact ⟨fun o ho => hw o ⟨ho.1, by have := ho.2; exact this⟩, ⟨zOfInt 0, rfl⟩⟩

theorem nsg_init {m : mem} (hm : Genv.init_mem sparseProg = some m) : Sparse.Refine.SgArgOk m := by
  obtain ⟨v, hv, hi, -, hvol⟩ := Top.var_of_mapG info_nsg
  have h := (Top.var_initG sparse_ge_eq hm hv hvol).2
  rw [hi] at h
  have z8 : ∀ o : Nat, o < 992 → Mem.load .Mint8unsigned m Sparse.Refine.Block.nvSgArg (zOfInt o) =
      some (.Vint Lib.Integers.Int.zero) := fun o h2 => by
    refine h.1 .Mint8unsigned (zOfInt o) ?_ ?_ ⟨zOfInt o, ?_⟩
    · show intOfZ _ ≤ intOfZ _
      simp only [intOfZ_zOfInt, intOfZ_Z0]; omega
    · show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ (ZArith.BinInt.Z.add _ _)
      have e1 : intOfZ (size_chunk .Mint8unsigned) = 1 := rfl
      simp only [intOfZ_add, intOfZ_zOfInt, intOfZ_Z0, e1]; omega
    · apply intOfZ_injective
      simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul, intOfZ_mul]
      have e1 : intOfZ (align_chunk .Mint8unsigned) = 1 := rfl
      rw [e1, Int.one_mul]
  exact ⟨Top.globWritableG sparse_ge_eq hm info_nsg, fun o _ h2 => ⟨_, z8 o (by omega)⟩, e0_init hm,
    fun o _ h2 => z8 o h2⟩

/-- nausparse.c's statics in the initial memory. -/
theorem statics_init {m : mem} (hm : Genv.init_mem sparseProg = some m) :
    sparseRep.Work m ∧ (∀ z, ¬ sparseRep.IsWork m z) ∧ sparseRep.Tables m ∧
      ∀ b, DynAt m SN SNS 8 0 b := by
  have hdyn : ∀ p ∈ sparseSlots, ∀ b, p.At m 0 b := by
    intro p hp b
    simp only [sparseSlots, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact dyn_init hm _ b (by decide) (by decide) (by decide)
  have hnw : ∀ z, ¬ InUse m sparseSlots z := by
    rintro z ⟨p, hp, c, hc, d⟩
    exact dyn_zero_ne (hdyn p hp z) d hc
  have hsmall := of_decide_eq_true small_dec
  obtain ⟨l1, w1⟩ := stamp_init hm info_vm1v
  obtain ⟨l2, w2⟩ := stamp_init hm info_vm2v
  refine ⟨⟨⟨fun p hp => ⟨0, p.1, hdyn p hp _⟩, fun z hz => absurd hz (hnw z),
      fun p hp _ _ _ _ z hc _ d _ => (dyn_zero_ne (hdyn p hp z) d hc).elim⟩,
      fun z hz => valid_init hm (hsmall z (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hz)))),
      ⟨0, VM1, 32000, fun _ => 0, ⟨dyn_init hm 2 _ (by decide) (by decide) (by decide), l1, w1,
        by decide, by decide, ⟨Int.le_refl 0, by simp, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun h => absurd h (Nat.lt_irrefl 0)⟩⟩,
      ⟨0, VM2, 32000, fun _ => 0, ⟨dyn_init hm 2 _ (by decide) (by decide) (by decide), l2, w2,
        by decide, by decide, ⟨Int.le_refl 0, by simp, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun h => absurd h (Nat.lt_irrefl 0)⟩⟩,
      ⟨0, W3, dyn_init hm 4 _ (by decide) (by decide) (by decide), Sparse.HitsOk.zero _ _⟩,
      ⟨⟨0, W1, dyn_init hm 4 _ (by decide) (by decide) (by decide), Sparse.IntsOk.zero _ _⟩,
        ⟨0, W2, dyn_init hm 4 _ (by decide) (by decide) (by decide), Sparse.IntsOk.zero _ _⟩,
        ⟨0, W4, dyn_init hm 4 _ (by decide) (by decide) (by decide), Sparse.IntsOk.zero _ _⟩⟩,
      nsg_init hm, Top.globWritableG sparse_ge_eq hm info_nbc,
        Top.globWritableG sparse_ge_eq hm info_nia⟩,
    hnw, ?_, fun b => dyn_init hm 8 b (by decide) (by decide) (by decide)⟩
  intro i hi
  have := Top.table64G sparse_ge_eq hm info_bit i (by simpa [Init.bitWords] using hi)
  simp only [Init.bitWords, List.getElem_map, List.getElem_range] at this
  simp only [elemOfs, Int.zero_add, show csize .Mint64 = 8 from rfl]
  exact this

/-- `&dispatch_sparse` is a valid pointer in any memory that agrees with the
initial one on `dispatch_sparse`. -/
theorem dispatchSparse_vp {m₀ m : mem} (hm : Genv.init_mem sparseProg = some m₀) {S : block → Prop}
    (hu : Unch m₀ m S) (hS : ¬ S Block.dispatchSparse) :
    Mem.valid_pointer m Block.dispatchSparse (zOfInt 0) = true := by
  have hi := info_dispatchSparse
  cases hf : Genv.find_var_info sparseGe.genv_genv Block.dispatchSparse with
  | none => simp [infoG, hf] at hi
  | some v =>
    simp only [infoG, hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨hsz, hro, hvol⟩ := hi
    have h1 := (Top.var_initG sparse_ge_eq hm hf hvol).1
    have hp : Genv.perm_globvar v = .Writable := by
      unfold Genv.perm_globvar; rw [hro, hvol]; rfl
    rw [hp, hsz] at h1
    rw [Mem.valid_pointer_valid_access]
    apply hu.access _ _ _ _ hS
    refine ⟨fun o ho => Mem.perm_implies _ _ _ _ _ _ (h1 o ⟨ho.1, ?_⟩) (.perm_any_N _), ⟨zOfInt 0, rfl⟩⟩
    have := ho.2
    change intOfZ o < intOfZ _ at this ⊢
    simp only [intOfZ_zOfInt] at this ⊢
    change intOfZ o < intOfZ (ZArith.BinInt.Z.add (zOfInt 0) _) at this
    rw [intOfZ_add, intOfZ_zOfInt] at this
    have h1' : intOfZ (Common.Memdata.size_chunk Mint8unsigned) = 1 := rfl
    omega

end NautyVerified.Proofs.Sparsenauty
