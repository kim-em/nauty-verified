import NautyVerified.Proofs.RefineCore.C.CellsInv
import NautyVerified.Proofs.RefineCore.HexList
import NautyVerified.Proofs.Bestcell.Agree

/-!
# The model state in memory

`Ghost n L s st m`: memory `m` holds the model state `s` of `RefineCore` (frozen model):
`s` holds `refine`'s state `st` (`RefineCore.Corr`, for `lab`, `ptn`, `active` and the scalars,
which `Mem` keeps in memory), and the work arrays `count`, `bucket`, `workperm`, `posp`,
`workset` and `active` hold `s`'s contents. This is the ghost of `refine_core`'s loop: from
the callees' certificates each pass leaves the model's next state in memory
(`ghost_trivial`; the nontrivial pass is `cells_out` with `nontrivial_eq`).
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty
open NautyVerified.RefineCells (byteNat natByte ints words leBytes intBytes intAt wordAt)
open NautyVerified.RefineCells.CB
open NautyVerified.Proofs.Set (longs)

set_option linter.unusedSimpArgs false

/-! ## Words and arrays -/

/-- Two set representations of one set have the same words. -/
theorem setRep_unique {n M : Nat} {a b : Nat → BitVec 64} {S : VSet n} (ha : SetRep a M S)
    (hb : SetRep b M S) : ∀ k < M, a k = b k := by
  intro k hk
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have h1 := ha.2 (64 * k + i) (by omega)
  have h2 := hb.2 (64 * k + i) (by omega)
  simp only [SetwordsMem] at h1 h2
  have e1 : (64 * k + i) / 64 = k := by omega
  have e2 : (64 * k + i) % 64 = i := by omega
  rw [e1, e2] at h1 h2
  rw [h1, h2]

/-- Two arrays at the same place have the same elements. -/
theorem _root_.NautyVerified.Logic.ArrayAt.vals_eq {m : mem} {chunk : memory_chunk} {b : block} {base : Int}
    {v v' : Nat → val} {k : Nat} (h : ArrayAt m chunk b base v k) (h' : ArrayAt m chunk b base v' k) :
    ∀ i < k, v i = v' i := fun i hi => Option.some.inj ((h.load i hi).symm.trans (h'.load i hi))

/-- An array no written region reaches is kept. -/
theorem _root_.NautyVerified.Logic.ArrayAt.agrees {m m' : mem} {ls : List Hybrid.Footprint.Loc} (h : Hybrid.Footprint.Agrees m ls m')
    {chunk : memory_chunk} {b : block} {base : Int} {v : Nat → val} {k : Nat}
    (hcs : (size_chunk_nat chunk : Int) = csize chunk) (ha : ArrayAt m chunk b base v k)
    (hout : ∀ z : Z, base ≤ intOfZ z → intOfZ z < base + csize chunk * k →
      ¬ Hybrid.Footprint.InWritten ls b z) :
    ArrayAt m' chunk b base v k := by
  have hp := csize_pos chunk
  refine ⟨ha.base_nonneg, ha.fits, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Hybrid.Footprint.Agrees.load_eq h (fun z h1 h2 => hout z (by
      simp only [elemOfs, intOfZ_zOfInt] at h1; have := Int.mul_nonneg (Int.le_of_lt hp) (Int.natCast_nonneg i)
      omega) (by
      simp only [elemOfs, intOfZ_zOfInt] at h1 h2
      have : csize chunk * (i : Int) + csize chunk ≤ csize chunk * k := by
        rw [show csize chunk * (i : Int) + csize chunk = csize chunk * ((i : Int) + 1) by
          rw [Int.mul_add, Int.mul_one]]; exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hp)
      omega))]
    exact ha.load i hi
  · have hv := ha.writable i hi
    unfold Mem.valid_access Mem.range_perm Mem.perm at hv ⊢
    rw [h.access]
    exact hv

/-! ## The ghost -/

/-- Memory `m` holds the model state `s`, which holds `refine`'s state `st`. -/
structure Ghost (n : Nat) (L : Loc) (s : RefineCore.St) (st : RefineSt n) (m : mem) : Prop where
  corr : RefineCore.Corr L.M s st
  act : ArrayAt m .Mint64 L.ba L.ab (fun k => .Vlong (Int64.repr (zOfInt (s.active k).toNat))) L.M
  cnt : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (ir (s.count i))) n
  bkt : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (ir (s.bucket i))) (n + 2)
  wp : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (ir (s.workperm i))) n
  posp : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (ir (s.posp i))) n
  ws : ArrayAt m .Mint64 L.bS 0 (fun k => .Vlong (Int64.repr (zOfInt (s.workset k).toNat))) L.M

theorem Ghost.act_eq {n : Nat} {L : Loc} {ctx : Ctx n} {s : RefineCore.St} {st : RefineSt n} {m : mem}
    {aw : Nat → Lib.Integers.int64} (h : Ghost n L s st m) (hm : Mem m L ctx st aw) :
    ∀ k < L.M, s.active k = bv64 (aw k) := fun k hk => by
  have e := h.act.vals_eq hm.act k hk
  simp only [longs, val.Vlong.injEq] at e
  rw [← e, bv64_toNat_repr]

/-- The model's global facts for `refine`'s inputs. -/
theorem glob_of {n : Nat} {L : Loc} {ctx : Ctx n} {m : mem} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} (hok : Ok n L) (hm : Mem m L ctx st aw) :
    RefineCore.Glob ctx L.level (parOf n L) :=
  ⟨rfl, rfl, hok.levlt, by have := hok.Mlt; show 64 * L.M < _; omega, hok.n0,
    by have := hok.nlt; omega, hok.nM,
    fun v hv => Graph.setRep_congr (hm.graph.rep v hv) fun k hk => by
      simp only [parOf] at hk ⊢
      have h1 := Nat.mul_le_mul_left L.M (show v + 1 ≤ n by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      rw [Nat.mul_comm v L.M, NautyVerified.Proofs.RefineCells.wordAt_words (by omega)]⟩

/-! ## The trivial pass -/

theorem blk_ne {n : Nat} {L : Loc} (hok : Ok n L) (i j : Nat) (hij : i < j) (hj : j < 20) :
    L.blocks[i]'(by simp [Loc.blocks]; omega) ≠ L.blocks[j]'(by simp [Loc.blocks]; omega) :=
  pw_ne hok.distinct i j hij (by simp [Loc.blocks]; omega)

/-- `refine_trivial`'s regions miss `bucket`'s `int`s, `workperm` and `workset`. -/
theorem trivLocs_outB {n : Nat} {L : Loc} {bN : block} {oN : ptrofs} (hok : Ok n L) (hA : L.Apart bN)
    (z : Z) (hz : intOfZ z < 4 * ((n + 2 : Nat) : Int)) :
    ¬ Hybrid.Footprint.InWritten (trivLocsAt (hintLoc bN oN) L n) L.bB z := by
  rintro ⟨l, hl, -, hb, h1, -⟩
  simp only [trivLocsAt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blk_ne hok 0 9 (by decide) (by decide) hb
  · exact blk_ne hok 1 9 (by decide) (by decide) hb
  · exact blk_ne hok 2 9 (by decide) (by decide) hb
  · exact blk_ne hok 3 9 (by decide) (by decide) hb
  · exact blk_ne hok 4 9 (by decide) (by decide) hb
  · exact blk_ne hok 5 9 (by decide) (by decide) hb
  · exact hA 9 (by decide) hb.symm
  · simp only at h1
    rw [pospOfs_base (by have := hok.nlt; omega)] at h1
    omega

theorem trivLocs_outW {n : Nat} {L : Loc} {bN : block} {oN : ptrofs} (hok : Ok n L) (hA : L.Apart bN)
    (z : Z) : ¬ Hybrid.Footprint.InWritten (trivLocsAt (hintLoc bN oN) L n) L.bW z := by
  rintro ⟨l, hl, -, hb, -, -⟩
  simp only [trivLocsAt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blk_ne hok 0 7 (by decide) (by decide) hb
  · exact blk_ne hok 1 7 (by decide) (by decide) hb
  · exact blk_ne hok 2 7 (by decide) (by decide) hb
  · exact blk_ne hok 3 7 (by decide) (by decide) hb
  · exact blk_ne hok 4 7 (by decide) (by decide) hb
  · exact blk_ne hok 5 7 (by decide) (by decide) hb
  · exact hA 7 (by decide) hb.symm
  · exact blk_ne hok 7 9 (by decide) (by decide) hb.symm

theorem trivLocs_outS {n : Nat} {L : Loc} {bN : block} {oN : ptrofs} (hok : Ok n L) (hA : L.Apart bN)
    (z : Z) : ¬ Hybrid.Footprint.InWritten (trivLocsAt (hintLoc bN oN) L n) L.bS z := by
  rintro ⟨l, hl, -, hb, -, -⟩
  simp only [trivLocsAt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blk_ne hok 0 8 (by decide) (by decide) hb
  · exact blk_ne hok 1 8 (by decide) (by decide) hb
  · exact blk_ne hok 2 8 (by decide) (by decide) hb
  · exact blk_ne hok 3 8 (by decide) (by decide) hb
  · exact blk_ne hok 4 8 (by decide) (by decide) hb
  · exact blk_ne hok 5 8 (by decide) (by decide) hb
  · exact hA 8 (by decide) hb.symm
  · exact blk_ne hok 8 9 (by decide) (by decide) hb.symm

/-- The trivial pass on the ghost: a certified call of `refine_trivial` on memory holding the
model state `s` leaves memory holding the model's next state `RefineCore.trivial`, which holds
HexGraphIso's `refineTrivial`. -/
theorem ghost_trivial {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {split1 : Nat} {m m' : mem} {v : val} {sg : Senv.t}
    {bN : block} {oN : ptrofs} {s : RefineCore.St}
    (hfit : intOfZ (Ptrofs.unsigned oN) + 88 < 2 ^ 64) (hok : Ok n L) (hA : L.Apart bN)
    (hm : Mem m L ctx st aw) (hsp : split1 < n) (hnc : st.numcells < n)
    (hcode : st.longcode < 32768) (hC : StructOk bN oN 11 m)
    (hf : FieldsAtB bN oN m (trivFields L st split1))
    (hg : Ghost n L s st m) (hi : RefineCore.Inv (parOf n L) L.level s st)
    (hcert : RefineTrivial.Cert sg [.Vptr bN oN] m v m')
    (hag : Hybrid.Footprint.Agrees m (trivLocsAt (hintLoc bN oN) L n) m') :
    ∃ s', RefineCore.trivial (parOf n L) split1 s = some s' ∧
      RefineCore.Inv (parOf n L) L.level s' (refineTrivial ctx L.level split1 st) ∧
      Ghost n L s' (refineTrivial ctx L.level split1 st) m' ∧
      Mem.load .Mint32 m' bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 72)) = some (.Vint (ir s'.hint)) ∧
      v = .Vlong (lr s'.longcode) := by
  obtain ⟨s', hs', hi'⟩ := RefineCore.trivial_sim (glob_of hok hm) hi hnc hsp hcode
  have hact := hg.act_eq hm
  rw [trivial_run hg.corr hact] at hs'
  cases hrun : RefineTrivial.run (trivPar n L split1)
      (trivSt L st aw (fun i => ir (s.count i)) (fun i => ir (s.posp i))) with
  | none => rw [hrun] at hs'; cases hs'
  | some t =>
  rw [hrun] at hs'
  obtain rfl := (Option.some.inj hs').symm
  obtain ⟨hv, -, -, -, cnt', act', posp', hh⟩ :=
    triv_out hfit hok hm hsp hcode hC hf hg.cnt hg.posp hrun hcert
  refine ⟨_, trivial_eq hg.corr hact hrun, hi', ⟨hi'.corr, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hh, ir_wrap32], hv⟩
  · exact act'.congr fun k hk => by simp only [RefineCore.cutW, ite_eq_left hk]
  · exact cnt'.congr fun i hi => by simp only [RefineCore.cutI, ite_eq_left hi, ir_wrap32]
  · exact hg.bkt.agrees hag rfl fun z _ h2 => trivLocs_outB hok hA z (by
      have : csize Mint32 = 4 := rfl; rw [this] at h2; omega)
  · exact hg.wp.agrees hag rfl fun z _ _ => trivLocs_outW hok hA z
  · exact posp'.congr fun i hi => by simp only [RefineCore.cutI, ite_eq_left hi, ir_wrap32]
  · exact hg.ws.agrees hag rfl fun z _ _ => trivLocs_outS hok hA z

end NautyVerified.Proofs.Refine
