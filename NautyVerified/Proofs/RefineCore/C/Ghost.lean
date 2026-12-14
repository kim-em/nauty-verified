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

end NautyVerified.Proofs.Refine
