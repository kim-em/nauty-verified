import NautyVerified.Proofs.RefineCore.C.Finish
import NautyVerified.Proofs.RefineCore.C.BodyEntry
import NautyVerified.Proofs.Refine.TrivFoot

/-!
# `refine_core` certifies its calls: the exit side

`cert_rc`: the footprint premises at entry (the loaded fields, the regions `rcLocs`, their
bytes and their decoding, writable regions, disjointness; `C/BodyDecode.lean`), the model's
run on the decoded state, the frame `Agrees m (rcLocs n L bR) m'` and the new contents of each
written region give `RefineCore.Cert` (`Footprint.sem_of_agrees`).

`cont_rc`: memory holding the model state `s` (`Ghost`, with `refine`'s `Mem` for `lab`,
`ptn`, `*numcells`), plain `active` and `workset` and a zero scratch holds `encode` of `s` in
every written region. `run_rc`: the footprint computation on the viewed fields is the model's
`run` on the decoded state.

`workWords_exit`: the work arrays still hold `int`s and `long`s up to their capacities.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs
open Hex.GraphIso.Nauty (RefineSt Ctx)
open NautyVerified.RefineCells (byteNat natByte ints words leBytes intBytes intAt wordAt)
open NautyVerified.RefineCells.CB
open NautyVerified.Proofs.Set (longs)

set_option linter.unusedSimpArgs false

/-! ## The scratch -/

theorem encode_zeroLong :
    encode_val .Mint64 (.Vlong Int64.zero) = (List.replicate 8 (0 : Nat)).map (fun x => memval.Byte (natByte x)) := by
  rfl

theorem unsigned_88z : Ptrofs.unsigned (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)) = zOfInt 88 := by
  apply intOfZ_injective; rw [unsigned_88, intOfZ_zOfInt]

/-- The zero scratch's bytes. -/
theorem scratch_bytes {m : mem} {bR : block} (h : ScratchZero m bR) :
    Mem.loadbytes m bR (Ptrofs.unsigned (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)))
      (ZArith.BinInt.Z.of_nat 328) =
      some (((List.replicate 328 (0 : Nat)).map natByte).map memval.Byte) := by
  suffices ∀ k ≤ 41, Mem.loadbytes m bR (zOfInt 88) (zOfInt (8 * k : Nat)) =
      some ((List.replicate (8 * k) (0 : Nat)).map (fun x => memval.Byte (natByte x))) by
    rw [unsigned_88z, zofNat, List.map_map]
    exact this 41 (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact Mem.loadbytes_empty _ _ _ _ (by simp [intOfZ_zOfInt])
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := (h k (by omega)).1
    rw [encode_zeroLong] at h2
    rw [show 8 * (k + 1) = 8 * k + 8 by omega]
    have h2' : Mem.loadbytes m bR (zOfInt (88 + ((8 * k : Nat) : Int))) (zOfInt ((8 : Nat) : Int)) =
        some ((List.replicate 8 (0 : Nat)).map (fun x => memval.Byte (natByte x))) := by
      rw [show (88 : Int) + ((8 * k : Nat) : Int) = ((88 + 8 * k : Nat) : Int) by push_cast; rfl]
      exact h2
    rw [loadbytes_join h1 h2', ← List.map_append, List.replicate_append_replicate]

/-! ## The exit contents -/

/-- Memory holding the model state `s` holds `encode` of `s` in every written region. -/
theorem cont_rc {n : Nat} {L : Loc} {ctx : Ctx n} {bR : block} {m : mem} {s : RefineCore.St}
    {st : RefineSt n} {aw : Nat → Lib.Integers.int64} (hm : Mem m L ctx st aw)
    (hg : Ghost n L s st m) (hpa : PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M))
    (hpw : PlainAt m L.bS (Ptrofs.unsigned Ptrofs.zero) (8 * L.M)) (hz : ScratchZero m bR)
    (insN : List (List Nat)) :
    ∀ p ∈ (rcLocs n L bR).zip ((RefineCore.encode (parOf n L) s insN).map (·.map natByte)),
      p.1.writes = true →
      Mem.loadbytes m p.1.b (Ptrofs.unsigned p.1.ofs) (ZArith.BinInt.Z.of_nat p.1.len) =
        some (p.2.map memval.Byte) := by
  have hc := hg.corr
  have u0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := unsigned_zero'
  intro p hp hw
  simp only [RefineCore.encode, rcLocs, List.map, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hw
  · exact NautyVerified.Proofs.RefineCells.cont_int (f := s.lab)
      (hm.lab.congr fun i hi => by show _ = val.Vint (ir (s.lab i)); rw [hc.lab i hi]; rfl)
  · exact NautyVerified.Proofs.RefineCells.cont_int (f := s.ptn)
      (hm.ptn.congr fun i hi => by show _ = val.Vint (ir (s.ptn i)); rw [hc.ptn i hi]; rfl)
  · have := NautyVerified.Proofs.RefineCells.cont_int (f := fun _ => s.numcells) (n := 1)
      (hm.nc.congr fun i hi => by show _ = val.Vint (ir s.numcells); rw [hc.numcells])
    rw [ints_one] at this
    exact this
  · exact NautyVerified.Proofs.RefineCells.cont_int (f := s.count) hg.cnt
  · exact act_after (aw := fun k => Int64.repr (zOfInt (s.active k).toNat)) hg.act hpa
      fun k _ => bv64_toNat_repr _
  · have ha : ArrayAt m .Mint64 L.bS (intOfZ (Ptrofs.unsigned Ptrofs.zero))
        (longs fun k => Int64.repr (zOfInt (s.workset k).toNat)) L.M := by
      rw [u0]; exact hg.ws
    exact act_after ha hpw fun k _ => bv64_toNat_repr _
  · have ha : ArrayAt m .Mint32 L.bB (NautyVerified.Proofs.RefineCells.base Ptrofs.zero)
        (NautyVerified.Proofs.RefineCells.I32 s.bucket) (n + 2) := by
      show ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned Ptrofs.zero)) _ _
      rw [u0]; exact hg.bkt
    exact NautyVerified.Proofs.RefineCells.cont_int ha
  · have ha : ArrayAt m .Mint32 L.bW (NautyVerified.Proofs.RefineCells.base Ptrofs.zero)
        (NautyVerified.Proofs.RefineCells.I32 s.workperm) n := by
      show ArrayAt m .Mint32 L.bW (intOfZ (Ptrofs.unsigned Ptrofs.zero)) _ _
      rw [u0]; exact hg.wp
    exact NautyVerified.Proofs.RefineCells.cont_int ha
  · exact NautyVerified.Proofs.RefineCells.cont_int (f := s.posp) hg.posp
  · exact scratch_bytes hz

/-! ## The work arrays at exit -/

/-- An array whose first `k` elements are in `m'` and whose other elements no written region
reaches. -/
theorem arr_glue {m m' : mem} {ls : List Hybrid.Footprint.Loc} (hA : Hybrid.Footprint.Agrees m ls m')
    {chunk : memory_chunk} {b : block} {base : Int} {v w : Nat → val} {k cap : Nat}
    (hcs : (size_chunk_nat chunk : Int) = csize chunk) (h0 : ArrayAt m chunk b base v cap)
    (h1 : ArrayAt m' chunk b base w k) (hk : k ≤ cap)
    (hout : ∀ z : Z, base + csize chunk * k ≤ intOfZ z → intOfZ z < base + csize chunk * cap →
      ¬ Hybrid.Footprint.InWritten ls b z) :
    ArrayAt m' chunk b base (fun i => if i < k then w i else v i) cap := by
  have hp := csize_pos chunk
  refine ⟨h0.base_nonneg, h0.fits, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hik : i < k
    · rw [if_pos hik]; exact h1.load i hik
    · rw [if_neg hik]
      have e1 : csize chunk * (k : Int) ≤ csize chunk * (i : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hp)
      have e2 : csize chunk * (i : Int) + csize chunk ≤ csize chunk * cap := by
        rw [show csize chunk * (i : Int) + csize chunk = csize chunk * ((i : Int) + 1) by
          rw [Int.mul_add, Int.mul_one]]
        exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hp)
      rw [Hybrid.Footprint.Agrees.load_eq hA (fun z h1 h2 => hout z (by
        simp only [elemOfs, intOfZ_zOfInt] at h1; omega) (by
        simp only [elemOfs, intOfZ_zOfInt] at h2; omega))]
      exact h0.load i hi
  · have hv := h0.writable i hi
    unfold Mem.valid_access Mem.range_perm Mem.perm at hv ⊢
    rw [hA.access]
    exact hv

/-- Two adjacent `int` arrays. -/
theorem arr_app32 {m : mem} {b : block} {base : Int} {v w : Nat → val} {j k : Nat}
    (h0 : ArrayAt m .Mint32 b base v j) (h1 : ArrayAt m .Mint32 b (base + 4 * (j : Int)) w k) :
    ArrayAt m .Mint32 b base (fun i => if i < j then v i else w (i - j)) (j + k) := by
  have c4 : csize .Mint32 = 4 := rfl
  have e : ∀ i, j ≤ i → elemOfs .Mint32 (base + 4 * (j : Int)) (i - j) = elemOfs .Mint32 base i :=
    fun i h => by
      simp only [elemOfs, c4]
      rw [show base + 4 * (j : Int) + 4 * ((i - j : Nat) : Int) = base + 4 * (i : Int) by omega]
  refine ⟨h0.base_nonneg, by have := h1.fits; rw [c4] at this ⊢; push_cast; omega,
    fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hik : i < j
    · rw [if_pos hik]; exact h0.load i hik
    · rw [if_neg hik, ← e i (by omega)]; exact h1.load (i - j) (by omega)
  · by_cases hik : i < j
    · exact h0.writable i hik
    · rw [← e i (by omega)]; exact h1.writable (i - j) (by omega)

section
variable {n : Nat} {L : Loc} {bR : block}

theorem rcLocs_outW (hok : Ok n L) (hA : L.Apart bR) (z : Z) (hz : 4 * (n : Int) ≤ intOfZ z) :
    ¬ Hybrid.Footprint.InWritten (rcLocs n L bR) L.bW z := by
  rintro ⟨l, hl, hw, hb, h1, h2⟩
  simp only [rcLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hw
  · exact blk_ne hok 1 7 (by decide) (by decide) hb
  · exact blk_ne hok 2 7 (by decide) (by decide) hb
  · exact blk_ne hok 3 7 (by decide) (by decide) hb
  · exact blk_ne hok 4 7 (by decide) (by decide) hb
  · exact blk_ne hok 5 7 (by decide) (by decide) hb
  · exact blk_ne hok 7 8 (by decide) (by decide) hb.symm
  · exact blk_ne hok 7 9 (by decide) (by decide) hb.symm
  · simp only [unsigned_zero'] at h2; push_cast at h2; omega
  · exact blk_ne hok 7 9 (by decide) (by decide) hb.symm
  · exact hA 7 (by decide) hb.symm

theorem rcLocs_outS (hok : Ok n L) (hA : L.Apart bR) (z : Z) (hz : 8 * (L.M : Int) ≤ intOfZ z) :
    ¬ Hybrid.Footprint.InWritten (rcLocs n L bR) L.bS z := by
  rintro ⟨l, hl, hw, hb, h1, h2⟩
  simp only [rcLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hw
  · exact blk_ne hok 1 8 (by decide) (by decide) hb
  · exact blk_ne hok 2 8 (by decide) (by decide) hb
  · exact blk_ne hok 3 8 (by decide) (by decide) hb
  · exact blk_ne hok 4 8 (by decide) (by decide) hb
  · exact blk_ne hok 5 8 (by decide) (by decide) hb
  · simp only [unsigned_zero'] at h2; push_cast at h2; omega
  · exact blk_ne hok 8 9 (by decide) (by decide) hb.symm
  · exact blk_ne hok 7 8 (by decide) (by decide) hb
  · exact blk_ne hok 8 9 (by decide) (by decide) hb.symm
  · exact hA 8 (by decide) hb.symm

theorem rcLocs_outB (hok : Ok n L) (hA : L.Apart bR) (z : Z)
    (hz : 4 * (2 * (n : Int) + 2) ≤ intOfZ z) :
    ¬ Hybrid.Footprint.InWritten (rcLocs n L bR) L.bB z := by
  rintro ⟨l, hl, hw, hb, h1, h2⟩
  simp only [rcLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hw
  · exact blk_ne hok 1 9 (by decide) (by decide) hb
  · exact blk_ne hok 2 9 (by decide) (by decide) hb
  · exact blk_ne hok 3 9 (by decide) (by decide) hb
  · exact blk_ne hok 4 9 (by decide) (by decide) hb
  · exact blk_ne hok 5 9 (by decide) (by decide) hb
  · exact blk_ne hok 8 9 (by decide) (by decide) hb
  · simp only [unsigned_zero'] at h2; push_cast at h2; omega
  · exact blk_ne hok 7 9 (by decide) (by decide) hb
  · simp only at h2
    rw [pospOfs_base (by have := hok.nlt; omega)] at h2
    push_cast at h2; omega
  · exact hA 9 (by decide) hb.symm

end

/-- The work arrays at exit: the ghost's arrays below the regions' ends, the entry contents
beyond. -/
theorem workWords_exit {n : Nat} {L : Loc} {bR : block} {m m' : mem} {s : RefineCore.St}
    {st : RefineSt n} (hok : Ok n L) (hA : L.Apart bR) (hcS : L.M ≤ L.capS)
    (hcB : 2 * n + 2 ≤ L.capB) (hW : WorkWords n L m)
    (hag : Hybrid.Footprint.Agrees m (rcLocs n L bR) m') (hg : Ghost n L s st m') :
    WorkWords n L m' := by
  obtain ⟨-, ⟨vW, hvW⟩, ⟨vS, hvS⟩, ⟨vB, hvB⟩⟩ := hW
  have c4 : csize .Mint32 = 4 := rfl
  have c8 : csize .Mint64 = 8 := rfl
  have hcW := hok.capW
  refine ⟨⟨_, hg.cnt⟩, ?_, ?_, ?_⟩
  · refine ⟨fun i => if i < n then ir (s.workperm i) else vW i, ?_⟩
    refine (arr_glue hag rfl hvW hg.wp hcW fun z h1 _ => rcLocs_outW hok hA z (by
      rw [c4] at h1; omega)).congr fun i _ => ?_
    dsimp only; split <;> rfl
  · refine ⟨fun i => if i < L.M then Int64.repr (zOfInt (s.workset i).toNat) else vS i, ?_⟩
    refine (arr_glue hag rfl hvS hg.ws hcS fun z h1 _ => rcLocs_outS hok hA z (by
      rw [c8] at h1; omega)).congr fun i _ => ?_
    dsimp only; split <;> rfl
  · have hpb : intOfZ (Ptrofs.unsigned (pospOfs n)) = 0 + 4 * ((n + 2 : Nat) : Int) := by
      rw [pospOfs_base (by have := hok.nlt; omega)]; omega
    have hp : ArrayAt m' .Mint32 L.bB (0 + 4 * ((n + 2 : Nat) : Int))
        (fun i => .Vint (ir (s.posp i))) n := by rw [← hpb]; exact hg.posp
    have happ := arr_app32 hg.bkt (by simpa using hp)
    have hg1 := arr_glue hag rfl hvB happ (by omega) fun z h1 _ => rcLocs_outB hok hA z (by
      rw [c4] at h1; push_cast at h1; omega)
    refine ⟨fun i => if i < n + 2 + n then
      (if i < n + 2 then ir (s.bucket i) else ir (s.posp (i - (n + 2)))) else vB i, ?_⟩
    refine hg1.congr fun i _ => ?_
    dsimp only; split
    · split <;> rfl
    · rfl

/-! ## The footprint computation -/

/-- The footprint computation on the viewed arguments and fields is the model's `run` on the
decoded entry state. -/
theorem run_rc {vs : List val} {ins : List (List byte)} {n : Nat} {L : Loc} {sE sF : RefineCore.St}
    {c : Int} (h10 : vs[10]? = some (.Vint (ir L.level))) (h11 : vs[11]? = some (.Vint (ir L.M)))
    (h12 : vs[12]? = some (.Vint (ir n))) (hlev : L.level < 2147483648) (hM : L.M < 2147483648)
    (hn : n < 2147483648)
    (hdec : RefineCore.decode (L.level : Int) (L.M : Int) (n : Int) (ins.map (·.map byteNat)) =
      some (parOf n L, sE))
    (hrun : RefineCore.run (parOf n L) sE = some (c, sF)) :
    RefineCore.spec.run vs ins = some (.Vint (ir c),
      (RefineCore.encode (parOf n L) sF (ins.map (·.map byteNat))).map (·.map natByte)) := by
  simp only [RefineCore.spec, RefineCore.callRun, h10, h11, h12]
  rw [signed_ir hlev, signed_ir hM, signed_ir hn]
  simp only [RefineCore.onBytes, hdec, hrun, Option.map_some]

/-- The new contents have the regions' lengths. -/
theorem len_rc {n : Nat} {L : Loc} {bR : block} (s : RefineCore.St) (insN : List (List Nat)) :
    ∀ p ∈ (rcLocs n L bR).zip ((RefineCore.encode (parOf n L) s insN).map (·.map natByte)),
      p.1.writes = true → p.2.length = p.1.len := by
  intro p hp hw
  simp only [RefineCore.encode, rcLocs, List.map, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hw
  all_goals (simp only [List.length_map, length_ints, length_words, length_intBytes,
    List.length_replicate, RefineCore.scratchLen]; try rfl)

/-- The footprint premises at entry (`C/BodyDecode.lean` proves them from `CorePre`). -/
def RcEntry {n : Nat} (m : mem) (L : Loc) (bR : block) (lab ptn : Array Nat) (numcells : Nat)
    (aw : Nat → Lib.Integers.int64) : Prop :=
  ∃ ptrs : List val,
    Hybrid.Footprint.loadFields m ([.Vptr bR Ptrofs.zero] : List val) RefineCore.fields = some ptrs ∧
    Hybrid.Footprint.locate (([.Vptr bR Ptrofs.zero] : List val) ++ ptrs)
      (RefineCore.spec.regions ((([.Vptr bR Ptrofs.zero] : List val) ++ ptrs).map Hybrid.Footprint.view)) =
        some (rcLocs n L bR) ∧
    ((([.Vptr bR Ptrofs.zero] : List val) ++ ptrs).map Hybrid.Footprint.view)[10]? = some (.Vint (ir L.level)) ∧
    ((([.Vptr bR Ptrofs.zero] : List val) ++ ptrs).map Hybrid.Footprint.view)[11]? = some (.Vint (ir L.M)) ∧
    ((([.Vptr bR Ptrofs.zero] : List val) ++ ptrs).map Hybrid.Footprint.view)[12]? = some (.Vint (ir n)) ∧
    Hybrid.Footprint.Disjoint (Hybrid.Footprint.fieldLocs ([.Vptr bR Ptrofs.zero] : List val) RefineCore.spec.fields ++
      rcLocs n L bR) ∧
    (∀ l ∈ rcLocs n L bR, l.writes = true → Mem.range_perm m l.b (Ptrofs.unsigned l.ofs)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len)) .Cur .Writable) ∧
    ∃ (ins : List (List byte)) (sE : RefineCore.St) (wsv : Nat → Lib.Integers.int64),
      Hybrid.Footprint.readAll m (rcLocs n L bR) = some ins ∧
      RefineCore.decode (L.level : Int) (L.M : Int) (n : Int) (ins.map (·.map byteNat)) =
        some (parOf n L, sE) ∧
      ArrayAt m .Mint64 L.bS 0 (fun i => .Vlong (wsv i)) L.capS ∧
      (∀ i < n, sE.lab i = (lab[i]! : Int)) ∧ (∀ i < n, sE.ptn i = (ptn[i]! : Int)) ∧
      sE.numcells = (numcells : Int) ∧ (∀ k < L.M, sE.active k = bv64 (aw k)) ∧
      (∀ k < L.M, sE.workset k = bv64 (wsv k)) ∧ RefineCore.Dom (parOf n L) sE

variable {xi : ExternalCalls}

/-- `refine_core`'s entry temporaries. -/
abbrev rcEntry (bR : block) : temp_env :=
  PTree.set dense.id.«r» (.Vptr bR Ptrofs.zero) (create_undef_temps dense.fn.refine_core.fn_temps)

/-- `refine_core` meets `refineCoreSpec`, given the footprint premises at entry. -/
theorem refineCore_satisfies_of
    (hE : ∀ {n : Nat} {m : mem} {L : Loc} {bR : block} {ctx : Ctx n} {lab ptn : Array Nat}
      {active : Hex.GraphIso.Nauty.VSet n} {numcells : Nat} {aw : Nat → Lib.Integers.int64},
      CorePre m L bR ctx lab ptn active numcells aw → RcEntry (n := n) m L bR lab ptn numcells aw) :
    RefineCoreSat xi := by
  intro n L bR ctx lab ptn active numcells aw
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = rcEntry bR ∧ m = m₀) ?_ ?_ (record := ?_)
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, rcEntry bR, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hpre⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    have hok := hpre.ok
    have hcS := hpre.capS
    have hcB := hpre.capB
    have hA : L.Apart bR := fun i h => hpre.apart _ (List.getElem_mem _)
    obtain ⟨ptrs, hfetch, hloc, h10, h11, h12, hdis, hwr, ins, sE, wsv, hread, hdec, hws0, hlab,
      hptn, hnc, hact, hws, hdom⟩ := hE hpre
    rw [dense.fn.refine_core.fn_body_eq, coreBody_eq]
    refine wp_corePrelude (ls := rcLocs n L bR) (temps_gss _ _ _) hpre sE wsv hws0 hlab hptn hnc
      hact hws rc_cnt rc_wp rc_bkt rc_posp rc_act rc_ws ?_
    intro le1 m1 cnt hentry hd1 hx1 hg1 hi1 hagB1 hpw1 hu1 hk1
    apply wp_seq
    refine wp_mainLoopCG hok hA hcS hpre.symm hd1 hx1 hg1 hi1 hagB1.1 hpw1 ?_
    intro le2 m2 s' hd2 hx2 hg2 hi2 hloop hag2 hpw2 hu2 hk2
    simp only [seqPost]
    refine wp_finishC hok hd2 (hpre.scratch.w.keep (hk1.trans hk2)) hx2.fields hag2 ?_
    intro m3 hz3 hu3 hk3 hag3 hF3
    simp only [Post.after, E0_append]
    obtain ⟨aw2, hm2, -⟩ := hd2
    have hm3 := hm2.unchAt hok hA hu3
    have hg3 := hg2.unch hu3 (hA 5 (by decide)) (hA 4 (by decide)) (hA 9 (by decide))
      (hA 7 (by decide)) (hA 8 (by decide))
    have hpa3 := PlainAt.unch hu3 (hA 5 (by decide)) _ _ hx2.act
    have hpw3 := PlainAt.unch hu3 (hA 8 (by decide)) _ _ hpw2
    have hc := hg2.corr
    -- the model's run
    have hnc0 : ¬ s'.numcells < 0 := by rw [hc.numcells]; omega
    have hmash : RefineCells.mash s'.longcode s'.numcells.toNat =
        Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.refineLoop ctx L.level (4 * n + 8) (initSt lab ptn active numcells)).longcode
          (Hex.GraphIso.Nauty.refineLoop ctx L.level (4 * n + 8) (initSt lab ptn active numcells)).numcells := by
      rw [hc.longcode, hc.numcells, Int.toNat_natCast]; rfl
    have hrun : RefineCore.run (parOf n L) sE = some
        (((RefineCells.mash s'.longcode s'.numcells.toNat % 32767 : Nat) : Int),
          { s' with longcode := RefineCells.mash s'.longcode s'.numcells.toNat }) := by
      rw [RefineCore.run_eq hdom, hentry]
      simp only [Option.bind_some]
      rw [show (parOf n L).n = n from rfl, hloop]
      simp only [Option.bind_some, hnc0, ite_false]
    have hran := run_rc (vs := (([.Vptr bR Ptrofs.zero] : List val) ++ ptrs).map Hybrid.Footprint.view) h10 h11 h12
      hok.levlt (by have := hok.Mlt; omega) (by have := hok.nlt; omega) hdec hrun
    rw [hmash] at hran
    refine ⟨rfl, rfl, ⟨aw2, ⟨hm3.graph, hm3.lab, hm3.ptn, hm3.nc, hm3.act, hm3.actRep, hm3.cnt, hm3.dW,
      hm3.dS, hm3.dB, hm3.bit, hm3.bytes, hm3.left⟩⟩, (hu1.trans hu2).trans (hu3.mono fun _ h => .inr h),
      (hk1.trans hk2).trans hk3, hF3, hz3,
      workWords_exit hok hA hcS hcB hpre.words hag3 hg3, ?_⟩
    exact Hybrid.Footprint.sem_of_agrees (S := RefineCore.spec)
      (fun a ha => by simp at ha; subst ha; trivial) hfetch hloc hdis hread hran
      (by simp [RefineCore.encode, rcLocs])
      (fun p hp hw => ⟨len_rc _ _ p hp hw, hwr p.1 (List.of_mem_zip hp).1 hw⟩) hag3
      (cont_rc hm3 hg3 hpa3 hpw3 hz3 _)
  · intro R hR heq args m t v m' _ hpost
    simp only [recordedFunctions, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact ⟨hpost.1, hpost.2.2.2.2.2.2.2.2⟩
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)

end NautyVerified.Proofs.Refine
