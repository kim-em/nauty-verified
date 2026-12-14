import NautyVerified.Proofs.RefineCore.C.TrivInv

/-!
# What a certified call of `refine_cells` leaves

As `TrivInv.lean` for `refine_trivial`: from the callee's certificate (`RefineCells.Cert`) at
the call memory, the exit memory holds the encoding of the frozen model's result
`RefineCells.run` on the decoded entry state (`cells_out`), and `nontrivial_eq` writes the
decoded entry state as the cut contents `RefineCore.nontrivial` hands the model.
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

/-- The entry state `refine_cells` decodes from the call's bytes (`run_cells`' state). -/
def cellsSt {n : Nat} (L : Loc) (st : RefineSt n) (aw : Nat → Lib.Integers.int64)
    (cv bv wv pv : Nat → Lib.Integers.int) (lc : Nat) : RefineCells.St :=
  { lab := intAt (ints (fun i => (bv32 (ir (st.lab[i]! : Int))).toInt) n),
    ptn := intAt (ints (fun i => (bv32 (ir (st.ptn[i]! : Int))).toInt) n),
    count := intAt (ints (fun i => (bv32 (cv i)).toInt) n),
    bucket := intAt (ints (fun i => (bv32 (bv i)).toInt) (n + 2)),
    workperm := intAt (ints (fun i => (bv32 (wv i)).toInt) n),
    active := wordAt (words (fun i => bv64 (aw i)) L.M),
    numcells := intAt (ints (fun _ => (bv32 (ir (st.numcells : Int))).toInt) 1) 0,
    hint := intAt (leBytes 4 (bv32 (ir st.hint)).toNat ++ leBytes 4 (bv32 (ir st.maxpos)).toNat) 0,
    maxpos := intAt (leBytes 4 (bv32 (ir st.hint)).toNat ++ leBytes 4 (bv32 (ir st.maxpos)).toNat) 1,
    longcode := lc,
    posp := intAt (ints (fun i => (bv32 (pv i)).toInt) n) }

/-- The footprint computation at the call, from the model's run on the decoded state. -/
theorem run_cellsE {n : Nat} {L : Loc} {st st1 : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv pv : Nat → Lib.Integers.int} {lo w : Nat}
    {ins : List (List byte)} {bN : block} {oN : ptrofs} (hok : Ok n L) (hlo : lo + w ≤ L.M)
    (hc1 : st1.longcode < 32768)
    (hins : ins.map (·.map byteNat) = cellsIns L st aw w2 cv bv wv (ir st.hint) (ir st.maxpos) pv)
    {c : RefineCells.St}
    (hrun : RefineCells.run (cellsPar n L lo w w2) (cellsSt L st aw cv bv wv pv st1.longcode) = some c) :
    RefineCells.spec.run (([.Vptr bN oN] : List val) ++ cellsPtrs L st1 lo w |>.map
        Hybrid.Footprint.view) ins =
      some (.Vlong (lr c.longcode),
        (RefineCells.encode (cellsPar n L lo w w2) c (cellsIns L st aw w2 cv bv wv (ir st.hint)
          (ir st.maxpos) pv)).map (·.map natByte)) := by
  have hn := hok.nlt
  have hMl := hok.Mlt
  have hlev := hok.levlt
  simp only [RefineCells.spec, RefineCells.callRun, cellsPtrs, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, Hybrid.Footprint.view, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [hins, signed_ir hlev, signed_ir (show L.M < 2147483648 by omega), signed_ir (show n < 2147483648 by omega),
    signed_ir (show lo < 2147483648 by omega), signed_ir (show w < 2147483648 by omega),
    signed_lr' (by omega) (by omega)]
  simp only [RefineCells.onBytes, cellsIns, RefineCells.decode]
  rw [ite_eq_left_iff.2 fun h => absurd ⟨by omega, by omega, by omega, by omega, by omega⟩ h]
  change Option.map _ (Option.map (fun s' => (s'.longcode, RefineCells.encode (cellsPar n L lo w w2) s' _))
    (RefineCells.run (cellsPar n L lo w w2) (cellsSt L st aw cv bv wv pv st1.longcode))) = _
  rw [hrun]
  rfl

/-- What a certified call of `refine_cells` leaves: the model's result `c` on the decoded
entry state, in every written region. -/
theorem cells_out {n : Nat} {L : Loc} {ctx : Ctx n} {st st1 : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv pv : Nat → Lib.Integers.int} {lo w : Nat}
    {m m' : mem} {v : val} {sg : Senv.t} {bN : block} {oN : ptrofs} {c : RefineCells.St}
    (hfit : intOfZ (Ptrofs.unsigned oN) + 112 < 2 ^ 64) (hok : Ok n L) (hm : Mem m L ctx st aw)
    (hlo : lo + w ≤ L.M) (hc1 : st1.longcode < 32768) (hC : StructOk bN oN 14 m)
    (hf : FieldsAtB bN oN m (cellsFields L st1 lo w)) (hh : st1.hint = st.hint)
    (hmx : st1.maxpos = st.maxpos)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hW : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (wv i)) n)
    (hB : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (bv i)) (n + 2))
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M)
    (hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n)
    (hrun : RefineCells.run (cellsPar n L lo w w2) (cellsSt L st aw cv bv wv pv st1.longcode) = some c)
    (hcert : RefineCells.Cert sg [.Vptr bN oN] m v m') :
    v = .Vlong (lr c.longcode) ∧
    ArrayAt m' .Mint32 L.bl L.lb (fun i => .Vint (ir (c.lab i))) n ∧
    ArrayAt m' .Mint32 L.bp L.pb (fun i => .Vint (ir (c.ptn i))) n ∧
    ArrayAt m' .Mint32 L.bn L.nb (fun _ => .Vint (ir c.numcells)) 1 ∧
    ArrayAt m' .Mint32 L.bc L.cb (fun i => .Vint (ir (c.count i))) n ∧
    ArrayAt m' .Mint64 L.ba L.ab (fun i => .Vlong (Int64.repr (zOfInt (c.active i).toNat))) L.M ∧
    ArrayAt m' .Mint32 L.bB 0 (fun i => .Vint (ir (c.bucket i))) (n + 2) ∧
    ArrayAt m' .Mint32 L.bW 0 (fun i => .Vint (ir (c.workperm i))) n ∧
    ArrayAt m' .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (ir (c.posp i))) n ∧
    Mem.load .Mint32 m' bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 92)) = some (.Vint (ir c.hint)) ∧
    Mem.load .Mint32 m' bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 96)) = some (.Vint (ir c.maxpos)) := by
  have hn := hok.nlt
  have hMl := hok.Mlt
  have h92 := hf (92, .Mint32, .Vint (ir st1.hint)) (by simp [cellsFields])
  have h96 := hf (96, .Mint32, .Vint (ir st1.maxpos)) (by simp [cellsFields])
  rw [hh] at h92
  rw [hmx] at h96
  obtain ⟨ins, hread, hins⟩ := readAll_cellsAt (st := st) hfit hok hm hc hW hB hS h92 h96 hP
  have hran := run_cellsE (bN := bN) (oN := oN) hok hlo hc1 hins hrun
  obtain ⟨m'', hsem, hsame⟩ := hcert
  cases hsem with
  | exec _ _ _ ptrs locs ins' res outs _ _ fetched located disjoint read ran written =>
  rw [show RefineCells.spec.fields = RefineCells.fields from rfl, loadFields_cells hfit hf] at fetched
  obtain rfl := Option.some.inj fetched
  rw [locate_cells _ _ _ _ _ _ (by omega) (by omega)] at located
  obtain rfl := Option.some.inj located
  rw [hread] at read
  obtain rfl := Option.some.inj read
  rw [hran] at ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ran)
  have d : Hybrid.Footprint.Disjoint (cellsLocsAt (hmLoc bN oN) L n) := (List.pairwise_append.1 disjoint).2.1
  have hlb := fun p hp hw => (hsame.loadbytes _ _ _).trans
    (Hybrid.Footprint.writeAll_loadbytes written d p hp hw)
  have hacc : ∀ b c o, Mem.valid_access m c b o .Writable → Mem.valid_access m' c b o .Writable :=
    fun _ _ _ hv => hsame.valid_access.2
      ⟨fun z hz => (Hybrid.Footprint.writeAll_perm written _ _ _ _).1 (hv.1 z hz), hv.2⟩
  rw [← unsigned_zero_int] at hW hB hS
  have lab' := arr32_after hm.lab (hacc _) (hlb (⟨L.bl, L.lofs, 4 * n, true, false⟩,
    (ints c.lab n).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have ptn' := arr32_after hm.ptn (hacc _) (hlb (⟨L.bp, L.pofs, 4 * n, true, false⟩,
    (ints c.ptn n).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have nc' := arr32_after (k := 1) (f := fun _ => c.numcells) hm.nc (hacc _)
    (by rw [ints_one]; exact hlb (⟨L.bn, L.nofs, 4, true, false⟩,
      (intBytes c.numcells).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have cnt' := arr32_after hc (hacc _) (hlb (⟨L.bc, L.cofs, 4 * n, true, false⟩,
    (ints c.count n).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have act' := arr64_after hm.act (hacc _) (hlb (⟨L.ba, L.aofs, 8 * L.M, true, true⟩,
    (words c.active L.M).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have bkt' := arr32_after hB (hacc _) (hlb (⟨L.bB, Ptrofs.zero, 4 * (n + 2), true, false⟩,
    (ints c.bucket (n + 2)).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have wp' := arr32_after hW (hacc _) (hlb (⟨L.bW, Ptrofs.zero, 4 * n, true, false⟩,
    (ints c.workperm n).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have posp' := arr32_after hP (hacc _) (hlb (⟨L.bB, pospOfs n, 4 * n, true, false⟩,
    (ints c.posp n).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  obtain ⟨lh, lm⟩ := load_after hfit (hC.dvd8 (by decide)) (hlb (hmLoc bN oN,
    (intBytes c.hint ++ intBytes c.maxpos).map natByte)
    (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  rw [unsigned_zero_int] at bkt' wp'
  exact ⟨rfl, lab', ptn', nc', cnt', act', bkt', wp', posp', lh, lm⟩

/-! ## The model's nontrivial pass on the call's contents -/

/-- The model's workset after `EMPTYSET` and the splitter's labels. -/
abbrev wsOf (P : RefineCore.Par) (split1 split2 : Nat) (s : RefineCore.St) : Nat → BitVec 64 :=
  RefineCore.addLabs s.lab (split2 + 1 - split1) split1
    (fun k => if k < P.m then 0 else s.workset k)

theorem intAt_hm (h x : Int) :
    intAt (leBytes 4 (bv32 (ir h)).toNat ++ leBytes 4 (bv32 (ir x)).toNat) 0 = RefineCore.wrap32 h ∧
    intAt (leBytes 4 (bv32 (ir h)).toNat ++ leBytes 4 (bv32 (ir x)).toNat) 1 = RefineCore.wrap32 x := by
  have e : leBytes 4 (bv32 (ir h)).toNat ++ leBytes 4 (bv32 (ir x)).toNat =
      ints (fun i => if i = 0 then (bv32 (ir h)).toInt else (bv32 (ir x)).toInt) 2 := by
    rw [← ints_two, ← NautyVerified.Proofs.RefineCells.intBytes_bv32,
      ← NautyVerified.Proofs.RefineCells.intBytes_bv32]
    simp
  rw [e, RefineCore.intAt_ints, RefineCore.intAt_ints]
  refine ⟨?_, ?_⟩ <;> simp only [RefineCore.cutI, Nat.reduceLT, Nat.one_ne_zero, ↓reduceIte,
    toInt_bv32_ir, wrap32_wrap32]

theorem cellsPar_eq (n : Nat) (L : Loc) (lo w : Nat) (w2 : Nat → Lib.Integers.int64)
    (ws : Nat → BitVec 64) (hws : ∀ k < L.M, bv64 (w2 k) = ws k) :
    cellsPar n L lo w w2 = ⟨(parOf n L).n, (parOf n L).m, lo, w, (parOf n L).level,
      RefineCore.cutW ((parOf n L).m * (parOf n L).n) (parOf n L).g, RefineCore.cutW (parOf n L).m ws⟩ := by
  simp only [cellsPar, parOf, cutW_wordAt]
  rw [show wordAt (words (fun i => bv64 (w2 i)) L.M) = RefineCore.cutW L.M (fun i => bv64 (w2 i)) from
    funext (RefineCore.wordAt_words _ _), cutW_congr hws]

/-- `RefineCore.nontrivial` on a model state `s` held at the call, with the workset `w2` and
its window `lo`, `w` as the model computes them, is the callee's model run `c` on the
decoded entry state, cut. -/
theorem nontrivial_eq {n : Nat} {L : Loc} {st st1 : RefineSt n} {aw w2 : Nat → Lib.Integers.int64}
    {split1 split2 lo w : Nat} {s : RefineCore.St} (hc : RefineCore.Corr L.M s st)
    (hact : ∀ k < L.M, s.active k = bv64 (aw k))
    (hws : ∀ k < L.M, bv64 (w2 k) = wsOf (parOf n L) split1 split2 s k)
    (hlo : lo = RefineCore.lowNZ (wsOf (parOf n L) split1 split2 s) L.M 0)
    (hw : w = RefineCore.highNZ (wsOf (parOf n L) split1 split2 s) L.M L.M - lo)
    (hlc : st1.longcode = RefineCells.mash s.longcode (split2 + 1 - split1))
    {c : RefineCells.St}
    (hrun : RefineCells.run (cellsPar n L lo w w2)
      (cellsSt L st aw (fun i => ir (s.count i)) (fun i => ir (s.bucket i))
        (fun i => ir (s.workperm i)) (fun i => ir (s.posp i)) st1.longcode) = some c) :
    RefineCore.nontrivial (parOf n L) split1 split2 s = some
      { s with workset := wsOf (parOf n L) split1 split2 s,
               lab := RefineCore.cutI n c.lab, ptn := RefineCore.cutI n c.ptn,
               count := RefineCore.cutI n c.count, bucket := RefineCore.cutI (n + 2) c.bucket,
               workperm := RefineCore.cutI n c.workperm, active := RefineCore.cutW L.M c.active,
               numcells := RefineCore.wrap32 c.numcells, hint := RefineCore.wrap32 c.hint,
               maxpos := RefineCore.wrap32 c.maxpos, longcode := c.longcode,
               posp := RefineCore.cutI n c.posp } := by
  have hS : cellsSt L st aw (fun i => ir (s.count i)) (fun i => ir (s.bucket i))
      (fun i => ir (s.workperm i)) (fun i => ir (s.posp i)) st1.longcode =
      ⟨RefineCore.cutI n s.lab, RefineCore.cutI n s.ptn, RefineCore.cutI n s.count,
       RefineCore.cutI (n + 2) s.bucket, RefineCore.cutI n s.workperm,
       RefineCore.cutW L.M s.active, RefineCore.wrap32 s.numcells, RefineCore.wrap32 s.hint,
       RefineCore.wrap32 s.maxpos, RefineCells.mash s.longcode (split2 + 1 - split1),
       RefineCore.cutI n s.posp⟩ := by
    simp only [cellsSt, intAt_ints_ir, intAt_ints1_ir, (intAt_hm _ _).1, (intAt_hm _ _).2]
    rw [show wordAt (words (fun i => bv64 (aw i)) L.M) = RefineCore.cutW L.M (fun i => bv64 (aw i)) from
      funext (RefineCore.wordAt_words _ _)]
    rw [RefineCells.St.mk.injEq]
    refine ⟨cutI_congr fun i hi => by rw [hc.lab i hi], cutI_congr fun i hi => by rw [hc.ptn i hi],
      rfl, rfl, rfl, cutW_congr fun k hk => (hact k hk).symm, by rw [hc.numcells], by rw [hc.hint],
      by rw [hc.maxpos], hlc, rfl⟩
  rw [cellsPar_eq n L lo w w2 _ hws, hS] at hrun
  subst hw
  subst hlo
  have e1 : (parOf n L).m = L.M := rfl
  have e2 : (parOf n L).n = n := rfl
  simp only [RefineCore.nontrivial, wsOf, e1, e2] at hrun ⊢
  rw [hrun]
