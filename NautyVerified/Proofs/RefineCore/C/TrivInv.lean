import NautyVerified.Proofs.Refine.TrivFoot
import NautyVerified.Proofs.RefineCore.Cut
import NautyVerified.Proofs.RefineCore.CutEnc
import NautyVerified.Proofs.RefineCore.Corr

/-!
# What a certified call of `refine_trivial` leaves

`refine_core` calls `refine_trivial` as a footprint call. From the callee's certificate
(`RefineTrivial.Cert`) at the call memory, and the call memory's contents, the exit memory
holds exactly the encoding of the frozen model's result `RefineTrivial.run` on the decoded
entry state (`triv_out`). `trivSt_cut` writes the decoded entry state as the cut contents
`RefineCore.trivial` hands the model.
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

set_option linter.unusedSimpArgs false

/-! ## Wrapping -/

theorem toInt_bv32_ir (x : Int) : (bv32 (ir x)).toInt = RefineCore.wrap32 x := by
  rw [bv32_ir, BitVec.toInt_ofInt]
  simp only [RefineCore.wrap32, Int.bmod]
  rw [show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 from rfl, show ((2 : Int) ^ 32 + 1) / 2 = 2 ^ 31 from rfl]

theorem wrap32_wrap32 (x : Int) : RefineCore.wrap32 (RefineCore.wrap32 x) = RefineCore.wrap32 x := by
  have h0 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  have h1 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
  simp only [RefineCore.wrap32]
  split <;> split <;> omega

theorem ir_wrap32 (x : Int) : ir (RefineCore.wrap32 x) = ir x := by
  rw [← ir_emod (RefineCore.wrap32 x), RefineCore.wrap32_emod, ir_emod]

theorem cutI_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i < n, RefineCore.wrap32 (f i) = RefineCore.wrap32 (g i)) :
    RefineCore.cutI n f = RefineCore.cutI n g := by
  funext i; simp only [RefineCore.cutI]; split
  · exact h i ‹_›
  · rfl

theorem cutW_congr {m : Nat} {f g : Nat → BitVec 64} (h : ∀ k < m, f k = g k) :
    RefineCore.cutW m f = RefineCore.cutW m g := by
  funext k; simp only [RefineCore.cutW]; split
  · exact h k ‹_›
  · rfl

theorem cutI_cutI (n : Nat) (f : Nat → Int) :
    RefineCore.cutI n (RefineCore.cutI n f) = RefineCore.cutI n f :=
  cutI_congr fun i hi => by simp only [RefineCore.cutI, ite_eq_left hi, wrap32_wrap32]

theorem cutW_cutW (m : Nat) (f : Nat → BitVec 64) :
    RefineCore.cutW m (RefineCore.cutW m f) = RefineCore.cutW m f :=
  cutW_congr fun k hk => by simp only [RefineCore.cutW, ite_eq_left hk]

/-- An `int` array of `ir` values decodes to the cut contents. -/
theorem intAt_ints_ir (n : Nat) (f : Nat → Int) :
    intAt (ints (fun i => (bv32 (ir (f i))).toInt) n) = RefineCore.cutI n f := by
  funext i
  rw [RefineCore.intAt_ints]
  exact congrFun (cutI_congr fun i _ => by rw [toInt_bv32_ir, wrap32_wrap32]) i

theorem intAt_leBytes_ir (x : Int) : intAt (leBytes 4 (bv32 (ir x)).toNat) 0 = RefineCore.wrap32 x := by
  rw [← NautyVerified.Proofs.RefineCells.intBytes_bv32, RefineCore.wrap32_eq, toInt_bv32_ir,
    wrap32_wrap32]

theorem intAt_ints1_ir (x : Int) :
    intAt (ints (fun _ => (bv32 (ir x)).toInt) 1) 0 = RefineCore.wrap32 x := by
  rw [RefineCore.intAt_ints]
  simp only [RefineCore.cutI, ite_eq_left (show 0 < 1 by decide), toInt_bv32_ir, wrap32_wrap32]

/-! ## The run -/

open NautyVerified.RefineTrivial (Par St)

/-- The footprint computation at the call, from the model's run on the decoded state. -/
theorem run_trivE {bN : block} {oN : ptrofs} {n : Nat} {L : Loc} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {cv pv : Nat → Lib.Integers.int} {split1 : Nat}
    {ins : List (List byte)} (hok : Ok n L) (hsp : split1 < n) (hcode : st.longcode < 32768)
    (hins : ins.map (·.map byteNat) = trivIns L st aw cv pv) {t : St}
    (hrun : RefineTrivial.run (trivPar n L split1) (trivSt L st aw cv pv) = some t) :
    RefineTrivial.spec.run (([.Vptr bN oN] : List val) ++ trivPtrs L st split1 |>.map
        Hybrid.Footprint.view) ins =
      some (.Vlong (lr t.longcode),
        (RefineTrivial.encode (trivPar n L split1) t (trivIns L st aw cv pv)).map (·.map natByte)) := by
  have hn := hok.nlt
  have hMl := hok.Mlt
  have hlev := hok.levlt
  simp only [RefineTrivial.spec, RefineTrivial.callRun, trivPtrs, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, Hybrid.Footprint.view, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [hins, signed_ir hlev, signed_ir (show L.M < 2147483648 by omega),
    signed_ir (show n < 2147483648 by omega), signed_ir (show split1 < 2147483648 by omega),
    signed_lr' (by omega) (by omega)]
  simp only [RefineTrivial.onBytes, trivIns, RefineTrivial.decode]
  rw [ite_eq_left_iff.2 fun h => absurd ⟨by omega, by omega, by omega, by omega⟩ h]
  change Option.map _ (Option.map (fun s' => (s'.longcode, RefineTrivial.encode (trivPar n L split1) s' _))
    (RefineTrivial.run (trivPar n L split1) (trivSt L st aw cv pv))) = _
  rw [hrun]
  rfl

/-! ## The exit memory -/

/-- A 4-byte `int` region holding `intBytes h` loads `ir h`. -/
theorem load_int_after {m : mem} {h : Int} {b : block} {o : Z}
    (hal : (4 : Int) ∣ intOfZ o)
    (hl : Mem.loadbytes m b o (ZArith.BinInt.Z.of_nat 4) =
      some (((intBytes h).map natByte).map memval.Byte)) :
    Mem.load .Mint32 m b o = some (.Vint (ir h)) := by
  rw [List.map_map] at hl
  change Mem.loadbytes m b o (size_chunk .Mint32) = some (toMem (intBytes h)) at hl
  have hd : ZArith.BinInt.Z.divide (align_chunk .Mint32) o := by
    obtain ⟨q, hq⟩ := hal
    refine ⟨zOfInt q, ?_⟩
    apply intOfZ_injective
    have h4 : intOfZ (align_chunk .Mint32) = 4 := rfl
    simp only [ZArith.BinInt.Z.mul, intOfZ_mul, h4, intOfZ_zOfInt, hq, Int.mul_comm]
  rw [load32_of_bytes (intBytes_lt h) hl hd, le_intBytes, ir_emod]

/-- What a certified call of `refine_trivial` leaves: the model's result `t` on the decoded
entry state, in every written region. -/
theorem triv_out {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {cv pv : Nat → Lib.Integers.int} {split1 : Nat}
    {m m' : mem} {v : val} {sg : Senv.t} {bN : block} {oN : ptrofs} {t : St}
    (hfit : intOfZ (Ptrofs.unsigned oN) + 88 < 2 ^ 64) (hok : Ok n L) (hm : Mem m L ctx st aw)
    (hsp : split1 < n) (hcode : st.longcode < 32768) (hC : StructOk bN oN 11 m)
    (hf : FieldsAtB bN oN m (trivFields L st split1))
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hp : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n)
    (hrun : RefineTrivial.run (trivPar n L split1) (trivSt L st aw cv pv) = some t)
    (hcert : RefineTrivial.Cert sg [.Vptr bN oN] m v m') :
    v = .Vlong (lr t.longcode) ∧
    ArrayAt m' .Mint32 L.bl L.lb (fun i => .Vint (ir (t.lab i))) n ∧
    ArrayAt m' .Mint32 L.bp L.pb (fun i => .Vint (ir (t.ptn i))) n ∧
    ArrayAt m' .Mint32 L.bn L.nb (fun _ => .Vint (ir t.numcells)) 1 ∧
    ArrayAt m' .Mint32 L.bc L.cb (fun i => .Vint (ir (t.count i))) n ∧
    ArrayAt m' .Mint64 L.ba L.ab (fun i => .Vlong (Int64.repr (zOfInt (t.active i).toNat))) L.M ∧
    ArrayAt m' .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (ir (t.posp i))) n ∧
    Mem.load .Mint32 m' bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 72)) = some (.Vint (ir t.hint)) := by
  have hn := hok.nlt
  have hMl := hok.Mlt
  obtain ⟨ins, hread, hins⟩ := readAll_triv (bN := bN) hfit hok hm hc
    (hf (72, .Mint32, .Vint (ir st.hint)) (by simp [trivFields])) hp
  have hran := run_trivE (bN := bN) (oN := oN) hok hsp hcode hins hrun
  obtain ⟨m'', hsem, hsame⟩ := hcert
  cases hsem with
  | exec _ _ _ ptrs locs ins' res outs _ _ fetched located disjoint read ran written =>
  rw [show RefineTrivial.spec.fields = RefineTrivial.fields from rfl, loadFields_triv hfit hf] at fetched
  obtain rfl := Option.some.inj fetched
  rw [locate_triv _ _ _ _ _ (by omega) (by omega)] at located
  obtain rfl := Option.some.inj located
  rw [hread] at read
  obtain rfl := Option.some.inj read
  rw [hran] at ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ran)
  have d : Hybrid.Footprint.Disjoint (trivLocsAt (hintLoc bN oN) L n) :=
    (List.pairwise_append.1 disjoint).2.1
  have hlb := fun p hp hw => (hsame.loadbytes _ _ _).trans
    (Hybrid.Footprint.writeAll_loadbytes written d p hp hw)
  have hacc : ∀ b c o, Mem.valid_access m c b o .Writable → Mem.valid_access m' c b o .Writable :=
    fun _ _ _ hv => hsame.valid_access.2
      ⟨fun z hz => (Hybrid.Footprint.writeAll_perm written _ _ _ _).1 (hv.1 z hz), hv.2⟩
  have lab' := arr32_after hm.lab (hacc _) (hlb (⟨L.bl, L.lofs, 4 * n, true, false⟩,
    (ints t.lab n).map natByte) (by simp [trivLocsAt, RefineTrivial.encode, trivPar]) rfl)
  have ptn' := arr32_after hm.ptn (hacc _) (hlb (⟨L.bp, L.pofs, 4 * n, true, false⟩,
    (ints t.ptn n).map natByte) (by simp [trivLocsAt, RefineTrivial.encode, trivPar]) rfl)
  have nc' := arr32_after (k := 1) (f := fun _ => t.numcells) hm.nc (hacc _)
    (by rw [ints_one]; exact hlb (⟨L.bn, L.nofs, 4, true, false⟩,
      (intBytes t.numcells).map natByte) (by simp [trivLocsAt, RefineTrivial.encode, trivPar]) rfl)
  have cnt' := arr32_after hc (hacc _) (hlb (⟨L.bc, L.cofs, 4 * n, true, false⟩,
    (ints t.count n).map natByte) (by simp [trivLocsAt, RefineTrivial.encode, trivPar]) rfl)
  have act' := arr64_after hm.act (hacc _) (hlb (⟨L.ba, L.aofs, 8 * L.M, true, true⟩,
    (words t.active L.M).map natByte) (by simp [trivLocsAt, RefineTrivial.encode, trivPar]) rfl)
  have posp' := arr32_after hp (hacc _) (hlb (⟨L.bB, pospOfs n, 4 * n, true, false⟩,
    (ints t.posp n).map natByte) (by simp [trivLocsAt, RefineTrivial.encode, trivPar]) rfl)
  have hh := hlb (hintLoc bN oN, (intBytes t.hint).map natByte)
    (by simp [trivLocsAt, RefineTrivial.encode, trivPar]) rfl
  simp only [hintLoc] at hh
  rw [unsigned_addK (by omega)] at hh
  have hal : (4 : Int) ∣ intOfZ (zOfInt (intOfZ (Ptrofs.unsigned oN) + 72)) := by
    rw [intOfZ_zOfInt]
    obtain ⟨q, hq⟩ := hC.dvd8 (by decide)
    exact ⟨2 * q + 18, by omega⟩
  exact ⟨rfl, lab', ptn', nc', cnt', act', posp', load_int_after hal hh⟩

/-! ## The model's trivial pass on the call's contents -/

/-- The model's read-only inputs in `refine`'s state. -/
def parOf (n : Nat) (L : Loc) : RefineCore.Par :=
  { n := n, m := L.M, level := L.level, g := wordAt (words (fun i => bv64 (L.gw i)) (L.M * n)) }

theorem cutW_wordAt (m : Nat) (f : Nat → BitVec 64) :
    RefineCore.cutW m (wordAt (words f m)) = wordAt (words f m) := by
  have : wordAt (words f m) = RefineCore.cutW m f := funext (RefineCore.wordAt_words f m)
  rw [this, cutW_cutW]

theorem trivPar_eq (n : Nat) (L : Loc) (split1 : Nat) :
    trivPar n L split1 = ⟨(parOf n L).n, (parOf n L).m, (parOf n L).level, split1,
      RefineCore.cutW ((parOf n L).m * (parOf n L).n) (parOf n L).g⟩ := by
  simp only [trivPar, parOf, cutW_wordAt]

/-- The decoded entry state of `refine_trivial` is the cut contents of a model state `s` held
at the call. -/
theorem trivSt_eq {n : Nat} {L : Loc} {st : RefineSt n} {aw : Nat → Lib.Integers.int64}
    {s : RefineCore.St} (hc : RefineCore.Corr L.M s st)
    (hact : ∀ k < L.M, s.active k = bv64 (aw k)) :
    trivSt L st aw (fun i => ir (s.count i)) (fun i => ir (s.posp i)) =
      ⟨RefineCore.cutI n s.lab, RefineCore.cutI n s.ptn, RefineCore.cutI n s.count,
       RefineCore.cutW L.M s.active, RefineCore.wrap32 s.numcells, RefineCore.wrap32 s.hint,
       s.longcode, RefineCore.cutI n s.posp⟩ := by
  simp only [trivSt, intAt_ints_ir, intAt_ints1_ir, intAt_leBytes_ir]
  rw [show wordAt (words (fun i => bv64 (aw i)) L.M) = RefineCore.cutW L.M (fun i => bv64 (aw i)) from
    funext (RefineCore.wordAt_words _ _)]
  rw [RefineTrivial.St.mk.injEq]
  exact ⟨cutI_congr fun i hi => by rw [hc.lab i hi], cutI_congr fun i hi => by rw [hc.ptn i hi],
    rfl, cutW_congr fun k hk => (hact k hk).symm, by rw [hc.numcells], by rw [hc.hint],
    hc.longcode.symm, rfl⟩

/-- `RefineCore.trivial` on a model state `s` held at the call (`refine`'s state `st` with its
active words `aw`, `count` holding `s.count`, `posp` holding `s.posp`) is the callee's model run
on the decoded entry state, cut. -/
theorem trivial_run {n : Nat} {L : Loc} {st : RefineSt n} {aw : Nat → Lib.Integers.int64}
    {split1 : Nat} {s : RefineCore.St} (hc : RefineCore.Corr L.M s st)
    (hact : ∀ k < L.M, s.active k = bv64 (aw k)) :
    RefineCore.trivial (parOf n L) split1 s =
      (RefineTrivial.run (trivPar n L split1)
        (trivSt L st aw (fun i => ir (s.count i)) (fun i => ir (s.posp i)))).map fun t =>
      { s with lab := RefineCore.cutI n t.lab, ptn := RefineCore.cutI n t.ptn,
               count := RefineCore.cutI n t.count, active := RefineCore.cutW L.M t.active,
               numcells := RefineCore.wrap32 t.numcells, hint := RefineCore.wrap32 t.hint,
               longcode := t.longcode, posp := RefineCore.cutI n t.posp } := by
  rw [trivPar_eq, trivSt_eq hc hact]
  simp only [RefineCore.trivial, parOf]
  cases RefineTrivial.run _ _ <;> rfl

theorem trivial_eq {n : Nat} {L : Loc} {st : RefineSt n} {aw : Nat → Lib.Integers.int64}
    {split1 : Nat} {s : RefineCore.St} (hc : RefineCore.Corr L.M s st)
    (hact : ∀ k < L.M, s.active k = bv64 (aw k)) {t : St}
    (hrun : RefineTrivial.run (trivPar n L split1)
      (trivSt L st aw (fun i => ir (s.count i)) (fun i => ir (s.posp i))) = some t) :
    RefineCore.trivial (parOf n L) split1 s = some
      { s with lab := RefineCore.cutI n t.lab, ptn := RefineCore.cutI n t.ptn,
               count := RefineCore.cutI n t.count, active := RefineCore.cutW L.M t.active,
               numcells := RefineCore.wrap32 t.numcells, hint := RefineCore.wrap32 t.hint,
               longcode := t.longcode, posp := RefineCore.cutI n t.posp } := by
  rw [trivial_run hc hact, hrun]; rfl

end NautyVerified.Proofs.Refine
