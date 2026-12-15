import NautyVerified.Proofs.Refine.TrivialList
import NautyVerified.Proofs.Refine.CellsCall
import NautyVerified.Proofs.RefineTrivial.FunSpec

/-!
# `refine_trivial` certifies its calls

`refineTrivial_satisfies`: the C function `refine_trivial` meets `trivSpecC`, which is
`trivSpec` (the walk of `Refine/TrivialList.lean`, against HexGraphIso's `refineTrivial`)
with two more premises, `active` holding plain bytes and the code below `2^15`, and with
the certificate `RefineTrivial.Cert` in its postcondition: the footprint call
`Footprint.Sem RefineTrivial.spec` runs from the same entry memory to the same result,
in a memory with the same contents as the C function's exit memory.

The footprint premises come from `refine`'s state as for `refine_cells`
(`Refine/CellsCall.lean`): the loaded fields (`loadFields_triv`), the regions
(`locate_triv`), their bytes (`readAll_triv`) and the model's run (`run_triv`, by
`RunHex`). The walk runs in lockstep with the model from the decoded entry state, so its
exit memory holds the model's outputs, and it writes only plain bytes inside the regions
(`Footprint.AgreesB`); `Footprint.sem_of_agrees` gives the certificate.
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

local notation "N" => Block.nvCellsArg

set_option linter.unusedSimpArgs false

/-! ## The footprint premises

The struct is at block `bN` and offset `oN` (`Block.nvCellsArg` and `Ptrofs.zero` for
`refine`'s `nv_triv_arg`), its 88 bytes below `2^64`. -/

/-- The struct's `hint` region. -/
abbrev hintLoc (bN : block) (oN : ptrofs) : Hybrid.Footprint.Loc :=
  ⟨bN, Ptrofs.add oN (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72)), 4, true, false⟩

/-- The fields `refine_trivial` loads, in `RefineTrivial.fields`' order. -/
def trivPtrs {n : Nat} (L : Loc) (st : RefineSt n) (split1 : Nat) : List val :=
  [.Vptr L.bg L.gofs, .Vptr L.bl L.lofs, .Vptr L.bp L.pofs, .Vptr L.bn L.nofs, .Vptr L.bc L.cofs,
   .Vptr L.ba L.aofs, .Vint (ir L.level), .Vint (ir L.M), .Vint (ir n), .Vint (ir split1),
   .Vlong (lr st.longcode), .Vptr L.bB Ptrofs.zero]

theorem loadFields_triv {n : Nat} {m : mem} {L : Loc} {st : RefineSt n} {split1 : Nat}
    {bN : block} {oN : ptrofs} (hfit : intOfZ (Ptrofs.unsigned oN) + 88 < 2 ^ 64)
    (hf : FieldsAtB bN oN m (trivFields L st split1)) :
    Hybrid.Footprint.loadFields m [.Vptr bN oN] RefineTrivial.fields =
      some (trivPtrs L st split1) := by
  have g : ∀ o c v, (o, c, v) ∈ trivFields L st split1 → intOfZ (Ptrofs.unsigned oN) + o < 2 ^ 64 →
      Mem.loadv c m (.Vptr bN (Ptrofs.add oN (Ptrofs.repr (ZArith.BinInt.Z.of_nat o)))) =
        some v := fun o c v h ho => by
    simp only [Mem.loadv, unsigned_addK ho]; exact hf _ h
  simp only [RefineTrivial.fields, Hybrid.Footprint.loadFields, List.getElem?_cons_zero]
  rw [g _ _ _ (by simp [trivFields]; rfl) (by omega), g _ _ _ (by simp [trivFields]; rfl) (by omega),
    g _ _ _ (by simp [trivFields]; rfl) (by omega), g _ _ _ (by simp [trivFields]; rfl) (by omega),
    g _ _ _ (by simp [trivFields]; rfl) (by omega), g _ _ _ (by simp [trivFields]; rfl) (by omega),
    g _ _ _ (by simp [trivFields]; rfl) (by omega), g _ _ _ (by simp [trivFields]; rfl) (by omega),
    g _ _ _ (by simp [trivFields]; rfl) (by omega), g _ _ _ (by simp [trivFields]; rfl) (by omega),
    g _ _ _ (by simp [trivFields]; rfl) (by omega), g _ _ _ (by simp [trivFields]; rfl) (by omega)]
  rfl

/-- The arguments as the computation sees them. -/
theorem view_triv {n : Nat} (bN : block) (oN : ptrofs) (L : Loc) (st : RefineSt n) (split1 : Nat) :
    (([.Vptr bN oN] : List val) ++ trivPtrs L st split1).map Hybrid.Footprint.view =
      [.Vundef, .Vundef, .Vundef, .Vundef, .Vundef, .Vundef, .Vundef,
       .Vint (ir L.level), .Vint (ir L.M), .Vint (ir n), .Vint (ir split1),
       .Vlong (lr st.longcode), .Vundef] := rfl

/-- `bucket + 4 (n + 2)`, as `locate` computes it, is `posp`. -/
theorem padd_posp (n : Nat) :
    Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat (4 * (n + 2)))) = pospOfs n := by
  apply bvp_inj.1
  rw [bvp_add, bvp_zero, bvp_repr, intOfZ_of_nat, pospOfs, ptrTo, bvp_repr, intOfZ_zOfInt]
  simp

theorem locate_triv {n : Nat} (bN : block) (oN : ptrofs) (L : Loc) (st : RefineSt n) (split1 : Nat)
    (hM : L.M < 2147483648) (hn : n < 2147483648) :
    Hybrid.Footprint.locate (([.Vptr bN oN] : List val) ++ trivPtrs L st split1)
      (RefineTrivial.spec.regions
        ((([.Vptr bN oN] : List val) ++ trivPtrs L st split1).map Hybrid.Footprint.view)) =
      some (trivLocsAt (hintLoc bN oN) L n) := by
  rw [view_triv]
  simp only [RefineTrivial.spec, RefineTrivial.regions, RefineCells.len, List.getElem?_cons_succ,
    List.getElem?_cons_zero, signed_ir hM, signed_ir hn, Int.toNat_natCast]
  simp only [Hybrid.Footprint.locate, trivPtrs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, padd0, padd_posp, Option.map_some, trivLocsAt]

/-- The struct's `hint`. -/
theorem readAll_consH {m : mem} {ls : List Hybrid.Footprint.Loc} {rest : List (List byte)}
    {x : Lib.Integers.int} {bN : block} {oN : ptrofs} (hfit : intOfZ (Ptrofs.unsigned oN) + 88 < 2 ^ 64)
    (hx : Mem.load .Mint32 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 72)) = some (.Vint x))
    (hrest : Hybrid.Footprint.readAll m ls = some rest) :
    ∃ xs, Hybrid.Footprint.readAll m (hintLoc bN oN :: ls) = some (xs :: rest) ∧
      xs.map byteNat = leBytes 4 (bv32 x).toNat := by
  have h1 := bytes_of_load32 hx
  obtain ⟨xs, hr, hxs⟩ := readBytes_toMem (leBytes 4 (bv32 x).toNat) (leBytes_lt _ _)
  refine ⟨xs, readAll_cons (l := hintLoc bN oN) (by simp) (fun h' => by cases h') ?_ hr hrest, hxs⟩
  rw [unsigned_addK (by omega)]
  exact h1

/-- The bytes `refine_trivial` reads, decoded. -/
def trivIns {n : Nat} (L : Loc) (st : RefineSt n) (aw : Nat → Lib.Integers.int64)
    (cv pv : Nat → Lib.Integers.int) : List (List Nat) :=
  [words (fun i => bv64 (L.gw i)) (L.M * n),
   ints (fun i => (bv32 (ir (st.lab[i]! : Int))).toInt) n,
   ints (fun i => (bv32 (ir (st.ptn[i]! : Int))).toInt) n,
   ints (fun _ => (bv32 (ir (st.numcells : Int))).toInt) 1,
   ints (fun i => (bv32 (cv i)).toInt) n,
   words (fun i => bv64 (aw i)) L.M,
   leBytes 4 (bv32 (ir (st.hint : Int))).toNat,
   ints (fun i => (bv32 (pv i)).toInt) n]

theorem readAll_triv {n : Nat} {m : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {cv pv : Nat → Lib.Integers.int} {bN : block} {oN : ptrofs}
    (hfit : intOfZ (Ptrofs.unsigned oN) + 88 < 2 ^ 64)
    (hok : Ok n L) (hm : Mem m L ctx st aw)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hx : Mem.load .Mint32 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 72)) = some (.Vint (ir st.hint)))
    (hp : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n) :
    ∃ ins, Hybrid.Footprint.readAll m (trivLocsAt (hintLoc bN oN) L n) = some ins ∧
      ins.map (·.map byteNat) = trivIns L st aw cv pv := by
  have hn0 := hok.n0
  have hM1 := hok.M1
  obtain ⟨i7, r7, e7⟩ := readAll_cons32 (l := ⟨L.bB, pospOfs n, 4 * n, true, false⟩) (ls := [])
    rfl rfl hp hn0 rfl
  obtain ⟨i6, r6, e6⟩ := readAll_consH hfit hx r7
  obtain ⟨i5, r5, e5⟩ := readAll_cons64 (l := ⟨L.ba, L.aofs, 8 * L.M, true, true⟩) rfl rfl hm.act hM1 r6
  obtain ⟨i4, r4, e4⟩ := readAll_cons32 (l := ⟨L.bc, L.cofs, 4 * n, true, false⟩) rfl rfl hc hn0 r5
  obtain ⟨i3, r3, e3⟩ := readAll_cons32 (l := ⟨L.bn, L.nofs, 4, true, false⟩) (k := 1) rfl rfl hm.nc
    (by decide) r4
  obtain ⟨i2, r2, e2⟩ := readAll_cons32 (l := ⟨L.bp, L.pofs, 4 * n, true, false⟩) rfl rfl hm.ptn hn0 r3
  obtain ⟨i1, r1, e1⟩ := readAll_cons32 (l := ⟨L.bl, L.lofs, 4 * n, true, false⟩) rfl rfl hm.lab hn0 r2
  obtain ⟨i0, r0, e0⟩ := readAll_cons64 (l := ⟨L.bg, L.gofs, 8 * L.M * n, false, true⟩) (k := L.M * n)
    (Nat.mul_assoc _ _ _) rfl hm.graph.arr (Nat.mul_pos hM1 hn0) r1
  exact ⟨_, r0, by simp only [List.map_cons, List.map_nil, e0, e1, e2, e3, e4, e5, e6, e7, trivIns]⟩

open NautyVerified.RefineTrivial (Par St Corr)

/-- The model's read-only inputs in `refine`'s state. -/
def trivPar (n : Nat) (L : Loc) (split1 : Nat) : Par :=
  { n := n, m := L.M, level := L.level, split1 := split1,
    g := wordAt (words (fun i => bv64 (L.gw i)) (L.M * n)) }

/-- The model's entry state, decoded from the bytes. -/
def trivSt {n : Nat} (L : Loc) (st : RefineSt n) (aw : Nat → Lib.Integers.int64)
    (cv pv : Nat → Lib.Integers.int) : St :=
  { lab := intAt (ints (fun i => (bv32 (ir (st.lab[i]! : Int))).toInt) n),
    ptn := intAt (ints (fun i => (bv32 (ir (st.ptn[i]! : Int))).toInt) n),
    count := intAt (ints (fun i => (bv32 (cv i)).toInt) n),
    active := wordAt (words (fun i => bv64 (aw i)) L.M),
    numcells := intAt (ints (fun _ => (bv32 (ir (st.numcells : Int))).toInt) 1) 0,
    hint := intAt (leBytes 4 (bv32 (ir (st.hint : Int))).toNat) 0,
    longcode := st.longcode,
    posp := intAt (ints (fun i => (bv32 (pv i)).toInt) n) }

theorem ir_toInt (c : Lib.Integers.int) : ir (bv32 c).toInt = c := by
  rw [← intOfZ_Int_signed]; exact NautyVerified.Proofs.RefineCells.ir_signed c

theorem run_triv (hR : RefineTrivial.RunHex) {bN : block} {oN : ptrofs} {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {cv pv : Nat → Lib.Integers.int} {split1 : Nat}
    {m : mem} {ins : List (List byte)}
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hi : StInv n L st) (hnc : st.numcells < n)
    (hsp : split1 < n) (hcode : st.longcode < 32768)
    (hins : ins.map (·.map byteNat) = trivIns L st aw cv pv)
    (hL : CellList.ListOk (cntOf cv) st.ptn L.level n)
    (hP : PospOk (fun i => .Vint (pv i)) st.ptn L.level n) :
    ∃ sF, RefineCells.PospI (trivSt L st aw cv pv).posp st.ptn L.level n ∧ SetRep (RefineTrivial.row (trivPar n L split1) ((trivSt L st aw cv pv).lab split1).toNat)
        L.M ctx.g[st.lab[split1]!]! ∧
      Corr L.M (trivSt L st aw cv pv) st ∧
      RefineTrivial.cells (trivPar n L split1)
        (RefineTrivial.row (trivPar n L split1) ((trivSt L st aw cv pv).lab split1).toNat) (n + 1) 0 0
        (trivSt L st aw cv pv) = some sF ∧
      RefineTrivial.spec.run (([.Vptr bN oN] : List val) ++ trivPtrs L st split1 |>.map
        Hybrid.Footprint.view) ins =
        some (.Vlong (lr sF.longcode),
          (RefineTrivial.encode (trivPar n L split1) sF (trivIns L st aw cv pv)).map (·.map natByte)) := by
  have hn := hok.nlt
  have hMl := hok.Mlt
  have hlev := hok.levlt
  have hso := hi.ok
  have hcd := hi.code
  have hv0 : st.lab[split1]! < n := hso.labOk split1 (by rw [hso.labSize]; exact hsp)
  have hmh : leBytes 4 (bv32 (ir (st.hint : Int))).toNat = ints (fun _ => (st.hint : Int)) 1 := by
    rw [ints_one, ← intBytes_bv32, toInt_ir ⟨by omega, by have := hi.hint; omega⟩]
  have hcorr : Corr L.M (trivSt L st aw cv pv) st :=
    { lab := fun i hi' => by
        have := hso.labOk i (by rw [hso.labSize]; exact hi')
        show intAt _ i = _
        rw [intAt_ints hi' (by rw [toInt_ir ⟨by omega, by omega⟩]; omega), toInt_ir ⟨by omega, by omega⟩]
      ptn := fun i hi' => by
        have := hi.ptnSmall i hi'
        show intAt _ i = _
        rw [intAt_ints hi' (by rw [toInt_ir ⟨by omega, by omega⟩]; omega), toInt_ir ⟨by omega, by omega⟩]
      active := Graph.setRep_congr hm.actRep fun k hk => (wordAt_words (f := fun i => bv64 (aw i)) hk).symm
      numcells := by
        show intAt _ 0 = _
        have := hi.ncSmall
        rw [intAt_ints (by decide) (by rw [toInt_ir ⟨by omega, by omega⟩]; omega),
          toInt_ir ⟨by omega, by omega⟩]
      hint := by
        show intAt _ 0 = _
        rw [hmh, intAt_ints (by decide) (by have := hi.hint; exact ⟨by omega, by omega⟩)]
      longcode := rfl }
  have hg : ∀ v < n, SetRep (fun k => (trivPar n L split1).g (v * (trivPar n L split1).m + k))
      (trivPar n L split1).m ctx.g[v]! := fun v hv =>
    Graph.setRep_congr (hm.graph.rep v hv) fun k hk => by
      simp only [trivPar] at hk ⊢
      have h1 := Nat.mul_le_mul_left L.M (show v + 1 ≤ n by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      rw [Nat.mul_comm v L.M, wordAt_words (by omega)]
  have hpI : RefineCells.PospI (trivSt L st aw cv pv).posp st.ptn L.level n := by
    have e : ∀ c < n, (trivSt L st aw cv pv).posp c = (bv32 (pv c)).toInt := fun c hc =>
      intAt_ints hc (inInt_bv32 (pv c))
    refine (RefineCells.pospOk_iff (by rw [hso.ptnSize]; omega) (fun c hc => ?_) (fun c hc => ?_)).1 hP
    · rw [e c hc, ir_toInt]
    · rw [e c hc]; exact inInt_bv32 (pv c)
  obtain ⟨sF, hrun, -, -, -⟩ := hR (ctx := ctx) (level := L.level) (split1 := split1)
    (P := trivPar n L split1) (s := trivSt L st aw cv pv)
    rfl rfl rfl (show 64 * L.M < _ by omega) (by omega) hg hso hnc hsp hcode hcorr
    (CellList.Seg.congr hL (fun j _ hj => by
      show (intAt _ j).toNat = _
      rw [intAt_ints hj (inInt_bv32 (cv j))]) fun _ _ _ => rfl) hpI
  have hcells := hrun
  unfold RefineTrivial.run at hcells
  split at hcells
  rotate_left
  · cases hcells
  have hl0 : ((trivSt L st aw cv pv).lab split1).toNat = st.lab[split1]! := by
    rw [hcorr.lab split1 hsp]; simp
  refine ⟨sF, hpI, ?_, hcorr, hcells, ?_⟩
  · show SetRep (fun k => (trivPar n L split1).g (_ * (trivPar n L split1).m + k)) _ _
    rw [hl0]
    exact hg _ hv0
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

theorem map_byte_of : ∀ {l : List memval}, (∀ x ∈ l, ∃ y, x = memval.Byte y) →
    ∃ ys : List byte, l = ys.map memval.Byte
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨y, rfl⟩ := h x (.head _)
    obtain ⟨ys, rfl⟩ := map_byte_of fun z hz => h z (.tail _ hz)
    exact ⟨y :: ys, rfl⟩

theorem getN_byteW {c c' : ZMap.t memval}
    (hw : ∀ z, ZMap.get z c' = ZMap.get z c ∨ ∃ y, ZMap.get z c' = memval.Byte y) :
    ∀ (k : Nat) (p : Z), (∀ x ∈ Mem.getN k p c, ∃ y, x = memval.Byte y) →
      ∀ x ∈ Mem.getN k p c', ∃ y, x = memval.Byte y
  | 0, _, _, x, hx => by simp [Mem.getN] at hx
  | k + 1, p, h, x, hx => by
    simp only [Mem.getN, List.mem_cons] at hx h
    rcases hx with rfl | hx
    · rcases hw p with e | e
      · rw [e]; exact h _ (.inl rfl)
      · exact e
    · exact getN_byteW hw k _ (fun x hx => h x (.inr hx)) x hx

/-- A region of plain bytes stays plain under plain writes. -/
theorem PlainAt.agreesB {m m' : mem} {ls : List Hybrid.Footprint.Loc} {b : block} {o : Z} {len : Nat}
    (hp : PlainAt m b o len) (h : Hybrid.Footprint.AgreesB m ls m') : PlainAt m' b o len := by
  obtain ⟨ys, hys⟩ := hp
  have hr := Mem.loadbytes_range_perm _ _ _ _ _ hys
  have hr' : Mem.range_perm m' b o (ZArith.BinInt.Z.add o (ZArith.BinInt.Z.of_nat len)) .Cur .Readable :=
    fun z hz => by
      have := hr z hz
      unfold Mem.perm at this ⊢
      rw [h.1.access]
      exact this
  unfold PlainAt Mem.loadbytes
  unfold Mem.loadbytes at hys
  split at hys
  · obtain ⟨zs, hzs⟩ := map_byte_of (getN_byteW (h.2 b) _ _ (by
      rw [Option.some.inj hys]
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨y, rfl⟩))
    refine ⟨zs, ?_⟩
    split
    · rw [hzs]
    · rename_i hne
      exfalso
      apply hne
      cases hdec : Mem.range_perm_dec m' b o (ZArith.BinInt.Z.add o (ZArith.BinInt.Z.of_nat len)) .Cur .Readable with
      | left _ => rfl
      | right hn => exact absurd hr' hn
  · cases hys

/-- A `long` word of plain bytes holds its value's bytes. -/
theorem bytes_of_load64 {m : mem} {b : block} {o : Z} {x : Lib.Integers.int64} {ys : List byte}
    (hl : Mem.load .Mint64 m b o = some (.Vlong x))
    (hp : Mem.loadbytes m b o (size_chunk .Mint64) = some (ys.map memval.Byte)) :
    ys.map byteNat = leBytes 8 (bv64 x).toNat := by
  have hlen := Mem.loadbytes_length _ _ _ _ _ hp
  have h8 : ys.length = 8 := by
    have := hlen
    simp only [List.length_map] at this
    exact this
  have hb : ∀ z ∈ ys.map byteNat, z < 256 := fun z hz => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hz; exact byteNat_lt y
  rw [← toMem_map_byteNat] at hp
  have h2 := load64_of_bytes hb hp (Mem.load_valid_access _ _ _ _ _ hl).2
  rw [hl] at h2
  obtain rfl := val.Vlong.inj (Option.some.inj h2)
  have hlt := le_lt (ys.map byteNat) hb
  rw [List.length_map, h8] at hlt
  have e : (bv64 (Int64.repr (zOfInt (NautyVerified.RefineCells.le (ys.map byteNat) : Int)))).toNat =
      NautyVerified.RefineCells.le (ys.map byteNat) := by
    rw [bv64_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [e]
  have := leBytes_le (ys.map byteNat) hb
  rw [List.length_map, h8] at this
  exact this.symm

/-- `active`'s bytes at exit: its words, as plain bytes. -/
theorem act_after {m : mem} {b : block} {o : ptrofs} {M : Nat} {aw : Nat → Lib.Integers.int64}
    {f : Nat → BitVec 64}
    (harr : ArrayAt m .Mint64 b (intOfZ (Ptrofs.unsigned o)) (longs aw) M)
    (hp : PlainAt m b (Ptrofs.unsigned o) (8 * M)) (hf : ∀ k < M, bv64 (aw k) = f k) :
    Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (8 * M)) =
      some (((words f M).map natByte).map memval.Byte) := by
  obtain ⟨ys, hys⟩ := hp
  rw [← zOfInt_intOfZ (Ptrofs.unsigned o), zofNat] at hys ⊢
  rw [List.map_map, show (memval.Byte ∘ natByte) = fun x => memval.Byte (natByte x) from rfl]
  change _ = some (toMem (words f M))
  generalize intOfZ (Ptrofs.unsigned o) = base at harr hys ⊢
  suffices ∀ k ≤ M, Mem.loadbytes m b (zOfInt base) (zOfInt (8 * k : Nat)) =
      some (toMem (words f k)) from this M (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact Mem.loadbytes_empty _ _ _ _ (by simp [intOfZ_zOfInt])
  | succ k ih =>
    have h1 := ih (by omega)
    have hs := loadbytes_sub hys (s := 8 * k) (k := 8) (by omega)
    rw [← List.map_drop, ← List.map_take] at hs
    have hl : Mem.load .Mint64 m b (zOfInt (base + ((8 * k : Nat) : Int))) = some (.Vlong (aw k)) := by
      have := harr.load k (by omega)
      have e : zOfInt (base + ((8 * k : Nat) : Int)) = elemOfs .Mint64 base k := by
        simp only [elemOfs, csize]; congr 1
      rw [e]; exact this
    have hw := bytes_of_load64 hl hs
    rw [hf k (by omega)] at hw
    rw [words_succ, toMem_append, show 8 * (k + 1) = 8 * k + 8 by omega]
    refine loadbytes_join h1 ?_
    rw [hs, ← toMem_map_byteNat, hw]

theorem setRep_words' {n M : Nat} {ws wt : Nat → BitVec 64} {s : VSet n} (hs : SetRep ws M s)
    (ht : SetRep wt M s) : ∀ i < M, ws i = wt i := by
  intro i hi
  apply BitVec.eq_of_getMsbD_eq
  intro j hj
  have hv : 64 * i + j < 64 * M := by omega
  have e1 : (64 * i + j) / 64 = i := by omega
  have e2 : (64 * i + j) % 64 = j := by omega
  have h1 := hs.2 _ hv
  have h2 := ht.2 _ hv
  simp only [SetwordsMem, e1, e2] at h1 h2
  rw [h1, h2]

/-! ## The certificate -/

theorem triv_distinct {n : Nat} {L : Loc} {bN : block} (hok : Ok n L) (hA : L.Apart bN) :
    [bN, L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bB].Pairwise (· ≠ ·) := by
  have := pw_idx hok.distinct [0, 1, 2, 3, 4, 5, 9] (by decide) (by simp [Loc.blocks]) bN
  refine List.pairwise_cons.2 ⟨?_, by simpa [Loc.blocks] using this⟩
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hA 0 (by decide)).symm
  · exact (hA 1 (by decide)).symm
  · exact (hA 2 (by decide)).symm
  · exact (hA 3 (by decide)).symm
  · exact (hA 4 (by decide)).symm
  · exact (hA 5 (by decide)).symm
  · exact (hA 9 (by decide)).symm

theorem disjoint_triv {n : Nat} {L : Loc} {bN : block} {oN : ptrofs} (hok : Ok n L) (hA : L.Apart bN)
    (hfit : intOfZ (Ptrofs.unsigned oN) + 88 < 2 ^ 64) :
    Hybrid.Footprint.Disjoint (Hybrid.Footprint.fieldLocs [.Vptr bN oN] RefineTrivial.spec.fields ++
      trivLocsAt (hintLoc bN oN) L n) := by
  have hd := triv_distinct hok hA
  have hfo : ∀ k : Nat, k ≤ 88 → Ptrofs.unsigned (Ptrofs.add oN (Ptrofs.repr (ZArith.BinInt.Z.of_nat k))) =
      zOfInt (intOfZ (Ptrofs.unsigned oN) + k) := fun k hk => unsigned_addK (by omega)
  have u0 := hfo 0 (by decide); have u8 := hfo 8 (by decide); have u16 := hfo 16 (by decide)
  have u24 := hfo 24 (by decide); have u32 := hfo 32 (by decide); have u40 := hfo 40 (by decide)
  have u48 := hfo 48 (by decide); have u56 := hfo 56 (by decide); have u60 := hfo 60 (by decide)
  have u64 := hfo 64 (by decide); have u68 := hfo 68 (by decide); have u72 := hfo 72 (by decide)
  have u80 := hfo 80 (by decide)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, ne_eq] at hd
  have s64 : size_chunk_nat .Mint64 = 8 := by decide
  have s32 : size_chunk_nat .Mint32 = 4 := by decide
  simp only [Hybrid.Footprint.Disjoint, RefineTrivial.spec, RefineTrivial.fields,
    Hybrid.Footprint.fieldLocs, List.getElem?_cons_zero, trivLocsAt, hintLoc,
    List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, s64, s32]
  repeat' apply And.intro
  all_goals first
    | (intro _ h; exact h.elim)
    | (left; dsimp only; intro h; simp [h] at hd; done)
    | (right; dsimp only
       try simp only [u0, u8, u16, u24, u32, u40, u48, u56, u60, u64, u68, u72, u80, intOfZ_zOfInt]
       omega)

theorem cert_triv {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {cv pv : Nat → Lib.Integers.int} {split1 : Nat}
    {m m' : mem} {ins : List (List byte)} {sF : St} {sg : Senv.t} {bN : block} {oN : ptrofs}
    (hfit : intOfZ (Ptrofs.unsigned oN) + 88 < 2 ^ 64) (hA : L.Apart bN)
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hC : StructOk bN oN 11 m)
    (hf : FieldsAtB bN oN m (trivFields L st split1))
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hp : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n)
    (hread : Hybrid.Footprint.readAll m (trivLocsAt (hintLoc bN oN) L n) = some ins)
    (hran : RefineTrivial.spec.run (([.Vptr bN oN] : List val) ++ trivPtrs L st split1 |>.map
        Hybrid.Footprint.view) ins =
        some (.Vlong (lr sF.longcode),
          (RefineTrivial.encode (trivPar n L split1) sF (trivIns L st aw cv pv)).map (·.map natByte)))
    (hag : Hybrid.Footprint.Agrees m (trivLocsAt (hintLoc bN oN) L n) m')
    (hlab : ArrayAt m' .Mint32 L.bl L.lb (fun i => .Vint (ir (sF.lab i))) n)
    (hptn : ArrayAt m' .Mint32 L.bp L.pb (fun i => .Vint (ir (sF.ptn i))) n)
    (hnc : ArrayAt m' .Mint32 L.bn L.nb (fun _ => .Vint (ir sF.numcells)) 1)
    (hcnt : ArrayAt m' .Mint32 L.bc L.cb (fun i => .Vint (ir (sF.count i))) n)
    (hact : Mem.loadbytes m' L.ba (Ptrofs.unsigned L.aofs) (ZArith.BinInt.Z.of_nat (8 * L.M)) =
      some (((words sF.active L.M).map natByte).map memval.Byte))
    (hhint : Mem.loadbytes m' bN (Ptrofs.unsigned (Ptrofs.add oN (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72))))
      (ZArith.BinInt.Z.of_nat 4) = some (((intBytes sF.hint).map natByte).map memval.Byte))
    (hpos : ArrayAt m' .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n)))
      (fun i => .Vint (ir (sF.posp i))) n) :
    RefineTrivial.Cert sg [.Vptr bN oN] m (.Vlong (lr sF.longcode)) m' := by
  have hn := hok.nlt
  have hMl := hok.Mlt
  have hn0 := hok.n0
  have hM1 := hok.M1
  refine Hybrid.Footprint.sem_of_agrees (S := RefineTrivial.spec)
    (fun a ha => by simp at ha; subst ha; trivial) (loadFields_triv hfit hf)
    (locate_triv bN oN L st split1 (by omega) (by omega)) (disjoint_triv hok hA hfit) hread hran ?len ?wr hag ?cont
  case len => simp [RefineTrivial.encode, trivLocsAt]
  case wr =>
    intro p hp hw
    simp only [RefineTrivial.encode, trivLocsAt, hintLoc, trivPar, List.map, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, List.getD] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (try simp at hw)
    all_goals dsimp only
    all_goals refine ⟨by simp [length_ints, length_words, intBytes, length_leBytes], ?_⟩
    · exact (region32 hm.lab hn0).2.2 rfl
    · exact (region32 hm.ptn hn0).2.2 rfl
    · exact (region32 hm.nc (by decide)).2.2 rfl
    · exact (region32 hc hn0).2.2 rfl
    · exact (region64 (wr := true) hm.act hM1).2.2 rfl
    · have hv := hC.access (i := 9) (c := .Mint32) (k := 72) (by decide) (by decide) (by decide) (by decide)
      rw [unsigned_addK (by omega)]
      exact hv.1
    · exact (region32 hp hn0).2.2 rfl
  case cont =>
    intro p hp hw
    simp only [RefineTrivial.encode, trivLocsAt, hintLoc, trivPar, List.map, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, List.getD] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (try simp at hw)
    · exact NautyVerified.Proofs.RefineCells.cont_int hlab
    · exact NautyVerified.Proofs.RefineCells.cont_int hptn
    · have := NautyVerified.Proofs.RefineCells.cont_int (f := fun _ => sF.numcells) hnc
      rw [ints_one] at this
      exact this
    · exact NautyVerified.Proofs.RefineCells.cont_int hcnt
    · exact hact
    · exact hhint
    · exact NautyVerified.Proofs.RefineCells.cont_int hpos

/-! ## The function -/

variable {xi : ExternalCalls}

/-- `trivSpecC` for the struct at any block `bN` and offset `oN` (`trivSpecAt`). -/
def trivSpecCAt (bN : block) (oN : ptrofs) {n : Nat} (L : Loc) (ctx : Ctx n) (st : RefineSt n)
    (aw : Nat → Lib.Integers.int64) (split1 : Nat) : FunSpec where
  pre args m := (trivSpecAt bN oN L ctx st aw split1).pre args m ∧ st.longcode < 32768 ∧
    PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M)
  post args m t v m' := (trivSpecAt bN oN L ctx st aw split1).post args m t v m' ∧
    RefineTrivial.Cert (Genv.to_senv ge.genv_genv) args m v m' ∧
    -- (refine_core, A3c3) outside the routine's written bytes memory is unchanged
    Hybrid.Footprint.AgreesB m (trivLocsAt (hintLoc bN oN) L n) m'

/-- `trivSpec`, with the code below `2^15` and `active` holding plain bytes on entry, and
with the call certified (`RefineTrivial.Cert`, the certificate `Logic.recordedFunctions`
records for `refine_trivial`). -/
def trivSpecC {n : Nat} (L : Loc) (ctx : Ctx n) (st : RefineSt n)
    (aw : Nat → Lib.Integers.int64) (split1 : Nat) : FunSpec where
  pre args m := (trivSpec L ctx st aw split1).pre args m ∧ st.longcode < 32768 ∧
    PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M)
  post args m t v m' := (trivSpec L ctx st aw split1).post args m t v m' ∧
    RefineTrivial.Cert (Genv.to_senv ge.genv_genv) args m v m' ∧
    -- frame (work arrays): the call writes plain bytes in its regions only
    Hybrid.Footprint.AgreesB m (trivLocs L n) m'

theorem refineTrivial_satisfiesAt (bN : block) (oN : ptrofs) {n : Nat} (L : Loc) (ctx : Ctx n)
    (st : RefineSt n) (aw : Nat → Lib.Integers.int64) (split1 : Nat) :
    Satisfies xi ge (.Internal dense.fn.refine_trivial) (trivSpecCAt bN oN L ctx st aw split1) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = trivEntryAt bN oN ∧ m = m₀) ?_ ?_ (record := ?_)
  · rintro args m ⟨⟨rfl, -⟩, -⟩
    refine ⟨empty_env, trivEntryAt bN oN, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨⟨rfl, hfit, hA, hf, hC, hok, hm, hi, hnc, hsp, hx, hbk⟩, hcode, hpa⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    have hn := hok.nlt
    have D := hok.distinct
    have hbcN : L.bc ≠ bN := hA 4 (by decide)
    -- The footprint call's premises.
    obtain ⟨⟨cv, hcv, hiv, hL⟩, ⟨pv, hpv, hpo⟩, hcap⟩ := hx
    obtain ⟨hlo, ⟨pvi, hpvi⟩⟩ := hbk
    have hpvv : ∀ j < n, pv j = .Vint (pvi j) := fun j hj => by
      have h1 := hpv.load j hj
      rw [hpvi.load j hj] at h1
      exact (Option.some.inj h1).symm
    have hP : PospOk (fun i => .Vint (pvi i)) st.ptn L.level n := fun c hc hs => by
      obtain ⟨e, he, hie⟩ := hpo c hc hs
      exact ⟨e, (hpvv c hc).symm.trans he, hie⟩
    let cvi : Nat → Lib.Integers.int := fun j => Classical.choose (hiv j)
    have hcvi : ∀ j, cv j = .Vint (cvi j) := fun j => Classical.choose_spec (hiv j)
    have hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cvi i)) n :=
      hcv.congr fun i _ => hcvi i
    have hL' : CellList.ListOk (cntOf cvi) st.ptn L.level n :=
      CellList.Seg.congr hL (fun j _ _ => by
        simp only [cntOf, hcvi j, dec]
        split <;> omega) fun _ _ _ => rfl
    have hx72 : Mem.load .Mint32 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 72)) = some (.Vint (ir st.hint)) :=
      hf (72, .Mint32, .Vint (ir st.hint)) (by simp [trivFields])
    obtain ⟨ins, hread, hins⟩ := readAll_triv hfit hok hm hc hx72 hpvi
    obtain ⟨sF, hpI0, hgr, hcorr, hcells, hran⟩ :=
      run_triv RefineTrivial.run_refineTrivial (bN := bN) (oN := oN) hok hm hi hnc hsp hcode hins hL' hP
    have hcs0 : ∀ v, ArrayAt m .Mint32 L.bc L.cb v n → CntRel n v (trivSt L st aw cvi pvi) := by
      intro v hv j hj
      have e : v j = .Vint (cvi j) := by
        have h1 := hv.load j hj
        rw [hc.load j hj] at h1
        exact (Option.some.inj h1).symm
      have hs : (trivSt L st aw cvi pvi).count j = (bv32 (cvi j)).toInt :=
        intAt_ints hj (inInt_bv32 (cvi j))
      have hb := inInt_bv32 (cvi j)
      unfold InInt at hb
      rw [hs, e, ir_toInt]
      exact ⟨rfl, hb.1, hb.2⟩
    have hps0 : ∀ v, ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) v n →
        PospRel n v (trivSt L st aw cvi pvi).posp := by
      intro v hv j hj
      have e : v j = .Vint (pvi j) := by
        have h1 := hv.load j hj
        rw [hpvi.load j hj] at h1
        exact (Option.some.inj h1).symm
      have hs : (trivSt L st aw cvi pvi).posp j = (bv32 (pvi j)).toInt :=
        intAt_ints hj (inInt_bv32 (pvi j))
      have hb := inInt_bv32 (pvi j)
      unfold InInt at hb
      rw [hs, e, ir_toInt]
      exact ⟨rfl, hb.1, hb.2⟩
    have hB48 : Mem.load .Mint64 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 48)) = some (.Vptr L.bB Ptrofs.zero) :=
      hf (48, .Mint64, .Vptr L.bB Ptrofs.zero) (by simp [trivFields])
    rw [dense.fn.refine_trivial.fn_body_eq, callee_bodyL]
    refine wp_trivLoadsAt hfit hf ?_
    refine wp_trivialBodyL _ (lh := hintLoc bN oN) hfit hok hm (trivLoadedAt_tmp bN oN L st split1) hi hnc rfl hsp
      ⟨⟨cv, hcv, hiv, hL⟩, ⟨pv, hpv, hpo⟩, hcap⟩ ⟨hlo, pvi, hpvi⟩ rfl hB48
      (P := trivPar n L split1) rfl rfl hgr hcorr hcs0 hps0 hpI0 hcells ?_
    intro le' m' ⟨aw', hm'⟩ ht' hi' hx' hbk' hu hk hag hcorrF ⟨cvF, hcvF, hcsF⟩ ⟨pvF, hpvF, hpsF⟩
    have hBN : L.bB ≠ bN := hA 9 (by decide)
    have hC' : StructOk bN oN 11 m' := hC.unch hu (by
      rintro ((h | h | h | h) | h | h)
      · exact hA 1 (by decide) h.symm
      · exact hA 2 (by decide) h.symm
      · exact hA 3 (by decide) h.symm
      · exact hA 5 (by decide) h.symm
      · exact hA 4 (by decide) h.symm
      · exact hBN h.symm)
    have hh := hi'.hint
    have hhn := hok.nlt
    wp_step
    refine wp_storeHintAt (h := (refineTrivial ctx L.level split1 st).hint) hfit ht'.a ht'.hint hC' ?_
    intro m'' hst
    simp only [seqPost, Post.after, E0_append]
    have hu2 : Unch m' m'' (· = bN) := Unch.store hst rfl
    wp_step; wp_step
    apply wp_return_some (v := .Vlong (lr (refineTrivial ctx L.level split1 st).longcode))
    · simp only [Exec.evalExpr, ht'.longcode]
    · simp only [typeof, dense.fn.refine_trivial.fn_return_eq, cop]
      rfl
    · exact Nextelement.free_empty m''
    have hm'' := hm'.unchAt hok hA hu2
    refine ⟨⟨rfl, rfl, ⟨aw', hm''⟩, hi', ?_, ?_, ?_, ?_,
      hk.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt, intOfZ_Ptrofs_unsigned]; omega))⟩, ?_⟩
    · obtain ⟨⟨v, hv, hiv, hl⟩, ⟨pv', hpv', hpo'⟩, hcap'⟩ := hx'
      exact ⟨⟨v, hv.unch hu2 hbcN, hiv, hl⟩, ⟨pv', hpv'.unch hu2 hBN, hpo'⟩, hcap'⟩
    · obtain ⟨⟨lv, hlv⟩, ⟨pv', hpv'⟩⟩ := hbk'
      exact ⟨⟨lv, hlv.unch hu2 hBN⟩, ⟨pv', hpv'.unch hu2 hBN⟩⟩
    · rw [Mem.load_store_same _ _ _ _ _ _ hst]; rfl
    · exact (hu.mono fun _ h => .inl h).trans (hu2.mono fun _ h => .inr h)
    -- The certificate.
    have h72 : Ptrofs.unsigned (Ptrofs.add oN (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72))) =
        zOfInt (intOfZ (Ptrofs.unsigned oN) + 72) := unsigned_addK (by omega)
    have hag'' : Hybrid.Footprint.AgreesB m (trivLocsAt (hintLoc bN oN) L n) m'' :=
      ⟨hag.1.store hst fun z h1 h2 => ⟨hintLoc bN oN, by simp [trivLocsAt], rfl, rfl,
          by rw [h72]; exact h1, by rw [h72]; exact h2⟩,
        hag.2.trans (Hybrid.Footprint.byteW_store hst (Hybrid.Footprint.plainV_int _))⟩
    have hpa'' := hpa.agreesB hag''
    have hhint : Mem.loadbytes m'' bN (Ptrofs.unsigned (Ptrofs.add oN (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72))))
        (ZArith.BinInt.Z.of_nat 4) =
        some (((intBytes sF.hint).map natByte).map memval.Byte) := by
      have := Mem.loadbytes_store_same _ _ _ _ _ _ hst
      rw [NautyVerified.Proofs.RefineCells.encode_ir, NautyVerified.Proofs.RefineCells.toMem_eq] at this
      rw [h72, hcorrF.hint]
      exact this
    have hlc : (refineTrivial ctx L.level split1 st).longcode = sF.longcode := hcorrF.longcode.symm
    rw [hlc]
    refine ⟨?_, hag''⟩
    exact cert_triv hfit hA hok hm hC hf hc hpvi hread hran hag''.1
      (hm''.lab.congr fun i hi => by rw [hcorrF.lab i hi]; rfl)
      (hm''.ptn.congr fun i hi => by rw [hcorrF.ptn i hi]; rfl)
      (hm''.nc.congr fun i hi => by rw [hcorrF.numcells])
      ((hcvF.unch hu2 hbcN).congr fun i hi => (hcsF i hi).1)
      (act_after hm''.act hpa'' fun k hk => setRep_words' hm''.actRep hcorrF.active k hk)
      hhint ((hpvF.unch hu2 hBN).congr fun i hi => (hpsF i hi).1)
  · intro R hR heq args m t v m' _ hpost
    simp only [recordedFunctions, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact ⟨hpost.1.1, hpost.2.1⟩
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)

theorem refineTrivial_satisfies {n : Nat} (L : Loc) (ctx : Ctx n)
    (st : RefineSt n) (aw : Nat → Lib.Integers.int64) (split1 : Nat) :
    Satisfies xi ge (.Internal dense.fn.refine_trivial) (trivSpecC L ctx st aw split1) :=
  Satisfies.mono (S := trivSpecCAt N Ptrofs.zero L ctx st aw split1)
    (fun _ _ h => ⟨trivSpec_pre_at h.1, h.2⟩) (fun _ _ _ _ _ _ h => ⟨trivSpec_post_at h.1, h.2.1, h.2.2⟩)
    (refineTrivial_satisfiesAt N Ptrofs.zero L ctx st aw split1)

end NautyVerified.Proofs.Refine
