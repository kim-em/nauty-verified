import Track4.Sp.Lib.Nauty
import Track4.Sp.Lib.Heap
import Track4.Sp.Fn.Memset
import NautyVerified.Spec.Setwords

/-!
# Calling `memset` to clear a set, and nautil.c's `bit[]`

Shared by the contracts of nautil.c's functions that start with `EMPTYSET(s, m)` (gcc: `memset(s,
0, 8 * m)` guarded by `s < s + 8 * m`) and add elements with `ADDELEMENT` (an `or` of
`bit[x & 63]` into word `x >> 6`).

* `memset_cells_sparse`: `memset(d, 0, k * M)` over `CellsAt k d vs M`, in `step1` form on the sparse
  program (for `call_step1`), entered at `chunk004`'s address. It returns the zero cells, keeps
  `rom`, and keeps any `Absent b nb` fact about data memory (`Absent.post`), so `bit[]` loads
  from `.rodata` still work after the call.
* `KeysLe`, `Absent.post`: a callee whose contract is frame-polymorphic keeps `Absent` facts.
* `nautilBit`, `bitU`, `sparse_nautilBit`: nautil.c's `bit[]` (`0x411880`) in the sparse image's
  read-only memory; `nautilBit_addr` is the address `kstep` computes for `bit(,%rdx,8)`.
* `addW`, `CellsAt.addW`: `ADDELEMENT` on `CellsAt 8 p (words ws) M`, in the form of
  `NautyVerified.Spec.setRep_insert`; `words_zero`: zero cells are the empty set's words.
* `and63_ofNat32`, `sar6_ofNat32`: the bit position and word index of an `int` element.
* `ofNat_lt_add`: the guard `s < s + 8 * m` holds when the array does not wrap.
-/

namespace Track4.Sp

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (bitAt SetRep)
open Track4.Sparse Track4.Dense

/-! ## Keys and `Absent` across calls -/

/-- Every heap satisfying `Q` has only keys some heap satisfying `P` has: a callee that turns `P`
into `Q` adds no key. -/
def KeysLe (P Q : Mem 64 → Prop) : Prop := ∀ m1 m2, P m1 → Q m2 → ∀ a, a ∈ m2 → a ∈ m1

theorem KeysLe.sep {P1 P2 Q1 Q2 : Mem 64 → Prop} (h1 : KeysLe P1 Q1) (h2 : KeysLe P2 Q2) :
    KeysLe (P1 ⋆ P2) (Q1 ⋆ Q2) := by
  rintro m1 m2 ⟨a1, b1, hu1, -, hp1, hp2⟩ ⟨a2, b2, hu2, -, hq1, hq2⟩ x hx
  rw [← hu2, union_eq, mem_union_iff] at hx
  rw [← hu1, union_eq, mem_union_iff]
  rcases hx with hx | hx
  · exact .inl (h1 _ _ hp1 hq1 x hx)
  · exact .inr (h2 _ _ hp2 hq2 x hx)

theorem mem_owned {k : Nat} {d : BitVec 64} {m : Mem 64} (h : Owned k d m) (a : BitVec 64) :
    a ∈ m ↔ ∃ i < k, a = d + BitVec.ofNat 64 i := by
  obtain ⟨bs, hl, rfl⟩ := h
  rw [mem_At_iff, hl]

/-- Two predicates that only hold of `k` owned bytes at `d`. -/
theorem KeysLe.of_owned {P Q : Mem 64 → Prop} {k : Nat} {d : BitVec 64}
    (hP : ∀ m, P m → Owned k d m) (hQ : ∀ m, Q m → Owned k d m) : KeysLe P Q := by
  intro m1 m2 h1 h2 a ha
  rw [mem_owned (hP _ h1)]
  exact (mem_owned (hQ _ h2) a).1 ha

theorem KeysLe.refl (P : Mem 64 → Prop) {k : Nat} {d : BitVec 64} (hP : ∀ m, P m → Owned k d m) :
    KeysLe P P := KeysLe.of_owned hP hP

theorem KeysLe.emp : KeysLe emp emp := by
  intro m1 m2 _ h2 a ha
  rw [h2] at ha
  exact absurd ha (Std.ExtHashMap.not_mem_empty)

theorem Absent.mono {b : BitVec 64} {n : Nat} {m m' : Mem 64} (h : Absent b n m)
    (hs : ∀ a, a ∈ m' → a ∈ m) : Absent b n m' :=
  fun i hi hx => h i hi (hs _ hx)

/-- Strengthen a frame by the `Absent` fact of the whole memory. -/
theorem Absent.frame {b : BitVec 64} {nb : Nat} {P R : Mem 64 → Prop} {m : Mem 64}
    (hpre : m =⋆ P ⋆ R) (ha : Absent b nb m) : m =⋆ P ⋆ (fun x => R x ∧ Absent b nb x) := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := hpre
  exact ⟨m1, m2, hu, hd, h1, h2, ha.mono fun x hx => by
    rw [← hu, union_eq, mem_union_iff]; exact .inr hx⟩

/-- A callee that turns `P` into `Q` (with `KeysLe P Q`) for any frame keeps data memory free of
the `nb` bytes at `b`: call it with the frame `R ∧ Absent b nb` (`Absent.frame`), then drop the
conjunct. -/
theorem Absent.post {b : BitVec 64} {nb : Nat} {P Q R : Mem 64 → Prop} {m m' : Mem 64}
    (hpre : m =⋆ P ⋆ R) (ha : Absent b nb m) (hk : KeysLe P Q)
    (hpost : m' =⋆ Q ⋆ (fun x => R x ∧ Absent b nb x)) :
    (m' =⋆ Q ⋆ R) ∧ Absent b nb m' := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := hpre
  obtain ⟨q, r, hu', hd', hq, hr, hra⟩ := hpost
  refine ⟨⟨q, r, hu', hd', hq, hr⟩, fun i hi hx => ?_⟩
  rw [← hu', union_eq, mem_union_iff] at hx
  rcases hx with hx | hx
  · exact ha i hi (by rw [← hu, union_eq, mem_union_iff]; exact .inl (hk _ _ h1 hq _ hx))
  · exact hra i hi hx

/-! ## `memset` over an array of cells, in the sparse program -/

/-- `memset(d, 0, k * M)` from `chunk004`'s entry (the address a caller's `call` reaches) in the
sparse program: the cells become zero; `rax = d`; read-only memory and any `Absent b nb` fact about
data memory are kept. -/
theorem memset_cells_sparse (k M : Nat) (d : BitVec 64) (vs : Nat → Int) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData) (hcall : SysV.Call 0 (CellsAt k d vs M ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = d) (hrsi : t.regs.rsi.toBitVec.setWidth 8 = 0#8)
    (hrdx : t.regs.rdx.toBitVec.toNat = k * M) (hkm : k * M ≤ 2 ^ 64)
    (b : BitVec 64) (nb : Nat) (habs : Absent b nb t.dmem) :
    Eventually (step1 sparseProg.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0 (CellsAt k d (fun _ => 0) M ⋆ R) ra t st.data ∧
        st.data.regs.rax.toBitVec = d ∧ st.data.rom = t.rom ∧ Absent b nb st.data.dmem)
      ⟨t, (letI := chunk004_WF; chunk004.toExecutable.addrOf 0)⟩ := by
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hpre : t.dmem =⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆
      CellsAt k d vs M)) ⋆ R := by
    rw [sep_assoc, sep_assoc]; exact hm
  have hgen : ∀ R' : Mem 64 → Prop, (t.dmem =⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ CellsAt k d vs M)) ⋆ R') →
      Eventually (step1 sparseProg.toExecutable)
        (fun st => st.pc = ra ∧ SysV.Ret 0 (CellsAt k d (fun _ => 0) M ⋆ R') ra t st.data ∧
          st.data.regs.rax.toBitVec = d ∧ st.data.rom = t.rom)
        ⟨t, (letI := chunk004_WF; chunk004.toExecutable.addrOf 0)⟩ := by
    intro R' h'
    rw [sep_assoc, sep_assoc] at h'
    refine eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩)
      (eventually_rom (chunk004_eventually
        (@Fn.Memset.memset_zero_cells chunk004_WF k M d vs R' ra t ⟨hal, hdf, h'⟩ hrdi hrsi hrdx
          hkm)))
  have hk : KeysLe (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆
      CellsAt k d vs M)) (Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆
      CellsAt k d (fun _ => 0) M)) :=
    KeysLe.sep (KeysLe.of_owned (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h))
      (KeysLe.sep (KeysLe.refl _ (fun _ h => h))
        (KeysLe.of_owned (fun m h => CellsAt.owned k d vs M m hkm h)
          (fun m h => CellsAt.owned k d _ M m hkm h)))
  -- Run memset with the frame `R ∧ Absent b nb`, then read off both facts.
  refine eventually_weaken _ _ _ _ ?_ (hgen _ (Absent.frame hpre habs))
  rintro st ⟨hpc, ⟨hrsp, hdf', hsv, hmem⟩, hrax, hrom⟩
  have hmem' : st.data.dmem =⋆ (Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆
      CellsAt k d (fun _ => 0) M)) ⋆ (fun x => R x ∧ Absent b nb x) := by
    rw [sep_assoc, sep_assoc]; exact hmem
  obtain ⟨hm1, hab⟩ := Absent.post hpre habs hk hmem'
  exact ⟨hpc, ⟨hrsp, hdf', hsv, by rw [sep_assoc, sep_assoc] at hm1; exact hm1⟩, hrax, hrom, hab⟩

/-! ## nautil.c's `bit[]` in the sparse image -/

/-- nautil.c's `bit[]` table, in `.rodata`. -/
abbrev nautilBit : BitVec 64 := 0x411880#64

/-- `bit[i]` as `Mem.loadInt` reads it (unsigned): `bitAt i`. -/
def bitU (i : Nat) : Int := ((bitAt i).toNat : Int)

theorem ofInt_bitU (i : Nat) : BitVec.ofInt 64 (bitU i) = bitAt i := by
  rw [bitU, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem loadBytes_of_get' {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (h : ∀ i (hi : i < bs.length), m.get? (a + BitVec.ofNat 64 i) = some bs[i]) :
    m.loadBytes a bs.length = some bs := by
  rw [Mem.loadBytes]
  rw [show (List.range bs.length).map (fun i => m.get? (a + BitVec.ofNat 64 i)) = bs.map some by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]; exact h i h1]
  simpa using List.mapM_pure (m := Option) (f := id) (l := bs)

private theorem sparse_romMem' : sparseImage.romMem =
    ((∅ : Mem 64).storeBytes (BitVec.ofNat 64 0x400000) sparsePiece_0000).storeBytes
      (BitVec.ofNat 64 0x411000) (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)) := by
  have e : sparseImage.romSegments = [(0x400000, sparsePiece_0000),
      (0x411000, sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000))] := rfl
  simp only [Image.romMem, e, segmentMem, List.foldl]

theorem nautilBit_bytes : ∀ i < 64,
    Int.ofBytes ((sparsePiece_11000.drop (0x880 + 8 * i)).take 8) = bitU i := by
  decide +kernel

/-- nautil.c's `bit[]` is in the sparse image's read-only memory. -/
theorem sparse_nautilBit : RomCells 8 nautilBit bitU 64 sparseImage.romMem := by
  intro i hi
  have hl := sparsePiece_11000_length
  have hL : ((sparsePiece_11000.drop (0x880 + 8 * i)).take 8).length = 8 := by
    simp [hl]; omega
  have key := loadBytes_of_get' (m := ((∅ : Mem 64).storeBytes (BitVec.ofNat 64 0x400000)
      sparsePiece_0000).storeBytes (BitVec.ofNat 64 0x411000)
      (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)))
    (a := cellAddr 8 nautilBit i) (bs := (sparsePiece_11000.drop (0x880 + 8 * i)).take 8) (by
      intro j hj
      have hj' : j < 8 := by omega
      have ha : cellAddr 8 nautilBit i + BitVec.ofNat 64 j =
          BitVec.ofNat 64 0x411000 + BitVec.ofNat 64 (0x880 + 8 * i + j) := by
        rw [cellAddr, BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
      rw [ha, Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union, ← Std.ExtHashMap.get?_eq_getElem?,
        get?_At_idx _ _ _ (by omega) (by simp [hl, sparsePiece_12000_length, sparsePiece_13000_length])]
      rw [List.getElem?_append_left (by omega)]
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem?_eq_getElem (by omega : 0x880 + 8 * i + j < sparsePiece_11000.length)]
      rfl)
  rw [hL] at key
  rw [Mem.loadInt, sparse_romMem', key, Option.map_some, nautilBit_bytes i hi]

/-- The address of `bit(,%rdx,8)` (`base` none, `disp` `0x411880`), for `rdx = j < 64`. -/
theorem nautilBit_addr {j : Nat} (hj : j < 64) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4266112) = cellAddr 8 nautilBit j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4266112 = 4266112 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
    show BitVec.ofInt 64 (4266112 : Int) = 4266112#64 from rfl]
  bv_omega

/-! ## Sets of setwords: `EMPTYSET` and `ADDELEMENT` -/

/-- Zero cells are the words of the empty set. -/
theorem words_zero (d : BitVec 64) (M : Nat) :
    CellsAt 8 d (fun _ => 0) M = CellsAt 8 d (words fun _ => 0#64) M :=
  CellsAt.congr fun _ _ => by simp [words]

/-- `ADDELEMENT(s, v)` on words: `bit[v % 64]` or-ed into word `v / 64` (the shape of
`NautyVerified.Spec.setRep_insert`). -/
def addW (ws : Nat → BitVec 64) (v : Nat) : Nat → BitVec 64 :=
  fun w => if w = v / 64 then ws w ||| bitAt (v % 64) else ws w

theorem setRep_addW {n M : Nat} {ws : Nat → BitVec 64} {s : Hex.GraphIso.Nauty.VSet n}
    (h : SetRep ws M s) {v : Nat} (hv : v < n) : SetRep (addW ws v) M (s.insert v) :=
  NautyVerified.Spec.setRep_insert h hv

theorem upd_words (ws : Nat → BitVec 64) (i : Nat) (x : BitVec 64) :
    upd (words ws) i x.toInt = words (fun w => if w = i then x else ws w) := by
  funext w; by_cases h : w = i <;> simp [upd, words, h]

/-- The store of `ADDELEMENT`: word `v / 64` of the set becomes `ws (v / 64) ||| bitAt (v % 64)`. -/
theorem CellsAt.addW {m : Mem 64} {p : BitVec 64} {ws : Nat → BitVec 64} {M : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt 8 p (words ws) M ⋆ R) {v : Nat} (hv : v / 64 < M) :
    m.storeInt (cellAddr 8 p (v / 64)) 8 (ws (v / 64) ||| bitAt (v % 64)).toInt =⋆
      CellsAt 8 p (words (addW ws v)) M ⋆ R := by
  have := CellsAt.store h hv (ws (v / 64) ||| bitAt (v % 64)).toInt
  rw [upd_words] at this
  refine (congrArg (fun f => (CellsAt 8 p (words f) M ⋆ R) _) ?_).mp this
  funext w; by_cases hw : w = v / 64 <;> simp [Track4.Sp.addW, hw]

/-! ## `int` arguments on the stack -/

/-- An `int` argument passed on the stack: the 8-byte slot at `a`, whose low 32 bits are `x`
(the same as `Track4.Sp.NautyState.ArgInt`, which lives in a module these contracts do not import). -/
def StackInt (a : BitVec 64) (x : Int) : Mem 64 → Prop := fun m =>
  ∃ v : BitVec 64, v.setWidth 32 = BitVec.ofInt 32 x ∧ cell 8 a v.toInt m

theorem ofInt32_toInt (v : BitVec 64) : BitVec.ofInt 32 v.toInt = v.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  have := v.isLt
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

/-- The 4-byte load of a stack `int` argument (`movl`/`movslq disp(%rsp)`): its low bytes, with a
frame, reading `x`. -/
theorem StackInt.load {m : Mem 64} {a : BitVec 64} {x : Int} {F : Mem 64 → Prop}
    (h : m =⋆ StackInt a x ⋆ F) :
    ∃ (bs : List UInt8) (F' : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 x ∧ (m =⋆ Eq (bs.At a) ⋆ F') := by
  obtain ⟨m1, m2, hu, hd, ⟨v, hv, hc⟩, h2⟩ := h
  unfold cell at hc
  rw [eqAt_window _ a 0 4 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length])] at hc
  rw [show a + BitVec.ofNat 64 0 = a by simp] at hc
  refine ⟨((Int.toBytes 8 v.toInt).drop 0).take 4, (Eq (((Int.toBytes 8 v.toInt).take 0).At a) ⋆
    Eq (((Int.toBytes 8 v.toInt).drop (0 + 4)).At (a + BitVec.ofNat 64 (0 + 4)))) ⋆ F,
    by simp [Int.toBytes_length], ?_, ?_⟩
  · rw [List.drop_zero, ← BitVec.ofInt_ofBytes_take 32 4 rfl, ofBytes_toBytes, ← hv,
      ← ofInt32_toInt]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, Int.take]
    rw [Int.emod_emod_of_dvd _ (by decide)]
  · rw [← sep_assoc]; exact ⟨m1, m2, hu, hd, hc, h2⟩

/-! ## Indices of an `int` element -/

/-- `and $63` of a small `int`. -/
theorem and63_ofNat32 (x : Nat) :
    BitVec.ofNat 32 x &&& BitVec.ofNat 32 63 = BitVec.ofNat 32 (x % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `sar $6` of a non-negative `int`. -/
theorem sar6_ofNat32 {x : Nat} (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 x).sshiftRight 6 = BitVec.ofNat 32 (x / 64) := by
  rw [BitVec.sshiftRight_eq_of_msb_false (Fn.msb_ofNat32 hx)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- gcc's `EMPTYSET` guard `s < s + 8 m` (`jae` skips the `memset`) holds for a non-empty array
that does not wrap around the address space. -/
theorem ofNat_lt_add {p : BitVec 64} {k : Nat} (hk : 0 < k) (hp : p.toNat + k < 2 ^ 64) :
    p < p + BitVec.ofNat 64 k := by
  rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hp]
  omega

end Track4.Sp
