import NautyVerified.Proofs.Sparse.Refine.SgCall

/-!
# `refine_sg`'s call of `refine_sg_pure`: what it leaves

`post_sg`: from `refine_sg_pure`'s certificate (`Cert`) at the state `pre_sg` takes,
memory holds the main loop's result (`lab`, `ptn`, the active words), the model's
scratch in the work and mark arrays, the old contents of the work arrays beyond `n`,
the new `numcells` and stamps in `nv_sg_arg`'s tail (`After`), and the call
returns `MASH(longcode, numcells)`.
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Refine (unsigned_off padd0 signed_lr')
open NautyVerified.RefineCells.CB (toMem toMem_append zofNat loadbytes_sub toMem_drop_take
  length_intBytes load32_of_bytes intBytes_lt le_intBytes ir_emod bv64_toNat_repr)
open NautyVerified.Hybrid.SameContents (Same)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Spec.SortC (iterF)

attribute [local instance] NautyEnv.sparse

local notation "N" => Block.nvSgArg

/-- `writeAll` changes block `b` only inside `[lo, hi)` when its written regions in `b`
lie there. -/
theorem outside_writeAll {m m' : mem} {ls : List Hybrid.Footprint.Loc} {outs : List (List byte)}
    (w : Hybrid.Footprint.writeAll m ls outs = some m') {b : block} {lo hi : Int}
    (hl : ∀ l ∈ ls, l.writes = true → l.b = b →
      lo ≤ intOfZ (Ptrofs.unsigned l.ofs) ∧ intOfZ (Ptrofs.unsigned l.ofs) + l.len ≤ hi) :
    Outside m m' b lo hi where
  load c o ho := NautyVerified.Proofs.Refine.load_writeAll
    (P := fun b' z => b' = b ∧ (intOfZ z < lo ∨ hi ≤ intOfZ z)) w
    (fun l hl' hw i h1 h2 hP => by
      obtain ⟨hb, hP⟩ := hP
      obtain ⟨a1, a2⟩ := hl l hl' hw hb
      change intOfZ _ ≤ intOfZ _ at h1
      change intOfZ _ < intOfZ _ at h2
      rw [intOfZ_add, intOfZ_of_nat] at h2
      omega)
    (fun i ⟨h1, h2⟩ => by
      refine ⟨rfl, ?_⟩
      change intOfZ _ ≤ intOfZ _ at h1
      change intOfZ _ < intOfZ _ at h2
      rw [intOfZ_add, intOfZ_zOfInt] at h2
      rw [intOfZ_zOfInt] at h1
      have : intOfZ (size_chunk c) = csize c := rfl
      omega)
  access c o p h := ⟨fun z hz => (Hybrid.Footprint.writeAll_perm w _ _ _ _).1 (h.1 z hz), h.2⟩

theorem _root_.NautyVerified.Logic.Outside.same {m m₁ m₂ : mem} {b : block} {lo hi : Int} (h : Outside m m₂ b lo hi)
    (hs : NautyVerified.Hybrid.SameContents.Same m₁ m₂) : Outside m m₁ b lo hi :=
  ⟨fun c o ho => (hs.load c b _).trans (h.load c o ho),
    fun c o p hv => hs.valid_access.2 (h.access c o p hv)⟩

/-- An array outside the changed range keeps its contents. -/
theorem _root_.NautyVerified.Logic.ArrayAt.of_outside {m m' : mem} {c : memory_chunk} {b : block} {base : Int}
    {vals : Nat → val} {k : Nat} (h : ArrayAt m c b base vals k) {lo hi : Int}
    (ho : Outside m m' b lo hi) (hhi : hi ≤ base) : ArrayAt m' c b base vals k :=
  ⟨h.base_nonneg, h.fits, fun i hi' => by
      have hc := csize_pos c
      have : 0 ≤ csize c * (i : Int) := Int.mul_nonneg (by omega) (by omega)
      rw [elemOfs, ho.load _ _ (.inr (by omega))]
      exact h.load i hi',
    fun i hi' => ho.access _ _ _ (h.writable i hi')⟩

/-- Entries with the same image under an injective-on-`ls` map are equal. -/
theorem eq_of_pairwise {α β : Type} (f : α → β) : ∀ {ls : List α}, (ls.map f).Pairwise (· ≠ ·) →
    ∀ {x y : α}, x ∈ ls → y ∈ ls → f x = f y → x = y
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | a :: ls, h, x, y, hx, hy, he => by
    rw [List.map_cons, List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with ex | hx <;> rcases List.mem_cons.1 hy with ey | hy
    · rw [ex, ey]
    · rw [ex] at he; exact absurd he (h.1 _ (List.mem_map_of_mem hy))
    · rw [ey] at he; exact absurd he.symm (h.1 _ (List.mem_map_of_mem hx))
    · exact eq_of_pairwise f h.2 hx hy he

/-- `nv_sg_arg`'s tail up to `bm` after the call: `numcells`, the stamps, plain bytes. -/
theorem tail_after332 {m : mem} {a b c : Int} {stk : Nat → Int}
    (hl : Mem.loadbytes m N (Ptrofs.unsigned ofs148) (ZArith.BinInt.Z.of_nat (12 + 4 * 80)) =
      some (((Sparse.RefineSg.sBytes 4 a ++ Sparse.RefineSg.sBytes 4 b ++ Sparse.RefineSg.sBytes 4 c ++
        Sparse.RefineSg.arr 4 stk 80).map Sparse.RefineSg.natByte).map memval.Byte)) :
    Mem.load .Mint32 m N (zOfInt 148) = some (.Vint (ir a)) ∧
      Mem.load .Mint32 m N (zOfInt 152) = some (.Vint (ir b)) ∧
      Mem.load .Mint32 m N (zOfInt 156) = some (.Vint (ir c)) ∧
      ∀ o : Nat, 148 ≤ o → o < 480 → ∃ x, Mem.load .Mint8unsigned m N (zOfInt o) = some (.Vint x) := by
  rw [List.map_map, unsigned_off (by decide), zofNat] at hl
  have hp := load8_of_loadbytes (o := 148) (k := 12 + 4 * 80)
    (ys := (Sparse.RefineSg.sBytes 4 a ++ Sparse.RefineSg.sBytes 4 b ++ Sparse.RefineSg.sBytes 4 c ++
        Sparse.RefineSg.arr 4 stk 80).map Sparse.RefineSg.natByte)
    (by rw [zofNat, List.map_map]; exact hl)
  change Mem.loadbytes m N (zOfInt 148) (zOfInt (332 : Nat)) =
    some (toMem (RefineCells.intBytes a ++ RefineCells.intBytes b ++ RefineCells.intBytes c ++
      RefineCells.ints stk 80)) at hl
  have h1 := loadbytes_sub hl (s := 0) (k := 4) (by decide)
  have h2 := loadbytes_sub hl (s := 4) (k := 4) (by decide)
  have h3 := loadbytes_sub hl (s := 8) (k := 4) (by decide)
  rw [toMem_drop_take] at h1 h2 h3
  have la := length_intBytes a
  have lb := length_intBytes b
  have lc := length_intBytes c
  rw [List.drop_zero, List.append_assoc, List.append_assoc,
    List.take_left' la] at h1
  rw [List.append_assoc, List.append_assoc, List.drop_left' la,
    List.take_left' lb] at h2
  rw [List.append_assoc, List.append_assoc, List.drop_append,
    List.drop_eq_nil_of_le (by omega), la, List.nil_append,
    List.drop_left' (show (RefineCells.intBytes b).length = 8 - 4 by rw [lb]), List.take_left' lc] at h3
  rw [show (148 : Int) + ((0 : Nat) : Int) = 148 by omega] at h1
  rw [show (148 : Int) + ((4 : Nat) : Int) = 152 by omega] at h2
  rw [show (148 : Int) + ((8 : Nat) : Int) = 156 by omega] at h3
  have e : ∀ v : Int, Lib.Integers.Int.repr (zOfInt ((RefineCells.le (RefineCells.intBytes v) : Nat) : Int)) =
      ir v := fun v => by rw [le_intBytes, ir_emod]
  refine ⟨?_, ?_, ?_, fun o h1' h2' => ?_⟩
  · rw [load32_of_bytes (intBytes_lt a) h1 ⟨zOfInt 37, rfl⟩, e]
  · rw [load32_of_bytes (intBytes_lt b) h2 ⟨zOfInt 38, rfl⟩, e]
  · rw [load32_of_bytes (intBytes_lt c) h3 ⟨zOfInt 39, rfl⟩, e]
  · have := hp (o - 148) (by omega)
    rwa [show (148 : Int) + ((o - 148 : Nat) : Int) = (o : Int) by omega] at this

/-- `nv_sg_arg`'s tail after the call: `numcells`, the stamps, plain bytes, and `bm`'s zeros. -/
theorem tail_after {m : mem} {a b c : Int} {stk : Nat → Int}
    (hl : Mem.loadbytes m N (Ptrofs.unsigned ofs148) (ZArith.BinInt.Z.of_nat (12 + 4 * 80 + 8 * 64)) =
      some (((Sparse.RefineSg.sBytes 4 a ++ Sparse.RefineSg.sBytes 4 b ++ Sparse.RefineSg.sBytes 4 c ++
        Sparse.RefineSg.arr 4 stk 80 ++ List.replicate 512 0).map Sparse.RefineSg.natByte).map memval.Byte)) :
    Mem.load .Mint32 m N (zOfInt 148) = some (.Vint (ir a)) ∧
      Mem.load .Mint32 m N (zOfInt 152) = some (.Vint (ir b)) ∧
      Mem.load .Mint32 m N (zOfInt 156) = some (.Vint (ir c)) ∧
      (∀ o : Nat, 148 ≤ o → o < 480 → ∃ x, Mem.load .Mint8unsigned m N (zOfInt o) = some (.Vint x)) ∧
      SgZero m := by
  have hXl : (Sparse.RefineSg.sBytes 4 a ++ Sparse.RefineSg.sBytes 4 b ++ Sparse.RefineSg.sBytes 4 c ++
      Sparse.RefineSg.arr 4 stk 80).length = 332 := by
    simp [Sparse.RefineSg.sBytes, Sparse.RefineSg.leBytes, Sparse.RefineSg.arr]
    decide
  have hl' := hl
  rw [unsigned_off (by decide), zofNat] at hl'
  have h332 := loadbytes_sub hl' (s := 0) (k := 332) (by decide)
  rw [List.drop_zero, List.map_append, List.map_append,
    List.take_left' (by rw [List.length_map, List.length_map, hXl])] at h332
  have hz := loadbytes_sub hl' (s := 332) (k := 512) (by decide)
  rw [List.map_append, List.map_append,
    List.drop_left' (by rw [List.length_map, List.length_map, hXl]),
    List.take_of_length_le (by rw [List.length_map, List.length_map, List.length_replicate]; exact Nat.le_refl _),
    List.map_replicate, List.map_replicate] at hz
  have hz' : Mem.loadbytes m N (zOfInt 480) (ZArith.BinInt.Z.of_nat 512) =
      some (List.replicate 512 (.Byte (NautyVerified.RefineCells.natByte 0))) := by
    rw [zofNat]; exact hz
  obtain ⟨l148, l152, l156, l8⟩ := tail_after332 (a := a) (b := b) (c := c) (stk := stk)
    (by rw [unsigned_off (by decide), zofNat]; exact h332)
  refine ⟨l148, l152, l156, l8, fun o h1 h2 => ?_⟩
  have := load8z_of_loadbytes hz' (o - 480) (by omega)
  rwa [show (480 : Int) + ((o - 480 : Nat) : Int) = (o : Int) by omega] at this

/-- What the call of `refine_sg_pure` leaves, from `m` to `m'`, with the main loop's
result `fin`: its `lab`, `ptn` and active words, the model's scratch in the first `n`
entries of the work arrays (the old contents of `S` beyond), the mark arrays under the
new stamps, the new `numcells` and stamps in `nv_sg_arg`'s tail. -/
structure SgAfter {n : Nat} (L : Loc) (S : Scr) (fin : RefineSt n) (m m' : mem) : Prop where
  lab : ArrayAt m' .Mint32 L.bl L.lb (ints fin.lab) n
  ptn : ArrayAt m' .Mint32 L.bp L.pb (ints fin.ptn) n
  act : ∃ aw : Nat → Lib.Integers.int64, ArrayAt m' .Mint64 L.ba L.ab (longs aw) L.M ∧
    Spec.SetRep (fun w => bv64 (aw w)) L.M fin.active
  w1 : ∃ c : Nat → Lib.Integers.int,
    ArrayAt m' .Mint32 L.b1 0 (fun i => if i < n then .Vint (c i) else S.w1 i) L.c1
  w2 : ∃ c : Nat → Lib.Integers.int,
    ArrayAt m' .Mint32 L.b2 0 (fun i => if i < n then .Vint (c i) else S.w2 i) L.c2
  w4 : ∃ c : Nat → Lib.Integers.int,
    ArrayAt m' .Mint32 L.b4 0 (fun i => if i < n then .Vint (c i) else S.w4 i) L.c4
  w3 : ∃ h : Array Nat, h.size = n ∧ (∀ i < n, h[i]! < 2147483648) ∧
    ArrayAt m' .Mint32 L.b3 0 (ints h) n
  hi : W3Hi m' L n
  k1 : ∃ (st : Nat) (mk : Nat → Int), 1 ≤ st ∧ st ≤ 32000 ∧
    Mem.load .Mint32 m' N (zOfInt 152) = some (.Vint (ir st)) ∧
    ArrayAt m' .Mint16signed L.mb1 0 (Sparse.markVals mk) L.mc1 ∧
    ∀ i < L.mc1, 0 ≤ mk i ∧ mk i ≤ st
  k2 : ∃ (st : Nat) (mk : Nat → Int), 1 ≤ st ∧ st ≤ 32000 ∧
    Mem.load .Mint32 m' N (zOfInt 156) = some (.Vint (ir st)) ∧
    ArrayAt m' .Mint16signed L.mb2 0 (Sparse.markVals mk) L.mc2 ∧
    ∀ i < L.mc2, 0 ≤ mk i ∧ mk i ≤ st
  nc : Mem.load .Mint32 m' N (zOfInt 148) = some (.Vint (ir fin.numcells))
  sg : SgArgOk m'
  unch : Unch m m' (fun z => z ∈ [L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2, N])
  keep : Alloc.KeepA m m'
  valid : ∀ z, Mem.valid_block m z → Mem.valid_block m' z

theorem _root_.NautyVerified.Logic.ArrayAt.rebase {m : mem} {c : memory_chunk} {b : block} {base base' : Int}
    {vals : Nat → val} {k : Nat} (h : ArrayAt m c b base vals k) (e : base' = base) :
    ArrayAt m c b base' vals k := e ▸ h

theorem _root_.NautyVerified.Logic.Outside.rebase {m m' : mem} {b : block} {lo hi lo' hi' : Int} (h : Outside m m' b lo hi)
    (e1 : lo' = lo) (e2 : hi' = hi) : Outside m m' b lo' hi' := e1 ▸ e2 ▸ h

theorem stamp_nat {x : Int} (h : 1 ≤ x ∧ x ≤ 32000) : ∃ st : Nat, (st : Int) = x ∧ 1 ≤ st ∧ st ≤ 32000 :=
  ⟨x.toNat, by omega, by omega, by omega⟩

/-- The call's postcondition. -/
theorem post_sg (hR : NautyVerified.Sparse.RefineSg.RunHex) {n : Nat} {L : Loc}
    {G : Hex.SparseGraph n} {t : RefineSt n} {S : Scr} {E : ELoc} {d : Bool}
    {ev cv av kv : Nat → Lib.Integers.int} {m m' : mem} {v : val} {sg : Senv.t}
    (hok : Ok n L) (hm : Mem m L G t S) (hr : RepD d L t S) (hv : t.Valid L.level)
    (hb : Budget L.level t) (hc : t.longcode < 2 ^ 31)
    (hsat : (iterF (loopStep (.ofGraph G) L.level) n t).queue.isEmpty = true ∨
      n ≤ (iterF (loopStep (.ofGraph G) L.level) n t).numcells)
    (hf : SgFieldsAt m (callFields L t S E d)) (hsg : SgArgOk m)
    (he : ArrayAt m .Mint32 E.b (intOfZ (Ptrofs.unsigned E.ofs)) (fun j => .Vint (ev j)) E.len)
    (he0 : 0 < E.len) (hel : G.neighbors.size ≤ E.len) (helt : E.len < 2 ^ 62)
    (hev : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int))
    (hcv : ArrayAt m .Mint32 L.b1 0 (fun i => .Vint (cv i)) n)
    (hav : ArrayAt m .Mint32 L.b2 0 (fun i => .Vint (av i)) n)
    (hkv : ArrayAt m .Mint32 L.b4 0 (fun i => .Vint (kv i)) n)
    (hcst : d = true → ∀ v < n, cv v = ir (t.cellstart[v]! : Int))
    (hq : ∀ i < t.queue.size, av i = ir (t.queue[i]! : Int))
    (hdist : [L.bl, L.bp, L.ba, L.bv, L.bd, E.b, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2, N].Pairwise (· ≠ ·))
    (hcert : Sparse.RefineSg.Cert sg [.Vptr N Ptrofs.zero] m v m') :
    let fin := iterF (loopStep (.ofGraph G) L.level) n t
    v = .Vlong (lr (Hex.GraphIso.Nauty.mash fin.longcode fin.numcells : Nat)) ∧ SgAfter L S fin m m' ∧
      fin.Valid L.level ∧ fin.numcells + n ≤ 2 * n + Hex.GraphIso.Nauty.bcount fin.ptn L.level n := by
  intro fin
  have hn := hok.nlt
  have hMl := hok.Mlt
  have hlev := hok.levlt
  have hq' := queue_size_le hv.queue.set
  have hc1 := hm.k1.dyn.capLt
  have hc2 := hm.k2.dyn.capLt
  obtain ⟨stk, ins, hread, hins, hstkl⟩ := readAll_sg (d := d) hok hm hf hsg he he0 hcv hav hkv
  obtain ⟨s', hrun, hcorr, hscr, hval, hbud⟩ := run_sg (d := d) (ev := ev) (cv := cv) (av := av)
    (kv := kv) hR stk hok hm hr hv hb hc hsat hcst hq hev hel
  obtain ⟨m'', hsem, hsame⟩ := hcert
  cases hsem with
  | exec _ _ _ ptrs locs ins' res outs _ _ fetched located disjoint read ran written =>
  rw [loadFields_sg hf] at fetched
  obtain rfl := Option.some.inj fetched
  rw [locate_sg L t E d (by omega) (by omega) (by omega) (by omega) (by omega)] at located
  obtain rfl := Option.some.inj located
  rw [hread] at read
  obtain rfl := Option.some.inj read
  rw [callRun_sg L t E d ins (by omega) (by omega) (by omega) (by omega) hlev (by omega) (by omega)
    (by omega), NautyVerified.Sparse.RefineSg.SB.byteNat_eq, hins] at ran
  simp only [sgIns, Sparse.RefineSg.onBytes] at ran
  rw [decode_sg (h12 := tailB_drop t S hstkl)] at ran
  simp only [sgIns] at hrun
  simp only [hrun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ran
  obtain ⟨rfl, rfl⟩ := ran
  have d : Hybrid.Footprint.Disjoint (sgLocs n L E) := (List.pairwise_append.1 disjoint).2.1
  have hlb := fun p hp hw => (hsame.loadbytes _ _ _).trans
    (Hybrid.Footprint.writeAll_loadbytes written d p hp hw)
  have hacc : ∀ b c o, Mem.valid_access m c b o .Writable → Mem.valid_access m' c b o .Writable :=
    fun _ _ _ hv => hsame.valid_access.2
      ⟨fun z hz => (Hybrid.Footprint.writeAll_perm written _ _ _ _).1 (hv.1 z hz), hv.2⟩
  have hd : ((sgLocs n L E).map Hybrid.Footprint.Loc.b).Pairwise (· ≠ ·) := hdist
  have hout : ∀ l0 ∈ sgLocs n L E, Outside m m' l0.b (intOfZ (Ptrofs.unsigned l0.ofs))
      (intOfZ (Ptrofs.unsigned l0.ofs) + l0.len) := fun l0 h0 =>
    (outside_writeAll written fun l hl _ hb => by
      rw [eq_of_pairwise _ hd hl h0 hb]; exact ⟨Int.le_refl _, Int.le_refl _⟩).same hsame
  have z : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := by simp
  have lab' := NautyVerified.Proofs.Refine.arr32_after hm.lab (hacc _)
    (hlb (⟨L.bl, L.lofs, 4 * n, true, false⟩, (Sparse.RefineSg.arr 4 s'.lab n).map Sparse.RefineSg.natByte)
      (by simp [sgLocs, Sparse.RefineSg.encode, sgPar]) rfl)
  have ptn' := NautyVerified.Proofs.Refine.arr32_after hm.ptn (hacc _)
    (hlb (⟨L.bp, L.pofs, 4 * n, true, false⟩, (Sparse.RefineSg.arr 4 s'.ptn n).map Sparse.RefineSg.natByte)
      (by simp [sgLocs, Sparse.RefineSg.encode, sgPar]) rfl)
  have act' := NautyVerified.Proofs.Refine.arr64_after hm.act (hacc _)
    (hlb (⟨L.ba, L.aofs, 8 * L.M, true, true⟩,
      (Sparse.RefineSg.words s'.active L.M).map Sparse.RefineSg.natByte)
      (by simp [sgLocs, Sparse.RefineSg.encode, sgPar]) rfl)
  have hw3 := hm.w3
  rw [← z] at hcv hav hkv hw3
  have w1n := NautyVerified.Proofs.Refine.arr32_after hcv (hacc _)
    (hlb (⟨L.b1, Ptrofs.zero, 4 * n, true, false⟩, (Sparse.RefineSg.arr 4 s'.cst n).map Sparse.RefineSg.natByte)
      (by simp [sgLocs, Sparse.RefineSg.encode, sgPar]) rfl)
  have w2n := NautyVerified.Proofs.Refine.arr32_after hav (hacc _)
    (hlb (⟨L.b2, Ptrofs.zero, 4 * n, true, false⟩, (Sparse.RefineSg.arr 4 s'.act n).map Sparse.RefineSg.natByte)
      (by simp [sgLocs, Sparse.RefineSg.encode, sgPar]) rfl)
  have w3n := NautyVerified.Proofs.Refine.arr32_after hw3 (hacc _)
    (hlb (⟨L.b3, Ptrofs.zero, 4 * n, true, false⟩, (Sparse.RefineSg.arr 4 s'.hits n).map Sparse.RefineSg.natByte)
      (by simp [sgLocs, Sparse.RefineSg.encode, sgPar]) rfl)
  have w4n := NautyVerified.Proofs.Refine.arr32_after hkv (hacc _)
    (hlb (⟨L.b4, Ptrofs.zero, 4 * n, true, false⟩, (Sparse.RefineSg.arr 4 s'.hcl n).map Sparse.RefineSg.natByte)
      (by simp [sgLocs, Sparse.RefineSg.encode, sgPar]) rfl)
  have k1l := hlb (⟨L.mb1, Ptrofs.zero, 2 * L.mc1, true, false⟩,
      (Sparse.RefineSg.arr 2 s'.vm1 L.mc1).map Sparse.RefineSg.natByte)
      (by simp [sgLocs, Sparse.RefineSg.encode, sgPar]) rfl
  have k2l := hlb (⟨L.mb2, Ptrofs.zero, 2 * L.mc2, true, false⟩,
      (Sparse.RefineSg.arr 2 s'.vm2 L.mc2).map Sparse.RefineSg.natByte)
      (by simp [sgLocs, Sparse.RefineSg.encode, sgPar]) rfl
  have tl := hlb (⟨N, ofs148, 12 + 4 * 80 + 8 * 64, true, false⟩,
      (Sparse.RefineSg.sBytes 4 s'.numcells ++ Sparse.RefineSg.sBytes 4 s'.mv1 ++
        Sparse.RefineSg.sBytes 4 s'.mv2 ++ Sparse.RefineSg.arr 4 s'.stk 80 ++
        List.replicate 512 0).map Sparse.RefineSg.natByte)
      (by
        simp only [sgLocs, Sparse.RefineSg.encode, List.map_cons, List.map_nil, List.zip_cons_cons,
          List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
        iterate 12 right
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [tailB_drop t S hstkl]) rfl
  obtain ⟨l148, l152, l156, l8, lz⟩ := tail_after tl
  have c4 : csize .Mint32 = 4 := rfl
  have o1 := hout ⟨L.b1, Ptrofs.zero, 4 * n, true, false⟩ (by simp [sgLocs])
  have o2 := hout ⟨L.b2, Ptrofs.zero, 4 * n, true, false⟩ (by simp [sgLocs])
  have o3 := hout ⟨L.b3, Ptrofs.zero, 4 * n, true, false⟩ (by simp [sgLocs])
  have o4 := hout ⟨L.b4, Ptrofs.zero, 4 * n, true, false⟩ (by simp [sgLocs])
  have wext : ∀ {b : block} {c : Nat} {f : Nat → Int} {old : Nat → val},
      ArrayAt m .Mint32 b 0 old c → n ≤ c →
      ArrayAt m' .Mint32 b (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (fun i => .Vint (ir (f i))) n →
      Outside m m' b (intOfZ (Ptrofs.unsigned Ptrofs.zero))
        (intOfZ (Ptrofs.unsigned Ptrofs.zero) + ((4 * n : Nat) : Int)) →
      ∃ c' : Nat → Lib.Integers.int,
        ArrayAt m' .Mint32 b 0 (fun i => if i < n then .Vint (c' i) else old i) c :=
    fun {_ _ f _} ha _ hn ho => ⟨fun i => ir (f i),
      (ha.outside 0 n (hn.rebase (by rw [z]; simp)) (ho.rebase (by rw [z]; simp)
        (by rw [z, c4]; push_cast; omega))).congr fun i _ => by
          by_cases hi : i < n <;> simp [hi]⟩
  obtain ⟨st1, est1, s1a, s1b⟩ := stamp_nat hscr.mv1
  obtain ⟨st2, est2, s2a, s2b⟩ := stamp_nat hscr.mv2
  have hN : N ∈ ([L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2] ++ [N] : List block) :=
    List.mem_append_right _ (List.mem_singleton_self N)
  have hu : Unch m m' (fun z => z ∈ [L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2, N]) :=
    NautyVerified.Proofs.Refine.Unch.same (NautyVerified.Proofs.Refine.unch_writeAll written
      fun l hl hw => by
        simp only [sgLocs, List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact absurd hw Bool.false_ne_true | exact hN | simp) hsame
  refine ⟨by rw [hcorr.longcode], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu,
    NautyVerified.Proofs.Refine.KeepA.same (NautyVerified.Proofs.Refine.keepA_writeAll written) hsame,
    fun z hz => hsame.valid_block.2 (Hybrid.Footprint.writeAll_valid written z hz)⟩,
    hval, hbud⟩
  · exact lab'.congr fun i hi => by rw [hcorr.lab i hi]; rfl
  · exact ptn'.congr fun i hi => by rw [hcorr.ptn i hi]; rfl
  · exact ⟨fun i => Int64.repr (zOfInt (s'.active i).toNat), act',
      NautyVerified.Proofs.Graph.setRep_congr hcorr.active fun k _ => (bv64_toNat_repr _).symm⟩
  · exact wext hm.w1 hok.c1 w1n o1
  · exact wext hm.w2 hok.c2 w2n o2
  · exact wext hm.w4 hok.c4 w4n o4
  · refine ⟨Array.ofFn (n := n) fun i => (s'.hits i).toNat, by simp, fun i hi => ?_,
      (w3n.rebase (by rw [z])).congr fun i hi => ?_⟩
    · have := hscr.hits i hi
      rw [getElem!_pos (Array.ofFn (n := n) fun j => (s'.hits j).toNat) i (by simpa using hi),
        Array.getElem_ofFn]
      dsimp only
      omega
    · have := hscr.hits i hi
      show _ = Vint (ir (((Array.ofFn (n := n) fun j => (s'.hits j).toNat)[i]! : Nat) : Int))
      rw [getElem!_pos (Array.ofFn (n := n) fun j => (s'.hits j).toNat) i (by simpa using hi),
        Array.getElem_ofFn, Int.toNat_of_nonneg this.1]
  · obtain ⟨T, hT, ha⟩ := hm.hi
    exact ⟨T, hT, ha.of_outside o3 (by rw [z, c4]; push_cast; omega)⟩
  · refine ⟨st1, s'.vm1, s1a, s1b, by rw [l152, est1], ?_, fun i hi => ?_⟩
    · rw [List.map_map] at k1l
      exact NautyVerified.Sparse.RefineSg.SB.array16_of_bytes (base := 0)
        (by rw [← zofNat]; exact k1l)
        (fun i hi => ⟨(hscr.vm1 i hi).1, by have := (hscr.vm1 i hi).2; omega⟩)
        (fun i hi => hacc _ _ _ (hm.k1.arr.writable i hi)) (Int.le_refl _) (by omega)
    · exact ⟨(hscr.vm1 i hi).1, by rw [est1]; exact (hscr.vm1 i hi).2⟩
  · refine ⟨st2, s'.vm2, s2a, s2b, by rw [l156, est2], ?_, fun i hi => ?_⟩
    · rw [List.map_map] at k2l
      exact NautyVerified.Sparse.RefineSg.SB.array16_of_bytes (base := 0)
        (by rw [← zofNat]; exact k2l)
        (fun i hi => ⟨(hscr.vm2 i hi).1, by have := (hscr.vm2 i hi).2; omega⟩)
        (fun i hi => hacc _ _ _ (hm.k2.arr.writable i hi)) (Int.le_refl _) (by omega)
    · exact ⟨(hscr.vm2 i hi).1, by rw [est2]; exact (hscr.vm2 i hi).2⟩
  · rw [l148, hcorr.numcells]
  · have hnot : Block.nvSgE0 ∉ [L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2, N] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
      all_goals exact fun e => hok.e0w _ (by simp [Loc.wblocks]) e.symm
    obtain ⟨x0, hx0⟩ := hsg.2.2.1
    exact ⟨fun o ho => hsame.perm.2 ((Hybrid.Footprint.writeAll_perm written _ _ _ _).1 (hsg.1 o ho)), l8,
      ⟨x0, hx0.unch hu hnot⟩, lz⟩

end NautyVerified.Proofs.Sparse.Refine
