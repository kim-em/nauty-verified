import Track4.Sp.Fn.Nauty.FrontA

/-!
# `nauty()`: indices 548 to the `memset` of `fixedpts` (index 568)

`r13 = stats`; `stats->grpsize1 = 1.0` (8 bytes from `.rodata` `0x411828`, `NT`'s
`RomInv nautyOneA 8`), `grpsize2 = 0`, `numgenerators = 0`, `numorbits = n`, `numnodes`,
`numbadleaves`, `tctotal`, `canupdates` zero (two `movups` of `xmm0 = 0`); `EMPTYSET(fixedpts, m)`:
`M > 0`, so the `jae 40472b` skip at `0x404767` is not taken; `m` is spilled to the frame
slot `0x08`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## The `statsblk` as a region -/

/-- The fields `l` tile the bytes from offset `o` in order. -/
def fbTiles : List StatsF → Nat → Bool
  | [], _ => true
  | f :: l, o => f.off == o && fbTiles l (o + f.width)

theorem fb_cells_owned (sb : BitVec 64) : ∀ (l : List StatsF) (o : Nat), l.Nodup →
    fbTiles l o = true → o + (l.map StatsF.width).sum ≤ 2 ^ 64 → ∀ m,
    Owned (l.map StatsF.width).sum (sb + BitVec.ofNat 64 o) m → ∃ T, (statsR sb).cells l T m
  | [], o, _, _, _, m, h => ⟨fun _ => 0, by
      rw [List.map_nil, List.sum_nil, Owned.zero] at h; exact h⟩
  | f :: l, o, hnd, ht, hs, m, h => by
      simp only [fbTiles, Bool.and_eq_true, beq_iff_eq] at ht
      simp only [List.map_cons, List.sum_cons] at hs h
      rw [Owned.split _ _ _ (by omega)] at h
      obtain ⟨x, y, hu, hd, ⟨bs, hl, hx⟩, hy⟩ := h
      have ea : sb + BitVec.ofNat 64 o + BitVec.ofNat 64 f.width =
          sb + BitVec.ofNat 64 (o + f.width) := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
      rw [ea] at hy
      obtain ⟨T, hT⟩ := fb_cells_owned sb l (o + f.width) (List.nodup_cons.1 hnd).2 ht.2
        (by omega) y hy
      refine ⟨setF T f (Int.ofBytes bs), ?_⟩
      simp only [Region.cells, List.map_cons, sepList]
      refine ⟨x, y, hu, hd, ?_, ?_⟩
      · simp only [setF_self, cell]
        rw [show (statsR sb).width f = f.width from rfl, Int.toBytes_ofBytes _ _ (by omega),
          List.take_of_length_le (by omega),
          show (statsR sb).addr f = sb + BitVec.ofNat 64 f.off from rfl, ht.1]
        exact hx
      · have e : (statsR sb).cells l (setF T f (Int.ofBytes bs)) = (statsR sb).cells l T :=
          Region.cells_congr _ fun g hg => by
            have : g ≠ f := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hg)
            simp [setF, this]
        have := hT
        rw [← e] at this
        exact this

/-- 88 owned bytes are a `statsblk`. -/
theorem fb_stats_owned {sb : BitVec 64} {m : Mem 64} (h : Owned 88 sb m) :
    ∃ T, (statsR sb).At T m := by
  have := fb_cells_owned sb StatsF.all 0 StatsF.nodup_all (by decide) (by decide) m
    (by rw [show (StatsF.all.map StatsF.width).sum = 88 by decide, BitVec.add_zero]; exact h)
  exact this

/-- A store into a field of the `statsblk`. -/
theorem fb_st {sb : BitVec 64} {T : StatsF → Int} {F : Mem 64 → Prop} {m m' : Mem 64}
    (f : StatsF) (h : m =⋆ (statsR sb).At T ⋆ F) {x : BitVec 64} {k : Nat} {v : Int}
    (hm' : m.storeInt x k v = m') (hx : x = sb + BitVec.ofNat 64 f.off)
    (hk : f.width = k) : m' =⋆ (statsR sb).At (setF T f v) ⋆ F := by
  subst hm' hx hk; exact (statsR sb).store h f v

/-! ## `grpsize1`'s `1.0` -/

theorem fb_rom8 (m : Mem 64) (off : Nat) (bs : List UInt8) (hoff : off + 8 ≤ 4096)
    (hb : (sparsePiece_11000.drop off).take 8 = bs) :
    Mem.loadBytes ((m.storeBytes (BitVec.ofNat 64 0x411000)
      (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)))) (BitVec.ofNat 64 (0x411000 + off)) 8 =
      some bs := by
  have hl := sparsePiece_11000_length
  have hbl : bs.length = 8 := by rw [← hb]; simp [hl]; omega
  rw [← hbl]
  refine loadBytes_of_get (bs := bs) fun i hi => ?_
  have hi' : i < 8 := by omega
  have ha : BitVec.ofNat 64 (0x411000 + off) + BitVec.ofNat 64 i =
      BitVec.ofNat 64 0x411000 + BitVec.ofNat 64 (off + i) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add off i, BitVec.add_assoc]
  rw [ha, Mem.storeBytes, get?_eq_getElem?, union_eq, getElem?_union, ← get?_eq_getElem?,
    get?_At_idx _ _ _ (by omega) (by simp [hl, sparsePiece_12000_length, sparsePiece_13000_length])]
  have h1 := congrArg (·[i]?) hb
  simp only [List.getElem?_take, List.getElem?_drop, hi', ↓reduceIte] at h1
  rw [List.getElem?_append_left (by omega), h1, List.getElem?_eq_getElem hi]
  rfl

theorem fb_one : Mem.loadInt sparseImage.romMem nautyOneA 8 =
    some (Int.ofBytes ((sparsePiece_11000.drop 0x828).take 8)) := by
  rw [Mem.loadInt, sparse_romMem]
  rw [show nautyOneA = BitVec.ofNat 64 (0x411000 + 0x828) from rfl, fb_rom8 _ 0x828 _ (by omega) rfl,
    Option.map_some]

/-! ## The registers the segments keep -/

/-- The registers indices 548 to 598 keep (all but `r13`). -/
structure FK (s d : MachineData) : Prop where
  rsp : d.regs.rsp = s.regs.rsp
  df : d.df = s.df
  rbx : d.regs.rbx = s.regs.rbx
  rbp : d.regs.rbp = s.regs.rbp
  r12 : d.regs.r12 = s.regs.r12
  r14 : d.regs.r14 = s.regs.r14
  r15 : d.regs.r15 = s.regs.r15
  r8 : d.regs.r8 = s.regs.r8
  rom : d.rom = s.rom

theorem FK.trans {s d e : MachineData} (h1 : FK s d) (h2 : FK d e) : FK s e :=
  ⟨h2.rsp.trans h1.rsp, h2.df.trans h1.df, h2.rbx.trans h1.rbx, h2.rbp.trans h1.rbp,
    h2.r12.trans h1.r12, h2.r14.trans h1.r14, h2.r15.trans h1.r15, h2.r8.trans h1.r8,
    h2.rom.trans h1.rom⟩

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- Index 548 to 550: `r13 = stats`. -/
theorem fb548 (s : MachineData) (B : NautyF → Int) (W : Mem 64 → Prop) (sb : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At B ⋆ W) (hst : B .stats = sb.toInt) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 550 ∧ FK s st.data ∧
      st.data.dmem = s.dmem ∧ st.data.regs.r13.toBitVec = sb) ⟨s, A 548⟩ := by
  have h1 := nautyR.load hm .stats
  rw [hst] at h1
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.stats) sb.toInt)) = sb
  rw [show nautyR.width NautyF.stats = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl,
    BitVec.ofInt_toInt]

end

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx
use_load_rom

theorem fb_a551 : ((Layout.apply chunk025 chunk025_layout.toLayout).addrOf 551 + 53507).toBitVec =
    nautyOneA := by
  rw [show (Layout.apply chunk025 chunk025_layout.toLayout).addrOf 551 = (0x404725 : Int64) from
    (A_eq 551).trans (by decide)]
  decide

set_option maxHeartbeats 1000000 in
/-- Index 550: `rax = 1.0` (`.rodata` `0x411828`). -/
theorem fb550 (s : MachineData) (hrom : s.rom = sparseImage.romMem)
    (hab : Absent nautyOneA 8 s.dmem) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 551 ∧ FK s st.data ∧
      st.data.dmem = s.dmem ∧ st.data.regs.r13 = s.regs.r13) ⟨s, A 550⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [address_size, rip_addr]
    rw [fb_a551]
    exact loadInt_none (by decide) (by simpa using hab 0 (by decide))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [address_size, rip_addr]
    rw [fb_a551, hrom]
    exact fb_one
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

end

theorem fb_pxor (r : BitVec 512) :
    (r.replaceLow (BitVec.ofNat 128 r.toNat ^^^ BitVec.ofNat 128 r.toNat)).setWidth 128 = 0#128 := by
  rw [BitVec.xor_self]
  apply BitVec.eq_of_toNat_eq
  have := Calloc.replaceLow_low128 r 0#128
  rw [BitVec.toNat_setWidth]
  have h2 := congrArg BitVec.toNat this
  simpa using h2

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- Indices 551 to 557: `xmm0 = 0`, `rdx = m`, `stats->grpsize1 = rax`, `rax = fixedpts`,
`rcx = m`, `rdx = 8 m`. -/
theorem fb551 (s : MachineData) (B : NautyF → Int) (T : StatsF → Int) (F : Mem 64 → Prop)
    (sb : BitVec 64) (M p : Nat)
    (hm : s.dmem =⋆ nautyR.At B ⋆ ((statsR sb).At T ⋆ F)) (hr13 : s.regs.r13.toBitVec = sb)
    (hbm : B .m = M) (hbf : B .fixedpts = p) (hM : M ≤ 1024) (hp : p < 2 ^ 47) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 557 ∧ FK s st.data ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 p ∧
      st.data.regs.rcx.toBitVec = BitVec.ofNat 64 M ∧
      st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (8 * M) ∧
      st.data.zmms.zmm0.setWidth 128 = 0#128 ∧
      ∃ v, (st.data.dmem =⋆ nautyR.At B ⋆ ((statsR sb).At (setF T .grpsize1 v) ⋆ F)))
      ⟨s, A 551⟩ := by
  have h1 := nautyR.load hm .m
  rw [hbm] at h1
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.m = 4 from rfl, sx_val M (by omega)]
  have hs := (statsR sb).load (sep_swap hm) .grpsize1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hs (by simp only [statsR, StatsF.off]; naddrs hr13)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hm1 := fb_st .grpsize1 (sep_swap hm) hd1 (by simp only [StatsF.off]; naddrs hr13) rfl
  clear hd1
  have h2 := nautyR.load (sep_swap hm1) .fixedpts
  rw [hbf] at h2
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.fixedpts = 8 from rfl, q8_val p (by omega)]
  have e8 : BitVec.ofNat 64 M <<< 3 = BitVec.ofNat 64 (8 * M) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, e8]
  sym =>
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
    fb_pxor _, _, sep_swap hm1⟩

end

end Track4.Sp.Fn.NautyBody
