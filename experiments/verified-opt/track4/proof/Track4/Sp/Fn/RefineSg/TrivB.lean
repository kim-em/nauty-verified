import Track4.Sp.Fn.RefineSg.TrivA
import Track4.Sp.Fn.RefineSg.TrivPure
import Track4.Sp.Fn.RefineSg.NtSg
import Track4.Sp.Fn.RefineSg.StartA

/-!
# `refine_sg`'s trivial pass, part B: the splitter's row (directives 781-791)

`tb_a`: `vertex = lab[split]`, `rcx = v[vertex]`, `rdx = d[vertex]`, slot `0x08` = slot `0x28`
xor `0x6b1d`; no neighbours -> 686 (`BotIn`), else on to 792 (`TB792`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)
open Track4.IO (rip_addr bv_ne_zero)

theorem tb_row_bounds {P : RP} {st : RefineSt P.n} (hv : st.Valid P.level) {q : Nat} (hq : q < P.n) :
    st.lab[q]! < P.n ∧ P.G.offsets[st.lab[q]!]! + (Graph.ofGraph P.G).degree st.lab[q]! ≤
      P.G.neighbors.size := by
  have hl := Hex.GraphIso.Nauty.Sparse.perm_bound hv.lab hq
  have hlo := P.G.offset_mono (i := st.lab[q]!) (j := st.lab[q]! + 1) (by omega) (by omega)
  have hhi := P.G.offset_le (i := st.lab[q]! + 1) (by omega)
  refine ⟨hl, ?_⟩
  simp only [Graph.degree, Graph.ofGraph]; omega

/-- A vertex has at most `n` neighbours (its row has no repeats). -/
theorem tb_degree_le {n : Nat} (G : Hex.SparseGraph n) {v : Nat} (hv : v < n) :
    (Graph.ofGraph G).degree v ≤ n := by
  have hnd := Hex.GraphIso.Nauty.Sparse.Graph.row_nodup G ⟨v, hv⟩
  have hs := List.Nodup.length_le_of_subset hnd (l₂ := List.range n) fun x hx => by
    simp only [Graph.row, List.mem_map, List.mem_range'] at hx
    obtain ⟨e, he, rfl⟩ := hx
    have hlo := G.offset_mono (i := v) (j := v + 1) (by omega) (by omega)
    have hhi := G.offset_le (i := v + 1) (by omega)
    exact List.mem_range.2 (Graph.neighbor_lt G ⟨v, hv⟩ (by simp only [Graph.ofGraph] at he ⊢; omega))
  simpa [Graph.row, Graph.degree] using hs

/-- The fresh scratch with the pass's stamp `1` and nothing marked. -/
def scr1 {n : Nat} (st : RefineSt n) (W : Nat → Int) : RefineSt n :=
  { withScrX st W with marks := Array.replicate n 0, vmarks := Array.replicate n 0, stamp := 1 }

/-- The trivial pass on a splitter without neighbours only stamps and hashes `0`. -/
theorem ss_deg0 {n : Nat} (g : Graph n) (level split : Nat) (st : RefineSt n) (W : Nat → Int)
    (hd : g.degree st.lab[split]! = 0) :
    splitSingleton g level split (withScrX st W) =
      (scr1 st W).hash 0 := by
  rw [NautyVerified.Proofs.Sparse.Refine.Trivial.splitSingleton_eq]
  have hs : markScan g (withScrX st W).cellstart (withScrX st W).marks (withScrX st W).vmarks
      ((withScrX st W).stamp + 1) (withScrX st W).lab[split]! =
      (Array.replicate n 0, #[], Array.replicate n 0) := by
    rw [scanAt_full]
    simp only [Graph.degree] at hd
    show scanAt g st.cellstart g.offsets[st.lab[split]!]!
      (g.offsets[st.lab[split]! + 1]! - g.offsets[st.lab[split]!]!) = _
    rw [hd]; rfl
  simp only [hs, sortCells_small (X := (#[] : Array Nat)) (by decide)]
  rfl

/-- `Rep` of the degree-0 result, slot `0x08` changed. -/
theorem rep_deg0 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (W : Nat → Int) (x : Int) :
    Rep P { V with fr := setF V.fr .s08 x }
      ((scr1 st W).hash 0) :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, by
    show BitVec.ofInt 32 (setF V.fr .s08 x .s24) = _
    rw [setF_ne _ _ (by decide)]; exact h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

/-- `Rep` with slot `0x08` changed. -/
theorem rep_s08 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (x : Int) :
    Rep P { V with fr := setF V.fr .s08 x } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, by
    show BitVec.ofInt 32 (setF V.fr .s08 x .s24) = _
    rw [setF_ne _ _ (by decide)]; exact h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

theorem tb_xor2 (lc : Nat) : lc ^^^ 0x6b1d ^^^ 0x6b1d = lc := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem tb_xor (lc : Nat) (h : lc < 32768) :
    BitVec.ofNat 64 lc ^^^ 27421#64 = BitVec.ofNat 64 (lc ^^^ 0x6b1d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : lc < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 0x6b1d < 2 ^ 64),
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (by omega) (by decide))]

theorem tb_mash0 (lc : Nat) (h : lc < 32768) : Hex.GraphIso.Nauty.mash lc 0 = lc ^^^ 0x6b1d := by
  unfold Hex.GraphIso.Nauty.mash
  rw [Nat.add_zero]
  apply Nat.and_two_pow_sub_one_of_lt_two_pow (n := 15)
  exact Nat.xor_lt_two_pow (by omega) (by decide)

/-- **At 792**: the splitter has neighbours; `rcx = v[vertex]`, `rdx = d[vertex]`. -/
structure TB792 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  c : TrC t P st split V s
  rbx : s.regs.rbx.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st1
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  fresh1 : ∀ i < P.mc1, V.mk1 i < V.st1
  fresh2 : ∀ i < P.mc2, V.mk2 i < V.st2
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 P.G.offsets[st.lab[split]!]!
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (P.g.degree st.lab[split]!)
  d0 : 0 < P.g.degree st.lab[split]!

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem tb_a (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (W : Nat → Int)
    (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level) (hT : T781 t P st split V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 686 1555) ∧ P.g.degree st.lab[split]! = 0 ∧
        ∃ V', BotIn t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 792 1555) ∧
        ∃ x, TB792 t P st split { V with fr := setF V.fr .s08 x } m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 781⟩ := by
  have hC := hT.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hq := hC.lt
  have hn1 := hF.nm.nlt
  have hsb := sg_bounds hm
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hq
  have hlq : V.lab split = (st.lab[split]! : Int) := hC.rep.lab split hq
  have hlb := hF.labB
  have hvb := hsb.vLt
  have hdb := hsb.dLt
  obtain ⟨F50, h50⟩ := fr_load hm .s50
  obtain ⟨F58, h58⟩ := fr_load hm .s58
  obtain ⟨F28, h28⟩ := fr_load hm .s28
  obtain ⟨Fl, hlab⟩ := lab_load hm hq
  obtain ⟨Fv, hvl⟩ := sgv_ld hm hl
  obtain ⟨Fd, hdl⟩ := sgd_ld hm hl
  have e50 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s50.width (V.fr .s50))) = P.L.v := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s50))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.at_.fr.v]
  have e58 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s58.width (V.fr .s58))) = P.L.d := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s58))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.at_.fr.d]
  have e28 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s28.width (V.fr .s28))) =
      BitVec.ofNat 64 st.longcode := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s28))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.code]
  have elb : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab split)))) =
      BitVec.ofNat 64 st.lab[split]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hlq, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  have ev : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.G.offsets[st.lab[split]!]! : Int))) =
      BitVec.ofNat 64 P.G.offsets[st.lab[split]!]! := by
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  have ed : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      ((Graph.ofGraph P.G).degree st.lab[split]! : Int)))) =
      BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[split]!) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by have := tb_degree_le P.G hl; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hlab ?_
    kaddr; simp only [cellAddr, hC.regs.lab, hC.rbp, Int.natCast_one,
      show BitVec.ofInt 64 (1 : Int) = 1#64 from rfl, BitVec.mul_one]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, elb]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h50 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 80) = 80#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h58 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 88) = 88#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e50, e58]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hvl ?_
    kaddr; simp only [cellAddr, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hdl ?_
    kaddr; simp only [cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ev, ed]
  obtain ⟨F8, h8⟩ := fr_load hm .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h28 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    refine at_eq h8 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access,
    Kraken.Effects.All, e28]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s08 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  rename_i vx fa
  have hvx : vx = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d) := by
    simp (config := { zetaDelta := true }) only [vx, Nat.shiftRight_zero, ofNat_toNat_bv, e28]
    exact tb_xor _ hC.lc
  clear_value vx
  subst hvx
  simp only [ofNat_toNat_bv] at hm1
  have hs08 : BitVec.ofInt 64 (setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt .s08) =
      BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d) := by
    rw [setF_self, BitVec.ofInt_toInt]
  have hs28 : BitVec.ofInt 64 (setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt .s28) =
      BitVec.ofNat 64 st.longcode := by
    rw [setF_ne _ _ (by decide)]; exact hC.code
  have hregs := hC.regs
  have hdl := tb_degree_le P.G hl
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[split]!) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self, ofNat_toNat_bv]
  clear_value vt; subst hvt
  by_cases hd0 : (Graph.ofGraph P.G).degree st.lab[split]! = 0
  · have hz : (BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[split]!) == BitVec.zero 64) = true := by
      rw [hd0]; rfl
    sym =>
    kstep 1
    tactic =>
    simp only [hz, ↓reduceIte]
    have hr := ss_deg0 P.g P.level split st W hd0
    have hlc : ((scr1 st W).hash 0).longcode = st.longcode ^^^ 0x6b1d := tb_mash0 _ hC.lc
    have hc1 : BitVec.ofInt 64 (setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt .s08) =
        BitVec.ofNat 64 (splitSingleton P.g P.level split (withScrX st W)).longcode := by
      rw [hr, hlc]; exact hs08
    have hc2 : BitVec.ofInt 64 (setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt .s28) =
        BitVec.ofNat 64 ((splitSingleton P.g P.level split (withScrX st W)).longcode ^^^ 0x6b1d) := by
      rw [hr, hlc, tb_xor2]; exact hs28
    have hrep : Rep P { V with fr := setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt }
        (splitSingleton P.g P.level split (withScrX st W)) := by
      rw [hr]; exact rep_deg0 hC.rep W _
    exact .done _ (Or.inl ⟨rfl, hd0, { V with fr := setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt },
      ⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩, frOk_set hC.at_.fr (by decide) _, hm1⟩,
      hrep, ⟨hregs.lab, hregs.ptn, hregs.level⟩, hc1, hc2⟩)
  · have hz : (BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[split]!) == BitVec.zero 64) = false :=
      Track4.IO.bv_ne_zero (by rw [BitVec.toNat_ofNat]; omega)
    sym =>
    kstep 1
    tactic =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, _, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      frOk_set hC.at_.fr (by decide) _, hm1⟩, rep_s08 hC.rep _, ⟨hregs.lab, hregs.ptn, hregs.level⟩,
      hC.lt, hC.rbp, hs28, hC.lc⟩, hT.rbx, hT.r13, hT.fresh1, hT.fresh2, hs08, rfl, rfl, Nat.pos_of_ne_zero hd0⟩⟩)
