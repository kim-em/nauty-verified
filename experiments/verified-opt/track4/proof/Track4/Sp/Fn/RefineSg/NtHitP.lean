import Track4.Sp.Fn.RefineSg.NtCntL
import HexGraphIso.Nauty.Sparse.TouchSort

/-!
# `refine_sg`'s nontrivial pass, part 2p: after the count scan (pure)

`nt_cinv_end`: the count scan's ghost invariant `CInv` at the end of the splitter cell (from
`cinv_init`, `cinv_upto`, `cinv_next`); `nt_end`: the touched starts are fewer than `n` and below `n`,
the hit counts below `2^31`. `HV`: the value facts that hold from the hit count (510) to the cell
loop (519); `ntmid_of` builds `NtMid` from them, `passend_of` the `PassEnd` of the empty case.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.SparseDispatch
open Hex.GraphIso.Nauty (mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial

theorem sortCells_size' (xs : Array Nat) : (sortCells xs).size = xs.size := by
  have h := (Hex.GraphIso.Nauty.Sparse.sortCells_perm xs).length_eq
  simpa using h

theorem sortCells_one (xs : Array Nat) (h : xs.size = 1) : sortCells xs = xs := by
  have hp := Hex.GraphIso.Nauty.Sparse.sortCells_perm xs
  obtain ⟨l⟩ := xs
  match l, h with
  | [a], _ =>
    have e : (sortCells ⟨[a]⟩).toList = [a] := List.perm_singleton.mp hp
    exact Array.ext' e

/-- `CInv` at the end of the splitter cell. -/
theorem nt_cinv_end {P : RP} {st : RefineSt P.n} {W : Nat → Int} {split : Nat}
    (hv : st.Valid P.level) (hn : P.n < 2 ^ 31) (hsp : split < P.n)
    (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level)
    (hW : ∀ v < P.n, (withScrX st W).hits[v]! < 2 ^ 31) :
    CInv P.G (withScrX st W) split ((withScrX st W).cellend[split]! + 1) 0 := by
  have hvX := withScrX_valid hv W
  obtain ⟨_, hse, hce⟩ := split_cell hvX hsp hstart
  have key : ∀ d, split + d ≤ (withScrX st W).cellend[split]! + 1 →
      CInv P.G (withScrX st W) split (split + d) 0 := by
    intro d
    induction d with
    | zero => intro _; exact cinv_init P.G hvX split hW
    | succ d ih =>
      intro hd
      have h := ih (by omega)
      have hq : split + d < P.n := by omega
      have h2 := cinv_next P.G (show split ≤ split + d by omega)
        (cinv_upto P.G hvX hn hq h _ (Nat.le_refl _))
      rwa [show split + d + 1 = split + (d + 1) by omega] at h2
  have h3 := key ((withScrX st W).cellend[split]! + 1 - split) (by omega)
  rwa [show split + ((withScrX st W).cellend[split]! + 1 - split) =
    (withScrX st W).cellend[split]! + 1 by omega] at h3

/-- After the count scan: at most `n` touched starts, each below `n`; hit counts below `2^31`. -/
theorem nt_end {P : RP} {st : RefineSt P.n} {W : Nat → Int} {split : Nat}
    (hv : st.Valid P.level) (hn : P.n < 2 ^ 31) (hsp : split < P.n)
    (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level)
    (hW : ∀ v < P.n, (withScrX st W).hits[v]! < 2 ^ 31) :
    (ntC P st W split).2.2.size ≤ P.n ∧
      (∀ i < (ntC P st W split).2.2.size, (ntC P st W split).2.2[i]! < P.n) ∧
      ∀ v < P.n, (ntC P st W split).2.1[v]! < 2 ^ 31 := by
  obtain ⟨hsc, hb⟩ := nt_cinv_end hv hn hsp hstart hW
  have hm : ∀ x, x ∈ (ntC P st W split).2.2.toList → x < P.n :=
    fun x hx => ((hsc.touch.members x).mp hx).1
  refine ⟨touched_le' hsc, fun i hi => hm _ ?_, hb⟩
  rw [getElem!_pos _ i hi]; exact Array.getElem_mem_toList hi

/-- The value facts from the hit count (510) to the cell loop (519). -/
structure HV (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) : Prop where
  vlab : V.lab = V0.lab
  vptn : V.ptn = V0.ptn
  vnc : V.nc = V0.nc
  vaw : V.aw = V0.aw
  vw1 : V.w1 = V0.w1
  vw2 : V.w2 = V0.w2
  vst1 : V.st1 = V0.st1
  vmk2 : V.mk2 = V0.mk2
  vst2 : V.st2 = V0.st2
  rep : Rep P V0 st
  fr24 : V.fr .s24 = V0.fr .s24
  fr40 : V.fr .s40 = V0.fr .s40
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.p4
  hits : ∀ v < P.n, V.w3 v = ((ntC P st V0.w3 split).2.1[v]! : Int)
  hhi : ∀ v, P.n ≤ v → V.w3 v = V0.w3 v
  mkb : ∀ k < P.mc1, 0 ≤ V.mk1 k ∧ V.mk1 k ≤ V0.st1
  s08 : BitVec.ofInt 64 (V.fr .s08) =
    BitVec.ofNat 64 (mash st.longcode (ntC P st V0.w3 split).2.2.size)
  s74 : V.fr .s74 = ((ntC P st V0.w3 split).2.2.size : Int)

section
variable {P : RP} {st : RefineSt P.n} {split : Nat} {V0 V : BV}

theorem HV.setfr (h : HV P st split V0 V) (f : RSF)
    (hf : f ≠ .s24 ∧ f ≠ .s40 ∧ f ≠ .s18 ∧ f ≠ .s08 ∧ f ≠ .s74) (x : Int) :
    HV P st split V0 { V with fr := setF V.fr f x } :=
  ⟨h.vlab, h.vptn, h.vnc, h.vaw, h.vw1, h.vw2, h.vst1, h.vmk2, h.vst2, h.rep,
    by show setF V.fr f x .s24 = _; rw [setF_ne _ _ (Ne.symm hf.1)]; exact h.fr24,
    by show setF V.fr f x .s40 = _; rw [setF_ne _ _ (Ne.symm hf.2.1)]; exact h.fr40,
    by show BitVec.ofInt 64 (setF V.fr f x .s18) = _; rw [setF_ne _ _ (Ne.symm hf.2.2.1)]; exact h.s18,
    h.hits, h.hhi, h.mkb,
    by show BitVec.ofInt 64 (setF V.fr f x .s08) = _; rw [setF_ne _ _ (Ne.symm hf.2.2.2.1)]; exact h.s08,
    by show setF V.fr f x .s74 = _; rw [setF_ne _ _ (Ne.symm hf.2.2.2.2)]; exact h.s74⟩

theorem HV.w4 (h : HV P st split V0 V) (w : Nat → Int) : HV P st split V0 { V with w4 := w } :=
  ⟨h.vlab, h.vptn, h.vnc, h.vaw, h.vw1, h.vw2, h.vst1, h.vmk2, h.vst2, h.rep, h.fr24, h.fr40,
    h.s18, h.hits, h.hhi, h.mkb, h.s08, h.s74⟩

theorem HV.marks (h : HV P st split V0 V)
    (hb : ∀ v < P.n, (ntC P st V0.w3 split).2.1[v]! < 2 ^ 31) : MarksOk P V := by
  have hM := h.rep.marks
  refine ⟨by rw [h.vst1]; exact hM.st1, by rw [h.vst2]; exact hM.st2,
    fun i hi => by rw [h.vst1]; exact h.mkb i hi,
    fun i hi => by rw [h.vmk2, h.vst2]; exact hM.mk2 i hi, fun i hi => ?_⟩
  by_cases hin : i < P.n
  · rw [h.hits i hin]; have := hb i hin; omega
  · rw [h.hhi i (by omega)]; exact hM.hits i hi

theorem HV.repS (h : HV P st split V0 V) (hM : MarksOk P V) :
    Rep P V (ntS P st V0.w3 split) := by
  have r := h.rep
  exact ⟨fun i hi => by rw [h.vlab]; exact r.lab i hi, fun i hi => by rw [h.vptn]; exact r.ptn i hi,
    by rw [h.vnc]; exact r.nc, by rw [h.vaw]; exact r.act,
    fun v hv => by rw [h.vw1]; exact r.starts v hv,
    fun i hi => by rw [h.vw2]; exact r.queue i hi, by rw [h.fr24]; exact r.nactive, hM, r.ptnSmall⟩

end

theorem nt_hb {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V0 V : BV}
    (hF : Fixed t P) (h : HV P st split V0 V) (hsti : StI P st) (hlt : split < P.n)
    (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level) :
    (ntC P st V0.w3 split).2.2.size ≤ P.n ∧
      (∀ i < (ntC P st V0.w3 split).2.2.size, (ntC P st V0.w3 split).2.2[i]! < P.n) ∧
      ∀ v < P.n, (ntC P st V0.w3 split).2.1[v]! < 2 ^ 31 := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  have hc3 : P.n ≤ P.c3 := hF.c3
  refine nt_end hsti.valid hn hlt hstart fun v hv => ?_
  rw [withScrX_hits _ _ hv]
  have := h.rep.marks.hits v (show v < P.c3 by omega)
  omega

/-- **`NtMid`** (519) from the value facts and the sorted `HITCELL`. -/
theorem ntmid_of {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V0 V : BV}
    {s : MachineData} (hF : Fixed t P) (h : HV P st split V0 V) (hA : At t P V s)
    (hreg : LoopRegs P s) (h14 : s.regs.r14.toBitVec = P.p1) (hbx : s.regs.rbx.toBitVec = P.p3)
    (hsti : StI P st) (hlt : split < P.n) (hnt : P.level < st.ptn[split]!)
    (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level)
    (h40 : BitVec.ofInt 64 (V0.fr .s40) = P.p2)
    (hpos : 0 < (ntC P st V0.w3 split).2.2.size)
    (hcells : ∀ i < (ntT P st V0.w3 split).size, V.w4 i = ((ntT P st V0.w3 split)[i]! : Int)) :
    NtMid t P st split V0.w3 V s := by
  obtain ⟨-, -, hb⟩ := nt_hb hF h hsti hlt hstart
  have hM := h.marks hb
  refine ⟨hA, h.repS hM, hsti, hlt, hnt, hstart, h.hits, hcells, ?_, ?_, ?_, hreg, h14, hbx, h.s18,
    by rw [h.fr40]; exact h40⟩
  · rw [sortCells_size']; exact hpos
  · rw [h.s74, sortCells_size']
  · rw [h.s08]
    show BitVec.ofNat 64 (mash st.longcode _) =
      BitVec.ofNat 64 (mash st.longcode (sortCells (ntC P st V0.w3 split).2.2).size)
    rw [sortCells_size']

/-- **`PassEnd`** (683) when no cell is touched. -/
theorem passend_of {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V0 V : BV}
    {s : MachineData} (hF : Fixed t P) (h : HV P st split V0 V) (hA : At t P V s)
    (hreg : LoopRegs P s) (hsti : StI P st) (hlt : split < P.n)
    (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level)
    (h0 : (ntC P st V0.w3 split).2.2.size = 0)
    (hrax : s.regs.rax.toBitVec =
      BitVec.ofNat 64 (mash st.longcode (ntC P st V0.w3 split).2.2.size)) :
    PassEnd t P (Hex.GraphIso.Nauty.Sparse.splitNontrivial P.g P.level split (withScrX st V0.w3))
      V s := by
  obtain ⟨-, -, hb⟩ := nt_hb hF h hsti hlt hstart
  have hM := h.marks hb
  have hl : (ntT P st V0.w3 split).toList = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [Array.length_toList, sortCells_size', h0]
  rw [ntS_split, hl, List.foldl_nil]
  have ec : (ntS P st V0.w3 split).longcode = mash st.longcode (ntC P st V0.w3 split).2.2.size := by
    show mash st.longcode (sortCells (ntC P st V0.w3 split).2.2).size = _
    rw [sortCells_size']
  exact ⟨hA, h.repS hM, hreg, by rw [ec]; exact h.s08, by rw [ec]; exact hrax⟩

end Track4.Sp.Fn.RefineSg
