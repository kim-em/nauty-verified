import Track4.Fn.Refine1.PlaceTail
import Track4.Fn.Refine1.PlaceEq

/-!
# `nt_place`: from `NtCounted` (index 220) to `NtCellOut` (index 360)

The blocks: the equal-counts case (`eqc_spec`), or the window scan (`entry_spec`, `scan_loop`),
the placement (`setup_spec`, `place_loop`), the copy back (`alias_spec`, then `scalar_spec` or
`sse_spec`) and the active-set fix (`fix_spec`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

/-- HexGraphIso's new `lab`. -/
def PC.L (C : PC n) : Array Nat :=
  Hex.GraphIso.Nauty.writeSegment C.st.lab C.c1
    (Hex.GraphIso.Nauty.segmentOf C.st.lab C.c1 C.cs (Hex.GraphIso.Nauty.countValues C.cs))

theorem st2_eq (C : PC n) (hC : C.Ok) (hne : C.A ≠ C.B) :
    C.st2 = Hex.GraphIso.Nauty.nontrivialFix C.c1 { C.WS with lab := C.L } := by
  rw [PC.st2, nontrivialCell_nec _ _ _ _ hC.cok.c12 hne, windowScan_scanAt]; rfl

theorem cp_final (C : PC n) (hC : C.Ok) (wv0 : Nat → Int) :
    C.cp (C.wv wv0 C.cs.length) C.cs.length = arrInt C.L := by
  have hl := cs_len C
  have hc12 := hC.cok.c12
  have hc2n := hC.cok.c2n
  have hls := hC.cok.inv.ok.labSize
  funext q
  simp only [PC.cp]
  by_cases hq : C.c1 ≤ q ∧ q < C.c1 + C.cs.length
  · rw [if_pos hq]
    exact wpv_cell hl hc12 hc2n hls wv0 q hq.1 (by omega)
  · rw [if_neg hq]
    simp only [arrInt, PC.L]
    rw [Hex.GraphIso.Nauty.writeSegment_outside _ _ _ q
      (by rw [seg_len (n := n) _ _ (cs_ne C hC)]; omega)]

theorem lab_lt (C : PC n) (hC : C.Ok) (k : Nat) : C.st.lab[k]! < n := by
  have hc2n := hC.cok.c2n
  by_cases hk : k < C.st.lab.size
  · exact hC.cok.inv.ok.labOk k hk
  · rw [getElem!_neg C.st.lab k hk]; show 0 < n; omega

theorem wfr_final (C : PC n) (hC : C.Ok) (wv0 : Nat → Int) : WFr C (C.wv wv0 C.cs.length) := by
  have hl := cs_len C
  have hc12 := hC.cok.c12
  have hc2n := hC.cok.c2n
  have hn64 := hC.eok.n64
  have hls := hC.cok.inv.ok.labSize
  intro q h1 h2
  have e := wpv_cell hl hc12 hc2n hls wv0 q h1 h2
  have hseg : ∀ x ∈ Hex.GraphIso.Nauty.segmentOf C.st.lab C.c1 C.cs
      (Hex.GraphIso.Nauty.countValues C.cs), x < n := by
    intro x hx
    simp only [Hex.GraphIso.Nauty.segmentOf, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, ⟨_, _, rfl⟩⟩ := hx
    exact lab_lt C hC _
  have hok := Hex.GraphIso.Nauty.writeSegment_ok _ C.st.lab C.c1 hC.cok.inv.ok.labOk hseg
  have hlt := hok.2 q (by rw [hok.1, hls]; omega)
  show 0 ≤ C.wv wv0 C.cs.length q ∧ C.wv wv0 C.cs.length q < 2 ^ 31
  rw [show C.wv wv0 C.cs.length q = _ from e]
  constructor
  · omega
  · have : (Hex.GraphIso.Nauty.writeSegment C.st.lab C.c1 (Hex.GraphIso.Nauty.segmentOf C.st.lab
      C.c1 C.cs (Hex.GraphIso.Nauty.countValues C.cs)))[q]! < 2 ^ 31 := by omega
    omega

section Blocks
variable [WellFormedLayout refine1Prog]

theorem sse_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (hwF : WFr C wF) (s : MachineData) (h : V307 C W b w bk wF s)
    (hF : ∀ s, CB C W b w bk wF (C.cp wF C.cs.length) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 346⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 307⟩ := by
  have h4 := h.len4
  refine qentry_spec C hC W b w bk wF s h fun s0 h0 => ?_
  exact qloop C hC W b w bk wF (fun s1 h1 => tailA_spec C hC W b w bk wF s1 h1 hF
    (fun s2 h2 => tailB_spec C hC W b w bk wF hwF s2 h2 hF)) _ 0 rfl (by omega) s0 h0

theorem copy_spec (C : PC n) (hC : C.Ok) (hne : C.A ≠ C.B) (W : RefineSt n) (b : FrameF → Int)
    (w : BitVec 64) (bk wv0 : Nat → Int) (s : MachineData)
    (h : PInv C W b w C.cs.length bk wv0 s) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 295⟩ := by
  have hwF := wfr_final C hC wv0
  have hst := st2_eq C hC hne
  have hF : ∀ s, CB C W b w bk (C.wv wv0 C.cs.length)
      (C.cp (C.wv wv0 C.cs.length) C.cs.length) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 346⟩ := by
    intro s hc
    rw [cp_final C hC] at hc
    exact fix_spec C hC W b w bk _ C.L s hst hc
  exact alias_spec C hC W b w bk wv0 s h (fun s hS => scalar_spec C hC W b w bk _ hwF s hS hF)
    (fun s hV => sse_spec C hC W b w bk _ hwF s hV hF)

/-- From index 220 on `refine1Prog`. -/
theorem place_spec (C : PC n) (hC : C.Ok) (s : MachineData) (hbase : Base C.E s)
    (hm : MemAt C.E C.b0 (Bd C.E (arrInt C.st.lab) (arrInt C.st.ptn) C.st.numcells C.w0 C.cnt
      C.bk0 (DynBlock 4 (C.E.nb .workpermSz) (C.E.nb .workperm))) s)
    (hr14 : s.regs.r14.toBitVec = C.E.bkp)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 C.A)
    (hrbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 C.B) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 220⟩ := by
  by_cases heq : C.A = C.B
  · exact eqc_spec C hC s hbase hm hr14 hr13 hrcx hrbp heq
  · have hAB := A_le_B C hC
    have hl := cs_len C
    have hc12 := hC.cok.c12
    refine entry_spec C hC s hbase hm hr14 hr13 hrcx hrbp heq fun x w bk s h => ?_
    refine scan_loop C hC (fun W b w bk s hd => ?_) _ 0 rfl (by omega) x w bk s h
    refine setup_spec C hC W b w bk s hd fun b w bk wv0 s hp => ?_
    exact place_loop C hC W b w wv0 (fun bk s hp => copy_spec C hC heq W b w bk wv0 s hp)
      _ 0 rfl (by omega) bk s hp

end Blocks

/-- `NtPlaceSpec`, given that the `bucket` block is below `2 ^ 47`. -/
theorem nt_place' {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 : Nat)
    (s : MachineData) (hok : E.Ok) (h : NtCounted E ws st cell1 cell2 s)
    (bkB : 0 ≤ E.nb .bucket ∧ E.nb .bucket + 4 * E.bkN ≤ 2 ^ 47) :
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = A049 360 ∧
        NtCellOut E ws (Hex.GraphIso.Nauty.nontrivialCell E.ctx E.level ws cell1 cell2 st) cell2
          st'.data)
      ⟨s, A049 220⟩ := by
  obtain ⟨w, b, cnt, bk, hbase, hsl, hscal, hact, hm, hfix, hcok, h1, h1x, h1y, h4, h2, hlc, h4p,
    hd, _, hr13, hcs, hbk, hrcx, hrbp⟩ := h
  let C : PC n := ⟨E, ws, st, cell1, cell2, b, w, cnt, bk⟩
  have hC : C.Ok := ⟨hok, hcok, hsl, hscal, hact, hfix.level, hfix.wperm, hfix.ws0, h1, h1x, h1y,
    h4, h2, hlc, h4p, hd, hcs, hbk, bkB⟩
  exact lift049 (P := fun A st' => st'.pc = A 360 ∧
      NtCellOut E ws (Hex.GraphIso.Nauty.nontrivialCell E.ctx E.level ws cell1 cell2 st) cell2
        st'.data)
    (place_spec C hC s hbase hm hfix.r14 hr13 hrcx hrbp)

end Track4.Fn.Refine1.Place
