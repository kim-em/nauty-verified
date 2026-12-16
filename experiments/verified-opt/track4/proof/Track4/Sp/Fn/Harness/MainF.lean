import Track4.Sp.Fn.Harness.MainE
import Track4.Sp.Fn.Harness.MainDefs
import Track4.Shared.Fn.Harness.MainPure

/-!
# The sparse `main` (chunk 0): the colour loop in the process (`L401090`, idx 37..44)

`col_loop`: from `i` colours read to all `n`, by induction on `n - i`: `nv_read()` per vertex
(`rd37_seg`, `rdcall`), the colour stored and `ebp` the running maximum (`col_body`); exits to
`addrOf 45` with the colour array `keyOf G` and `ebp = maxc G`. The colour helpers (`csI`,
`colPre`, …) are over a dense coloured graph (`G.toDense` for the sparse `G`; same colouring), so
the dense `MainPure` lemmas apply.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN Track4.Sp.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs (colours keyOf maxc)
open Track4.Fn.Harness.MainPure (colours_length keyOf_ge keyOf_bound maxc_take_succ maxc_take_full)

/-- The colours as `main` reads them (`Encodes`' colour block). -/
def csI {n k : Nat} (G : Hex.GraphIso.Colored n k) : List Int := (colours G).map (fun c : Nat => (c : Int))

/-- The colour array after `i` colours were read. -/
def colPre {n k : Nat} (G : Hex.GraphIso.Colored n k) (i : Nat) : Nat → Int :=
  fun v => if v < i then (keyOf G v : Int) else 0

theorem colPre_zero {n k : Nat} (G : Hex.GraphIso.Colored n k) : colPre G 0 = fun _ => 0 := by
  funext v; simp [colPre]

theorem colPre_succ {n k : Nat} (G : Hex.GraphIso.Colored n k) (i : Nat) :
    upd (colPre G i) i (keyOf G i : Int) = colPre G (i + 1) := by
  funext v; unfold upd colPre
  by_cases h : v = i
  · subst h; simp
  · by_cases h' : v < i
    · simp [h, h', show v < i + 1 by omega]
    · simp [h, h', show ¬ v < i + 1 by omega]

theorem colPre_full {n k : Nat} (G : Hex.GraphIso.Colored n k) :
    colPre G n = fun v => (keyOf G v : Int) := by
  funext v; unfold colPre
  by_cases h : v < n
  · simp [h]
  · simp [h, keyOf_ge G (by omega : n ≤ v)]

theorem csI_drop {n k : Nat} (G : Hex.GraphIso.Colored n k) {i : Nat} (hi : i < n) :
    (csI G).drop i = (keyOf G i : Int) :: (csI G).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [csI, colours_length]; exact hi)]
  congr 1
  simp only [csI, List.getElem_map, keyOf]
  rw [getElem!_pos _ i (by rw [colours_length]; exact hi)]

theorem csI_drop_full {n k : Nat} (G : Hex.GraphIso.Colored n k) : (csI G).drop n = [] :=
  List.drop_of_length_le (by simp [csI, colours_length])

theorem take_max_lt {n k : Nat} (G : Hex.GraphIso.Colored n k) (hk : k ≤ 65536) :
    ∀ i ≤ n, ((colours G).take i).foldl max 0 < 2 ^ 31 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    rw [maxc_take_succ G (by omega)]
    have h1 := keyOf_bound G (v := i) (by omega)
    have h2 := ih (by omega)
    simp only [Nat.max_def]; split <;> omega

section ColLoop
attribute [local instance] chunk000_layout

set_option maxHeartbeats 8000000 in
/-- The colour loop (`0x4010d0`), from `i` colours read to all `n`, in the process: `nv_read()`
per vertex, the colour stored, `ebp` the running maximum. -/
theorem col_loop {n k : Nat} (G : Hex.GraphIso.Colored n k) (rest : List Int) (sp : BitVec 64)
    (p1 : Nat) (W : Mem 64 → Prop) (v12 v13 v15 vbx : UInt64) (out0 : List (Nat × List UInt8))
    (hk' : k ≤ 65536) (hn : n ≤ 65536) (hp1 : p1 + 4 * n ≤ 2 ^ 47) (hal : sp.toNat % 16 = 0)
    {P : Proc → Prop}
    (hk : ∀ (os' : OS) (s' : MachineData) (I' : List UInt8), s'.regs.rsp.toBitVec = sp →
      s'.df = false → s'.regs.rbx = vbx →
      s'.regs.rbp.toBitVec = BitVec.ofNat 64 (maxc G) → s'.regs.r12 = v12 → s'.regs.r13 = v13 →
      s'.regs.r15 = v15 → os'.out = out0 → LinesLeft rest I' →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os'.stdin I' ⋆
        (CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G v : Int)) n ⋆
        (cell 8 (sp + 8) ((p1 + 4 * n : Nat) : Int) ⋆ W)))) → TT s' →
      Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 45⟩, os', none⟩) :
    ∀ (j i : Nat) (os : OS) (s : MachineData) (I : List UInt8), n - i = j → i < n →
      os.out = out0 → s.regs.rsp.toBitVec = sp → s.df = false →
      s.regs.rbx = vbx →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (((colours G).take i).foldl max 0) →
      s.regs.r14.toBitVec = BitVec.ofNat 64 (p1 + 4 * i) → s.regs.r12 = v12 → s.regs.r13 = v13 →
      s.regs.r15 = v15 → LinesLeft ((csI G).drop i ++ rest) I →
      (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆
        (CellsAt 4 (BitVec.ofNat 64 p1) (colPre G i) n ⋆
        (cell 8 (sp + 8) ((p1 + 4 * n : Nat) : Int) ⋆ W)))) → TT s →
      Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 37⟩, os, none⟩ := by
  intro j
  induction j with
  | zero => intro i _ _ _ hj hi; omega
  | succ j ih =>
  intro i os s I hj hi hout hsp hdf hbx hbp h14 h12 h13 h15 hll hm htt
  rw [csI_drop G hi, List.cons_append] at hll
  have hb := take_max_lt G hk' i (by omega)
  have hx := keyOf_bound G hi
  refine rdcall (ret := chunk000.toExecutable.addrOf 39) (keyOf G i : Int) _ I (CellsAt 4 (BitVec.ofNat 64 p1) (colPre G i) n ⋆
      (cell 8 (sp + 8) ((p1 + 4 * n : Nat) : Int) ⋆ W))
    (fun d => d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
      d.regs.r13 = s.regs.r13 ∧ d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15)
    hal htt c0_read39 (by omega) (by omega) hll ?_ ?_
  · rw [sparseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', h1, h2, h3, h4, h5, h6, hm'⟩ =>
      ⟨hpc, by rw [hrsp, hsp], by rw [hdf', hdf], ⟨h1, h2, h3, h4, h5, h6⟩,
        by rw [hsp] at hm'; exact hm'⟩) (chunk000_eventually' (rd37_seg s (InState os.stdin I ⋆
        (CellsAt 4 (BitVec.ofNat 64 p1) (colPre G i) n ⋆
        (cell 8 (sp + 8) ((p1 + 4 * n : Nat) : Int) ⋆ W))) (by rw [hsp]; exact hm)))
  rintro d s1 os1 I1 ⟨q1, q2, q3, q4, q5, q6⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hsp1 hdf1 hrax1 hout1
    hll1 hm1 htt1
  have hm1' : s1.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (colPre G i) n ⋆
      (cell 8 (s1.regs.rsp.toBitVec + 8) ((p1 + 4 * n : Nat) : Int) ⋆
      (Owned 8 (sp - 8) ⋆ (InState os1.stdin I1 ⋆ W))) := by rw [hsp1]; ecancel
  refine lift_tt (by
    rw [sparseImage_exe]
    exact chunk000_eventually' (col_body s1 p1 n i _ (keyOf G i) (colPre G i) _ hi hn hp1
      (by omega) (by omega) (by rw [hrax1, BitVec.ofInt_natCast]) (by rw [sbp, q2, hbp])
      (by rw [s14, q5, h14]) hm1')) htt1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hbx2, hbp2, h142, h122, h132, h152, hm2⟩ htt2
  simp only at hpc2 hsp2 hdf2 hbx2 hbp2 h122 h132 h142 h152 hm2 htt2
  rw [hsp1] at hm2
  have hmax := maxc_take_succ G hi
  rw [colPre_succ] at hm2
  by_cases hl : i + 1 = n
  · rw [if_pos hl] at hpc2
    subst hpc2
    rw [hl, csI_drop_full, List.nil_append] at hll1
    rw [hl, colPre_full] at hm2
    exact hk os1 s2 I1 (by rw [hsp2, hsp1]) (by rw [hdf2, hdf1]) (by rw [hbx2, sbx, q1, hbx])
      (by
        have e : (colours G).take (i + 1) = (colours G).take n := by rw [hl]
        rw [hbp2, ← hmax, e, maxc_take_full]) (by rw [h122, s12, q3, h12])
      (by rw [h132, s13, q4, h13]) (by rw [h152, s15, q6, h15]) (hout1.trans hout) hll1
      (by ecancel) htt2
  · rw [if_neg hl] at hpc2
    subst hpc2
    exact ih (i + 1) os1 s2 I1 (by omega) (by omega) (hout1.trans hout) (by rw [hsp2, hsp1])
      (by rw [hdf2, hdf1]) (by rw [hbx2, sbx, q1, hbx]) (by rw [hbp2, hmax]) h142
      (by rw [h122, s12, q3, h12]) (by rw [h132, s13, q4, h13]) (by rw [h152, s15, q6, h15]) hll1
      (by ecancel) htt2

end ColLoop

end Track4.Sp.Fn.Harness.Main
