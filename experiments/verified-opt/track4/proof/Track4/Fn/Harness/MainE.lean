import Track4.Fn.Harness.MainD
import Track4.Fn.Harness.MainPure
import Track4.Fn.T3NvRead.Spec

/-!
# `main` (chunk 0): the colour loop (`0x4010d0`)

`rdcall`: a call of `nv_read()` at the end of a step1 segment, in the process.
`col_body`: idx 55..60 (`cmp`, store, `cmovl`, advance, `jne`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure

/-- A call of `nv_read()` at the end of a step1 segment, in the process: it reads `x`. -/
theorem rdcall {P : Proc → Prop} {os : OS} {init : MachineState} {ret target : Int64}
    {S : BitVec 64} (x : Int) (xs : List Int) (I : List UInt8) (F : Mem 64 → Prop)
    (Q : MachineData → Prop) (hS : S.toNat % 16 = 0) (ht : TT init.data)
    (htgt : target = Int64.ofInt 0x40a680) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hll : LinesLeft (x :: xs) I)
    (hseg : Eventually (step1 denseImage.exe) (fun st => st.pc = target ∧
      st.data.regs.rsp.toBitVec = S - 8 ∧ st.data.df = false ∧ Q st.data ∧
      (st.data.dmem =⋆ RetCell ret (S - 8) ⋆ (InState os.stdin I ⋆ F))) init)
    (hk : ∀ d s (os' : OS) (I' : List UInt8), Q d → SavedRegs d s → s.regs.rsp.toBitVec = S →
      s.df = false → s.regs.rax.toBitVec = BitVec.ofInt 64 x → os'.out = os.out →
      LinesLeft xs I' → (s.dmem =⋆ Owned 8 (S - 8) ⋆ (InState os'.stdin I' ⋆ F)) → TT s →
      Eventually (Proc.step denseImage) P ⟨⟨s, ret⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨init, os, none⟩ := by
  refine lift_tt hseg ht ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrsp, hdf, hq, hm⟩ htt
  simp only at hpc hrsp hdf hq hm htt ⊢
  subst hpc
  rw [htgt]
  obtain ⟨hra, hll'⟩ := readsAs_lines hll hx1 hx2
  refine ProcSpec.call (ProcSpec.tt (Track3.NvRead.t3_nv_read_spec I _ x F ret))
    ⟨⟨⟨?_, hdf, ?_⟩, hra⟩, htt⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; bv_omega
  · rw [hrsp, reserve0, emp_sep]; exact hm
  rintro os' s ⟨⟨hout, ⟨hrsp', hdf', hsav, hm'⟩, hrax, -, -⟩, htt'⟩
  rw [hrsp, reserve0, emp_sep] at hm'
  exact hk d s os' _ hq hsav (by rw [hrsp', hrsp]; bv_omega) hdf' hrax hout hll' hm' htt'

/-- Storing into cell `i` of an array, the address and value up to equality. -/
theorem store_cells {m : Mem 64} {k : Nat} {a a' : BitVec 64} {vs : Nat → Int} {n i : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt k a vs n ⋆ R) (hi : i < n)
    (ha : a' = cellAddr k a i) {v v' : Int} (hv : v' = v) :
    m.storeInt a' k v' =⋆ CellsAt k a (upd vs i v) n ⋆ R := by
  subst ha hv; exact CellsAt.store h hi _

theorem toInt32_ofNat {x : Nat} (h : x < 2 ^ 31) : (BitVec.ofNat 32 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

/-- `cmp %eax,%ebp; cmovl %eax,%ebp` on small naturals: the maximum. -/
theorem cmovl_max {mx x : Nat} (hmx : mx < 2 ^ 31) (hx : x < 2 ^ 31) :
    (if ((BitVec.ofNat 32 mx - BitVec.ofNat 32 x).msb !=
        ((BitVec.ofNat 32 mx - BitVec.ofNat 32 x).toInt !=
          (BitVec.ofNat 32 mx).toInt - (BitVec.ofNat 32 x).toInt)) = true
      then BitVec.ofNat 32 x else BitVec.ofNat 32 mx) = BitVec.ofNat 32 (max mx x) := by
  rw [cond_l32, toInt32_ofNat hmx, toInt32_ofNat hx]
  by_cases h : mx < x
  · have h' : (mx : Int) < (x : Int) := by omega
    simp only [h', decide_true, ↓reduceIte]; rw [Nat.max_eq_right (by omega)]
  · have h' : ¬ (mx : Int) < (x : Int) := by omega
    simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.max_eq_left (by omega)]

theorem i64_0 : Int64.toInt 0 = 0 := by decide

theorem ofNat_add4 (a : Nat) : 4#64 + BitVec.ofNat 64 a = BitVec.ofNat 64 (a + 4) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem ofNat_eqz {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 a - BitVec.ofNat 64 b) == BitVec.zero 64) = decide (a = b) := by
  rw [cond_z64]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    simp [h, this]

section Col
attribute [local instance] chunk000_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 53..54: the colour loop's `call nv_read`. -/
theorem rd53_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 55 + 38315 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 55) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 53⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 55..60: colour `x` stored at `r12`, `ebp = max ebp x`, `r12 += 4`, back to `0x4010d0`
unless `r12` reached `rbx`. -/
theorem col_body (s : MachineData) (p1 n i mx x : Nat) (vs : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (hn : n ≤ 65536) (hp1 : p1 + 4 * n ≤ 2 ^ 47) (hmx : mx < 2 ^ 31) (hx : x < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 mx)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (p1 + 4 * i))
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (p1 + 4 * n))
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) vs n ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => (if i + 1 = n then st.pc = chunk000.toExecutable.addrOf 61
          else st.pc = chunk000.toExecutable.addrOf 53) ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (max mx x) ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 (p1 + 4 * (i + 1)) ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (upd vs i (x : Int)) n ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 55⟩ := by
  obtain ⟨F, hF⟩ := CellsAt.load hm hi
  have hca : s.regs.r12.toBitVec = cellAddr 4 (BitVec.ofNat 64 p1) i := by
    rw [hr12]; simp only [cellAddr, BitVec.ofNat_add]
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF (by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, Track4.Fn.ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, i64_0]
      exact hca.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : dm1 =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (upd vs i (x : Int)) n ⋆ X := by
    rw [← hA]
    refine store_cells hm hi ?_ ?_
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, Track4.Fn.ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, i64_0]
      exact hca
    · rw [← UInt64.toNat_toBitVec, hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
  clear hA
  sym =>
  kstep 4
  tactic =>
  rename_i vbp v12 _ vc _
  have hvbp : vbp = BitVec.ofNat 32 (max mx x) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbp, hrax, sw_ofNat]
    exact cmovl_max hmx hx
  clear_value vbp; subst hvbp
  have hv12 : v12 = BitVec.ofNat 64 (p1 + 4 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr12]
    rw [ofNat_add4]; congr 1
  clear_value v12; subst hv12
  have hvc : (vc == BitVec.zero 64) = decide (i + 1 = n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx]
    rw [ofNat_eqz (by omega) (by omega)]
    by_cases h : i + 1 = n <;> simp [h] <;> omega
  simp only [hvc]
  by_cases hl : i + 1 = n
  · simp only [hl, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp, rfl, rfl, rfl, by simp only []; exact zx_ofNat (by omega), rfl, rfl, rfl,
      rfl, hm1⟩
  · simp only [hl, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp, rfl, rfl, rfl, by simp only []; exact zx_ofNat (by omega), rfl, rfl,
      rfl, rfl, hm1⟩

end Col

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
    (p1 : Nat) (W : Mem 64 → Prop) (v13 v14 v15 : UInt64) (out0 : List (Nat × List UInt8))
    (hk' : k ≤ 65536) (hn : n ≤ 65536) (hp1 : p1 + 4 * n ≤ 2 ^ 47) (hal : sp.toNat % 16 = 0)
    {P : Proc → Prop}
    (hk : ∀ (os' : OS) (s' : MachineData) (I' : List UInt8), s'.regs.rsp.toBitVec = sp →
      s'.df = false → s'.regs.rbx.toBitVec = BitVec.ofNat 64 (p1 + 4 * n) →
      s'.regs.rbp.toBitVec = BitVec.ofNat 64 (maxc G) → s'.regs.r13 = v13 → s'.regs.r14 = v14 →
      s'.regs.r15 = v15 → os'.out = out0 → LinesLeft rest I' →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os'.stdin I' ⋆
        (CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G v : Int)) n ⋆ W))) → TT s' →
      Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 61⟩, os', none⟩) :
    ∀ (j i : Nat) (os : OS) (s : MachineData) (I : List UInt8), n - i = j → i < n →
      os.out = out0 → s.regs.rsp.toBitVec = sp → s.df = false →
      s.regs.rbx.toBitVec = BitVec.ofNat 64 (p1 + 4 * n) →
      s.regs.rbp.toBitVec = BitVec.ofNat 64 (((colours G).take i).foldl max 0) →
      s.regs.r12.toBitVec = BitVec.ofNat 64 (p1 + 4 * i) → s.regs.r13 = v13 → s.regs.r14 = v14 →
      s.regs.r15 = v15 → LinesLeft ((csI G).drop i ++ rest) I →
      (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆
        (CellsAt 4 (BitVec.ofNat 64 p1) (colPre G i) n ⋆ W))) → TT s →
      Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 53⟩, os, none⟩ := by
  intro j
  induction j with
  | zero => intro i _ _ _ hj hi; omega
  | succ j ih =>
  intro i os s I hj hi hout hsp hdf hbx hbp h12 h13 h14 h15 hll hm htt
  rw [csI_drop G hi, List.cons_append] at hll
  have hb := take_max_lt G hk' i (by omega)
  have hx := keyOf_bound G hi
  refine rdcall (ret := chunk000.toExecutable.addrOf 55) (keyOf G i : Int) _ I (CellsAt 4 (BitVec.ofNat 64 p1) (colPre G i) n ⋆ W)
    (fun d => d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
      d.regs.r13 = s.regs.r13 ∧ d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15)
    hal htt c0_read55 (by omega) (by omega) hll ?_ ?_
  · rw [denseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', h1, h2, h3, h4, h5, h6, hm'⟩ =>
      ⟨hpc, by rw [hrsp, hsp], by rw [hdf', hdf], ⟨h1, h2, h3, h4, h5, h6⟩,
        by rw [hsp] at hm'; exact hm'⟩) (chunk000_eventually' (rd53_seg s (InState os.stdin I ⋆
        (CellsAt 4 (BitVec.ofNat 64 p1) (colPre G i) n ⋆ W)) (by rw [hsp]; exact hm)))
  rintro d s1 os1 I1 ⟨q1, q2, q3, q4, q5, q6⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hsp1 hdf1 hrax1 hout1
    hll1 hm1 htt1
  have hm1' : s1.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (colPre G i) n ⋆
      (Owned 8 (sp - 8) ⋆ (InState os1.stdin I1 ⋆ W)) := by ecancel
  refine lift_tt (by
    rw [denseImage_exe]
    exact chunk000_eventually' (col_body s1 p1 n i _ (keyOf G i) (colPre G i) _ hi hn hp1
      (by omega) (by omega) (by rw [hrax1, BitVec.ofInt_natCast]) (by rw [sbp, q2, hbp])
      (by rw [s12, q3, h12]) (by rw [sbx, q1, hbx]) hm1')) htt1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hbx2, hbp2, h122, h132, h142, h152, hm2⟩ htt2
  simp only at hpc2 hsp2 hdf2 hbx2 hbp2 h122 h132 h142 h152 hm2 htt2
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
        rw [hbp2, ← hmax, e, maxc_take_full]) (by rw [h132, s13, q4, h13])
      (by rw [h142, s14, q5, h14]) (by rw [h152, s15, q6, h15]) (hout1.trans hout) hll1
      (by ecancel) htt2
  · rw [if_neg hl] at hpc2
    subst hpc2
    exact ih (i + 1) os1 s2 I1 (by omega) (by omega) (hout1.trans hout) (by rw [hsp2, hsp1])
      (by rw [hdf2, hdf1]) (by rw [hbx2, sbx, q1, hbx]) (by rw [hbp2, hmax]) h122
      (by rw [h132, s13, q4, h13]) (by rw [h142, s14, q5, h14]) (by rw [h152, s15, q6, h15]) hll1
      (by ecancel) htt2

end ColLoop

end Track4.Fn.Harness.Main
