import Track4.Sp.Fn.RefineSg.PickA
import Track4.Sp.Fn.RefineSg.IfaceAt
import Track4.Sp.Fn.RefineSg.NtCntW
import Track4.Sp.Fn.T3Triv.WSegs
import Track4.Sp.Fn.T3Triv.WLabels

/-!
# `refine_sg`'s splitter choice in the sparse program, iteration 7 (`segPickTP`)

The pick's eleven jccs are traps of `refineSgProg` (`PickWS`); the `refineSgProg` runs (`pk_head`,
`pk_345`, the probes, `pk_last`, moved by `xfer`) stop at them in `PkStop`. Here the jccs are
stepped in the whole program (`chunk_jcc_detour` on piece 060, whose indices agree with
`refineSgProg`'s up to 443): 344 `jle L40de80` (taken: `t3s_tp963`, `SegPick963W`), probe `j`'s
`jge L40de83` at `345 + 8 j` (taken: `t3s_tp887`, `SegPick887W`), 442 `jle L40deda` (taken: the
trivial pass's entry `t3s_tp950`); not taken, the next `refineSgProg` segment. The probes are a
chain: `pkW` by induction on the probes left.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch Track4.Dense
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.Sp.Fn.T3Triv (SegPick963W SegPick887W)

set_option maxRecDepth 100000

/-! ## Piece 060's jccs and addresses -/

theorem p60_jle344 : sparseProgs[60][344]? =
    some (.instr (.regular .W64 .W64 (.jcc .le "L40de80"))) := by
  show Sparse.chunk060[344]? = _; decide +kernel

theorem p60_jle442 : sparseProgs[60][442]? =
    some (.instr (.regular .W64 .W64 (.jcc .le "L40deda"))) := by
  show Sparse.chunk060[442]? = _; decide +kernel

theorem p60_jge (j : Nat) (h1 : 1 ≤ j) (h9 : j ≤ 9) : sparseProgs[60][345 + 8 * j]? =
    some (.instr (.regular .W64 .W64 (.jcc .ge "L40de83"))) := by
  show Sparse.chunk060[345 + 8 * j]? = _
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem p60_sA344 : (placedExe 0x40aa40 Sparse.chunk060_expected).addrOf 344 = sA 344 := by
  decide +kernel

theorem p60_sA345 : (placedExe 0x40aa40 Sparse.chunk060_expected).addrOf 345 = sA 345 := by
  decide +kernel

theorem p60_sA442 : (placedExe 0x40aa40 Sparse.chunk060_expected).addrOf 442 = sA 442 := by
  decide +kernel

theorem p60_sA443 : (placedExe 0x40aa40 Sparse.chunk060_expected).addrOf 443 = sA 443 := by
  decide +kernel

theorem p60_sAj (j : Nat) (h1 : 1 ≤ j) (h9 : j ≤ 9) :
    (placedExe 0x40aa40 Sparse.chunk060_expected).addrOf (345 + 8 * j) = sA (345 + 8 * j) ∧
    (placedExe 0x40aa40 Sparse.chunk060_expected).addrOf (345 + 8 * j + 1) =
      sA (345 + 8 * j + 1) := by
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel⟩

/-! ## The probes as one family -/

section
variable [WellFormedLayout refineSgProg]

/-- Probe `j + 1` (`j < 9`), or `pk_last` (`j = 9`), from `ProbeIn (j + 1)`. -/
theorem pk_probeAt (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j) (hF : Fixed t P)
    (j : Nat) (h1 : 1 ≤ j) (h9 : j ≤ 9) (hP : ProbeIn t P st (j + 1) V s) :
    Eventually (step1 refineSgProg.toExecutable)
      (PkStop t P st (fun j => refineSgProg.toExecutable.addrOf (min j 1555)) (j + 1))
      ⟨s, refineSgProg.toExecutable.addrOf (338 + 8 * (j + 1))⟩ := by
  obtain ⟨hS, hk, hb, hrbx, hrdi⟩ := hP
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pk_probe2 t P st V s hAd hF hS hk hb hrbx hrdi
  · exact pk_probe3 t P st V s hAd hF hS hk hb hrbx hrdi
  · exact pk_probe4 t P st V s hAd hF hS hk hb hrbx hrdi
  · exact pk_probe5 t P st V s hAd hF hS hk hb hrbx hrdi
  · exact pk_probe6 t P st V s hAd hF hS hk hb hrbx hrdi
  · exact pk_probe7 t P st V s hAd hF hS hk hb hrbx hrdi
  · exact pk_probe8 t P st V s hAd hF hS hk hb hrbx hrdi
  · exact pk_probe9 t P st V s hAd hF hS hk hb hrbx hrdi
  · exact pk_last t P st V s hAd hF hS fun i hi => hb i (by omega)

end

/-! ## The chain in the whole program -/

/-- `SegPickAt e`'s postcondition. -/
abbrev PickQ (t : MachineData) (P : RP) (st : RefineSt P.n) (e : Int64) (s' : MachineState) :
    Prop :=
  (s'.pc = sA 692 ∧ P.n ≤ st.numcells ∧ ∃ V', FinEntry t P st V' s'.data) ∨
  (st.numcells < P.n ∧
    ∃ V', PassIn t P (preSplit (RefineSt.position P.level st) st)
        st.queue[RefineSt.position P.level st]! V' s'.data ∧
      ((s'.pc = e ∧ st.ptn[st.queue[RefineSt.position P.level st]!]! ≤ P.level) ∨
       (s'.pc = sA 443 ∧ P.level < st.ptn[st.queue[RefineSt.position P.level st]!]! ∧
         s'.data.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V'.st1 + 1))))

/-- The F targets' end (`SegPick963W` / `SegPick887W`) is `PickQ` at `0x40deda`. -/
theorem pkW_tp {t : MachineData} {P : RP} {st : RefineSt P.n} (hlt : st.numcells < P.n)
    {s : MachineState} {b : Int64}
    (h : Eventually (step1 sparseProg.toExecutable) (fun m => m.pc = 0x40deda ∧
      st.ptn[st.queue[RefineSt.position P.level st]!]! ≤ P.level ∧
      ∃ V', PassIn t P (preSplit (RefineSt.position P.level st) st)
        st.queue[RefineSt.position P.level st]! V' m.data) ⟨s.data, b⟩)
    (hb : s.pc = b) :
    Eventually (step1 sparseProg.toExecutable) (PickQ t P st 0x40deda) s := by
  obtain ⟨d, pc⟩ := s
  simp only at hb
  subst hb
  exact pk_evPost h fun _ ⟨hpc, hc, V', hI⟩ => Or.inr ⟨hlt, V', hI, Or.inl ⟨hpc, hc⟩⟩

/-- The `jle` 442 in the whole program. -/
theorem pkW_442 {t : MachineData} {P : RP} {st : RefineSt P.n} (m : MachineState)
    (hpc : m.pc = sA 442) (hT : T442 t P st m.data) :
    Eventually (step1 sparseProg.toExecutable) (PickQ t P st 0x40deda) m := by
  refine chunk_jcc_detour sparseProgs sparseLayoutCat 60 (by decide) (k := 442) p60_jle442
    T3Triv.sparse_label_L40deda (R := T442 t P st) ?_ ?_ ?_
  · rw [p60_addrOf, p60_sA442]
    exact .done _ ⟨hpc, hT⟩
  · intro d hT hg
    obtain ⟨hlt, V', hI, hle, -⟩ := hT
    exact .done _ (Or.inr ⟨hlt, V', hI, Or.inl ⟨rfl, hle hg⟩⟩)
  · intro d hT hg
    obtain ⟨hlt, V', hI, -, hgt⟩ := hT
    rw [p60_addrOf, p60_sA443]
    exact .done _ (Or.inr ⟨hlt, V', hI, Or.inr ⟨rfl, hgt hg⟩⟩)

/-- **The chain**: from any stop of the pick's `refineSgProg` runs with probe `k` on. -/
theorem pkW (h963 : SegPick963W) (h887 : SegPick887W) (t : MachineData) (P : RP)
    (st : RefineSt P.n) (hF : Fixed t P) :
    ∀ n k, k + n = 10 → ∀ m, PkStop t P st (fun j => sA (min j 1555)) k m →
      Eventually (step1 sparseProg.toExecutable) (PickQ t P st 0x40deda) m := by
  intro n
  induction n with
  | zero =>
    intro k hk m hm
    rcases hm with ⟨hpc, hge, hE⟩ | ⟨h0, -⟩ | ⟨j, hj, -, hj9, -⟩ | ⟨hpc, hT⟩
    · exact .done _ (Or.inl ⟨hpc, hge, hE⟩)
    · omega
    · omega
    · exact pkW_442 m hpc hT
  | succ n ih =>
    intro k hk m hm
    rcases hm with ⟨hpc, hge, hE⟩ | ⟨h0, hpc, hT⟩ | ⟨j, hj, hj1, hj9, hpc, hT⟩ | ⟨hpc, hT⟩
    · exact .done _ (Or.inl ⟨hpc, hge, hE⟩)
    · subst h0
      refine chunk_jcc_detour sparseProgs sparseLayoutCat 60 (by decide) (k := 344) p60_jle344
        T3Triv.sparse_label_L40de80 (R := T344 t P st) ?_ ?_ ?_
      · rw [p60_addrOf, p60_sA344]
        exact .done _ ⟨hpc, hT⟩
      · intro d hT hg
        obtain ⟨V, hI⟩ := hT.1 hg
        exact pkW_tp (s := ⟨d, 0x40de80⟩) hI.scan.lt
          (h963 t P st V d hF hI.scan hI.hc hI.rbx hI.rdx hI.rax hI.rbp) rfl
      · intro d hT hg
        obtain ⟨V, hS, hc, hrbx⟩ := hT.2 hg
        rw [p60_addrOf, p60_sA345]
        exact pk_evBind (xfer (fun A m => PkStop t P st A 1 m) 345 (by omega) d
          fun {_} hA => pk_345 t P st V d hA hF hS hc hrbx) (ih 1 (by omega))
    · have hA := p60_sAj j hj1 hj9
      refine chunk_jcc_detour sparseProgs sparseLayoutCat 60 (by decide) (k := 345 + 8 * j)
        (p60_jge j hj1 hj9) T3Triv.sparse_label_L40de83 (R := TP t P st j) ?_ ?_ ?_
      · rw [p60_addrOf, hA.1]
        have e : min (345 + 8 * j) 1555 = 345 + 8 * j := Nat.min_eq_left (by omega)
        simp only [e] at hpc
        exact .done _ ⟨hpc, hT⟩
      · intro d hT hg
        obtain ⟨V, hI⟩ := hT.1 hg
        exact pkW_tp (s := ⟨d, 0x40de83⟩) hI.scan.lt
          (h887 t P st V d hF hI.scan j hI.hi hI.hc hI.hb hI.rcx hI.rdx hI.rax hI.rbp) rfl
      · intro d hT hg
        obtain ⟨V, hP⟩ := hT.2 hg
        rw [p60_addrOf, hA.2]
        have e : 345 + 8 * j + 1 = 338 + 8 * (j + 1) := by omega
        rw [e]
        exact pk_evBind (xfer (fun A m => PkStop t P st A (j + 1) m) (338 + 8 * (j + 1))
          (by omega) d fun {_} hA => pk_probeAt t P st V d hA hF j hj1 hj9 hP)
          fun m hm => ih (k + 1) (by omega) m (pkStop_mono (by omega) hm)
    · exact pkW_442 m hpc hT

/-- **`SegPickAt 0x40deda`**: the splitter choice in the sparse program of iteration 7, the
trivial pass entered at `t3s_tp950`, given the F targets `t3s_tp963` / `t3s_tp887`. -/
theorem segPickTP (h963 : SegPick963W) (h887 : SegPick887W) : SegPickAt 0x40deda := by
  intro t P st V s hF hH
  exact pk_evBind (xfer (fun A m => PkStop t P st A 0 m) 335 (by omega) s
    fun {_} hA => pk_head t P st V s hA hF hH) (pkW h963 h887 t P st hF 10 0 rfl)

end Track4.Sp.Fn.RefineSg
