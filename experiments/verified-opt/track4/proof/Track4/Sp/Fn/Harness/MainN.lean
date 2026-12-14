import Track4.Sp.Fn.Harness.MainM

/-!
# The sparse `main` (chunk 0): the cell-end marking loop and the whole `lab`/`ptn` setup (idx 101..144)

Ported from the dense `Fn/Harness/MainN.lean`.

* `endptn_loop`: the loop at `L401203` (`addrOf 131`), by induction on `n - i`, with `ptn` holding
  `endPtn key L n i`, exiting at `addrOf 145`; `n - 1` is read from `0x1c(%rsp)` each pass.
* `lab_ptn`: idx 101..144 for `G`'s colours (those of `G.toDense`): `lab_all`, `p126_seg`,
  `endptn_loop`; `lab` and `ptn` end as the root partition's labelling and the harness's cell-end
  encoding (`rootPart_eq`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Fn.Harness.MainPure
open Track4.Fn.Harness.MainDefs (listed labAfter ptnAfter endPtn keyOf maxc)

section LoopN
attribute [local instance] chunk000_layout

set_option maxHeartbeats 8000000 in
/-- The cell-end marking loop (`L401203`), from position `i < n`. -/
theorem endptn_loop (key : Nat → Nat) (L : List Nat) (p1 p2 p3 n : Nat) (vsp : UInt64)
    (X : Mem 64 → Prop) (hn : n ≤ 65536) (hkey : ∀ v < n, key v < 2 ^ 31)
    (hL : ∀ x < n, L[x]! < n) :
    ∀ (j i : Nat) (s : MachineData), n - i = j → i < n →
      s.regs.rsp = vsp → s.df = false →
      s.regs.rax.toBitVec = BitVec.ofNat 64 i →
      s.regs.r15.toBitVec = BitVec.ofNat 64 p1 → s.regs.rbx.toBitVec = BitVec.ofNat 64 p2 →
      s.regs.r12.toBitVec = BitVec.ofNat 64 p3 → s.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1) →
      (s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p2) (fun x => (L[x]! : Int)) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p3) (endPtn key L n i) n ⋆
        (cell 4 (vsp.toBitVec + 28) ((n - 1 : Nat) : Int) ⋆ X)))) →
      Eventually (step1 chunk000.toExecutable)
        (fun st => st.pc = chunk000.toExecutable.addrOf 145 ∧ st.data.regs.rsp = vsp ∧
          st.data.df = false ∧
          st.data.regs.r15.toBitVec = BitVec.ofNat 64 p1 ∧
          st.data.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧
          st.data.regs.r12.toBitVec = BitVec.ofNat 64 p3 ∧
          st.data.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1) ∧
          (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
            (CellsAt 4 (BitVec.ofNat 64 p2) (fun x => (L[x]! : Int)) n ⋆
            (CellsAt 4 (BitVec.ofNat 64 p3) (endPtn key L n n) n ⋆
            (cell 4 (vsp.toBitVec + 28) ((n - 1 : Nat) : Int) ⋆ X)))))
        ⟨s, chunk000.toExecutable.addrOf 131⟩ := by
  intro j
  induction j with
  | zero => intro i s hj hi; omega
  | succ j ih =>
  intro i s hj hi hsp hdf hax h15 hbx h12 h13 hm
  have hl : s.dmem =⋆ cell 4 (s.regs.rsp.toBitVec + 28) ((n - 1 : Nat) : Int) ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p2) (fun x => (L[x]! : Int)) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p3) (endPtn key L n i) n ⋆ X))) := by
    rw [hsp]; exact sep_eqv (by ac_rfl) hm
  refine eventually_trans _ _ _ _ (p131_seg s p1 p2 n i key (fun x => L[x]!) _ _ hi hn hkey hL
    hax h15 hbx hl hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hd1, hax1, hbx1, hbp1, h121, h131, h141, h151⟩
  simp only at hpc1 hsp1 hdf1 hd1 hax1 hbx1 hbp1 h121 h131 h141 h151
  clear hl
  -- after the optional store: at addrOf 141 with ptn = endPtn key L n (i + 1)
  have hmid : Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 141 ∧ st.data.regs = s1.regs ∧
        st.data.df = s1.df ∧
        (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p2) (fun x => (L[x]! : Int)) n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p3) (endPtn key L n (i + 1)) n ⋆
          (cell 4 (vsp.toBitVec + 28) ((n - 1 : Nat) : Int) ⋆ X)))))
      ⟨s1, pc1⟩ := by
    by_cases hc : i + 1 = n ∨ key L[i]! ≠ key L[i + 1]!
    · rw [if_pos hc] at hpc1
      subst hpc1
      have hm' : s1.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p3) (endPtn key L n i) n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p2) (fun x => (L[x]! : Int)) n ⋆
          (cell 4 (vsp.toBitVec + 28) ((n - 1 : Nat) : Int) ⋆ X))) := by
        rw [hd1]; exact sep_eqv (by ac_rfl) hm
      refine eventually_trans _ _ _ _ (p139_seg s1 p3 n i _ _ hi (by rw [hax1, hax])
        (by rw [h121, h12]) hm') ?_
      rintro ⟨s2, pc2⟩ ⟨hpc2, hr2, hdf2, hm2⟩
      simp only at hpc2 hr2 hdf2 hm2
      subst hpc2
      rw [endPtn_mark hc] at hm2
      exact .done _ ⟨rfl, hr2, hdf2, sep_eqv (by ac_rfl) hm2⟩
    · rw [if_neg hc] at hpc1
      subst hpc1
      rw [← endPtn_keep hc]
      exact .done _ ⟨rfl, rfl, rfl, by simp only; rw [hd1]; exact hm⟩
  refine eventually_trans _ _ _ _ hmid ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hr2, hdf2, hm2⟩
  simp only at hpc2 hr2 hdf2 hm2
  subst hpc2
  have hax2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 i := by rw [hr2, hax1, hax]
  have h132 : s2.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1) := by rw [hr2, h131, h13]
  refine eventually_trans _ _ _ _ (p141_seg s2 n i hi hn hax2 h132) ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, hd3, hax3, hbx3, hbp3, h123, h133, h143, h153⟩
  simp only at hpc3 hsp3 hdf3 hd3 hax3 hbx3 hbp3 h123 h133 h143 h153
  rw [← hd3] at hm2
  by_cases hin : i + 1 = n
  · rw [if_pos hin] at hpc3
    subst hpc3
    rw [hin] at hm2
    exact .done _ ⟨rfl, by rw [hsp3, hr2, hsp1, hsp], by rw [hdf3, hdf2, hdf1, hdf],
      by rw [h153, hr2, h151, h15], by rw [hbx3, hr2, hbx1, hbx],
      by rw [h123, hr2, h121, h12], by rw [h133, h132], hm2⟩
  · rw [if_neg hin] at hpc3
    subst hpc3
    exact ih (i + 1) s3 (by omega) (by omega) (by rw [hsp3, hr2, hsp1, hsp])
      (by rw [hdf3, hdf2, hdf1, hdf]) (hax3 (by omega))
      (by rw [h153, hr2, h151, h15]) (by rw [hbx3, hr2, hbx1, hbx])
      (by rw [h123, hr2, h121, h12]) (by rw [h133, h132]) hm2


set_option maxHeartbeats 8000000 in
/-- idx 101..144: the `lab`/`ptn` loops and the cell-end marking loop, for `G`'s colours. -/
theorem lab_ptn {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (p1 p2 p3 : Nat) (Y : Mem 64 → Prop)
    (s : MachineData) (hn0 : 0 < n) (hn : n ≤ 65536) (hk : k ≤ 65536)
    (hdf : s.df = false) (h12 : s.regs.rbp.toBitVec = BitVec.ofNat 64 (maxc G.toDense))
    (h14 : s.regs.r15.toBitVec = BitVec.ofNat 64 p1) (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2)
    (h13 : s.regs.r12.toBitVec = BitVec.ofNat 64 p3) (h15 : s.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1))
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G.toDense v : Int)) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
      (cell 4 (s.regs.rsp.toBitVec + 28) ((n - 1 : Nat) : Int) ⋆ Y)))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 145 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = false ∧
        st.data.regs.r15.toBitVec = BitVec.ofNat 64 p1 ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 p3 ∧
        st.data.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1) ∧
        (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (keyOf G.toDense v : Int)) n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p2) (Track4.Sp.arrInt (rootPart G).1) n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p3)
            (Track4.Sp.arrInt (Track4.Sp.NautyTop.harnessPtn n (rootPart G).2)) n ⋆
          (cell 4 (s.regs.rsp.toBitVec + 28) ((n - 1 : Nat) : Int) ⋆ Y)))))
      ⟨s, chunk000.toExecutable.addrOf 101⟩ := by
  have hmxk := maxc_lt G.toDense hn0
  have hkey : ∀ v < n, keyOf G.toDense v < 2 ^ 31 := fun v hv => by
    have := keyOf_bound G.toDense hv; omega
  refine eventually_trans _ _ _ _ (lab_all (keyOf G.toDense) p1 p2 p3 n (maxc G.toDense) _ s hn0 hn
    (by omega) hkey hdf h12 h14 hbx h13 h15 hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hbp1, h141, hbx1, h131, h151, hm1⟩
  simp only at hpc1 hsp1 hdf1 hbp1 h141 hbx1 h131 h151 hm1
  subst hpc1
  have hlen : (listed (keyOf G.toDense) n (maxc G.toDense + 1) 0).length = n :=
    listed_full_length G.toDense
  have hLlt : ∀ x < n, (listed (keyOf G.toDense) n (maxc G.toDense + 1) 0)[x]! < n := by
    intro x hx
    rw [getElem!_pos _ x (by omega)]
    exact listed_lt (keyOf G.toDense) (Nat.zero_le n) _ (List.getElem_mem (by rw [hlen]; exact hx))
  have hlab : ∀ x < n, labAfter (keyOf G.toDense) n (maxc G.toDense + 1) 0 x =
      (((listed (keyOf G.toDense) n (maxc G.toDense + 1) 0)[x]! : Nat) : Int) := by
    intro x hx; simp only [labAfter, hlen, if_pos hx]
  have hlab' : ∀ x < n, (((listed (keyOf G.toDense) n (maxc G.toDense + 1) 0)[x]! : Nat) : Int) =
      Track4.Sp.arrInt (rootPart G).1 x := by
    intro x hx; rw [← hlab x hx, mainLab_eq G.toDense x hx, Track4.Sp.Fn.Harness.MainDefs.rootPart_eq]; rfl
  have hptn' : ∀ x < n, endPtn (keyOf G.toDense) (listed (keyOf G.toDense) n (maxc G.toDense + 1) 0)
      n n x = Track4.Sp.arrInt (Track4.Sp.NautyTop.harnessPtn n (rootPart G).2) x := by
    intro x hx; rw [mainPtn_eq G.toDense x hx, Track4.Sp.Fn.Harness.MainDefs.rootPart_eq]; rfl
  generalize listed (keyOf G.toDense) n (maxc G.toDense + 1) 0 = L at hLlt hlab hlab' hptn'
  have hptn : ∀ x < n, ptnAfter (keyOf G.toDense) n (maxc G.toDense + 1) 0 x =
      endPtn (keyOf G.toDense) L n 0 x := by
    intro x hx; rw [mainPtnOnes G.toDense x hx, endPtn_zero]
  rw [CellsAt.congr hlab, CellsAt.congr hptn] at hm1
  refine eventually_trans _ _ _ _ (p126_seg s1) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hd2, hax2, hbx2, hbp2, h122, h132, h142, h152⟩
  simp only at hpc2 hsp2 hdf2 hd2 hax2 hbx2 hbp2 h122 h132 h142 h152
  subst hpc2
  rw [← hd2] at hm1
  refine eventually_trans _ _ _ _ (endptn_loop (keyOf G.toDense) L p1 p2 p3 n s.regs.rsp
    Y hn hkey hLlt n 0 s2 (by omega) hn0
    (by rw [hsp2, hsp1]) (by rw [hdf2, hdf1])
    (by rw [hax2]) (by rw [h152, h141]) (by rw [hbx2, hbx1]) (by rw [h122, h131])
    (by rw [h132, h151]) hm1) ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, h153, hbx3, h123, h133, hm3⟩
  simp only at hpc3 hsp3 hdf3 h153 hbx3 h123 h133 hm3
  subst hpc3
  rw [CellsAt.congr hlab', CellsAt.congr hptn'] at hm3
  exact .done _ ⟨rfl, hsp3, hdf3, h153, hbx3, h123, h133, hm3⟩

end LoopN
end Track4.Sp.Fn.Harness.Main
