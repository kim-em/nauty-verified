import Track4.Sp.Fn.RefineSg.NtCntF
import Track4.Sp.Fn.RefineSg.NtCntC

/-!
# `refine_sg`'s nontrivial pass, part 1g: the count scan's loops (456-509)

Compositions of the step lemmas (`oh_body`, `ih_a`, `ik_step`, `ij_step`, `ih_m`, `cl_step`, `ot_step`):
`cl_loop` (the first-touch clearing), `nb_one` (one neighbour), `nb_loop` (a position's neighbours),
`oh_loop` (the positions of the splitter cell), `count_scan` (456 → 510, `OX`).
The ghost invariant is `CInv` (`NtCntP`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial

theorem ev_bind {e : Executable} {P Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 e) P s) (k : ∀ m, P m → Eventually (step1 e) Q m) :
    Eventually (step1 e) Q s :=
  eventually_trans _ _ _ _ h k

theorem ev_post {e : Executable} {P Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 e) P s) (k : ∀ m, P m → Q m) : Eventually (step1 e) Q s :=
  eventually_trans _ _ _ _ h fun m hm => .done _ (k m hm)

/-- `CInv` along a position's neighbours. -/
theorem cinv_upto {n : Nat} (G : Hex.SparseGraph n) {level : Nat} {s : RefineSt n} (hv : s.Valid level)
    (hn : n < 2 ^ 31) {split q : Nat} (hq : q < n) (h0 : CInv G s split q 0) :
    ∀ r, r ≤ deg (.ofGraph G) s q → CInv G s split q r
  | 0, _ => h0
  | r + 1, hr => cinv_step G hv hn hq (by omega) (cinv_upto G hv hn hq h0 r (by omega))

section
variable [WellFormedLayout refineSgProg]
variable (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 : BV)

theorem cl_loop (hF : Fixed t P) (hv : st.Valid P.level) (q r j k : Nat) :
    ∀ (d p : Nat) (V : BV) (s : MachineData), (sX P st V0.w3).cellend[k]! - p = d →
      CL t P st split V0 V q r j k p s →
      Eventually (step1 refineSgProg.toExecutable) (fun m =>
        m.pc = refineSgProg.toExecutable.addrOf 472 ∧
          ∃ V', IJ t P st split V0 V' q r (dF P st V0.w3 split q r k) j m.data)
        ⟨s, refineSgProg.toExecutable.addrOf 494⟩ := by
  intro d
  induction d with
  | zero =>
    intro p V s hd hL
    refine ev_post (cl_step t P st split V0 V q r j k p s hF hv hL) ?_
    rintro m (⟨_, hL'⟩ | ⟨hpc, x, hJ⟩)
    · exfalso; have := hL'.hpe; omega
    · exact ⟨hpc, _, hJ⟩
  | succ d ih =>
    intro p V s hd hL
    refine ev_bind (cl_step t P st split V0 V q r j k p s hF hv hL) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, hL'⟩ | ⟨hpc, x, hJ⟩)
    · simp only at hpc hL'
      subst hpc
      exact ih (p + 1) _ md (by omega) hL'
    · exact .done _ ⟨hpc, _, hJ⟩

theorem nb_one (hF : Fixed t P) (hv : st.Valid P.level) (q r : Nat) (V : BV) (s : MachineData)
    (hI : IH t P st split V0 V q r s) (hci : CInv P.G (sX P st V0.w3) split q r) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf 478 ∧ ∃ V', IH t P st split V0 V' q (r + 1) m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf 505 ∧ ∃ V', OT t P st split V0 V' q m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 478⟩ := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  have hci' := cinv_step P.G (withScrX_valid hv V0.w3) hn hI.hq hI.hr hci
  have kK : ∀ (V : BV) (md : MachineData), IK t P st split V0 V q r md →
      Eventually (step1 refineSgProg.toExecutable) (fun m =>
        (m.pc = refineSgProg.toExecutable.addrOf 478 ∧ ∃ V', IH t P st split V0 V' q (r + 1) m.data) ∨
        (m.pc = refineSgProg.toExecutable.addrOf 505 ∧ ∃ V', OT t P st split V0 V' q m.data))
        ⟨md, refineSgProg.toExecutable.addrOf 474⟩ := fun V md hK =>
    ev_post (ik_step t P st split V0 V q r md hv hK) fun m hm => hm.elim
      (fun ⟨h1, h2⟩ => Or.inl ⟨h1, _, h2⟩) (fun ⟨h1, _, h2⟩ => Or.inr ⟨h1, _, h2⟩)
  have kJ : ∀ (V : BV) (md : MachineData) (j : Nat),
      IJ t P st split V0 V q r (cE P st V0.w3 split q r) j md ∨
        (∃ k, IJ t P st split V0 V q r (dF P st V0.w3 split q r k) j md) →
      Eventually (step1 refineSgProg.toExecutable) (fun m =>
        (m.pc = refineSgProg.toExecutable.addrOf 478 ∧ ∃ V', IH t P st split V0 V' q (r + 1) m.data) ∨
        (m.pc = refineSgProg.toExecutable.addrOf 505 ∧ ∃ V', OT t P st split V0 V' q m.data))
        ⟨md, refineSgProg.toExecutable.addrOf 472⟩ := by
    intro V md j hJ
    obtain ⟨d, hJ⟩ : ∃ d, IJ t P st split V0 V q r d j md := by
      rcases hJ with h | ⟨k, h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    refine ev_bind (ij_step t P st split V0 V q r d j md hF hJ) ?_
    rintro ⟨md2, mpc2⟩ ⟨hpc2, hK⟩
    simp only at hpc2 hK
    subst hpc2
    exact kK _ md2 hK
  refine ev_bind (ih_a t P st split V0 V q r s hF hv hI hci') ?_
  rintro ⟨md, mpc⟩ (⟨hpc, hK⟩ | ⟨hpc, j, hJ⟩ | ⟨hpc, j, k, hM⟩) <;> simp only at hpc <;> subst hpc
  · exact kK V md hK
  · exact kJ V md j (Or.inl hJ)
  · refine ev_bind (ih_m t P st split V0 V q r j k md hF hM) ?_
    rintro ⟨md2, mpc2⟩ ⟨hpc2, hL⟩
    simp only at hpc2 hL
    subst hpc2
    refine ev_bind (cl_loop t P st split V0 hF hv q r j k _ k _ md2 rfl hL) ?_
    rintro ⟨md3, mpc3⟩ ⟨hpc3, V3, hJ3⟩
    simp only at hpc3 hJ3
    subst hpc3
    exact kJ V3 md3 j (Or.inr ⟨k, hJ3⟩)

theorem nb_loop (hF : Fixed t P) (hv : st.Valid P.level) (q : Nat) :
    ∀ (d r : Nat) (V : BV) (s : MachineData), deg P.g (sX P st V0.w3) q - r = d →
      IH t P st split V0 V q r s → CInv P.G (sX P st V0.w3) split q r →
      Eventually (step1 refineSgProg.toExecutable) (fun m =>
        m.pc = refineSgProg.toExecutable.addrOf 505 ∧ ∃ V', OT t P st split V0 V' q m.data)
        ⟨s, refineSgProg.toExecutable.addrOf 478⟩ := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  intro d
  induction d with
  | zero =>
    intro r V s hd hI _
    exfalso
    have h1 : r < deg P.g (sX P st V0.w3) q := hI.hr
    omega
  | succ d ih =>
    intro r V s hd hI hci
    refine ev_bind (nb_one t P st split V0 hF hv q r V s hI hci) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, V', hI'⟩ | ⟨hpc, V', hT⟩)
    · simp only at hpc hI'
      subst hpc
      exact ih (r + 1) V' md (by omega) hI'
        (cinv_step P.G (withScrX_valid hv V0.w3) hn hI.hq hI.hr hci)
    · exact .done _ ⟨hpc, V', hT⟩

theorem oh_loop (hF : Fixed t P) (hv : st.Valid P.level)
    (hcell : Hex.GraphIso.Nauty.IsCell st.ptn P.level split
      ((withScrX st V0.w3).cellend[split]! + 1 - split))
    (hce : (withScrX st V0.w3).cellend[split]! < P.n) :
    ∀ (d q : Nat) (V : BV) (s : MachineData), (withScrX st V0.w3).cellend[split]! - q = d →
      q ≤ (withScrX st V0.w3).cellend[split]! → OH t P st split V0 V q s →
      CInv P.G (sX P st V0.w3) split q 0 →
      Eventually (step1 refineSgProg.toExecutable) (fun m =>
        m.pc = refineSgProg.toExecutable.addrOf 510 ∧ ∃ V', OX t P st split V0 V' m.data)
        ⟨s, refineSgProg.toExecutable.addrOf 456⟩ := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  intro d
  induction d with
  | zero =>
    intro q V s hd hqe hO hci
    have kT : ∀ (V : BV) (md : MachineData), OT t P st split V0 V q md →
        Eventually (step1 refineSgProg.toExecutable) (fun m =>
          m.pc = refineSgProg.toExecutable.addrOf 510 ∧ ∃ V', OX t P st split V0 V' m.data)
          ⟨md, refineSgProg.toExecutable.addrOf 505⟩ := fun V md hT =>
      ev_post (ot_step t P st split V0 V q md hF hcell hqe hce hT) fun m hm => by
        rcases hm with ⟨_, h, _⟩ | ⟨h1, x, h2⟩
        · exfalso; omega
        · exact ⟨h1, _, h2⟩
    refine ev_bind (oh_body t P st split V0 V q s hF hv hO) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, _, hT⟩ | ⟨hpc, x, hI⟩) <;> simp only at hpc <;> subst hpc
    · exact kT V md hT
    · refine ev_bind (nb_loop t P st split V0 hF hv q _ 0 _ md rfl hI hci) ?_
      rintro ⟨md2, mpc2⟩ ⟨hpc2, V2, hT2⟩
      simp only at hpc2 hT2
      subst hpc2
      exact kT V2 md2 hT2
  | succ d ih =>
    intro q V s hd hqe hO hci
    have hq := hO.hq
    have hsq := hO.hsq
    have hcD := cinv_next P.G hsq (cinv_upto P.G (withScrX_valid hv V0.w3) hn hq hci _ (Nat.le_refl _))
    have kT : ∀ (V : BV) (md : MachineData), OT t P st split V0 V q md →
        Eventually (step1 refineSgProg.toExecutable) (fun m =>
          m.pc = refineSgProg.toExecutable.addrOf 510 ∧ ∃ V', OX t P st split V0 V' m.data)
          ⟨md, refineSgProg.toExecutable.addrOf 505⟩ := by
      intro V md hT
      refine ev_bind (ot_step t P st split V0 V q md hF hcell hqe hce hT) ?_
      rintro ⟨md2, mpc2⟩ (⟨hpc2, hle, x, hO2⟩ | ⟨hpc2, x, hX⟩)
      · simp only at hpc2 hO2
        subst hpc2
        exact ih (q + 1) _ md2 (by omega) hle hO2 hcD
      · exact .done _ ⟨hpc2, _, hX⟩
    refine ev_bind (oh_body t P st split V0 V q s hF hv hO) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, _, hT⟩ | ⟨hpc, x, hI⟩) <;> simp only at hpc <;> subst hpc
    · exact kT V md hT
    · refine ev_bind (nb_loop t P st split V0 hF hv q _ 0 _ md rfl hI hci) ?_
      rintro ⟨md2, mpc2⟩ ⟨hpc2, V2, hT2⟩
      simp only at hpc2 hT2
      subst hpc2
      exact kT V2 md2 hT2

omit [WellFormedLayout refineSgProg] in
theorem countTo_self {n : Nat} (g : Graph n) (s : RefineSt n) (split : Nat) :
    countTo g s split split = (s.marks, s.hits, #[]) := by
  simp [countTo]

/-- **The count scan** (446 → 510): from `NtR` (the stamp fresh) to `OX` with `countPhase`. -/
theorem count_scan (V : BV) (s : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j) (hF : Fixed t P)
    (hv : st.Valid P.level) (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level)
    (hR : NtR t P st split V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf 510 ∧ ∃ V', OX t P st split V V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 446⟩ := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  have hsp := hR.lt
  obtain ⟨hcell, hse, hce⟩ := split_cell (withScrX_valid hv V.w3) hsp hstart
  have hmk := hR.rep.marks
  have hc3 : P.n ≤ (P.b .work3Sz).toNat := hF.c3
  have hmc1 : P.n ≤ (P.b .vmark1Sz).toNat := hF.mc1
  refine ev_bind (nc_setup t P st split V s hAd hF hR) ?_
  rintro ⟨md, mpc⟩ ⟨hpc, x10, x18, h8, hN, hx10⟩
  simp only at hpc h8 hN
  subst hpc
  have hO : OH t P st split V { V with fr := setF (setF V.fr .s10 x10) .s18 x18 } split md := by
    refine ⟨hN, hsp, Nat.le_refl _, ?_, ?_, ?_⟩
    · show BitVec.ofInt 64 (setF (setF V.fr .s10 x10) .s18 x18 .s10) = _
      rw [setF_ne _ _ (show RSF.s10 ≠ RSF.s18 by decide), setF_self]; exact hx10
    · rw [h8, countTo_self]; rfl
    · rw [countTo_self]
      exact crel_init (st := st) (fun v hv => (hmk.hits v (show v < P.c3 by have : P.n ≤ P.c3 := hF.c3; omega)).1) hR.fresh
        (fun k hk => (hmk.mk1 k hk).1) hF.mc1
  have hci : CInv P.G (sX P st V.w3) split split 0 :=
    cinv_init P.G (withScrX_valid hv V.w3) split fun v hv => by
      rw [withScrX_hits _ _ hv]; have := hmk.hits v (show v < P.c3 by have : P.n ≤ P.c3 := hF.c3; omega); omega
  exact oh_loop t P st split V hF hv hcell hce _ split _ md rfl hse hO hci

end
end Track4.Sp.Fn.RefineSg
