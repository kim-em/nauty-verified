import Track4.Fn.Refine1.PrologueRun

/-!
# `refine1`'s prologue: `prologue_spec`

The entry's memory cut for the prologue (`entry_mem`), the init block's end turned into
`Head`/`ExitPt` for the environment with the final statics (`fin_out`), and
`prologue_spec : PrologueSpec`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Pro

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

variable {n : Nat}

/-! ## Stack arithmetic -/

/-- Data memory with a nonempty block at `b` beside `k` owned bytes: `k < 2^64`. -/
theorem owned_lt {k : Nat} {a b : BitVec 64} {bs : List UInt8} {F : Mem 64 → Prop}
    {m : Mem 64} (hbs : bs ≠ []) (h : m =⋆ Eq (bs.At b) ⋆ (Owned k a ⋆ F)) : k < 2 ^ 64 := by
  obtain ⟨m1, m2, -, hd, rfl, m3, m4, hu', -, ⟨cs, hl, rfl⟩, -⟩ := h
  apply Classical.byContradiction
  intro hn
  have h1 : b ∈ bs.At b := (mem_At_iff _ _ _).2 ⟨0, List.length_pos_iff.2 hbs, by simp⟩
  have h2 : b ∈ cs.At a := (mem_At_iff _ _ _).2 ⟨(b - a).toNat, by have := (b - a).isLt; omega,
    by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
  have h3 : b ∈ m2 := by rw [← hu']; exact mem_union_iff.2 (Or.inl h2)
  have h4 : b ∈ (bs.At b).inter m2 := mem_inter_iff.2 ⟨h1, h3⟩
  rw [hd] at h4
  exact not_mem_empty h4

theorem res216 (r : BitVec 64) (d : Nat) (hd : 216 ≤ d) (hlt : d < 2 ^ 64) :
    Reserve d r = Reserve (d - 216) (r - 216#64) ⋆ Owned 216 (r - 216#64) := by
  have h1 : BitVec.ofNat 64 d = BitVec.ofNat 64 (d - 216) + 216#64 := by
    rw [show (216#64 : BitVec 64) = BitVec.ofNat 64 216 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  have e1 : r - 216#64 - BitVec.ofNat 64 (d - 216) = r - BitVec.ofNat 64 d := by
    rw [h1]; bv_omega
  have e2 : r - BitVec.ofNat 64 d + BitVec.ofNat 64 (d - 216) = r - 216#64 := by
    rw [h1]; bv_omega
  have := Owned.split (d - 216) 216 (r - BitVec.ofNat 64 d) (by omega)
  rw [show d - 216 + 216 = d by omega, e2] at this
  simp only [Reserve]; rw [e1]; exact this

theorem res248 (a : BitVec 64) (d : Nat) (hd : 248 ≤ d) (hlt : d < 2 ^ 64) :
    Reserve (d - 216) a = Owned 8 (a - 8#64) ⋆ (Reserve 24 (a - 8#64) ⋆ Reserve (d - 248) (a - 32#64)) := by
  have h1 : BitVec.ofNat 64 (d - 216) = BitVec.ofNat 64 (d - 248) + 32#64 := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  have := Owned.split (d - 248) 32 (a - BitVec.ofNat 64 (d - 216)) (by omega)
  rw [show d - 248 + 32 = d - 216 by omega,
    show a - BitVec.ofNat 64 (d - 216) + BitVec.ofNat 64 (d - 248) = a - 32#64 by rw [h1]; bv_omega]
    at this
  have h32 := Owned.split 24 8 (a - 32#64) (by omega)
  rw [show a - 32#64 + BitVec.ofNat 64 24 = a - 8#64 by bv_omega] at h32
  simp only [Reserve]
  rw [this, h32, show a - 32#64 - BitVec.ofNat 64 (d - 248) = a - BitVec.ofNat 64 (d - 216) by
    rw [h1]; bv_omega, show a - 8#64 - BitVec.ofNat 64 24 = a - 32#64 by bv_omega]
  ac_rfl

theorem restCut_of {E : Env n} {d : Nat} {R : Mem 64 → Prop} (hd : 248 ≤ d) (hlt : d < 2 ^ 64)
    (hRest : E.Rest = Reserve (d - 216) E.a ⋆ (Heap ⋆ (Junk ⋆ R))) : RestCut E d R := by
  unfold RestCut; rw [hRest, res248 E.a d hd hlt]; ac_rfl

/-! ## Small facts -/

theorem cells1 (p : BitVec 64) (vs : Nat → Int) : CellsAt 8 p vs 1 = cell 8 p (vs 0) := by
  simp only [CellsAt, emp_sep, cellAddr, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]

theorem setRep1 {ws : Nat → BitVec 64} {s : VSet n} (h : SetRep ws 1 s) :
    SetRep (fun _ => ws 0) 1 s :=
  ⟨h.1, fun v hv => by rw [← h.2 v hv]; simp [SetwordsMem, Nat.div_eq_of_lt (by omega : v < 64)]⟩

/-- A second name for `Junk`, so that `ecancel` sees two different atoms. -/
def Junk' : Mem 64 → Prop := fun _ => True

theorem junk'_intro {Y : Mem 64 → Prop} {m : Mem 64} (h : Y m) : (Junk' ⋆ Y) m := by
  rw [← emp_sep Y] at h
  exact sep_mono (fun _ _ => trivial) (fun _ h => h) h

theorem junk_intro {Y : Mem 64 → Prop} {m : Mem 64} (h : Y m) : (Junk ⋆ Y) m := by
  rw [← emp_sep Y] at h
  exact sep_mono (fun _ _ => trivial) (fun _ h => h) h

theorem junk2 {Y : Mem 64 → Prop} {m : Mem 64} (h : ((Junk' ⋆ Junk) ⋆ Y) m) : (Junk ⋆ Y) m :=
  sep_mono (fun _ _ => trivial) (fun _ h => h) h

/-! ## The entry -/

theorem p_exl {α : Sort _} (P : α → Mem 64 → Prop) (Q : Mem 64 → Prop) :
    ((fun m => ∃ x, P x m) ⋆ Q) = fun m => ∃ x, (P x ⋆ Q) m := by
  funext m; apply propext; constructor
  · rintro ⟨a, b, hu, hd, ⟨x, hx⟩, hb⟩; exact ⟨x, a, b, hu, hd, hx, hb⟩
  · rintro ⟨x, a, b, hu, hd, hx, hb⟩; exact ⟨a, b, hu, hd, ⟨x, hx⟩, hb⟩

theorem p_exr {α : Sort _} (P : α → Mem 64 → Prop) (Q : Mem 64 → Prop) :
    (Q ⋆ fun m => ∃ x, P x m) = fun m => ∃ x, (Q ⋆ P x) m := by
  funext m; apply propext; constructor
  · rintro ⟨a, b, hu, hd, ha, ⟨x, hx⟩⟩; exact ⟨x, a, b, hu, hd, ha, hx⟩
  · rintro ⟨x, a, b, hu, hd, ha, hx⟩; exact ⟨a, b, hu, hd, ha, ⟨x, hx⟩⟩

theorem p_pl (p : Prop) (P Q : Mem 64 → Prop) :
    ((fun m => p ∧ P m) ⋆ Q) = fun m => p ∧ (P ⋆ Q) m := by
  funext m; apply propext; constructor
  · rintro ⟨a, b, hu, hd, ⟨hp, hx⟩, hb⟩; exact ⟨hp, a, b, hu, hd, hx, hb⟩
  · rintro ⟨hp, a, b, hu, hd, hx, hb⟩; exact ⟨a, b, hu, hd, ⟨hp, hx⟩, hb⟩

theorem p_pr (p : Prop) (P Q : Mem 64 → Prop) :
    (Q ⋆ fun m => p ∧ P m) = fun m => p ∧ (Q ⋆ P) m := by
  funext m; apply propext; constructor
  · rintro ⟨a, b, hu, hd, ha, ⟨hp, hx⟩⟩; exact ⟨hp, a, b, hu, hd, ha, hx⟩
  · rintro ⟨hp, a, b, hu, hd, ha, hx⟩; exact ⟨a, b, hu, hd, ha, ⟨hp, hx⟩⟩

theorem p_frame (a : BitVec 64) :
    Owned 216 a = fun m => ∃ b, (frameR a).At b m := by
  funext m; apply propext
  exact ⟨frame_of_owned, fun ⟨_, hb⟩ => owned_of_frame hb⟩

/-- **The entry's memory**, cut for the prologue. -/
theorem entry_mem (E : Env n) (d : Nat) (hd : 248 ≤ d) (st : RefineSt n) (dnSz dn : Int)
    (R : Mem 64 → Prop) (hRest : E.Rest = Reserve (d - 216) E.a ⋆ (Heap ⋆ (Junk ⋆ R)))
    (h : E.t.dmem =⋆ RetCell E.ra E.r ⋆ (Reserve d E.r ⋆ (StackArgs E.r E.pact E.pcode 1 n ⋆
      (RefineMem E.ctx E.g E.gw 1 E.pl E.pp E.pnc E.pcnt E.pact st dnSz dn ⋆ Owned 4 E.pcode ⋆
        Heap ⋆ R)))) :
    d < 2 ^ 64 ∧ (∀ v < n, SetRep (fun w => E.gw (1 * v + w)) 1 E.ctx.g[v]!) ∧
      ∃ (ws : Nat → BitVec 64) (b : FrameF → Int) (nb : NaugraphF → Int),
        SetRep ws 1 st.active ∧ nb .dnworkSz = dnSz ∧ nb .dnwork = dn ∧
        0 ≤ nb .workpermSz ∧ nb .workpermSz < 2 ^ 62 ∧
        E.t.dmem =⋆ PMem E st (ws 0) b nb (WZ nb ⋆ Junk) := by
  have hlt : d < 2 ^ 64 := owned_lt (bs := Int.toBytes 8 E.ra.toBitVec.toInt)
    (by rw [← List.length_pos_iff, Int.toBytes_length]; omega) h
  refine ⟨hlt, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : Mem 64, E.t.dmem = m := ⟨_, rfl⟩
  rw [hm] at h ⊢
  clear hm
  rw [res216 E.r d (by omega) hlt] at h
  unfold RefineMem GraphAt SetAt NaugraphAt at h
  rw [p_frame] at h
  simp only [p_exl, p_exr, p_pl, p_pr] at h
  obtain ⟨nb, hd1, hd2, ws, hws, hrows, b, h⟩ := h
  refine ⟨hrows, ws, b, nb, hws, hd1, hd2, ?_⟩
  rw [Nat.one_mul, cells1] at h
  simp only [words] at h
  have hj := junk_intro (junk'_intro h)
  clear h
  have hPM : m =⋆ PMem E st (ws 0) b nb (WZ nb ⋆ Junk) := by
    refine pmem_mono (Z := WZ nb ⋆ Junk')
      (fun _ h => sep_mono (fun _ h => h) (fun _ _ => trivial) h) ?_
    simp only [PMem, BodyS, Above, hRest, WZ, words]
    ecancel
  obtain ⟨F, hF⟩ : ∃ F, m =⋆ DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ F := by
    simp only [PMem, BodyS, WZ] at hPM; exact ⟨_, by ecancel⟩
  obtain ⟨_, _, _, _, ⟨h0, h1, _⟩, _⟩ := hF
  refine ⟨h0, ?_, hPM⟩
  rcases h1 with h1 | h1 <;> omega


/-! ## The end -/

/-- The prologue's state at the end of the init block, for the environment with the final
statics. -/
theorem fin_out (E : Env n) (d : Nat) (R : Mem 64 → Prop) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) (w : BitVec 64) (dnSz dn : Int)
    (hRest : E.Rest = Reserve (d - 216) E.a ⋆ (Heap ⋆ (Junk ⋆ R)))
    (hP : RefinePre n 1 E.level lab ptn numcells)
    (hrows : ∀ v < n, SetRep (fun w => E.gw (1 * v + w)) 1 E.ctx.g[v]!)
    (hws : SetRep (fun _ => w) 1 active) (m : MachineState)
    (h : Fin E (initSt lab ptn active numcells) w dnSz dn A049 m) :
    ∃ nb : NaugraphF → Int, ({ E with nb := nb } : Env n).Ok ∧ nb .dnworkSz = dnSz ∧
      nb .dnwork = dn ∧
      ((m.pc = A049 47 ∧ Head { E with nb := nb } (initSt lab ptn active numcells) m.data) ∨
        (m.pc = A049 538 ∧ n ≤ numcells ∧
          ExitPt { E with nb := nb } (initSt lab ptn active numcells) m.data)) := by
  obtain ⟨b, nb, hPS, hw1, hb1, hd1, hd2, hl8, hcode, hhint, hmax, hr15, hend⟩ := h
  let E' : Env n := { E with nb := nb }
  have hok : E'.Ok := ⟨hP.n0, by have := hP.nM; omega, hP.levlt, hrows, hw1, hb1, dense_bitTbl⟩
  have hinv : StInv n E'.level (initSt lab ptn active numcells) :=
    ⟨⟨hP.labSize, fun i hi => hP.labSmall i (by
      have hi' : i < lab.size := hi; rw [hP.labSize] at hi'; exact hi'), hP.ptnSize,
      by show ptn[ptn.size - 1]! ≤ E.level; rw [hP.ptnSize]; exact hP.ptnLast⟩,
     hP.ptnSmall, by have := hP.ncle; have := hP.n0; show numcells < 2 * n; omega,
     hP.n0, hP.n0, by have := hP.ncle; have := hP.nlt; show numcells < 2 ^ 31; omega⟩
  have hsl := hPS.sl
  have hat : At E' (initSt lab ptn active numcells) w b m.data := by
    refine ⟨⟨hPS.rsp, hPS.df, hPS.rom, hPS.abs⟩,
      ⟨hsl.g, hsl.lab, hsl.ptn, hsl.nc, hsl.cnt, hl8, hsl.rbx, hsl.rbp, hsl.r12, hsl.r13, hsl.r14,
        hsl.r15⟩, ⟨hcode, hhint, hmax⟩, hws, ?_⟩
    have hm := pmem_mono (Z' := WZ nb ⋆ Junk')
      (fun _ h => sep_mono (fun _ h => h) (fun _ _ => trivial) h) hPS.mem
    simp only [PMem, BodyS, hRest, WZ] at hm
    show m.data.dmem =⋆ (frameR E.a).At b ⋆ (Above E ⋆ BodyS E (initSt lab ptn active numcells) w
      (Owned (4 * n) E.pcnt ⋆ (WorkB nb ⋆ (Owned 4 E.pcode ⋆ E.Rest))))
    rw [hRest]
    have h2 : m.data.dmem =⋆ (Junk' ⋆ Junk) ⋆ ((frameR E.a).At b ⋆ (Above E ⋆
        (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl (arrInt (initSt lab ptn active numcells).lab) n ⋆
          (CellsAt 4 E.pp (arrInt (initSt lab ptn active numcells).ptn) n ⋆ (cell 4 E.pnc (initSt lab ptn active numcells).numcells ⋆
            (cell 8 E.pact w.toInt ⋆ (Owned (4 * n) E.pcnt ⋆ ((naugraphR.At nb ⋆ WZ nb) ⋆
              (Owned 4 E.pcode ⋆ (Reserve (d - 216) E.a ⋆ (Heap ⋆ R)))))))))))) := by
      simp only [WZ]; ecancel
    have h3 := junk2 h2
    clear h2 hm
    have h4 : m.data.dmem =⋆ (frameR E.a).At b ⋆ (Above E ⋆ BodyS E (initSt lab ptn active numcells) w
        (Owned (4 * n) E.pcnt ⋆ (WorkB nb ⋆ (Owned 4 E.pcode ⋆
          (Reserve (d - 216) E.a ⋆ (Heap ⋆ (Junk ⋆ R))))))) := by
      simp only [WZ, BodyS, WorkB] at h3 ⊢
      ecancel
    exact h4
  refine ⟨nb, hok, hd1, hd2, ?_⟩
  rcases hend with ⟨hpc, hlt, hrax⟩ | ⟨hpc, hge, hrax⟩
  · exact Or.inl ⟨hpc, w, b, hat, hr15, hinv, hlt, hrax⟩
  · exact Or.inr ⟨hpc, hge, w, b, hat, hinv, hrax⟩

/-! ## The prologue -/

theorem prologue_spec : PrologueSpec := by
  intro d n ctx g gw pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra os t P
    hd hpre hk
  obtain ⟨⟨hal, hdf, hmem⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hrom, habs, hP⟩ := hpre
  let E : Env n := ⟨ctx, gw, g, pl, pp, pnc, pcnt, pact, pcode, level, fun _ => 0, t, ra,
    Reserve (d - 216) (t.regs.rsp.toBitVec - 216#64) ⋆ (Heap ⋆ (Junk ⋆ R))⟩
  have hRest : E.Rest = Reserve (d - 216) E.a ⋆ (Heap ⋆ (Junk ⋆ R)) := rfl
  obtain ⟨hlt, hrows, ws, b, nb, hws, hd1, hd2, hw0, hw1, hm⟩ :=
    entry_mem E d hd (initSt lab ptn active numcells) dnSz dn R hRest hmem
  have hR : RestCut E d R := restCut_of hd hlt hRest
  have hF : B0Facts E nb dnSz dn :=
    ⟨hdf, hrom, hrdi, hrsi, hrdx, hr8, hr9, hrcx, hd1, hd2, hw0, hw1⟩
  have hnlt : n < 2 ^ 30 := hP.nlt
  exact run0 E (initSt lab ptn active numcells) (ws 0) dnSz dn d R hR hal hnlt hP.ncle
    (fun m hfin => by
      obtain ⟨nb', hok, hd1', hd2', hout⟩ :=
        fin_out E d R lab ptn active numcells (ws 0) dnSz dn hRest hP hrows (setRep1 hws) m hfin
      exact hk { E with nb := nb' } m.data m.pc
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd1', hd2'⟩ hok hout)
    b nb hm habs hF

end Track4.Fn.Refine1.Pro


#print axioms Track4.Fn.Refine1.Pro.prologue_spec
