import Track4.Sp.Fn.Nauty.Init
import Track4.Sp.Fn.Nauty.Orb2

/-!
# `nauty()`: indices 473 to 548 in the process

The sparse dispatch has `init = init_sg`, so `fa473` chains `gi473` (`initstatus = 0`, the
statics `canong = g = NULL`, the five pushed arguments, `call *%rax`), `init_sg` through its
dispatch contract `InitSgC` (it allocates `canong`'s arrays: `SgInitAt pc` becomes a blank
`CanonSgAt`), `gi494_514` (`g = g_arg`, `canong = canong_arg`, `doschreier = 0`) and `orb_seg`
(`orbits[i] = i`). The `.rodata` constants of the `orbits` loop are readable by `NT`, which holds
along the run (`eventually_nt`).

The stack: below the return-address slot at `sp - 144` the body's free stack
(`Reserve 24 (sp - 144) ⋆ Owned (D - 168) (sp - D)`) splits into the five argument cells at
`sp - 184`, `init_sg`'s return-address slot at `sp - 192`, its reservation and the rest
(`fa_stk`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse
open Track4.SparseDispatch (SgLoc SgAt SgInitAt CanonSgAt InitArgs InitSgC NM initSgD)

set_option maxRecDepth 100000

/-- The free stack below `nauty()`'s frame at the `init` call. -/
theorem fa_stk (sp : BitVec 64) (D : Nat) (hD : 248 ≤ D) (hD' : D < 2 ^ 32) :
    (Kraken.Stack.Reserve 24 (sp - 144) ⋆ Owned (D - 168) (sp - BitVec.ofNat 64 D)) =
      Owned 40 (sp - 184) ⋆ (Owned 8 (sp - 192) ⋆ (Kraken.Stack.Reserve 56 (sp - 192) ⋆
        Owned (D - 248) (sp - BitVec.ofNat 64 D))) := by
  unfold Kraken.Stack.Reserve
  have e1 := Owned.split (D - 248) 80 (sp - BitVec.ofNat 64 D) (by omega)
  rw [show D - 248 + 80 = D - 168 by omega] at e1
  have e2 := Owned.split 56 24 (sp - BitVec.ofNat 64 D + BitVec.ofNat 64 (D - 248)) (by omega)
  have e3 := Owned.split 8 16 (sp - BitVec.ofNat 64 D + BitVec.ofNat 64 (D - 248) +
    BitVec.ofNat 64 56) (by omega)
  have e4 := Owned.split 16 24 (sp - 184) (by omega)
  have hD2 : BitVec.ofNat 64 D = BitVec.ofNat 64 (D - 248) + 248#64 := by
    rw [show (248#64 : BitVec 64) = BitVec.ofNat 64 248 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  have a1 : sp - BitVec.ofNat 64 D + BitVec.ofNat 64 (D - 248) = sp - 192 - BitVec.ofNat 64 56 := by
    rw [hD2]; generalize BitVec.ofNat 64 (D - 248) = y; bv_omega
  rw [a1] at e2 e3
  have a2 : sp - 192 - BitVec.ofNat 64 56 + BitVec.ofNat 64 56 = sp - 192 := by bv_omega
  have a3 : sp - 192 + BitVec.ofNat 64 8 = sp - 184 := by bv_omega
  have a4 : sp - 184 + BitVec.ofNat 64 16 = sp - 144 - BitVec.ofNat 64 24 := by bv_omega
  rw [a2, a3] at e3
  rw [a4] at e4
  rw [show (24 + 16 : Nat) = 40 from rfl] at e4
  rw [e1, a1, e2, a2, show (8 + 16 : Nat) = 24 from rfl] at *
  rw [e3, e4]
  ac_rfl

theorem fa_mono {P P' Q Q' : Mem 64 → Prop} (hP : ∀ m, P m → P' m) (hQ : ∀ m, Q m → Q' m) :
    ∀ m, (P ⋆ Q) m → (P' ⋆ Q') m := fun _ h => sep_mono hP hQ h

/-- The bytes of an 8-byte cell only depend on the value modulo `2^64`. -/
theorem fa_bytes (x : Int) : Int.toBytes 8 x = Int.toBytes 8 (ptr (BitVec.ofInt 64 x)) := by
  rw [← Int.toBytes_emod 8 x, ← Int.toBytes_emod 8 (ptr _)]
  congr 1
  simp only [Int.take, ptr, BitVec.toNat_ofInt]
  omega

theorem fa_cell_ptr {a : BitVec 64} {x : Int} {p : BitVec 64} (h : BitVec.ofInt 64 x = p) :
    cell 8 a x = cell 8 a (ptr p) := by
  unfold cell; rw [fa_bytes x, h]

theorem fa_stackInt {a : BitVec 64} {r : UInt64} {x : Nat}
    (h : r.toBitVec.setWidth 32 = BitVec.ofNat 32 x) (m : Mem 64)
    (hm : cell 8 a r.toBitVec.toInt m) : StackInt a x m :=
  ⟨r.toBitVec, by rw [h]; simp, hm⟩

theorem fa_owned_stackInt {a : BitVec 64} {x : Int} {m : Mem 64} (h : StackInt a x m) :
    Owned 8 a m := by
  obtain ⟨v, _, h⟩ := h; exact owned_of_cell h

/-- The five pushed cells are `init_sg`'s stack arguments. -/
theorem fa_args (r : BitVec 64) (vs : Nat → Int) (pact popt pst : BitVec 64) (M n : Nat)
    (r3 r4 : UInt64)
    (h0 : BitVec.ofInt 64 (vs 0) = pact) (h1 : BitVec.ofInt 64 (vs 1) = popt)
    (h2 : BitVec.ofInt 64 (vs 2) = pst) (h3 : vs 3 = r3.toBitVec.toInt)
    (h4 : vs 4 = r4.toBitVec.toInt) (hM : r3.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hn : r4.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (m : Mem 64)
    (h : CellsAt 8 (r + 8) vs 5 m) : InitArgs r pact popt pst M n m := by
  simp only [CellsAt, cellAddr, emp_sep] at h
  unfold InitArgs
  rw [fa_cell_ptr h0, fa_cell_ptr h1, fa_cell_ptr h2, h3, h4] at h
  have b1 : r + 8 + BitVec.ofNat 64 (8 * 0) = r + 8 := by bv_omega
  have b2 : r + 8 + BitVec.ofNat 64 (8 * 1) = r + 16 := by bv_omega
  have b3 : r + 8 + BitVec.ofNat 64 (8 * 2) = r + 24 := by bv_omega
  have b4 : r + 8 + BitVec.ofNat 64 (8 * 3) = r + 32 := by bv_omega
  have b5 : r + 8 + BitVec.ofNat 64 (8 * 4) = r + 40 := by bv_omega
  rw [b1, b2, b3, b4, b5] at h
  exact fa_mono (fa_mono (fun _ h => h) (fa_stackInt hM)) (fa_stackInt hn) m h

/-- `init_sg`'s stack arguments, owned again after the call. -/
theorem fa_unargs (r : BitVec 64) (pact popt pst : BitVec 64) (M n : Nat) (m : Mem 64)
    (h : InitArgs r pact popt pst M n m) : Owned 40 (r + 8) m := by
  unfold InitArgs at h
  have e : Owned 40 (r + 8) = Owned 8 (r + 8) ⋆ Owned 8 (r + 16) ⋆ Owned 8 (r + 24) ⋆
      Owned 8 (r + 32) ⋆ Owned 8 (r + 40) := by
    rw [show (40 : Nat) = 32 + 8 from rfl, Owned.split 32 8 _ (by omega),
      show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
      show (24 : Nat) = 16 + 8 from rfl, Owned.split 16 8 _ (by omega),
      show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega)]
    have c1 : r + 8 + BitVec.ofNat 64 8 = r + 16 := by bv_omega
    have c2 : r + 8 + BitVec.ofNat 64 16 = r + 24 := by bv_omega
    have c3 : r + 8 + BitVec.ofNat 64 24 = r + 32 := by bv_omega
    have c4 : r + 8 + BitVec.ofNat 64 32 = r + 40 := by bv_omega
    rw [c1, c2, c3, c4]
  rw [e]
  exact fa_mono (fa_mono (fa_mono (fa_mono (fun _ h => owned_of_cell h)
    (fun _ h => owned_of_cell h)) (fun _ h => owned_of_cell h)) (fun _ h => fa_owned_stackInt h))
    (fun _ h => fa_owned_stackInt h) m h

theorem fa_w32 (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

theorem fa_opt (outf : Int) (fr : OptF → Int) :
    optR.At (optVals outf fr) = cell 4 optA 1 ⋆ optR.rest (optVals outf fr) .getcanon := by
  rw [optR.focus (optVals outf fr) .getcanon]; rfl

theorem fa_fr (sp : BitVec 64) (fv : FrF → Int) :
    (frR (sp - 136)).At (setF fv .l4c 0) =
      cell 4 (sp - 60) 0 ⋆ (frR (sp - 136)).rest fv .l4c := by
  rw [(frR (sp - 136)).focus (setF fv .l4c 0) .l4c, (frR (sp - 136)).rest_update, setF_self]
  have : (frR (sp - 136)).addr .l4c = sp - 60 := by
    show sp - 136 + BitVec.ofNat 64 0x4c = sp - 60; bv_omega
  rw [this]; rfl

theorem fa_B (B : NautyF → Int) (x y : Int) :
    setF (setF (setF (setF B .canong 0) .g 0) .g x) .canong y = setF (setF B .g x) .canong y := by
  funext f; unfold setF
  by_cases h1 : f = .canong <;> by_cases h2 : f = .g <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Indices 473 to 548 in the process**, through `init_sg`. -/
theorem fa473 {UA : Prop} (hDB : Track4.SparseDispatch.SparseDispatchBundle UA) (os : OS)
    (d : MachineData) (B : NautyF → Int) (fv : FrF → Int) (F : Mem 64 → Prop)
    (sp sg po pc : BitVec 64) (L : SgLoc) {n : Nat} (G : Hex.SparseGraph n) (M D : Nat)
    (v : Nat → Int) (outf : Int) (fr : OptF → Int)
    (hm : d.dmem =⋆ nautyR.At B ⋆ ((frR (sp - 136)).At fv ⋆ (CellsAt 4 po v n ⋆
      (Owned 8 (sp - 144) ⋆ ((Kraken.Stack.Reserve 24 (sp - 144) ⋆
        Owned (D - 168) (sp - BitVec.ofNat 64 D)) ⋆ (optR.At (optVals outf fr) ⋆
      (SgAt sg L G ⋆ (SgInitAt pc ⋆ (Heap ⋆ F)))))))))
    (hsp : d.regs.rsp.toBitVec = sp - 136) (hal : sp.toNat % 16 = 8) (hdf : d.df = false)
    (hdi : B .dInit = initA) (hds : B .doschreier = 0) (hbn : B .n = n)
    (hor : B .orbits = po.toInt) (hl18 : fv .l18 = sg.toInt)
    (hr8 : d.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hr9 : d.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr14 : d.regs.r14.toBitVec = optA) (hr15 : d.regs.r15.toBitVec = pc)
    (hn0 : 0 < n) (hnM : n ≤ 64 * M) (hM : M ≤ 1024) (hD : 248 ≤ D) (hD' : D < 2 ^ 32)
    (hpo : po.toNat + 4 * n ≤ 2 ^ 47) (hpc : pc.toNat + 80 ≤ 2 ^ 47) (hnt : NT d) :
    Eventually (Proc.step sparseImage) (Pt (A 548) (fun os' e => os' = os ∧
      e.regs.rsp = d.regs.rsp ∧ e.df = d.df ∧ SavedRegs d e ∧
      e.regs.r8.toBitVec = BitVec.ofNat 64 n ∧ NT e ∧
      (e.dmem =⋆ nautyR.At (setF (setF B .g sg.toInt) .canong pc.toInt) ⋆
        ((frR (sp - 136)).At (setF fv .l4c 0) ⋆ (CellsAt 4 po (fun i => (i : Int)) n ⋆
        (Owned 8 (sp - 144) ⋆ ((Kraken.Stack.Reserve 24 (sp - 144) ⋆
          Owned (D - 168) (sp - BitVec.ofNat 64 D)) ⋆ (optR.At (optVals outf fr) ⋆
        (SgAt sg L G ⋆ ((fun m => ∃ cl, CanonSgAt pc cl
          (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G)) 0 m) ⋆ (Heap ⋆ F)))))))))))
      ⟨⟨d, A 473⟩, os, none⟩ := by
  -- the stack at the call
  rw [fa_stk sp D hD hD'] at hm
  have hm0 := nb_sep_ac (Q := Owned 40 (sp - 184) ⋆ (nautyR.At B ⋆ ((frR (sp - 136)).At fv ⋆
      (Owned 8 (sp - 144) ⋆ (Owned 8 (sp - 192) ⋆ (Kraken.Stack.Reserve 56 (sp - 192) ⋆
      (Owned (D - 248) (sp - BitVec.ofNat 64 D) ⋆ (CellsAt 4 po v n ⋆
      (optR.At (optVals outf fr) ⋆ (SgAt sg L G ⋆ (SgInitAt pc ⋆ (Heap ⋆ F))))))))))))
    (by ac_rfl) hm
  rw [show (40 : Nat) = 8 * 5 from rfl] at hm0
  obtain ⟨vs, hm0'⟩ := (sep_ex (P := fun vs => CellsAt 8 (sp - 184) vs 5)).1
    (sep_mono (fun m h => CellsAt.of_owned 8 (sp - 184) 5 m (by omega) h) (fun _ h => h) hm0)
  have hm1 : d.dmem =⋆ nautyR.At B ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆
      (CellsAt 8 (sp - 184) vs 5 ⋆ (Owned 8 (sp - 192) ⋆ (Kraken.Stack.Reserve 56 (sp - 192) ⋆
      (Owned (D - 248) (sp - BitVec.ofNat 64 D) ⋆ (CellsAt 4 po v n ⋆
      (optR.At (optVals outf fr) ⋆ (SgAt sg L G ⋆ (SgInitAt pc ⋆ (Heap ⋆ F))))))))))) :=
    nb_sep_ac (by ac_rfl) hm0'
  -- 473 to the `init_sg` entry
  have h1 := pt_run (os := os) (gi473 d B fv _ sp vs hm1 hsp hdi)
  -- the frame of the call
  obtain ⟨R, hR⟩ : ∃ R : Mem 64 → Prop, R = nautyR.At (setF (setF B .canong 0) .g 0) ⋆
      ((frR (sp - 136)).rest fv .l4c ⋆ (Owned 8 (sp - 144) ⋆
      (Owned (D - 248) (sp - BitVec.ofNat 64 D) ⋆ (CellsAt 4 po v n ⋆
      (optR.rest (optVals outf fr) .getcanon ⋆ F))))) := ⟨_, rfl⟩
  have hNM : NM n M := ⟨hn0, by omega, hnM, by omega, by omega⟩
  have h2 := pt_call h1 (hDB.init G sg L 0x4342d0#64 pc 0x4342c8#64 d.regs.rbp.toBitVec
      d.regs.rbx.toBitVec (BitVec.ofInt 64 (B .active)) optA (sp - 60) M R (A 494))
    (fun σ ⟨hx, _, hpc', hsp', hdf', ⟨k1, k2, k3, k4, k5, k6⟩, _, hdi', hsi', hdx', hcx', h8', h9',
      x0, x2, hx0, hx2, hm'⟩ => by
      refine ⟨hx, hpc', ⟨by show σ.m.data.regs.rsp.toBitVec.toNat % 16 = 8; rw [hsp']; bv_omega,
        by rw [hdf', hdf], ?_⟩, by rw [hdi', hl18, BitVec.ofInt_toInt], hsi',
        by rw [hdx', hr15], hcx', h8', h9', hpc, hNM⟩
      rw [hsp', ← Track4.Sp.Dispatch.Heap_eq]
      rw [fa_fr, fa_opt] at hm'
      have hm'' := nb_sep_ac (Q := RetCell (A 494) (sp - 192) ⋆
          (Kraken.Stack.Reserve 56 (sp - 192) ⋆
          (CellsAt 8 (sp - 184) (upd (upd (upd (upd (upd vs 4 d.regs.r8.toBitVec.toInt) 3
            d.regs.r9.toBitVec.toInt) 2 x2) 1 d.regs.r14.toBitVec.toInt) 0 x0) 5 ⋆
          (SgAt sg L G ⋆ (SgInitAt pc ⋆ (cell 4 optA 1 ⋆ (cell 4 (sp - 60) 0 ⋆ (Heap ⋆ R))))))))
        (by rw [hR]; ac_rfl) hm'
      refine sep_mono (fun _ h => h) (fa_mono (fun _ h => h) (fa_mono (fun m h => ?_)
        (fa_mono (fun _ h => h) (fa_mono (fun _ h => h) (fa_mono (fun _ h => h)
          (fa_mono (fun _ h => owned_of_cell h) (fun _ h => h))))))) hm''
      have e : sp - 184 = sp - 192 + 8 := by bv_omega
      rw [e] at h
      exact fa_args _ _ _ _ _ M n d.regs.r9 d.regs.r8 (by simp [upd, hx0]) (by simp [upd, hr14])
        (by simp [upd, hx2]) (by simp [upd]) (by simp [upd]) hr9 hr8 m h)
  -- after the call
  refine eventually_trans _ _ _ _ (eventually_nt h2 hnt) fun σ' ⟨⟨hx', hpc', σ, ⟨hx, ho, hP⟩,
    ho', cl, hret⟩, hnt'⟩ => ?_
  obtain ⟨_, k1, k2, ⟨a1, a2, a3, a4, a5, a6⟩, _⟩ := hP
  obtain ⟨hsp2, hdf2, ⟨c1, c2, c3, c4, c5, c6⟩, hm2⟩ := hret
  obtain ⟨⟨e, pc2⟩, os2, ex2⟩ := σ'
  simp only at hx' hpc' ho' hsp2 hdf2 c1 c2 c3 c4 c5 c6 hm2 hnt'
  subst hx' hpc'
  rw [k1, ← Track4.Sp.Dispatch.Heap_eq, show initSgD = 56 from rfl] at hm2
  have hos2 : os2 = os := by rw [ho', ho]
  have hm2' := sep_mono (fun _ h => h) (fa_mono (fun _ h => h) (fa_mono
    (P' := Owned 40 (sp - 192 + 8)) (fun m h => fa_unargs _ _ _ _ _ _ m h) (fa_mono (fun _ h => h)
      (fa_mono (fun m h => (⟨cl, h⟩ : ∃ cl, CanonSgAt pc cl
        (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G)) 0 m)) (fun _ h => h))))) hm2
  rw [show sp - 192 + 8 = sp - 184 by bv_omega, hR] at hm2'
  have hm3 := nb_sep_ac (Q := nautyR.At (setF (setF B .canong 0) .g 0) ⋆
      ((cell 4 (sp - 60) 0 ⋆ (frR (sp - 136)).rest fv .l4c) ⋆ (CellsAt 4 po v n ⋆
      (Owned 8 (sp - 144) ⋆ ((Owned 40 (sp - 184) ⋆ (Owned 8 (sp - 192) ⋆
        (Kraken.Stack.Reserve 56 (sp - 192) ⋆ Owned (D - 248) (sp - BitVec.ofNat 64 D)))) ⋆
      ((cell 4 optA 1 ⋆ optR.rest (optVals outf fr) .getcanon) ⋆
      (SgAt sg L G ⋆ ((fun m => ∃ cl, CanonSgAt pc cl
          (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G)) 0 m) ⋆ (Heap ⋆ F)))))))))
    (by ac_rfl) hm2'
  rw [← fa_fr, ← fa_opt, ← fa_stk sp D hD hD'] at hm3
  -- 494 to 514
  have h3 := eventually_nt (pt_run (os := os2) (gi494_514 e (setF (setF B .canong 0) .g 0)
    (setF fv .l4c 0) _ sp sg n hm3 (by rw [hsp2, k1]; bv_omega) (setF_self _ _ _)
    (setF_self _ _ _) (by rw [setF_ne _ _ (by decide), setF_self])
    (by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), hds])
    (by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), hbn])
    (by rw [setF_ne _ _ (by decide), hl18]) hn0 (by omega))) hnt'
  refine eventually_trans _ _ _ _ h3 fun σ ⟨⟨hx, ho, hpc, j1, j2, ⟨i1, i2, i3, i4, i5, i6⟩, j4,
    j5, hax, hcx, hm4⟩, hnt4⟩ => ?_
  obtain ⟨⟨e2, pc3⟩, os3, ex3⟩ := σ
  simp only at hx ho hpc j1 j2 i1 i2 i3 i4 i5 i6 j4 j5 hax hcx hm4 hnt4
  subst hx ho hpc
  rw [fa_B, c6, a6, hr15] at hm4
  have hm5 := nb_sep_ac (Q := CellsAt 4 po v n ⋆
      (nautyR.At (setF (setF B .g sg.toInt) .canong pc.toInt) ⋆
        ((frR (sp - 136)).At (setF fv .l4c 0) ⋆ (Owned 8 (sp - 144) ⋆
        ((Kraken.Stack.Reserve 24 (sp - 144) ⋆ Owned (D - 168) (sp - BitVec.ofNat 64 D)) ⋆
        (optR.At (optVals outf fr) ⋆ (SgAt sg L G ⋆ ((fun m => ∃ cl, CanonSgAt pc cl
          (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G)) 0 m) ⋆ (Heap ⋆ F)))))))))
    (by ac_rfl) hm4
  -- 514 to 548
  have h4 := eventually_nt (pt_run (os := os3) (orb_seg e2 po n v _ hn0 (by omega) hpo hax
    (by rw [j5]; exact fa_w32 n)
    (by rw [hcx, setF_ne _ _ (by decide), setF_ne _ _ (by decide), hor, BitVec.ofInt_toInt])
    hnt4.2.1.1 hnt4.2.1.2 hm5)) hnt4
  refine eventually_weaken _ _ _ _ (fun σ ⟨⟨hx, ho, hpc, hK, _, hm6⟩, hnt5⟩ =>
    ⟨hx, hpc, ho.trans hos2, ?_, ?_, ?_, by rw [hK.r8]; exact j5, hnt5, nb_sep_ac (by ac_rfl) hm6⟩) h4
  · rw [hK.rsp]; apply UInt64.toBitVec_inj.1; rw [hsp, j1]
  · rw [hK.df, j2, hdf2, hdf]
  · exact ⟨by rw [hK.rbx, i1, c1, a1], by rw [hK.rbp, i2, c2, a2], by rw [hK.r12, i3, c3, a3],
      by rw [hK.r13, i4, c4, a4], by rw [hK.r14, i5, c5, a5], by rw [hK.r15, i6, c6, a6]⟩

end Track4.Sp.Fn.NautyBody
