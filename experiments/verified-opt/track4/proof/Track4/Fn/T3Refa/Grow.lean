import Track4.Fn.T3Refa.GrowCall
import Track4.Fn.Isautom
import Track4.Lib.RomInv

/-!
# `t3_refa`'s grow path (`SegGrow`) and its contract (Tier C)

`seg_grow`: from `RefineContract`'s precondition at `.Lra_grow`, the pushes (`g_push`), the
three `DYNALLOC1`s (`g_st1`, `g_st2`, `g_st3`) and the pops (`g_pop`) reach `t3_refine` with
the precondition again: the same parameters, naugraph.c's statics and blocks regrown inside
`NaugraphAt dnSz dn` (the old blocks handed back to the heap, as `free` does nothing), the same
`rsp`, callee-saved and argument registers, and the same OS. Read-only memory and the absence of
`bit[]` from data memory are kept along the way (`eventually_romInv`).

`dense_t3_refa_spec`: **`t3_refa`'s contract** at `0x40a440`, from `t3_refine`'s at `0x4098c0`.
-/

namespace Track3.Refa

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 Track4.Dense Track4.RefineC
open Track4.NautyState (setF NaugraphF naugraphR DynBlock NaugraphAt)
open Track3.Refine (RefPre pr_foc')
open Hex.GraphIso.Nauty (VSet)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- An 8-byte memory size from a separating conjunct (as `Track3.Refine.owned_lt`). -/
theorem g_owned_lt {n : Nat} {a b : BitVec 64} {bs : List UInt8} {F : Mem 64 → Prop}
    {m : Mem 64} (hbs : bs ≠ []) (h : m =⋆ Eq (bs.At b) ⋆ (Owned n a ⋆ F)) : n < 2 ^ 64 := by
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

/-- The caller's reservation, cut for the grow path: the rest, the callees' `32` bytes, the pad,
the six saved registers. -/
theorem g_reserve (r : BitVec 64) (d : Nat) (hd : 88 ≤ d) (hlt : d < 2 ^ 64) :
    Reserve d r = Owned (d - 88) (r - BitVec.ofNat 64 d) ⋆
      (Owned 32 (r - 88#64) ⋆ (Owned 8 (r - 56#64) ⋆ Slots r)) := by
  have h1 := Owned.split (d - 88) 88 (r - BitVec.ofNat 64 d) (by omega)
  have ea : r - BitVec.ofNat 64 d + BitVec.ofNat 64 (d - 88) = r - 88#64 := by
    have e : BitVec.ofNat 64 d = BitVec.ofNat 64 (d - 88) + 88#64 := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [e]; generalize BitVec.ofNat 64 (d - 88) = x; bv_omega
  rw [show d - 88 + 88 = d by omega, ea] at h1
  have h2 := Owned.split 32 56 (r - 88#64) (by omega)
  have h3 := Owned.split 8 48 (r - 56#64) (by omega)
  have h4 := Owned.split 8 40 (r - 48#64) (by omega)
  have h5 := Owned.split 8 32 (r - 40#64) (by omega)
  have h6 := Owned.split 8 24 (r - 32#64) (by omega)
  have h7 := Owned.split 8 16 (r - 24#64) (by omega)
  have h8 := Owned.split 8 8 (r - 16#64) (by omega)
  rw [show r - 88#64 + BitVec.ofNat 64 32 = r - 56#64 by bv_omega] at h2
  rw [show r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 by bv_omega] at h3
  rw [show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 by bv_omega] at h4
  rw [show r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 by bv_omega] at h5
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by bv_omega] at h6
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by bv_omega] at h7
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega] at h8
  rw [Reserve, h1, show (88 : Nat) = 32 + 56 from rfl, h2, show (56 : Nat) = 8 + 48 from rfl, h3,
    show (48 : Nat) = 8 + 40 from rfl, h4, show (40 : Nat) = 8 + 32 from rfl, h5,
    show (32 : Nat) = 8 + 24 from rfl, h6, show (24 : Nat) = 8 + 16 from rfl, h7,
    show (16 : Nat) = 8 + 8 from rfl, h8]
  unfold Slots; ac_rfl

theorem savedF_slots {r : BitVec 64} {t : MachineData} {m : Mem 64} (h : SavedF r t m) :
    Slots r m := by
  unfold SavedF at h; unfold Slots
  exact sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h)
    (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono
    (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h)
    (fun _ h => owned_of_cell h) h) h) h) h) h

theorem g_inS {r : BitVec 64} {t : MachineData} {P : GP} {nb : NaugraphF → Int}
    {Y : Mem 64 → Prop} :
    SavedF r t ⋆ GM P nb (NB3 nb ⋆ Y) = GM P nb (NB3 nb ⋆ (SavedF r t ⋆ Y)) := by
  unfold GM; ac_rfl

theorem g_cast {P Q : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ P) (e : P = Q) : m =⋆ Q := e ▸ h

theorem pack_si {a : BitVec 64} {x : Int} {v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hv : v.setWidth 32 = BitVec.ofInt 32 x) (h : m =⋆ cell 8 a v.toInt ⋆ F) :
    m =⋆ StackInt a x ⋆ F :=
  sep_mono (fun _ h => ⟨v, hv, h⟩) (fun _ h => h) h

theorem pack_ng {b : NaugraphF → Int} {dnSz dn : Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h1 : b .dnworkSz = dnSz) (h2 : b .dnwork = dn)
    (h : m =⋆ (naugraphR.At b ⋆ DynBlock 4 (b .bucketSz) (b .bucket) ⋆
      DynBlock 4 (b .workpermSz) (b .workperm) ⋆ DynBlock 8 (b .worksetSz) (b .workset)) ⋆ F) :
    m =⋆ NaugraphAt dnSz dn ⋆ F :=
  sep_mono (fun _ h => ⟨b, h1, h2, h⟩) (fun _ h => h) h

section
variable (d : Nat) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64)
  (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
  (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
  (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)

set_option maxHeartbeats 4000000 in
/-- **The grow path**, `.Lra_grow` to `t3_refine`, for `d ≥ 280` bytes of stack. -/
theorem seg_grow (hd : 280 ≤ d) :
    SegGrow d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra := by
  intro os t hpre
  obtain ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hrom, habs, hRP⟩ := hpre
  have hn : n < 2 ^ 30 := by have := hRP.nlt; omega
  have hM : M < 2 ^ 25 := by have := hRP.Mlt; omega
  have hlt : d < 2 ^ 64 := g_owned_lt (bs := Int.toBytes 8 ra.toBitVec.toInt)
    (by rw [← List.length_pos_iff, Int.toBytes_length]; omega) hm
  rw [g_reserve _ d (by omega) hlt] at hm
  unfold StackArgs RefineMem at hm
  -- the stack words of `m` and `n`, naugraph.c's statics and blocks
  refine pr_foc' (C := StackInt (t.regs.rsp.toBitVec + 24) M) (by ecancel) fun h1 => ?_
  clear hm
  obtain ⟨m1, m2, hu, hdj, ⟨vM, hvM, hc⟩, h2⟩ := h1
  have hm : t.dmem =⋆ cell 8 (t.regs.rsp.toBitVec + 24#64) vM.toInt ⋆ _ := ⟨m1, m2, hu, hdj, hc, h2⟩
  clear hc h2 hu hdj
  refine pr_foc' (C := StackInt (t.regs.rsp.toBitVec + 32) n) (by ecancel) fun h1 => ?_
  clear hm
  obtain ⟨m1, m2, hu, hdj, ⟨vn, hvn, hc⟩, h2⟩ := h1
  have hm : t.dmem =⋆ cell 8 (t.regs.rsp.toBitVec + 32#64) vn.toInt ⋆ _ := ⟨m1, m2, hu, hdj, hc, h2⟩
  clear hc h2 hu hdj
  refine pr_foc' (C := NaugraphAt dnSz dn) (by ecancel) fun h1 => ?_
  clear hm
  obtain ⟨m1, m2, hu, hdj, ⟨nb, hd1, hd2, hc⟩, h2⟩ := h1
  have hm : t.dmem =⋆ (naugraphR.At nb ⋆ DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset)) ⋆ _ :=
    ⟨m1, m2, hu, hdj, hc, h2⟩
  clear hc h2 hu hdj
  obtain ⟨Y, hS, hclose⟩ : ∃ Y, (t.dmem =⋆ Slots t.regs.rsp.toBitVec ⋆ (naugraphR.At nb ⋆
      (Owned 32 (t.regs.rsp.toBitVec - 88#64) ⋆ (cell 8 (t.regs.rsp.toBitVec + 24#64) vM.toInt ⋆
      (cell 8 (t.regs.rsp.toBitVec + 32#64) vn.toInt ⋆ (Heap ⋆ (NB3 nb ⋆ Y))))))) ∧
      ∀ nb' : NaugraphF → Int, nb' .dnworkSz = dnSz → nb' .dnwork = dn → ∀ m : Mem 64,
        (m =⋆ Slots t.regs.rsp.toBitVec ⋆ (naugraphR.At nb' ⋆
          (Owned 32 (t.regs.rsp.toBitVec - 88#64) ⋆ (cell 8 (t.regs.rsp.toBitVec + 24#64) vM.toInt ⋆
          (cell 8 (t.regs.rsp.toBitVec + 32#64) vn.toInt ⋆ (Heap ⋆ (NB3 nb' ⋆ Y))))))) →
        (m =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆
          (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
          (RefineMem ctx g gw M pl pp pnc pcnt pact (initSt lab ptn active numcells) dnSz dn ⋆
            Owned 4 pcode ⋆ Heap ⋆ R)))) := by
    refine ⟨_, by unfold NB3; ecancel, fun nb' e1 e2 m hm' => ?_⟩
    unfold NB3 at hm'
    clear hm
    refine pr_foc' (C := cell 8 (t.regs.rsp.toBitVec + 24#64) vM.toInt) (by ecancel) fun h1 => ?_
    clear hm'
    have h1 := pack_si hvM h1
    refine pr_foc' (C := cell 8 (t.regs.rsp.toBitVec + 32#64) vn.toInt) (by ecancel) fun h2 => ?_
    clear h1
    have h2 := pack_si hvn h2
    refine pr_foc' (C := naugraphR.At nb' ⋆ DynBlock 4 (nb' .bucketSz) (nb' .bucket) ⋆
      DynBlock 4 (nb' .workpermSz) (nb' .workperm) ⋆ DynBlock 8 (nb' .worksetSz) (nb' .workset))
      (by ecancel) fun h3 => ?_
    clear h2
    have h3 := pack_ng e1 e2 h3
    rw [g_reserve _ d (by omega) hlt]
    unfold StackArgs RefineMem
    simp only [sep_assoc]
    simp only [sep_emp] at h3
    rw [show t.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 24 from rfl,
      show t.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 32 from rfl] at h3
    exact g_cast h3 (by ac_rfl)
  clear hm
  -- the parameters of the grow path
  obtain ⟨P, hPr, hPM, hPn, hPvM, hPvn⟩ : ∃ P : GP, P.r = t.regs.rsp.toBitVec ∧ P.M = M ∧
      P.n = n ∧ P.vM = vM ∧ P.vn = vn := ⟨⟨_, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hok : P.Ok := ⟨by rw [hPvn, hPn]; exact hvn, by rw [hPvM, hPM]; exact hvM,
    by rw [hPn]; exact hn, by rw [hPM]; exact hM, by rw [hPr]; exact hal⟩
  have hS' : t.dmem =⋆ Slots t.regs.rsp.toBitVec ⋆ GM P nb (NB3 nb ⋆ Y) := by
    unfold GM; rw [hPr, hPvM, hPvn]; exact hS
  clear hS
  have hb : InRom denseImage.romMem Track4.Fn.bitTbl 512 := RomCells.inRom Track4.Fn.dense_bitTbl
  have core : Eventually (Proc.step denseImage)
      (fun σ => σ.exit = none ∧ σ.os = os ∧ σ.m.pc = Int64.ofInt 0x4098c0 ∧
        ∃ nb' : NaugraphF → Int, σ.m.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec ∧
          σ.m.data.regs.rdi = t.regs.rdi ∧ σ.m.data.regs.rsi = t.regs.rsi ∧
          σ.m.data.regs.rdx = t.regs.rdx ∧ σ.m.data.regs.rcx = t.regs.rcx ∧
          σ.m.data.regs.r8 = t.regs.r8 ∧ σ.m.data.regs.r9 = t.regs.r9 ∧
          SavedRegs t σ.m.data ∧ σ.m.data.df = false ∧
          (σ.m.data.dmem =⋆ GM P nb' (NB3 nb' ⋆ (SavedF t.regs.rsp.toBitVec t ⋆ Y))) ∧
          nb' .dnworkSz = dnSz ∧ nb' .dnwork = dn)
      ⟨⟨t, gA 10⟩, os, none⟩ := by
    refine g_run (F := fun A m => m.pc = A 18 ∧
        m.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧ m.data.df = t.df ∧
        SavedRegs t m.data ∧ m.data.rom = t.rom ∧
        (m.data.dmem =⋆ SavedF t.regs.rsp.toBitVec t ⋆ GM P nb (NB3 nb ⋆ Y)))
      (g_push t hS') ?_
    rintro ⟨s1, pc⟩ ⟨hpc, hrsp1, hdf1, hsv1, -, hm1⟩
    obtain rfl : pc = _ := hpc
    have hB1 : GB t P nb (NB3 nb ⋆ (SavedF t.regs.rsp.toBitVec t ⋆ Y)) s1 :=
      ⟨by rw [hrsp1, hPr], hdf1.trans hdf, by rw [← g_inS]; exact hm1, hsv1⟩
    refine g_st1 hok hB1 fun s2 nb2 hB2 hf2 => ?_
    refine g_st2 hok hB2 fun s3 nb3 hB3 hf3 => ?_
    refine g_st3 hok hB3 fun s4 nb4 hB4 hf4 => ?_
    have hm4 := hB4.mem
    rw [← g_inS] at hm4
    refine g_run (F := fun A m => m.pc = A 79 + -3259 ∧
        m.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec ∧
        m.data.regs.rdi = t.regs.rdi ∧ m.data.regs.rsi = t.regs.rsi ∧
        m.data.regs.rdx = t.regs.rdx ∧ m.data.regs.rcx = t.regs.rcx ∧
        m.data.regs.r8 = t.regs.r8 ∧ m.data.regs.r9 = t.regs.r9 ∧ SavedRegs s4 m.data ∧
        m.data.df = s4.df ∧ m.data.dmem = s4.dmem ∧ m.data.rom = s4.rom)
      (g_pop t s4 (by rw [hB4.rsp, hPr]) hm4) ?_
    rintro ⟨u, pc⟩ ⟨hpc, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hsvu, hdfu, hmu, -⟩
    obtain rfl : pc = _ := hpc
    rw [g_t3]
    refine .done _ ⟨rfl, rfl, rfl, nb4, hu1, hu2, hu3, hu4, hu5, hu6, hu7, sv_trans hB4.sv hsvu,
      hdfu.trans hB4.df, by rw [hmu]; exact hB4.mem, ?_, ?_⟩
    · rw [hf4 _ (by decide) (by decide), hf3 _ (by decide) (by decide),
        hf2 _ (by decide) (by decide)]; exact hd1
    · rw [hf4 _ (by decide) (by decide), hf3 _ (by decide) (by decide),
        hf2 _ (by decide) (by decide)]; exact hd2
  rw [← g_grow]
  refine eventually_trans _ _ _ _ (eventually_romInv hb core ⟨hrom, habs⟩) ?_
  rintro ⟨⟨u, pc⟩, os', ex⟩ ⟨⟨e1, e2, e3, nb', hu1, hu2, hu3, hu4, hu5, hu6, hu7, hsvu, hdfu,
    hmu, hd1', hd2'⟩, hrom', habs'⟩
  simp only at e1 e2 e3 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hsvu hdfu hmu hrom' habs'
  subst e1 e2 e3
  have hrsp : u.regs.rsp = t.regs.rsp := UInt64.toBitVec_inj.mp hu1
  refine .done _ ⟨rfl, rfl, rfl, ⟨hrsp, hsvu⟩, ⟨⟨?_, hdfu, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, hrom', ?_, hRP⟩⟩
  · show u.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hu1]; exact hal
  · rw [hu1]
    rw [← g_inS] at hmu
    have hmu' := sep_mono (fun _ h => savedF_slots h) (fun _ h => h) hmu
    unfold GM at hmu'
    rw [hPr, hPvM, hPvn] at hmu'
    exact hclose nb' hd1' hd2' _ hmu'
  · rw [hu2]; exact hrdi
  · rw [hu3]; exact hrsi
  · rw [hu4]; exact hrdx
  · rw [hu5]; exact hrcx
  · rw [hu6]; exact hr8
  · rw [hu7]; exact hr9
  · exact habs'

end


/-- **`t3_refa`'s contract** at `0x40a440` (`d ≥ 280` bytes of stack), from `t3_refine`'s at
`0x4098c0`: the entry block (`dense_entry`), then `t3_refine` directly or after the grow path
(`seg_grow`). -/
theorem dense_t3_refa_spec (d : Nat) (hd : 280 ≤ d) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n)
    (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
    (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (h3 : RefineContract (Int64.ofInt 0x4098c0) d ctx g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra) :
    RefineContract (Int64.ofInt 0x40a440) d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra :=
  dense_t3_refa_spec_of d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz
    dn R ra (seg_grow d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn
      R ra hd) h3

end Track3.Refa
