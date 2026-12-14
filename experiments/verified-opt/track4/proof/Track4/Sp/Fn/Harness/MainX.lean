import Track4.Sp.Fn.Harness.MainU
import Track4.Sp.Fn.Harness.MainW
import Track4.Sp.Fn.Harness.MainR
import Track4.Sp.Fn.Harness.MainY

/-!
# The sparse `main` (chunk 0): from `sparsenauty`'s return to `main`'s return, with `MainPost`

* `f328`, `ret_reserveS`, `struct80`, `sgAt_owned`, `stats_owned`, `frame_doneS`: the frame
  given back as `Owned 8 ⋆ Reserve (mainStackS n)` at `main`'s entry `rsp = sp + 376`.
* `rows_hyps`: the bounds the rows loop needs, from `CanonRowsI`.
* `fin159`: `out_lo`, `out_rows`, `out_tail`, `out_allS` and `main`'s postcondition;
  `fin_all`: `FinAll`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Sp.Fn.Harness.Entry
open Track4.Fn.Harness.MainDefs (i32 i64)
open Track4.SparseDispatch (SgLoc SgAt CanonSgAt CanonRowsI baseRows SgBounds)
open Track4.Sp.Search (emWords ctxOf)
open NautyVerified.Statement (expectedSparse)

/-- `main`'s 328-byte frame, as the pieces given back at the end. -/
theorem f328 (sp : BitVec 64) :
    Owned 328 sp = Owned 8 sp ⋆ (Owned 8 (sp + 8) ⋆ (Owned 8 (sp + 16) ⋆ (Owned 4 (sp + 24) ⋆ (Owned 4 (sp + 28) ⋆ (Owned 8 (sp + 32) ⋆ (Owned 8 (sp + 40) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 80 (sp + 64) ⋆ (Owned 8 (sp + 144) ⋆ (Owned 8 (sp + 152) ⋆ (Owned 4 (sp + 144 + 16) ⋆ (Owned 4 (sp + 144 + 20) ⋆ (Owned 8 (sp + 168) ⋆ (Owned 8 (sp + 176) ⋆ (Owned 8 (sp + 144 + 40) ⋆ (Owned 32 (sp + 144 + 48) ⋆ (Owned 88 (sp + 224) ⋆ Owned 16 (sp + 312))))))))))))))))))) := by
  have h19 : Owned 328 sp = Owned 312 sp ⋆ Owned 16 (sp + 312) :=
    owned_split_at sp (sp + 312) 312 16 (by bv_omega) (by omega)
  have h18 : Owned 312 sp = Owned 224 sp ⋆ Owned 88 (sp + 224) :=
    owned_split_at sp (sp + 224) 224 88 (by bv_omega) (by omega)
  have h17 : Owned 224 sp = Owned 192 sp ⋆ Owned 32 (sp + 144 + 48) :=
    owned_split_at sp (sp + 144 + 48) 192 32 (by bv_omega) (by omega)
  have h16 : Owned 192 sp = Owned 184 sp ⋆ Owned 8 (sp + 144 + 40) :=
    owned_split_at sp (sp + 144 + 40) 184 8 (by bv_omega) (by omega)
  have h15 : Owned 184 sp = Owned 176 sp ⋆ Owned 8 (sp + 176) :=
    owned_split_at sp (sp + 176) 176 8 (by bv_omega) (by omega)
  have h14 : Owned 176 sp = Owned 168 sp ⋆ Owned 8 (sp + 168) :=
    owned_split_at sp (sp + 168) 168 8 (by bv_omega) (by omega)
  have h13 : Owned 168 sp = Owned 164 sp ⋆ Owned 4 (sp + 144 + 20) :=
    owned_split_at sp (sp + 144 + 20) 164 4 (by bv_omega) (by omega)
  have h12 : Owned 164 sp = Owned 160 sp ⋆ Owned 4 (sp + 144 + 16) :=
    owned_split_at sp (sp + 144 + 16) 160 4 (by bv_omega) (by omega)
  have h11 : Owned 160 sp = Owned 152 sp ⋆ Owned 8 (sp + 152) :=
    owned_split_at sp (sp + 152) 152 8 (by bv_omega) (by omega)
  have h10 : Owned 152 sp = Owned 144 sp ⋆ Owned 8 (sp + 144) :=
    owned_split_at sp (sp + 144) 144 8 (by bv_omega) (by omega)
  have h9 : Owned 144 sp = Owned 64 sp ⋆ Owned 80 (sp + 64) :=
    owned_split_at sp (sp + 64) 64 80 (by bv_omega) (by omega)
  have h8 : Owned 64 sp = Owned 56 sp ⋆ Owned 8 (sp + 56) :=
    owned_split_at sp (sp + 56) 56 8 (by bv_omega) (by omega)
  have h7 : Owned 56 sp = Owned 48 sp ⋆ Owned 8 (sp + 48) :=
    owned_split_at sp (sp + 48) 48 8 (by bv_omega) (by omega)
  have h6 : Owned 48 sp = Owned 40 sp ⋆ Owned 8 (sp + 40) :=
    owned_split_at sp (sp + 40) 40 8 (by bv_omega) (by omega)
  have h5 : Owned 40 sp = Owned 32 sp ⋆ Owned 8 (sp + 32) :=
    owned_split_at sp (sp + 32) 32 8 (by bv_omega) (by omega)
  have h4 : Owned 32 sp = Owned 28 sp ⋆ Owned 4 (sp + 28) :=
    owned_split_at sp (sp + 28) 28 4 (by bv_omega) (by omega)
  have h3 : Owned 28 sp = Owned 24 sp ⋆ Owned 4 (sp + 24) :=
    owned_split_at sp (sp + 24) 24 4 (by bv_omega) (by omega)
  have h2 : Owned 24 sp = Owned 16 sp ⋆ Owned 8 (sp + 16) :=
    owned_split_at sp (sp + 16) 16 8 (by bv_omega) (by omega)
  have h1 : Owned 16 sp = Owned 8 sp ⋆ Owned 8 (sp + 8) :=
    owned_split_at sp (sp + 8) 8 8 (by bv_omega) (by omega)
  rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  simp only [sep_assoc]

theorem res40S (sp : BitVec 64) (n : Nat) (hn : n ≤ 65536) :
    Reserve (sparsenautyStack n) (sp - 24) =
      Owned 40 (sp - 64) ⋆ Reserve (sparsenautyStack n - 40) (sp - 64) := by
  have hL := mainStackS_lt hn
  rw [reserve_cut (sparsenautyStack n) 40 (sp - 24) (by simp only [sparsenautyStack]; omega)
    (by simp only [mainStackS] at hL; omega)]
  have e : sp - 24 - BitVec.ofNat 64 40 = sp - 64 := by bv_omega
  rw [e]
  congr 1
  rw [Reserve, e]

/-- `main`'s stack at entry (`rsp₀ = sp + 376`), as the pieces given back at the end. -/
theorem ret_reserveS (sp : BitVec 64) (n : Nat) (hn : n ≤ 65536) :
    Reserve (mainStackS n) (sp + 376) = Owned 8 (sp + 376 - 8) ⋆ (Owned 8 (sp + 376 - 16) ⋆ (Owned 8 (sp + 376 - 24) ⋆ (Owned 8 (sp + 376 - 32) ⋆ (Owned 8 (sp + 376 - 40) ⋆ (Owned 8 (sp + 376 - 48) ⋆ (Owned 8 (sp - 8) ⋆ (Owned 8 sp ⋆ (Owned 8 (sp + 8) ⋆ (Owned 8 (sp + 16) ⋆ (Owned 4 (sp + 24) ⋆ (Owned 4 (sp + 28) ⋆ (Owned 8 (sp + 32) ⋆ (Owned 8 (sp + 40) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 80 (sp + 64) ⋆ (Owned 8 (sp + 144) ⋆ (Owned 8 (sp + 152) ⋆ (Owned 4 (sp + 144 + 16) ⋆ (Owned 4 (sp + 144 + 20) ⋆ (Owned 8 (sp + 168) ⋆ (Owned 8 (sp + 176) ⋆ (Owned 8 (sp + 144 + 40) ⋆ (Owned 32 (sp + 144 + 48) ⋆ (Owned 88 (sp + 224) ⋆ (Owned 16 (sp + 312) ⋆ ((Owned 16 (sp - 64) ⋆ Owned 40 (sp - 48)) ⋆ Reserve (sparsenautyStack n - 40) (sp - 64)))))))))))))))))))))))))))) := by
  have hl : Reserve (mainStackS n - 384) (sp - 8) = Owned 8 (sp - 24) ⋆ (Owned 8 (sp - 16) ⋆
      Reserve (sparsenautyStack n) (sp - 24)) := low_sn n sp hn
  rw [main_stack_split (sp + 376) n hn, show sp + 376 - 384 = sp - 8 by bv_omega,
    show sp + 376 - 376 = sp by bv_omega, f328, hl, res40S sp n hn, ← own_lo]
  ac_rfl

/-- A `sparsegraph` struct's 80 bytes. -/
theorem struct80 (c : BitVec 64) {a b d e f g : Int} {P : Mem 64 → Prop}
    (hP : ∀ m, P m → Owned 32 (c + 48) m) {m : Mem 64}
    (h : (cell 8 c a ⋆ cell 8 (c + 8) b ⋆ cell 4 (c + 16) d ⋆ Owned 4 (c + 20) ⋆
      cell 8 (c + 24) e ⋆ cell 8 (c + 32) f ⋆ cell 8 (c + 40) g ⋆ P) m) : Owned 80 c m := by
  have e1 : Owned 80 c = Owned 48 c ⋆ Owned 32 (c + 48) := owned_split_at c _ 48 32 rfl (by omega)
  have e2 : Owned 48 c = Owned 40 c ⋆ Owned 8 (c + 40) := owned_split_at c _ 40 8 rfl (by omega)
  have e3 : Owned 40 c = Owned 32 c ⋆ Owned 8 (c + 32) := owned_split_at c _ 32 8 rfl (by omega)
  have e4 : Owned 32 c = Owned 24 c ⋆ Owned 8 (c + 24) := owned_split_at c _ 24 8 rfl (by omega)
  have e5 : Owned 24 c = Owned 20 c ⋆ Owned 4 (c + 20) := owned_split_at c _ 20 4 rfl (by omega)
  have e6 : Owned 20 c = Owned 16 c ⋆ Owned 4 (c + 16) := owned_split_at c _ 16 4 rfl (by omega)
  have e7 : Owned 16 c = Owned 8 c ⋆ Owned 8 (c + 8) := owned_split_at c _ 8 8 rfl (by omega)
  rw [e1, e2, e3, e4, e5, e6, e7]
  refine sep_mono (fun _ h => ?_) (hP) h
  refine sep_mono (fun _ h => ?_) (fun _ h => owned_of_cell h) h
  refine sep_mono (fun _ h => ?_) (fun _ h => owned_of_cell h) h
  refine sep_mono (fun _ h => ?_) (fun _ h => owned_of_cell h) h
  refine sep_mono (fun _ h => ?_) (fun _ h => h) h
  refine sep_mono (fun _ h => ?_) (fun _ h => owned_of_cell h) h
  exact sep_mono (fun _ h => owned_of_cell h) (fun _ h => owned_of_cell h) h

theorem sgAt_owned {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) {m : Mem 64}
    (h : SgAt sg L G m) : (Owned 80 sg ⋆ Junk) m := by
  obtain ⟨-, h⟩ := h
  have h' := sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h =>
    struct80 sg (fun _ h => h) h) (fun _ _ => (trivial : Junk _)) h)
    (fun _ _ => (trivial : Junk _)) h) (fun _ _ => (trivial : Junk _)) h
  simp only [sep_assoc] at h'
  exact sep_mono (fun _ h => h) (fun _ _ => trivial) h'

theorem statsR_tiles (sb : BitVec 64) : (statsR sb).tiles (statsR sb).all sb = true := by
  simp only [Region.tiles, statsR, StatsF.all, StatsF.width, StatsF.off, Bool.and_eq_true,
    beq_iff_eq, BitVec.add_assoc]
  simp

theorem stats_owned {sb : BitVec 64} {b : StatsF → Int} {m : Mem 64} (h : (statsR sb).At b m) :
    Owned 88 sb m := by
  unfold Region.At at h
  rw [region_cells_bytes _ b _ sb (statsR_tiles sb) (by rw [← Region.size, statsR_size]; omega)] at h
  exact ⟨_, by rw [flatMap_toBytes_length, ← Region.size, statsR_size], h⟩

theorem ret_owned {ra : Int64} {a : BitVec 64} {m : Mem 64} (h : RetCell ra a m) : Owned 8 a m :=
  ⟨_, Int.toBytes_length 8 _, h⟩

theorem sep_exL' {α : Sort _} (P : α → Mem 64 → Prop) (R : Mem 64 → Prop) :
    ((fun m => ∃ x, P x m) ⋆ R) = fun m => ∃ x, (P x ⋆ R) m := by
  funext m; apply propext; exact Track4.Sp.NautyState.sep_ex

theorem sep_exR' {α : Sort _} (P : α → Mem 64 → Prop) (R : Mem 64 → Prop) :
    (R ⋆ (fun m => ∃ x, P x m)) = fun m => ∃ x, (R ⋆ P x) m := by
  funext m; apply propext; rw [sep_comm, Track4.Sp.NautyState.sep_ex]
  exact exists_congr fun x => by rw [sep_comm]

theorem sep_pureL' (p : Prop) (P R : Mem 64 → Prop) :
    ((fun m => p ∧ P m) ⋆ R) = fun m => p ∧ (P ⋆ R) m := by
  funext m; apply propext; exact Track4.Sp.NautyState.sep_pure

theorem sep_pureR' (p : Prop) (P R : Mem 64 → Prop) :
    (R ⋆ (fun m => p ∧ P m)) = fun m => p ∧ (R ⋆ P) m := by
  funext m; apply propext; rw [sep_comm, Track4.Sp.NautyState.sep_pure, sep_comm]

theorem offs_monoX {n : Nat} {R : Hex.GraphIso.Nauty.Sparse.Rows n} {sr : Nat}
    {vv dv ev : Nat → Int} (h : CanonRowsI R sr vv dv ev) {a : Nat} :
    ∀ {b : Nat}, a ≤ b → b ≤ sr → R.offsets[a]! ≤ R.offsets[b]!
  | 0, hab, _ => by rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
  | b + 1, hab, hb => by
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · exact Nat.le_trans (offs_monoX h (by omega) (by omega)) (h.mono b (by omega))
    · rw [show a = b + 1 by omega]; exact Nat.le_refl _

/-- The bounds the rows loop needs, from the canonical store's `CanonRowsI`. -/
theorem rows_hyps {n : Nat} {R : Hex.GraphIso.Nauty.Sparse.Rows n} {vv dv ev : Nat → Int}
    (h : CanonRowsI R n vv dv ev) (hn : 0 < n) :
    (∀ i < n, 0 ≤ dv i ∧ dv i ≤ n) ∧
      (∀ i < n, 0 ≤ vv i ∧ (vv i).toNat + (dv i).toNat ≤ R.neighbors.size) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [h.d i hi]; have := h.deg i hi; omega
  · rw [h.v i hi, h.d i hi]
    have hm := h.mono i hi
    have hb := h.base_le
    have hle := offs_monoX h (a := i + 1) (b := n) (by omega) (Nat.le_refl n)
    have hbr : baseRows R n = R.offsets[n]! := by simp [baseRows, Nat.pos_iff_ne_zero.mp hn]
    simp only [Hex.GraphIso.Nauty.Sparse.Rows.degree]
    omega

theorem saved_owned {r : BitVec 64} {t : MachineData} {m : Mem 64} (h : Saved r t m) :
    (Owned 8 (r - 8) ⋆ (Owned 8 (r - 16) ⋆ (Owned 8 (r - 24) ⋆ (Owned 8 (r - 32) ⋆
      (Owned 8 (r - 40) ⋆ Owned 8 (r - 48)))))) m := by
  unfold Saved at h
  exact sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h)
    (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h)
    (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => owned_of_cell h) h) h) h) h) h

section Fin
attribute [local instance] chunk000_layout

/-- The rows loop's contract (`out_rows`, idx 184..213), as `fin159x` uses it. -/
def RowsSpec : Prop :=
  ∀ {P : Proc → Prop} (sp : BitVec 64) (n nde : Nat) (L' : SgLoc) (vv dv ev : Nat → Int)
    (O : List UInt8) (X : Mem 64 → Prop) (os : OS) (s : MachineData),
    sp.toNat % 16 = 0 → 0 < n → n < 2 ^ 30 → 4 * nde ≤ 2 ^ 40 →
    (∀ i < n, 0 ≤ dv i ∧ dv i ≤ n) → (∀ i < n, 0 ≤ vv i ∧ (vv i).toNat + (dv i).toNat ≤ nde) →
    L'.v.toNat + 8 * n ≤ 2 ^ 47 → L'.d.toNat + 4 * n ≤ 2 ^ 47 → L'.e.toNat + 4 * nde ≤ 2 ^ 47 →
    s.regs.rsp.toBitVec = sp → s.df = false → TT s →
    (s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os.out O ⋆
      (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (Track4.NautyState.ptr L'.v) ⋆
      (cell 8 (sp + 168) (Track4.NautyState.ptr L'.d) ⋆ (cell 8 (sp + 176) (Track4.NautyState.ptr L'.e) ⋆
      (CellsAt 8 L'.v vv n ⋆ (CellsAt 4 L'.d dv n ⋆ (CellsAt 4 L'.e ev nde ⋆ X)))))))))) →
    (∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp → s'.df = false →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆
        (OutState os'.out (O ++ decimalLines (4 :: (List.range n).flatMap (rowOutS vv dv ev))) ⋆
        (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (Track4.NautyState.ptr L'.v) ⋆
        (cell 8 (sp + 168) (Track4.NautyState.ptr L'.d) ⋆ (cell 8 (sp + 176) (Track4.NautyState.ptr L'.e) ⋆
        (CellsAt 8 L'.v vv n ⋆ (CellsAt 4 L'.d dv n ⋆ (CellsAt 4 L'.e ev nde ⋆ X)))))))))) → TT s' →
      Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 214⟩, os', none⟩) →
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 184⟩, os, none⟩


set_option maxHeartbeats 40000000 in
/-- From `sparsenauty`'s return (`addrOf 159`) to `main`'s return, given the rows loop. -/
theorem fin159x (hrows : RowsSpec) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn0 : 0 < n)
    (hmax : n ≤ NautyVerified.Statement.maxN)
    (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (t0 : MachineData)
    (ht0 : t0.regs.rsp.toBitVec = sp + 376) (ra : Int64) (L : SgLoc) (p2 p4 : Nat)
    (hp2 : p2 + 4 * n ≤ 2 ^ 47) (hp4 : p4 + 4 * n ≤ 2 ^ 47)
    (Rj : Mem 64 → Prop) (os0 os : OS) (s : MachineData)
    (hsp : s.regs.rsp.toBitVec = sp - 16) (hdf : s.df = false)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2) (htt : TT s)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 16) ⋆ (Owned 8 (sp - 24) ⋆
      (Reserve (sparsenautyStack n) (sp - 24) ⋆ (cell 8 (sp + 32) (p4 : Int) ⋆
      (OptsAt (ptr dummyfileA) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
      SnOut G (sp + 64) L (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (sp + 224) (sp + 144) os.out []
        (Heap ⋆ (Junk ⋆ FWS n sp t0 ra Rj)))))))))) :
    Eventually (Proc.step sparseImage)
      (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧ MainPost G ra os0 t0 σ.os σ.m.data)
      ⟨⟨s, chunk000.toExecutable.addrOf 159⟩, os, none⟩ := by
  have hn : n ≤ 65536 := hmax
  unfold SnOut StatsAt CanonSgAt at hm
  simp only [sep_exL', sep_exR', sep_pureL', sep_pureR'] at hm
  obtain ⟨fr, cl, nd0, nv, lens, vv, dv, ev, hR, -, hB, hm⟩ := hm
  have hrh := rows_hyps hR hn0
  rw [show sp + 144 + 8 = sp + 152 by bv_omega, show sp + 144 + 24 = sp + 168 by bv_omega,
    show sp + 144 + 32 = sp + 176 by bv_omega, res40S sp n hn] at hm
  unfold FWS at hm
  generalize hND : (Hex.GraphIso.Nauty.Sparse.updatecan (.ofGraph G.graph)
    (rootRes G).2.canong.toRows (rootRes G).2.canonlab (rootRes G).2.samerows).neighbors.size = nde
    at hm hrh hB
  generalize hvl : arrInt (rootRes G).snd.canonlab = vl at hm
  generalize hvo : arrInt (rootRes G).snd.orbits = vo at hm
  generalize hbS : statsOf (rootRes G).snd false fr = bS at hm
  generalize hO0 : [] ++ decimalLines (emWords (ctxOf G) true 1 (rootCells G) (rootSt G)) = O0 at hm
  generalize hOP : OptsAt (ptr dummyfileA) = OP at hm
  have hm1 : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 16) ⋆ (Owned 8 (sp - 24) ⋆
      (Owned 40 (sp - 64) ⋆ (OutState os.out O0 ⋆ LoFr sp n p2 p4 vl vo (Reserve (sparsenautyStack n - 40) (sp - 64) ⋆ (OP ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (SgAt (sp + 64) L G.graph ⋆ (cell 8 (sp + 144) nd0 ⋆ (cell 8 (sp + 152) (Track4.NautyState.ptr cl.v) ⋆ (cell 4 (sp + 144 + 16) nv ⋆ (Owned 4 (sp + 144 + 20) ⋆ (cell 8 (sp + 168) (Track4.NautyState.ptr cl.d) ⋆ (cell 8 (sp + 176) (Track4.NautyState.ptr cl.e) ⋆ (cell 8 (sp + 144 + 40) 0 ⋆ (CellsAt 8 (sp + 144 + 48) lens 4 ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆ (CellsAt 4 cl.e ev nde ⋆ ((statsR (sp + 224)).At bS ⋆ (Heap ⋆ (Junk ⋆ (Owned 8 sp ⋆ (Owned 8 (sp + 16) ⋆ (Owned 4 (sp + 24) ⋆ (Owned 4 (sp + 28) ⋆ (Owned 8 (sp + 40) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 16 (sp + 312) ⋆ (Saved (sp + 376) t0 ⋆ (RetCell ra (sp + 376) ⋆ (Rj)))))))))))))))))))))))))))))))))) := by
    unfold LoFr; exact sep_eqv (by ac_rfl) hm
  clear hm
  refine out_lo sp hal n p2 p4 vl vo O0 _ os s hn0 (by omega) (by omega) hsp hdf htt hbx hm1 ?_
  intro os1 s1 hsp1 hdf1 hm2 htt1
  unfold LoFr at hm2
  have hm3 : s1.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os1.out (O0 ++ decimalLines (loOut n vl vo)) ⋆ (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (Track4.NautyState.ptr cl.v) ⋆ (cell 8 (sp + 168) (Track4.NautyState.ptr cl.d) ⋆ (cell 8 (sp + 176) (Track4.NautyState.ptr cl.e) ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆ (CellsAt 4 cl.e ev nde ⋆ ((Owned 16 (sp - 64) ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) vl n ⋆ (CellsAt 4 (BitVec.ofNat 64 p4) vo n ⋆ (cell 8 (sp + 32) (p4 : Int) ⋆ (Reserve (sparsenautyStack n - 40) (sp - 64) ⋆ (OP ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (SgAt (sp + 64) L G.graph ⋆ (cell 8 (sp + 144) nd0 ⋆ (cell 4 (sp + 144 + 16) nv ⋆ (Owned 4 (sp + 144 + 20) ⋆ (cell 8 (sp + 144 + 40) 0 ⋆ (CellsAt 8 (sp + 144 + 48) lens 4 ⋆ ((statsR (sp + 224)).At bS ⋆ (Heap ⋆ (Junk ⋆ (Owned 8 sp ⋆ (Owned 8 (sp + 16) ⋆ (Owned 4 (sp + 24) ⋆ (Owned 4 (sp + 28) ⋆ (Owned 8 (sp + 40) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 16 (sp + 312) ⋆ (Saved (sp + 376) t0 ⋆ (RetCell ra (sp + 376) ⋆ (Rj)))))))))))))))))))))))))))))))))))))) := sep_eqv (by ac_rfl) hm2
  clear hm2
  refine hrows sp n nde cl vv dv ev _ _ os1 s1 hal hn0 (by have := hB.nlt; omega) hB.ndeLt hrh.1 hrh.2
    hB.vLt hB.dLt hB.eLt hsp1 hdf1 htt1 hm3 ?_
  intro os2 s2 hsp2 hdf2 hm4 htt2
  generalize hO2 : O0 ++ decimalLines (loOut n vl vo) ++
    decimalLines (4 :: (List.range n).flatMap (rowOutS vv dv ev)) = O2 at hm4
  have hm5 : s2.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (OutState os2.out O2 ⋆ ((statsR (sp + 224)).At bS ⋆ (Saved (sp + 376) t0 ⋆ (RetCell ra (sp + 376) ⋆ ((cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (cell 8 (sp + 152) (Track4.NautyState.ptr cl.v) ⋆ (cell 8 (sp + 168) (Track4.NautyState.ptr cl.d) ⋆ (cell 8 (sp + 176) (Track4.NautyState.ptr cl.e) ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆ (CellsAt 4 cl.e ev nde ⋆ (Owned 16 (sp - 64) ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) vl n ⋆ (CellsAt 4 (BitVec.ofNat 64 p4) vo n ⋆ (cell 8 (sp + 32) (p4 : Int) ⋆ (Reserve (sparsenautyStack n - 40) (sp - 64) ⋆ (OP ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (SgAt (sp + 64) L G.graph ⋆ (cell 8 (sp + 144) nd0 ⋆ (cell 4 (sp + 144 + 16) nv ⋆ (Owned 4 (sp + 144 + 20) ⋆ (cell 8 (sp + 144 + 40) 0 ⋆ (CellsAt 8 (sp + 144 + 48) lens 4 ⋆ (Heap ⋆ (Junk ⋆ (Owned 8 sp ⋆ (Owned 8 (sp + 16) ⋆ (Owned 4 (sp + 24) ⋆ (Owned 4 (sp + 28) ⋆ (Owned 8 (sp + 40) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 16 (sp + 312) ⋆ (Rj)))))))))))))))))))))))))))))))))))))) := sep_eqv (by ac_rfl) hm4
  clear hm4
  refine out_tail sp hal t0 ra bS O2 _ os2 s2 hsp2 hdf2 htt2 hm5 ?_
  intro os3 s3 hsp3 hdf3 hsav hrax hm6
  have hout : O2 ++ decimalLines (5 :: statOutS bS) = decimalLines (expectedSparse G) := by
    subst hO2 hO0 hvl hvo hbS
    rw [← out_allS G hn0 hmax vv dv ev fr hR]
    simp only [midOutS, loOut, decimalLines, List.flatMap_append, List.append_assoc]
  rw [hout] at hm6
  generalize hOS3 : OutState os3.out (decimalLines (expectedSparse G)) = OS3 at hm6
  have h7 : s3.dmem =⋆ RetCell ra (sp + 376) ⋆ (Saved (sp + 376) t0 ⋆ (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (Owned 16 (sp - 64) ⋆ (Reserve (sparsenautyStack n - 40) (sp - 64) ⋆ (Owned 8 sp ⋆ (cell 8 (sp + 8) ((4 * n : Nat) : Int) ⋆ (Owned 8 (sp + 16) ⋆ (Owned 4 (sp + 24) ⋆ (Owned 4 (sp + 28) ⋆ (cell 8 (sp + 32) (p4 : Int) ⋆ (Owned 8 (sp + 40) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (SgAt (sp + 64) L G.graph ⋆ (cell 8 (sp + 144) nd0 ⋆ (cell 8 (sp + 152) (Track4.NautyState.ptr cl.v) ⋆ (cell 4 (sp + 144 + 16) nv ⋆ (Owned 4 (sp + 144 + 20) ⋆ (cell 8 (sp + 168) (Track4.NautyState.ptr cl.d) ⋆ (cell 8 (sp + 176) (Track4.NautyState.ptr cl.e) ⋆ (cell 8 (sp + 144 + 40) 0 ⋆ (CellsAt 8 (sp + 144 + 48) lens 4 ⋆ ((statsR (sp + 224)).At bS ⋆ (Owned 16 (sp + 312) ⋆ (OS3 ⋆ (OP ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) vl n ⋆ (CellsAt 4 (BitVec.ofNat 64 p4) vo n ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆ (CellsAt 4 cl.e ev nde ⋆ (Heap ⋆ (Junk ⋆ (Rj))))))))))))))))))))))))))))))))))))) := sep_eqv (by ac_rfl) hm6
  clear hm6
  have h8 : s3.dmem =⋆ Owned 8 (sp + 376) ⋆ ((Owned 8 (sp + 376 - 8) ⋆ (Owned 8 (sp + 376 - 16) ⋆ (Owned 8 (sp + 376 - 24) ⋆ (Owned 8 (sp + 376 - 32) ⋆ (Owned 8 (sp + 376 - 40) ⋆ Owned 8 (sp + 376 - 48)))))) ⋆ (Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (Owned 16 (sp - 64) ⋆ (Reserve (sparsenautyStack n - 40) (sp - 64) ⋆ (Owned 8 sp ⋆ (Owned 8 (sp + 8) ⋆ (Owned 8 (sp + 16) ⋆ (Owned 4 (sp + 24) ⋆ (Owned 4 (sp + 28) ⋆ (Owned 8 (sp + 32) ⋆ (Owned 8 (sp + 40) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ ((Owned 80 (sp + 64) ⋆ Junk) ⋆ (Owned 8 (sp + 144) ⋆ (Owned 8 (sp + 152) ⋆ (Owned 4 (sp + 144 + 16) ⋆ (Owned 4 (sp + 144 + 20) ⋆ (Owned 8 (sp + 168) ⋆ (Owned 8 (sp + 176) ⋆ (Owned 8 (sp + 144 + 40) ⋆ (Owned 32 (sp + 144 + 48) ⋆ (Owned 88 (sp + 224) ⋆ (Owned 16 (sp + 312) ⋆ (OS3 ⋆ (Junk))))))))))))))))))))))))))) := sep_mono (fun _ h => ret_owned h) (fun _ h => sep_mono (fun _ h => saved_owned h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => sgAt_owned _ _ _ h) (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => (CellsAt.owned 8 _ lens 4 _ (by decide) h : Owned 32 _ _)) (fun _ h => sep_mono (fun _ h => stats_owned h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ _ => (trivial : Junk _)) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h7
  have h9 : s3.dmem =⋆ Owned 8 (sp + 376) ⋆ (Reserve (mainStackS n) (sp + 376) ⋆ (OS3 ⋆ (Junk ⋆ Junk))) := by
    rw [ret_reserveS sp n hn]; exact sep_eqv (by ac_rfl) h8
  clear h7 h8
  subst hOS3
  refine .done _ ⟨rfl, rfl, ⟨?_, hdf3, hsav, ?_⟩, hrax⟩
  · show s3.regs.rsp.toBitVec = t0.regs.rsp.toBitVec + 8
    rw [hsp3, ht0]; bv_omega
  · show s3.dmem =⋆ Owned 8 t0.regs.rsp.toBitVec ⋆ (Reserve (mainStackS n) t0.regs.rsp.toBitVec ⋆
      (OutState os3.out (decimalLines (expectedSparse G)) ⋆ Junk))
    rw [ht0]
    exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono (fun _ h => h) (fun _ _ => trivial) h) h) h9

/-- `out_rows` as `RowsSpec`. -/
theorem rows_spec : RowsSpec :=
  fun sp _ _ L' vv dv ev O X os s hal hn0 hn hnde hd hv hLv hLd hLe hsp hdf htt hm hk =>
    out_rows sp hal L' vv dv ev hn0 hn hnde hd hv hLv hLd hLe O X os s hsp hdf htt hm
      (fun os' s' h1 h2 h3 h4 => hk os' s' h1 h2 h4 h3)

/-- **From `sparsenauty`'s return (`addrOf 159`) to `main`'s return**, with `main`'s
postcondition. -/
theorem fin159 {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn0 : 0 < n)
    (hmax : n ≤ NautyVerified.Statement.maxN)
    (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (t0 : MachineData)
    (ht0 : t0.regs.rsp.toBitVec = sp + 376) (ra : Int64) (L : SgLoc) (p2 p4 : Nat)
    (hp2 : p2 + 4 * n ≤ 2 ^ 47) (hp4 : p4 + 4 * n ≤ 2 ^ 47)
    (Rj : Mem 64 → Prop) (os0 os : OS) (s : MachineData)
    (hsp : s.regs.rsp.toBitVec = sp - 16) (hdf : s.df = false)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2) (htt : TT s)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 16) ⋆ (Owned 8 (sp - 24) ⋆
      (Reserve (sparsenautyStack n) (sp - 24) ⋆ (cell 8 (sp + 32) (p4 : Int) ⋆
      (OptsAt (ptr dummyfileA) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
      SnOut G (sp + 64) L (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (sp + 224) (sp + 144) os.out []
        (Heap ⋆ (Junk ⋆ FWS n sp t0 ra Rj)))))))))) :
    Eventually (Proc.step sparseImage)
      (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧ MainPost G ra os0 t0 σ.os σ.m.data)
      ⟨⟨s, chunk000.toExecutable.addrOf 159⟩, os, none⟩ :=
  fin159x rows_spec G hn0 hmax sp hal t0 ht0 ra L p2 p4 hp2 hp4 Rj os0 os s hsp hdf hbx htt hm

/-- `fin159` for every graph and placement: `MainY`'s `FinAll`. -/
theorem fin_all : FinAll :=
  fun G sp t0 ra p2 p4 os0 hn0 hmax hal ht0 hp2 hp4 L Rj os s hsp hdf hbx htt hm =>
    fin159 G hn0 hmax sp hal t0 ht0 ra L p2 p4 hp2 hp4 Rj os0 os s hsp hdf hbx htt hm

end Fin
end Track4.Sp.Fn.Harness.Main
