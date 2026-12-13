import Track4.Sp.Fn.DistvalsStmt
import Track4.Sp.Fn.Distvals.Loop

/-!
# `distvals`: the contract (proof)

`sparse_distvals_spec`: `distvals` (`0x40a870`, `chunk059`) meets `DistvalsC`. The prologue
(`pro1_spec`, `pro2_spec`, `pro3_spec`, `Distvals/Entry.lean`), the fill (`fill_spec`,
`Distvals/Fill.lean`), the search loop (`bfs71`, `bfs106`, `Distvals/Loop.lean` over the segments
of `Distvals/Bfs.lean`) and the exit (`exit_spec`). Nothing is called: the `DYNALLOC1`
reallocation (indices 18-27, 115-120, 141-143) is not reached since `n ≤ work4_sz` (`pro2_spec`),
nor the `n ≤ 0` exit (index 121, `pro3_spec`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

theorem body_dx {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {pd : BitVec 64}
    {D : Nat → Int} {dcap : Nat} {qSz q : Int} {R : Mem 64 → Prop} {m : Mem 64} {r : BitVec 64}
    {vs : Nat → Int} {ra : Int64}
    (h : m =⋆ BodyMem r vs ra (DistvalsMem G sg L pd D dcap qSz q R)) :
    SgBounds sg L n G.neighbors.size ∧ 0 ≤ qSz ∧ (qSz.toNat = 0 ∨ (0 ≤ q ∧ q + 4 * qSz.toNat ≤ 2 ^ 47)) ∧
      ∃ Qm, m =⋆ BodyMem r vs ra (DX G sg L pd D dcap qSz q Qm R) := by
  unfold BodyMem Fr at h ⊢
  obtain ⟨m1, m2, hu, hd, h1, m3, m4, hu', hd', h3, m5, m6, hu'', hd'', h5, h6⟩ := h
  obtain ⟨hb, hq0, hqb, Qm, hX⟩ := dx_of_mem h6
  exact ⟨hb, hq0, hqb, Qm, m1, m2, hu, hd, h1, m3, m4, hu', hd', h3, m5, m6, hu'', hd'', h5, hX⟩

theorem body_back {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {pd : BitVec 64}
    {D : Nat → Int} {dcap : Nat} {qSz q : Int} {Qm : Nat → Int} {R : Mem 64 → Prop} {m : Mem 64}
    {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    (hb : SgBounds sg L n G.neighbors.size) (hq0 : 0 ≤ qSz)
    (hqb : qSz.toNat = 0 ∨ (0 ≤ q ∧ q + 4 * qSz.toNat ≤ 2 ^ 47))
    (h : m =⋆ BodyMem r vs ra (DX G sg L pd D dcap qSz q Qm R)) :
    m =⋆ BodyMem r vs ra (DistvalsMem G sg L pd D dcap qSz q R) := by
  unfold BodyMem Fr at h ⊢
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => mem_of_dx hb hq0 hqb h) h) h) h

set_option maxRecDepth 100000 in
theorem entry_eq : Int64.ofInt distvalsA = sparseProg.toExecutable.addrOf 10837 := by
  rw [← chunk059_addrOf 0 (by omega), Kraken.Executable.addrOf_zero]
  show _ = chunk059_WF.start
  rw [chunk059_start]; decide

attribute [local instance] chunk059_layout

/-- The body, from the entry to the return. -/
theorem body_spec (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (R : Mem 64 → Prop)
    (hcall : SysV.Call distvalsD (DistvalsMem G sg L pd D dcap qSz q R) ra t)
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 v0)
    (hrdx : t.regs.rdx.toBitVec = pd) (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hv0 : v0 < n) (hnd : n ≤ dcap) (hnq : (n : Int) ≤ qSz) (hpd : pd.toNat + 4 * dcap ≤ 2 ^ 47) :
    Eventually (step1 chunk059.toExecutable)
      (DvDone t (DistvalsMem G sg L pd (distvalsOut G v0 D) dcap qSz q R) ra)
      ⟨t, chunk059.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  obtain ⟨vs0, hm0⟩ := entry_mem hmem
  obtain ⟨hb, hq0, hqb, Qm, hm1⟩ := body_dx hm0
  have hn := hb.nlt
  have hn0 := hb.n0
  have hnde := hb.ndeLt
  have hnq' : n ≤ qSz.toNat := (Int.le_toNat hq0).mpr hnq
  have hq : qSz < 2 ^ 47 := by
    rcases hqb with h | h
    · omega
    · omega
  refine pro1_spec t ra G sg L v0 pd D dcap qSz q Qm R _ vs0 hdf hm1 hrdi hrsi hrdx hrcx hv0 hn
    fun vs s hsl hS hm => ?_
  have kf : ∀ s' Qm', S31 t.regs.rsp.toBitVec sg pd L n v0 q s' →
      (s'.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra (DX G sg L pd (distvalsOut G v0 D) dcap qSz q
        Qm' R)) →
      Eventually (step1 chunk059.toExecutable)
        (DvDone t (DistvalsMem G sg L pd (distvalsOut G v0 D) dcap qSz q R) ra)
        ⟨s', chunk059.toExecutable.addrOf 106⟩ := fun s' Qm' hS' hm' =>
    exit_spec t _ ra vs hsl s' hS'.rsp hS'.df (body_back hb hq0 hqb hm')
  refine pro2_spec _ ra G sg L v0 pd D dcap qSz q Qm R _ vs s hS hm hn hn0 hnq hq0 hq
    fun s2 hS2 e2 => ?_
  refine pro3_spec _ sg pd L v0 q _ s2 hS2 hn hn0 fun s3 hS3 e3 => ?_
  exact fill_spec hv0 hn hn0 hnd hnq' hpd (bfs71 hv0 hn hnd hnq' hnde kf) (bfs106 hv0 kf) s3 hS3
    (by rw [e3, e2]; exact hm)

end Track4.Sp.Fn.Distvals

namespace Track4.Sp.Fn
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn Track4.Sp.Fn.Distvals

/-- **The contract of `distvals`** (`DistvalsC`). -/
theorem sparse_distvals_spec {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int) (R : Mem 64 → Prop)
    (ra : Int64) :
    DistvalsC (Int64.ofInt distvalsA) G sg L v0 pd D dcap qSz q R ra := by
  refine ProcSpec.of_step1 fun t ⟨hcall, hrdi, hrsi, hrdx, hrcx, hv0, hnd, hnq, hpd⟩ => ?_
  rw [sparseImage_exe, entry_eq, ← show (letI := chunk059_layout;
    chunk059.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 10837 from chunk059_addrOf' 0
    (by omega)]
  exact chunk059_eventually'
    (body_spec t ra G sg L v0 pd D dcap qSz q R hcall hrdi hrsi hrdx hrcx hv0 hnd hnq hpd)

end Track4.Sp.Fn
