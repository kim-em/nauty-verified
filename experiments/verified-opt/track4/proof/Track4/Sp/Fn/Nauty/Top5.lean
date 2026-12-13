import Track4.Sp.Fn.Nauty.AddLoop

/-!
# `nauty()`: indices 937 to 473 in the process

`pae` runs `ae_seg` (the reloads and the `ADDELEMENT` loop) from `top_d`'s post: `active`
then represents `initActive n ends`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse Track4.Sp.Search
open NautyVerified.Spec (bitAt SetRep)
open NautyVerified.Spec.SearchInf (nautyInfinity)

set_option maxRecDepth 100000

/-- `top_d`'s memory with `active`'s words `ws`. -/
abbrev mem937 (sp : BitVec 64) (D : Nat) (outf : Int) (fr : OptF → Int) (fv : FrF → Int)
    (M n p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (B : NautyF → Int) (ends : List Nat) (pp : BitVec 64)
    (Y : Mem 64 → Prop) (ws : Nat → Int) : Mem 64 → Prop :=
  nautyR.At B ⋆ ((frR (sp - 136)).At (fvM fv M n) ⋆ (Owned 8 (sp - 144) ⋆
    (CellsAt 8 (BitVec.ofNat 64 p2) ws M ⋆
      rest403 sp D outf fr M n p0 p1 p3 p4 p5 p6 p7 p8
        (CellsAt 4 pp (arrInt (aePtn n ends)) n ⋆ Y))))

set_option maxHeartbeats 1000000 in
/-- **Indices 937 to 473 in the process.** -/
theorem pae (os : OS) (d : MachineData) (sp : BitVec 64) (D : Nat) (outf : Int)
    (fr : OptF → Int) (fv : FrF → Int) (M n p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (B : NautyF → Int)
    (ends : List Nat) (pp : BitVec 64) (Y : Mem 64 → Prop)
    (hm : d.dmem =⋆ mem937 sp D outf fr fv M n p0 p1 p2 p3 p4 p5 p6 p7 p8 B ends pp Y (fun _ => 0))
    (hsp : d.regs.rsp.toBitVec = sp - 136) (hrbx : d.regs.rbx.toBitVec = pp)
    (hr13 : d.regs.r13.toBitVec = BitVec.ofNat 64 p2) (hnt : NT d)
    (hM : M ≤ 1024) (hn0 : 0 < n) (hnM : n ≤ 64 * M) (hpp : pp.toNat + 4 * n ≤ 2 ^ 47)
    (hp2 : p2 + 8 * M ≤ 2 ^ 47)
    (hsort : ends.Pairwise (· < ·)) (hlt : ∀ e ∈ ends, e < n) (hlast : n - 1 ∈ ends) :
    Eventually (Proc.step sparseImage) (Pt (A 473) (fun os' e => os' = os ∧
      e.regs.rsp = d.regs.rsp ∧ e.df = d.df ∧ e.regs.rbx = d.regs.rbx ∧
      e.regs.rbp = d.regs.rbp ∧ e.regs.r12 = d.regs.r12 ∧ e.regs.r13 = d.regs.r13 ∧
      e.regs.r14 = d.regs.r14 ∧ e.regs.r15 = d.regs.r15 ∧
      e.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      e.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      ∃ ws, SetRep ws M (Hex.GraphIso.Nauty.initActive n ends) ∧
        e.dmem =⋆ mem937 sp D outf fr fv M n p0 p1 p2 p3 p4 p5 p6 p7 p8 B ends pp Y (words ws)))
      ⟨⟨d, A 937⟩, os, none⟩ := by
  have hrom : RomCells 8 nautyBit bitU 64 d.rom := by rw [hnt.1.1.1]; exact sparse_nautyBit
  have hab : Absent nautyBit 512 d.dmem := hnt.1.1.2
  have hp2' : (BitVec.ofNat 64 p2).toNat + 8 * M ≤ 2 ^ 47 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hp2
  have hma : d.dmem =⋆ AeMem n M ends pp (BitVec.ofNat 64 p2)
      (nautyR.At B ⋆ ((frR (sp - 136)).At (fvM fv M n) ⋆ (Owned 8 (sp - 144) ⋆
        rest403 sp D outf fr M n p0 p1 p3 p4 p5 p6 p7 p8 Y))) (fun _ => 0#64) := by
    have h := hm
    unfold mem937 at h
    rw [words_zero] at h
    unfold AeMem
    exact nb_sep_ac (by unfold rest403; ac_rfl) h
  have h1 := pt_run (os := os) (ae_seg d B fv _ sp n M ends pp (BitVec.ofNat 64 p2) _ hm hma hsp
    hrbx hr13 hrom hab (by omega) hn0 (by omega) hnM hpp hp2' hsort hlt hlast)
  refine eventually_weaken _ _ _ _ (fun σ ⟨hx, ho, hpc, k1, k2, k3, k4, k5, k6, k7, k8, _, k8', k9',
    ⟨ws, hws, hm'⟩, _⟩ => ⟨hx, hpc, ho, k1, k2, k3, k4, k5, k6, k7, k8, k8', k9', ws, hws, ?_⟩) h1
  unfold AeMem at hm'
  exact nb_sep_ac (by unfold mem937 rest403; ac_rfl) hm'

end Track4.Sp.Fn.NautyBody
