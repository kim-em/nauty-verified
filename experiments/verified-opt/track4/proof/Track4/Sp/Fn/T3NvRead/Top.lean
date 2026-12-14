import Track4.Sp.Fn.T3NvRead.Frame

/-!
# `t3s_nv_read`: the whole body (any layout)

`nr_body`: from the entry, `Fast` (returned on the fast path, exit `i`, value `V`) or `Old` at the
fallback target `tgt = addrOf 79 + -50491`.
-/

namespace Track3.SpNvRead

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sp.IO Track4.Sp.Fn

/-- Returned on the fast path: whitespace at `pos`, the digits `pos + 1 .. pos + i` of value `V`,
a non-digit at `pos + i`, and `ExitPost` with `inpos = pos + i`. -/
def Fast (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (pos len eof : Nat)
    (buf : List UInt8) (st : MachineState) : Prop :=
  ∃ i V, 2 ≤ i ∧ i ≤ 7 ∧ pos + 8 ≤ len ∧ IsSpace buf[pos]! ∧ Acc buf pos (i - 1) V ∧
    ¬ IsDigit buf[pos + i]! ∧ ExitPost t ra R (pos + i) len eof buf V st

/-- The body's goal. -/
def Goal (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (pos len eof : Nat)
    (buf : List UInt8) (tgt : Int64) (st : MachineState) : Prop :=
  Fast t ra R pos len eof buf st ∨ Old t tgt st

section
variable [WellFormedLayout nrProg]
variable {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {pos len eof : Nat} {buf : List UInt8}

theorem go_old (tgt : Int64) (htgt : nrProg.toExecutable.addrOf 79 + -50491 = tgt) :
    Hid <| ∀ s, Fix t s → Eventually (step1 nrProg.toExecutable) (Goal t ra R pos len eof buf tgt)
      ⟨s, nrProg.toExecutable.addrOf 77⟩ :=
  ⟨fun s hfx => eventually_weaken _ _ _ _ (fun _ h => Or.inr h) (nr_old s hfx tgt htgt)⟩

theorem go_exit (hin : In t ra R pos len eof buf) (tgt : Int64) (k n e : Nat) (hk : DigIx k n e)
    (h8 : pos + 8 ≤ len) (hsp : IsSpace buf[pos]!) (V : Nat) (hacc : Acc buf pos (k - 1) V)
    (s : MachineData) (hfx : Fix t s) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 pos)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 V) (hnd : ¬ IsDigit buf[pos + k]!) :
    Eventually (step1 nrProg.toExecutable) (Goal t ra R pos len eof buf tgt)
      ⟨s, nrProg.toExecutable.addrOf e⟩ := by
  have hx : ExIx k e := by unfold DigIx at hk; unfold ExIx; omega
  have hk7 : 2 ≤ k ∧ k ≤ 7 := by unfold DigIx at hk; omega
  exact eventually_weaken _ _ _ _
    (fun _ h => Or.inl ⟨k, V, hk7.1, hk7.2, h8, hsp, hacc, hnd, h⟩)
    (nr_exit k e hx hin s hfx hrcx V hrax)

/-- Digit `k ≤ 6`: the exit, or on to digit `k + 1` at `n + 6`. -/
theorem nr_stage (hin : In t ra R pos len eof buf) (tgt : Int64) (k n e : Nat) (hk : DigIx k n e)
    (hk6 : k ≤ 6) (h8 : pos + 8 ≤ len) (hsp : IsSpace buf[pos]!) (V : Nat)
    (hacc : Acc buf pos (k - 1) V) (s : MachineData) (hfx : Fix t s)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 pos)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 V)
    (K : Hid <| ∀ s' V', Fix t s' → s'.regs.rcx.toBitVec = BitVec.ofNat 64 pos →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 V' → Acc buf pos k V' →
      Eventually (step1 nrProg.toExecutable) (Goal t ra R pos len eof buf tgt)
        ⟨s', nrProg.toExecutable.addrOf (n + 6)⟩) :
    Eventually (step1 nrProg.toExecutable) (Goal t ra R pos len eof buf tgt)
      ⟨s, nrProg.toExecutable.addrOf n⟩ := by
  have hk7 : 2 ≤ k ∧ k ≤ 7 := by unfold DigIx at hk; omega
  have hbl := hin.bl
  have hlc := hin.lc
  refine nr_dig k n e hk hin s hfx hrcx h8 _
    ⟨fun s1 hfx1 hrcx1 hrax1 hnd => go_exit hin tgt k n e hk h8 hsp V hacc s1 hfx1 hrcx1
      (by rw [hrax1]; exact hrax) hnd⟩
    ⟨fun s1 hfx1 hrcx1 hrax1 hd hrdx => ?_⟩
  have hn : n + 4 = 16 ∨ n + 4 = 22 ∨ n + 4 = 28 ∨ n + 4 = 34 ∨ n + 4 = 40 := by
    unfold DigIx at hk; omega
  refine nr_lea (n + 4) hn s1 hfx1 V _ (by rw [hrax1]; exact hrax) hrdx _
    ⟨fun s2 hfx2 hrcx2 hrax2 => ?_⟩
  rw [show n + 4 + 2 = n + 6 by omega]
  have e1 : k - 1 + 1 = k := by omega
  have ha := acc_next (j := k - 1) hacc (by rw [e1]; omega) (by rw [e1]; exact hd)
  rw [e1] at ha
  exact K.out s2 _ hfx2 (by rw [hrcx2]; exact hrcx1) hrax2 ha

/-- Digit 7: the exit, or (seven digits) the old `nv_read`. -/
theorem nr_last (hin : In t ra R pos len eof buf) (tgt : Int64)
    (htgt : nrProg.toExecutable.addrOf 79 + -50491 = tgt) (h8 : pos + 8 ≤ len)
    (hsp : IsSpace buf[pos]!) (V : Nat) (hacc : Acc buf pos 6 V) (s : MachineData) (hfx : Fix t s)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 pos)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 V) :
    Eventually (step1 nrProg.toExecutable) (Goal t ra R pos len eof buf tgt)
      ⟨s, nrProg.toExecutable.addrOf 42⟩ :=
  nr_dig 7 42 67 (by unfold DigIx; simp) hin s hfx hrcx h8 _
    ⟨fun s1 hfx1 hrcx1 hrax1 hnd => go_exit hin tgt 7 42 67 (by unfold DigIx; simp) h8 hsp V hacc
      s1 hfx1 hrcx1 (by rw [hrax1]; exact hrax) hnd⟩
    ⟨fun s1 hfx1 _ _ _ _ => nr_j46 s1 hfx1 _ (go_old tgt htgt)⟩

/-- **The body of `t3s_nv_read`.** -/
theorem nr_body (hin : In t ra R pos len eof buf) (tgt : Int64)
    (htgt : nrProg.toExecutable.addrOf 79 + -50491 = tgt) :
    Eventually (step1 nrProg.toExecutable) (Goal t ra R pos len eof buf tgt)
      ⟨t, nrProg.toExecutable.addrOf 0⟩ := by
  have hbl := hin.bl
  have hlc := hin.lc
  refine nr_entry hin _ (go_old tgt htgt) ⟨fun s hfx hrcx h8 => ?_⟩
  refine nr_ws hin s hfx hrcx h8 _ (go_old tgt htgt) ⟨fun s1 hfx1 hrcx1 hsp => ?_⟩
  refine nr_c1 hin s1 hfx1 hrcx1 h8 _ (go_old tgt htgt) ⟨fun s2 hfx2 hrcx2 hd1 hrax2 => ?_⟩
  have hacc1 := acc_one (by omega) hd1
  refine nr_stage hin tgt 2 12 47 (by unfold DigIx; simp) (by omega) h8 hsp _ hacc1 s2 hfx2
    hrcx2 hrax2 ⟨fun s3 V3 hfx3 hrcx3 hrax3 hacc3 => ?_⟩
  refine nr_stage hin tgt 3 18 51 (by unfold DigIx; simp) (by omega) h8 hsp _ hacc3 s3 hfx3
    hrcx3 hrax3 ⟨fun s4 V4 hfx4 hrcx4 hrax4 hacc4 => ?_⟩
  refine nr_stage hin tgt 4 24 55 (by unfold DigIx; simp) (by omega) h8 hsp _ hacc4 s4 hfx4
    hrcx4 hrax4 ⟨fun s5 V5 hfx5 hrcx5 hrax5 hacc5 => ?_⟩
  refine nr_stage hin tgt 5 30 59 (by unfold DigIx; simp) (by omega) h8 hsp _ hacc5 s5 hfx5
    hrcx5 hrax5 ⟨fun s6 V6 hfx6 hrcx6 hrax6 hacc6 => ?_⟩
  refine nr_stage hin tgt 6 36 63 (by unfold DigIx; simp) (by omega) h8 hsp _ hacc6 s6 hfx6
    hrcx6 hrax6 ⟨fun s7 V7 hfx7 hrcx7 hrax7 hacc7 => ?_⟩
  exact nr_last hin tgt htgt h8 hsp _ hacc7 s7 hfx7 hrcx7 hrax7

end
end Track3.SpNvRead
