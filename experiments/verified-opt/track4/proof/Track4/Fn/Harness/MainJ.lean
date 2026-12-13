import Track4.Fn.Harness.MainI

/-!
# `main` (chunk 0): the graph build (`0x40112d`..`0x4011d0`)

* `r117_seg` (idx 117..121): the restore of `rbp`, `r12d`, `r14`, `rbx`, `r13`.
* `pre90` (idx 76..90, `0 < ne`): `jle` not taken and the saves before the loop.
* `slots_*`: the frame slots `0x20`..`0x48` back to owned words.
* `graph76`: idx 76..122 at process level, both `ne = 0` (`e76z_seg`) and `0 < ne` (`pre90`,
  `edge_loop`, `r117_seg`); ends at `L4011d0` with the graph holding `edgeWords M es ne`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit
open NautyVerified.Spec (bitAt)

section SegR
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 117..121: `mov %r13,%rbp; mov 0x20(%rsp),%r12d; mov 0x38(%rsp),%r14;
mov 0x40(%rsp),%rbx; mov 0x48(%rsp),%r13`, to `L4011d0`. -/
theorem r117_seg (s : MachineData) (mx : Nat) (a b c : BitVec 64) (X : Mem 64 → Prop)
    (hmx : mx < 2 ^ 31)
    (hm : s.dmem =⋆ cell 4 (s.regs.rsp.toBitVec + 32) (mx : Int) ⋆
      (cell 8 (s.regs.rsp.toBitVec + 56) a.toInt ⋆ (cell 8 (s.regs.rsp.toBitVec + 64) b.toInt ⋆
      (cell 8 (s.regs.rsp.toBitVec + 72) c.toInt ⋆ X)))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 122 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.regs.rbp = s.regs.r13 ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 mx ∧ st.data.regs.r14.toBitVec = a ∧
        st.data.regs.rbx.toBitVec = b ∧ st.data.regs.r13.toBitVec = c ∧
        st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 117⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have h1 : s.dmem =⋆ Eq ((Int.toBytes 4 (mx : Int)).At (R + 32)) ⋆
      (cell 8 (R + 56) a.toInt ⋆ (cell 8 (R + 64) b.toInt ⋆ (cell 8 (R + 72) c.toInt ⋆ X))) := by
    unfold cell at hm; exact hm
  have h2 : s.dmem =⋆ Eq ((Int.toBytes 8 a.toInt).At (R + 56)) ⋆
      (cell 4 (R + 32) (mx : Int) ⋆ (cell 8 (R + 64) b.toInt ⋆ (cell 8 (R + 72) c.toInt ⋆ X))) := by
    have := sep_swap hm; unfold cell at this ⊢; exact this
  have h3 : s.dmem =⋆ Eq ((Int.toBytes 8 b.toInt).At (R + 64)) ⋆
      (cell 4 (R + 32) (mx : Int) ⋆ (cell 8 (R + 56) a.toInt ⋆ (cell 8 (R + 72) c.toInt ⋆ X))) := by
    have : s.dmem =⋆ cell 8 (R + 64) b.toInt ⋆
      (cell 4 (R + 32) (mx : Int) ⋆ (cell 8 (R + 56) a.toInt ⋆ (cell 8 (R + 72) c.toInt ⋆ X))) := by
      ecancel
    unfold cell at this ⊢; exact this
  have h4 : s.dmem =⋆ Eq ((Int.toBytes 8 c.toInt).At (R + 72)) ⋆
      (cell 4 (R + 32) (mx : Int) ⋆ (cell 8 (R + 56) a.toInt ⋆ (cell 8 (R + 64) b.toInt ⋆ X))) := by
    have : s.dmem =⋆ cell 8 (R + 72) c.toInt ⋆
      (cell 4 (R + 32) (mx : Int) ⋆ (cell 8 (R + 56) a.toInt ⋆ (cell 8 (R + 64) b.toInt ⋆ X))) := by
      ecancel
    unfold cell at this ⊢; exact this
  clear hm
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h4 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · first
      | (show BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (mx : Int)))) = _
         rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, zx_ofNat (by omega)])
      | (simp (config := { zetaDelta := true }) only [Track4.ofInt_ofBytes_toBytes 32 4 rfl,
          BitVec.ofInt_natCast, UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq]
         first | rw [zx_ofNat (by omega)] | trace_state)
  all_goals first
    | (simp (config := { zetaDelta := true }) only [Track4.ofInt_ofBytes_toBytes 64 8 rfl,
        BitVec.ofInt_toInt, UInt64.toBitVec_ofBitVec]; done)
    | trace_state


set_option maxHeartbeats 4000000 in
/-- idx 76..90 when `0 < ne`: `jle` not taken, `r14`, `r12d` (`mx`), `rbx`, `r13` saved at
`0x38`, `0x20`, `0x40`, `0x48`; `r12 = M`, `rbx = ne`, `r13 = g` (old `rbp`), `rbp = 0`. -/
theorem pre90 (s : MachineData) (sp : BitVec 64) (ne mx M : Nat) (X : Mem 64 → Prop)
    (hne0 : 0 < ne) (hne : ne < 2 ^ 31) (hmx : mx < 2 ^ 31) (hM : M < 2 ^ 31)
    (hsp : s.regs.rsp.toBitVec = sp) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 mx)
    (hm : s.dmem =⋆ cell 8 (sp + 56) (ne : Int) ⋆ (Owned 4 (sp + 32) ⋆ (Owned 4 (sp + 32 + 4) ⋆
      (cell 8 (sp + 64) (M : Int) ⋆ (Owned 8 (sp + 72) ⋆ (cell 4 (sp + 48) (ne : Int) ⋆ X)))))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 90 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.regs.rbp.toBitVec = 0#64 ∧ st.data.regs.r13 = s.regs.rbp ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 ne ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 M ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 4 (sp + 32) (mx : Int) ⋆ (Owned 4 (sp + 32 + 4) ⋆
          (cell 8 (sp + 56) s.regs.r14.toBitVec.toInt ⋆ (cell 8 (sp + 64) s.regs.rbx.toBitVec.toInt ⋆
          (cell 8 (sp + 72) s.regs.r13.toBitVec.toInt ⋆ (cell 4 (sp + 48) (ne : Int) ⋆ X)))))))
      ⟨s, chunk000.toExecutable.addrOf 76⟩ := by
  refine eventually_trans _ _ _ _ (e76p_seg s ne _ hne0 hne (by rw [hsp]; exact hm)) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hm1, hsi1, hbx1, hbp1, h121, h131, h141, h151⟩
  simp only at hpc1 hsp1 hdf1 hm1 hsi1 hbx1 hbp1 h121 h131 h141 h151
  subst hpc1
  have hsp1' : s1.regs.rsp.toBitVec = sp := by rw [hsp1, hsp]
  rw [← hm1] at hm
  refine eventually_trans _ _ _ _ (e81_seg s1 mx _ hmx (by rw [h121, hr12])
    (by rw [hsp1']; exact sep_owned_of_cell hm)) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hr2, hdf2, hm2⟩
  simp only at hpc2 hr2 hdf2 hm2
  subst hpc2
  rw [hsp1'] at hm2
  have hsp2 : s2.regs.rsp.toBitVec = sp := by rw [hr2, hsp1']
  refine eventually_trans _ _ _ _ (e83_seg s2 M (cell 4 (sp + 32) (mx : Int) ⋆
    (cell 8 (sp + 56) s1.regs.r14.toBitVec.toInt ⋆ (Owned 4 (sp + 32 + 4) ⋆
    (Owned 8 (sp + 72) ⋆ (cell 4 (sp + 48) (ne : Int) ⋆ X))))) hM
    (by rw [hsp2]; clear hm hm1; ecancel)) ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, h123, hbx3, hbp3, hsi3, h133, h143, h153, hm3⟩
  simp only at hpc3 hsp3 hdf3 h123 hbx3 hbp3 hsi3 h133 h143 h153 hm3
  subst hpc3
  rw [hsp2] at hm3
  have hsp3' : s3.regs.rsp.toBitVec = sp := by rw [hsp3, hsp2]
  refine eventually_trans _ _ _ _ (e85_seg s3 ne (cell 8 (sp + 64) s2.regs.rbx.toBitVec.toInt ⋆
    (cell 4 (sp + 32) (mx : Int) ⋆ (cell 8 (sp + 56) s1.regs.r14.toBitVec.toInt ⋆
    (Owned 4 (sp + 32 + 4) ⋆ (Owned 8 (sp + 72) ⋆ X))))) hne
    (by rw [hsp3']; clear hm hm1 hm2; ecancel)) ?_
  rintro ⟨s4, pc4⟩ ⟨hpc4, hsp4, hdf4, hd4, hbx4, h124, hbp4, hsi4, h134, h144, h154⟩
  simp only at hpc4 hsp4 hdf4 hd4 hbx4 h124 hbp4 hsi4 h134 h144 h154
  subst hpc4
  have hsp4' : s4.regs.rsp.toBitVec = sp := by rw [hsp4, hsp3']
  rw [← hd4] at hm3
  refine eventually_weaken _ _ _ _ ?_ (e86_seg s4 (cell 4 (sp + 48) (ne : Int) ⋆
    (cell 8 (sp + 64) s2.regs.rbx.toBitVec.toInt ⋆
    (cell 4 (sp + 32) (mx : Int) ⋆ (cell 8 (sp + 56) s1.regs.r14.toBitVec.toInt ⋆
    (Owned 4 (sp + 32 + 4) ⋆ X))))) (by rw [hsi4, hsi3, hr2, hsi1])
    (by rw [hsp4']; clear hm hm1 hm2; ecancel))
  rintro ⟨s5, pc5⟩ ⟨hpc5, hsp5, hdf5, hbp5, h135, hbx5, h125, h145, h155, hm5⟩
  simp only at hpc5 hsp5 hdf5 hbp5 h135 hbx5 h125 h145 h155 hm5 ⊢
  rw [hsp4'] at hm5
  refine ⟨hpc5, by rw [hsp5, hsp4, hsp3, hr2, hsp1], by rw [hdf5, hdf4, hdf3, hdf2, hdf1],
    hbp5, by rw [h135, hbp4, hbp3, hr2, hbp1], by rw [hbx5, hbx4], by rw [h125, h124, h123],
    by rw [h145, h144, h143, hr2, h141], by rw [h155, h154, h153, hr2, h151], ?_⟩
  rw [h134, h133, hr2, h131, hbx1] at hm5
  rw [h141] at hm5
  clear hm hm1 hm2 hm3
  ecancel

end SegR

theorem owned8_of_o4 {m : Mem 64} {a : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Owned 4 a ⋆ (Owned 4 (a + 4) ⋆ F)) : m =⋆ Owned 8 a ⋆ F := by
  rw [show (8 : Nat) = 4 + 4 from rfl, Owned.split 4 4 a (by omega), sep_assoc]; exact h

theorem owned8_of_c4 {m : Mem 64} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ cell 4 a v ⋆ (Owned 4 (a + 4) ⋆ F)) : m =⋆ Owned 8 a ⋆ F :=
  owned8_of_o4 (sep_owned_of_cell h)

/-- The frame slots `0x20`..`0x48` as five owned words, on the `ne = 0` path. -/
theorem slots_z {m : Mem 64} {A B G F : Mem 64 → Prop} {sp : BitVec 64} {v1 v2 v3 v4 : Int}
    (h : m =⋆ A ⋆ (B ⋆ (cell 4 (sp + 48) v1 ⋆ (Owned 4 (sp + 48 + 4) ⋆ (cell 8 (sp + 56) v2 ⋆
      (cell 8 (sp + 32) v3 ⋆ (G ⋆ (cell 8 (sp + 64) v4 ⋆ (Owned 8 (sp + 72) ⋆ F))))))))) :
    m =⋆ A ⋆ (B ⋆ (G ⋆ (Owned 8 (sp + 32) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆
      (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 72) ⋆ F))))))) := by
  have h1 : m =⋆ cell 4 (sp + 48) v1 ⋆ (Owned 4 (sp + 48 + 4) ⋆ (cell 8 (sp + 56) v2 ⋆
      (cell 8 (sp + 32) v3 ⋆ (cell 8 (sp + 64) v4 ⋆ (A ⋆ (B ⋆ (G ⋆ (Owned 8 (sp + 72) ⋆ F)))))))) := by
    revert h
    generalize cell 4 (sp + 48) v1 = C1
    generalize Owned 4 (sp + 48 + 4) = C2
    generalize cell 8 (sp + 56) v2 = C3
    generalize cell 8 (sp + 32) v3 = C4
    generalize cell 8 (sp + 64) v4 = C5
    generalize Owned 8 (sp + 72) = C6
    intro h; exact sep_eqv (by ac_rfl) h
  have h2 : m =⋆ Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 8 (sp + 32) ⋆
      (Owned 8 (sp + 64) ⋆ (A ⋆ (B ⋆ (G ⋆ (Owned 8 (sp + 72) ⋆ F))))))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => owned_of_cell h)
    (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => h) h) h) h) (owned8_of_c4 h1)
  revert h2
  generalize Owned 8 (sp + 32) = C1
  generalize Owned 8 (sp + 48) = C2
  generalize Owned 8 (sp + 56) = C3
  generalize Owned 8 (sp + 64) = C4
  generalize Owned 8 (sp + 72) = C6
  intro h; exact sep_eqv (by ac_rfl) h

/-- The same at the restore's end, on the `0 < ne` path. -/
theorem slots_p {m : Mem 64} {A B G F : Mem 64 → Prop} {sp : BitVec 64} {v1 v2 v3 v4 v5 : Int}
    (h : m =⋆ A ⋆ (B ⋆ (G ⋆ (cell 4 (sp + 32) v1 ⋆ (Owned 4 (sp + 32 + 4) ⋆
      (cell 8 (sp + 56) v2 ⋆ (cell 8 (sp + 64) v3 ⋆ (cell 8 (sp + 72) v4 ⋆
      (cell 4 (sp + 48) v5 ⋆ (Owned 4 (sp + 48 + 4) ⋆ F)))))))))) :
    m =⋆ A ⋆ (B ⋆ (G ⋆ (Owned 8 (sp + 32) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆
      (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 72) ⋆ F))))))) := by
  have h1 : m =⋆ cell 4 (sp + 32) v1 ⋆ (Owned 4 (sp + 32 + 4) ⋆ (cell 4 (sp + 48) v5 ⋆
      (Owned 4 (sp + 48 + 4) ⋆ (cell 8 (sp + 56) v2 ⋆ (cell 8 (sp + 64) v3 ⋆
      (cell 8 (sp + 72) v4 ⋆ (A ⋆ (B ⋆ (G ⋆ F))))))))) := by
    revert h
    generalize cell 4 (sp + 32) v1 = C1
    generalize Owned 4 (sp + 32 + 4) = C2
    generalize cell 8 (sp + 56) v2 = C3
    generalize cell 8 (sp + 64) v3 = C4
    generalize cell 8 (sp + 72) v4 = C5
    generalize cell 4 (sp + 48) v5 = C6
    generalize Owned 4 (sp + 48 + 4) = C7
    intro h; exact sep_eqv (by ac_rfl) h
  have h2 := sep_mono (fun _ h => h) (fun _ h => owned8_of_c4 h) (owned8_of_c4 h1)
  have h3 : m =⋆ Owned 8 (sp + 32) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆
      (Owned 8 (sp + 64) ⋆ (Owned 8 (sp + 72) ⋆ (A ⋆ (B ⋆ (G ⋆ F))))))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
    sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h)
    (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => h) h) h) h) h) h2
  revert h3
  generalize Owned 8 (sp + 32) = C1
  generalize Owned 8 (sp + 48) = C2
  generalize Owned 8 (sp + 56) = C3
  generalize Owned 8 (sp + 64) = C4
  generalize Owned 8 (sp + 72) = C6
  intro h; exact sep_eqv (by ac_rfl) h


theorem slots_pre {m : Mem 64} {A B C D E G H J F : Mem 64 → Prop} {sp : BitVec 64} {v : Int}
    (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (cell 8 (sp + 32) v ⋆ (G ⋆ (H ⋆ (J ⋆ F))))))))) :
    m =⋆ E ⋆ (Owned 4 (sp + 32) ⋆ (Owned 4 (sp + 32 + 4) ⋆ (H ⋆ (J ⋆ (C ⋆ (A ⋆ (B ⋆
      (D ⋆ (G ⋆ F))))))))) := by
  have h1 := cell8_split (show m =⋆ cell 8 (sp + 32) v ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (G ⋆ (H ⋆
    (J ⋆ F)))))))) by revert h; generalize cell 8 (sp + 32) v = X; intro h; exact sep_eqv (by ac_rfl) h)
  revert h1
  generalize Owned 4 (sp + 32) = X1
  generalize Owned 4 (sp + 32 + 4) = X2
  intro h; exact sep_eqv (by ac_rfl) h

section Graph
attribute [local instance] chunk000_layout

set_option maxHeartbeats 8000000 in
/-- **The graph build** (idx 76..122): from `memset`'s return with `ne` read, through the edge
loop (when `0 < ne`) and the restore, to `L4011d0` (`addrOf 122`) with the graph holding
`edgeWords M es ne` and the frame slots `0x20`..`0x48` owned. -/
theorem graph76 {n : Nat} (es : List (Fin n × Fin n)) {P : Proc → Prop} (sp : BitVec 64)
    (hal : sp.toNat % 16 = 0) (M N p2 p5 mx : Nat) (F : Mem 64 → Prop) (v13 v14 v15 : UInt64)
    (out0 : List (Nat × List UInt8)) (os : OS) (s : MachineData) (I : List UInt8)
    (hn : n ≤ 65536) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 16) (hN : N = M * n)
    (hne : es.length < 2 ^ 31) (hmx : mx < 2 ^ 31)
    (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2) (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 p5)
    (h12 : s.regs.r12.toBitVec = BitVec.ofNat 64 mx) (h13 : s.regs.r13 = v13)
    (h14 : s.regs.r14 = v14) (h15 : s.regs.r15 = v15) (hout : os.out = out0)
    (hll : LinesLeft (edgeIns es) I)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆ (cell 4 (sp + 48) (es.length : Int) ⋆
      (Owned 4 (sp + 48 + 4) ⋆ (cell 8 (sp + 56) (es.length : Int) ⋆
      (cell 8 (sp + 32) ((8 * N : Nat) : Int) ⋆ (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆
      (cell 8 (sp + 64) (M : Int) ⋆ (Owned 8 (sp + 72) ⋆ F)))))))))
    (htt : TT s) (hri : RomInv denseImage.romMem mainBitA 512 s)
    (hk : ∀ (os' : OS) (s' : MachineData) (I' : List UInt8), s'.regs.rsp.toBitVec = sp →
      s'.df = false → s'.regs.rbx.toBitVec = BitVec.ofNat 64 p2 →
      s'.regs.rbp.toBitVec = BitVec.ofNat 64 p5 → s'.regs.r12.toBitVec = BitVec.ofNat 64 mx →
      s'.regs.r13.toBitVec = v13.toBitVec → s'.regs.r14.toBitVec = v14.toBitVec →
      s'.regs.r15 = v15 → os'.out = out0 → LinesLeft [] I' →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os'.stdin I' ⋆
        (CellsAt 8 (BitVec.ofNat 64 p5) (words (edgeWords M es es.length)) N ⋆
        (Owned 8 (sp + 32) ⋆ (Owned 8 (sp + 48) ⋆ (Owned 8 (sp + 56) ⋆ (Owned 8 (sp + 64) ⋆
        (Owned 8 (sp + 72) ⋆ F)))))))) → TT s' → RomInv denseImage.romMem mainBitA 512 s' →
      Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 122⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 76⟩, os, none⟩ := by
  have e0 : (fun _ => 0#64 : Nat → BitVec 64) = edgeWords M es 0 := (edgeWords_zero M es).symm
  rw [words_zero, e0] at hm
  rcases Nat.eq_zero_or_pos es.length with h0 | hpos
  · have hes : es = [] := List.eq_nil_of_length_eq_zero h0
    have hm0 := hm
    rw [h0] at hm0
    have hb := chunk000_eventually' (e76z_seg s (Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆
      (cell 4 (sp + 48) ((0 : Nat) : Int) ⋆ (Owned 4 (sp + 48 + 4) ⋆
      (cell 8 (sp + 32) ((8 * N : Nat) : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (words (edgeWords M es 0)) N ⋆
      (cell 8 (sp + 64) (M : Int) ⋆ (Owned 8 (sp + 72) ⋆ F)))))))) (by rw [hsp]; clear hm; ecancel))
    rw [← denseImage_exe] at hb
    refine lift_tt_ri hb htt hri ?_
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hd1, hbx1, hbp1, h121, h131, h141, h151⟩ htt1 hri1
    simp only at hpc1 hsp1 hdf1 hd1 hbx1 hbp1 h121 h131 h141 h151 htt1 hri1
    subst hpc1
    refine hk os s1 I (by rw [hsp1, hsp]) (by rw [hdf1, hdf]) (by rw [hbx1, hbx])
      (by rw [hbp1, hbp]) (by rw [h121, h12]) (by rw [h131, h13]) (by rw [h141, h14])
      (by rw [h151, h15]) hout (by rw [hes] at hll; exact hll) ?_ htt1 hri1
    rw [hd1, h0]
    exact slots_z hm0
  have hm1 := slots_pre hm
  have hb := chunk000_eventually' (pre90 s sp es.length mx M _ hpos hne hmx (by omega) hsp h12 hm1)
  rw [← denseImage_exe] at hb
  refine lift_tt_ri hb htt hri ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hbp1, h131, hbx1, h121, h141, h151, hm1'⟩ htt1 hri1
  simp only at hpc1 hsp1 hdf1 hbp1 h131 hbx1 h121 h141 h151 hm1' htt1 hri1
  subst hpc1
  refine edge_loop es M N p5 sp (cell 4 (sp + 32) (mx : Int) ⋆ (Owned 4 (sp + 32 + 4) ⋆
      (cell 8 (sp + 56) s.regs.r14.toBitVec.toInt ⋆ (cell 8 (sp + 64) s.regs.rbx.toBitVec.toInt ⋆
      (cell 8 (sp + 72) s.regs.r13.toBitVec.toInt ⋆ (cell 4 (sp + 48) (es.length : Int) ⋆
      (Owned 4 (sp + 48 + 4) ⋆ F))))))) v15 out0 hn hnM hM hN hne hal ?_ es.length 0 os s1 I
    (by omega) hpos hout (by rw [hsp1, hsp]) (by rw [hdf1, hdf]) hbx1
    (by rw [hbp1]) h121 (by rw [h131, hbp]) (by rw [h151, h15])
    (by rw [List.drop_zero]; exact hll) (by clear hm hm1; ecancel) htt1 hri1
  intro os2 s2 I2 hsp2 hdf2 hbx2 hbp2 h122 h132 h152 hout2 hll2 hm2 htt2 hri2
  have hb2 := chunk000_eventually' (r117_seg s2 mx s.regs.r14.toBitVec s.regs.rbx.toBitVec
    s.regs.r13.toBitVec (Owned 4 (sp + 32 + 4) ⋆ (cell 4 (sp + 48) (es.length : Int) ⋆
      (Owned 4 (sp + 48 + 4) ⋆ (Owned 8 (sp - 8) ⋆ (InState os2.stdin I2 ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (words (edgeWords M es es.length)) N ⋆ F))))))
    hmx (by rw [hsp2]; clear hm hm1 hm1'; ecancel))
  rw [← denseImage_exe] at hb2
  refine lift_tt_ri hb2 htt2 hri2 ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, hd3, hbp3, h123, h143, hbx3, h133, h153⟩ htt3 hri3
  simp only at hpc3 hsp3 hdf3 hd3 hbp3 h123 h143 hbx3 h133 h153 htt3 hri3
  subst hpc3
  refine hk os2 s3 I2 (by rw [hsp3, hsp2]) (by rw [hdf3, hdf2]) (by rw [hbx3, hbx])
    (by rw [hbp3, h132]) h123 (by rw [h133, h13]) (by rw [h143, h14]) (by rw [h153, h152])
    hout2 hll2 ?_ htt3 hri3
  rw [hd3]
  exact slots_p hm2

end Graph
end Track4.Fn.Harness.Main
