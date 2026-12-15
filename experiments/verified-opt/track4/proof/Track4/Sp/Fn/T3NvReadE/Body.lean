import Track4.Sp.Fn.T3NvReadE.Parse
import Track4.Sp.Fn.T3NvReadE.Loop2
import Track4.Sp.Fn.T3NvReadE.Done

/-!
# `t3s_nv_read_e`: the whole body (any layout)

`ne_body`: from the entry, `FastE` (returned through `.Lre_done` after `m + 1` readings, the first
`m` stored in `e[k..k+m)`) or `Old` at the fallback target `tgt = addrOf 162 + -54990`, with
nothing written. `ne_loop` is `.Lre_loop`, by induction on `nde - (k + j)`, with the invariant
`LInv` (`j` values stored, the `(j+1)`-th in `eax`).
-/

namespace Track3.SpNvReadE

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (cell CellsAt cellAddr upd)
open Track4.Sp.IO Track4.Sp.Fn
open Track3.SpNvRead (Hid In Fix Old Acc fast_reads)

/-- The frame below the slots: `Reserve 0`, the slot `104(%rsp)` (the caller's `96`) = `pe`, the
cells of `e` and the rest `R`. -/
def LG (t : MachineData) (R : Mem 64 → Prop) (pe nde : Nat) (ev : Nat → Int) : Mem 64 → Prop :=
  Reserve 0 t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 104) (pe : Int) ⋆
    (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ R))

/-- The memory around the input state during the loop. -/
def LM (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (pe nde c : Nat) (ev : Nat → Int) :
    Mem 64 → Prop :=
  RetCell ra t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆ LG t R pe nde ev)

/-- `LM` without the cells of `e`. -/
def LX (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (pe c : Nat) (q len eof : Nat)
    (buf : List UInt8) : Mem 64 → Prop :=
  cell 8 inposA q ⋆ (cell 8 inlenA len ⋆ (cell 4 ineofA eof ⋆ (Eq (buf.At inbufA) ⋆
    (RetCell ra t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 104) (pe : Int) ⋆ R)))))))

section Mem
variable {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {pe nde c q len eof : Nat}
  {buf : List UInt8} {ev : Nat → Int} {m : Mem 64}

theorem a8_16 (x : BitVec 64) : x + 8 + 16 = x + 24 := by rw [BitVec.add_assoc]; rfl
theorem a8_96 (x : BitVec 64) : x + 8 + 96 = x + 104 := by rw [BitVec.add_assoc]; rfl

theorem lm_entry (h : m =⋆ IMem (RdG ra (EFr (t.regs.rsp.toBitVec + 8) pe nde c ev ⋆ R) t) q len
    eof buf) : m =⋆ IMem (LM t ra R pe nde c ev) q len eof buf := by
  unfold RdG EFr at h; rw [a8_16, a8_96] at h; unfold LM LG; unfold IMem at h ⊢; ecancel

theorem lm_cells (h : m =⋆ IMem (LM t ra R pe nde c ev) q len eof buf) :
    m =⋆ CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ LX t ra R pe c q len eof buf := by
  unfold LM LG IMem at h; unfold LX; ecancel

theorem lm_uncells (h : m =⋆ CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ LX t ra R pe c q len eof buf) :
    m =⋆ IMem (LM t ra R pe nde c ev) q len eof buf := by
  unfold LX at h; unfold LM LG IMem; ecancel

theorem lm_k (h : m =⋆ IMem (LM t ra R pe nde c ev) q len eof buf) :
    m =⋆ cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆
      IMem (RetCell ra t.regs.rsp.toBitVec ⋆ LG t R pe nde ev) q len eof buf := by
  unfold LM at h; unfold IMem at h ⊢; ecancel

theorem lm_pe (h : m =⋆ IMem (LM t ra R pe nde c ev) q len eof buf) :
    m =⋆ cell 8 (t.regs.rsp.toBitVec + 104) (pe : Int) ⋆
      IMem (RetCell ra t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆
        (Reserve 0 t.regs.rsp.toBitVec ⋆ (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ R)))) q len
        eof buf := by
  unfold LM LG at h; unfold IMem at h ⊢; ecancel

end Mem

theorem saved_trans' {a b c : MachineData} (h1 : SavedRegs a b) (h2 : SavedRegs b c) :
    SavedRegs a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

/-- The input view at `p`. -/
abbrev View (buf : List UInt8) (p len : Nat) (stdin : List UInt8) : List UInt8 :=
  (buf.drop p).take (len - p) ++ stdin

/-- The facts of the entry that every state keeps. -/
structure Ctx (stdin : List UInt8) (xs : List Int) (pe nde k : Nat) (pos len eof : Nat)
    (buf : List UInt8) : Prop where
  bl : buf.length = bufCap
  pl : pos ≤ len
  lc : len ≤ bufCap
  e1 : eof ≤ 1
  ee : eof ≠ 0 → stdin = []
  hnde : nde ≤ 2 ^ 32
  hpe : pe + 4 * nde ≤ 2 ^ 47
  hk : k < nde
  xl : xs.length = nde - k

/-- `.Lre_loop`'s invariant: `j` values stored (`e[k..k+j)`), the `(j+1)`-th (`V`) in `eax`,
`rcx = p` just after it. -/
structure LInv (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (stdin I J : List UInt8)
    (xs : List Int) (pe nde k : Nat) (ev : Nat → Int) (pos len eof : Nat) (buf : List UInt8)
    (j p V : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp
  df : s.df = false
  saved : SavedRegs t s
  rom : s.rom = t.rom
  keys : SameKeys t.dmem s.dmem
  hm : s.dmem =⋆ IMem (LM t ra R pe nde k (fillE ev k (xs.take j))) pos len eof buf
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 V
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (k + j)
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 pe
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (nde - 1)
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 len
  pl : p ≤ len
  hV : V < 10 ^ 6
  hx : (V : Int) = xs.getD j 0
  hj : k + j < nde
  rd : ReadsN I (xs.take (j + 1)) (View buf p len stdin)
  rest : ReadsN (View buf p len stdin) (xs.drop (j + 1)) J

/-- Returned on the fast path, after `m + 1` readings. -/
def FastE (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (stdin I : List UInt8)
    (xs : List Int) (pe nde k : Nat) (ev : Nat → Int) (len eof : Nat) (buf : List UInt8)
    (st : MachineState) : Prop :=
  ∃ (m p V : Nat) (r : UInt64), k + (m + 1) ≤ nde ∧ p ≤ len ∧ (V : Int) = xs.getD m 0 ∧ V < 10 ^ 6 ∧
    ReadsN I (xs.take (m + 1)) (View buf p len stdin) ∧ r.toBitVec = BitVec.ofNat 64 V ∧
    ExitE t ra (LG t R pe nde (fillE ev k (xs.take m))) p len eof buf (k + m) r t.dmem st

/-- The body's goal. -/
def GoalE (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (stdin I : List UInt8)
    (xs : List Int) (pe nde k : Nat) (ev : Nat → Int) (len eof : Nat) (buf : List UInt8)
    (tgt : Int64) (st : MachineState) : Prop :=
  FastE t ra R stdin I xs pe nde k ev len eof buf st ∨ Old t tgt st

theorem getElem_of_bang {buf : List UInt8} {i : Nat} (h : i < buf.length) {P : UInt8 → Prop}
    (hp : P buf[i]!) : P (buf[i]'h) := by
  rw [← getElem!_pos buf i h]; exact hp

section
variable [WellFormedLayout neProg]
variable {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {stdin I J : List UInt8}
  {xs : List Int} {pe nde k : Nat} {ev : Nat → Int} {pos len eof : Nat} {buf : List UInt8}

set_option maxHeartbeats 4000000 in
/-- `.Lre_done` from the loop's state (`j` stored, `rcx = p`, `eax = V`). -/
theorem ne_fin (hc : Ctx stdin xs pe nde k pos len eof buf) (tgt : Int64) (j p V : Nat)
    (s0 s : MachineData) (hI : LInv t ra R stdin I J xs pe nde k ev pos len eof buf j p V s0)
    (hks : Keep s0 s) (hrax : s.regs.rax = s0.regs.rax)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p) :
    Eventually (step1 neProg.toExecutable) (GoalE t ra R stdin I xs pe nde k ev len eof buf tgt)
      ⟨s, neProg.toExecutable.addrOf 156⟩ := by
  have hnde := hc.hnde
  have hj := hI.hj
  have hm : s.dmem =⋆ IMem (RetCell ra t.regs.rsp.toBitVec ⋆
      (cell 8 (t.regs.rsp.toBitVec + 24) (k : Int) ⋆ LG t R pe nde (fillE ev k (xs.take j))))
      pos len eof buf := by rw [hks.dmem]; exact hI.hm
  refine eventually_weaken _ _ _ _ (fun st h => Or.inl ⟨j, p, V, s.regs.rax, by omega, hI.pl,
      hI.hx, hI.hV, hI.rd, by rw [hrax]; exact hI.rax, h⟩)
    (ne_done s (hks.rsp.trans hI.rsp) (hks.df.trans hI.df) (saved_trans' hI.saved hks.saved)
      (hks.rom.trans hI.rom) (by omega) (by rw [hks.r8]; exact hI.r8) hrcx hm
      (by rw [hks.dmem]; exact hI.keys))

theorem lt_2_31 {V : Nat} (h : V < 10 ^ 6) : V < 2 ^ 31 := Nat.lt_trans h (by decide)
theorem lt_2_32 {V : Nat} (h : V < 10 ^ 6) : V < 2 ^ 32 := Nat.lt_trans h (by decide)

set_option maxHeartbeats 8000000 in
/-- **`.Lre_loop`**, by induction on `nde - (k + j)`. -/
theorem ne_loop (hc : Ctx stdin xs pe nde k pos len eof buf) (tgt : Int64) :
    ∀ n j p V s, nde - (k + j) = n →
      LInv t ra R stdin I J xs pe nde k ev pos len eof buf j p V s →
      Eventually (step1 neProg.toExecutable)
        (GoalE t ra R stdin I xs pe nde k ev len eof buf tgt)
        ⟨s, neProg.toExecutable.addrOf 77⟩ := by
  intro n
  induction n with
  | zero => intro j p V s hn hI; have := hI.hj; omega
  | succ n ih =>
  intro j p V s hn hI
  have hnde := hc.hnde
  have hlc := hc.lc
  have hbl := hc.bl
  have hbc : bufCap = 65536 := rfl
  have hj := hI.hj
  have hpl := hI.pl
  refine ne_head s (k + j) nde p len (by omega) (by omega) (by omega) (by omega) (by omega) hI.r8 hI.r10
    hI.rcx hI.r11 _
    ⟨fun s1 hk1 hrax1 hrcx1 => ne_fin hc tgt j p V s s1 hI hk1 hrax1 (by rw [hrcx1]; exact hI.rcx)⟩
    ⟨fun s1 hk1 hrax1 hrcx1 hlt h8 => ?_⟩
  have hm1 : s1.dmem =⋆ IMem (LM t ra R pe nde k (fillE ev k (xs.take j))) pos len eof buf := by
    rw [hk1.dmem]; exact hI.hm
  refine ne_parse2 s1 hm1 hbl hlc (by rw [hrcx1]; exact hI.rcx) h8 _
    ⟨fun s2 hk2 hrax2 hrcx2 =>
      ne_fin hc tgt j p V s s2 hI (hk1.trans hk2) (by rw [hrax2, hrax1]) hrcx2⟩
    ⟨fun s2 i V' hk2 hrax2 hi2 hi7 hsp hacc hnd hV' hrcx2 hrsi2 => ?_⟩
  have hxl := hc.xl
  have hj1 : j + 1 < xs.length := by omega
  have hrest := hI.rest
  rw [drop_getD hj1] at hrest
  cases hrest with
  | cons hR1 hR2 =>
  obtain ⟨hx', hmid⟩ := fast_reads (by rw [hbl]; exact hlc) (by omega : p + i < len) hi2 rfl hR1
    (getElem_of_bang (i := p) (P := IsSpace) (by omega) hsp) hacc
    (getElem_of_bang (i := p + i) (P := fun b => ¬ IsDigit b) (by omega) hnd)
  subst hmid
  have hm2 : s2.dmem =⋆ IMem (LM t ra R pe nde k (fillE ev k (xs.take j))) pos len eof buf := by
    rw [hk2.dmem]; exact hm1
  refine ne_store s2 pe nde (k + j) V V' (fillE ev k (xs.take j)) (LX t ra R pe k pos len eof buf)
    hj hc.hpe (lt_2_31 hI.hV) (lt_2_32 hV') (by rw [hk2.r9, hk1.r9]; exact hI.r9)
    (by rw [hk2.r8, hk1.r8]; exact hI.r8) (by rw [hrax2, hrax1]; exact hI.rax) hrsi2
    (lm_cells hm2) _
    ⟨fun s3 hrsp3 hdf3 hsv3 hrom3 hrcx3 hr93 hr103 hr113 hr83 hrax3 hm3 hsk3 => ?_⟩
  have e : upd (fillE ev k (xs.take j)) (k + j) (V : Int) = fillE ev k (xs.take (j + 1)) := by
    rw [take_succ_getD (by omega), ← fillE_snoc, List.length_take, Nat.min_eq_left (by omega),
      hI.hx]
  rw [e] at hm3
  refine ih (j + 1) (p + i) V' s3 (by omega) ⟨?_, ?_, ?_, ?_, ?_, lm_uncells hm3, ?_, hrax3, hr83,
    ?_, ?_, ?_, by omega, hV', hx'.symm, by omega, ?_, hR2⟩
  · exact hrsp3.trans (hk2.rsp.trans (hk1.rsp.trans hI.rsp))
  · exact hdf3.trans (hk2.df.trans (hk1.df.trans hI.df))
  · exact saved_trans' hI.saved (saved_trans' hk1.saved (saved_trans' hk2.saved hsv3))
  · exact hrom3.trans (hk2.rom.trans (hk1.rom.trans hI.rom))
  · exact sameKeys_trans hI.keys (by rw [← hk1.dmem, ← hk2.dmem]; exact hsk3)
  · rw [hrcx3]; exact hrcx2
  · rw [hr93, hk2.r9, hk1.r9]; exact hI.r9
  · rw [hr103, hk2.r10, hk1.r10]; exact hI.r10
  · rw [hr113, hk2.r11, hk1.r11]; exact hI.r11
  · rw [take_succ_getD (by omega : j + 1 < xs.length)]
    exact ReadsN.append hI.rd (ReadsN.single hR1)

set_option maxHeartbeats 8000000 in
/-- **The body of `t3s_nv_read_e`.** -/
theorem ne_body (hin : In t ra (EFr (t.regs.rsp.toBitVec + 8) pe nde k ev ⋆ R) pos len eof buf)
    (hc : Ctx stdin xs pe nde k pos len eof buf) (hview : View buf pos len stdin = I)
    (hR : ReadsN I xs J) (hr14 : t.regs.r14.toBitVec = BitVec.ofNat 64 nde) (tgt : Int64)
    (htgt : neProg.toExecutable.addrOf 162 + -54990 = tgt) :
    Eventually (step1 neProg.toExecutable)
      (GoalE t ra R stdin I xs pe nde k ev len eof buf tgt)
      ⟨t, neProg.toExecutable.addrOf 0⟩ := by
  have hm0 := lm_entry hin.hm
  have hlc := hc.lc
  have hbl := hc.bl
  have hnde := hc.hnde
  have hbc : bufCap = 65536 := rfl
  have go_old : Hid <| ∀ s, Fix t s → Eventually (step1 neProg.toExecutable)
      (GoalE t ra R stdin I xs pe nde k ev len eof buf tgt) ⟨s, neProg.toExecutable.addrOf 160⟩ :=
    ⟨fun s hfx => eventually_weaken _ _ _ _ (fun _ h => Or.inr h) (ne_old s hfx tgt htgt)⟩
  refine ne_entry hin _ go_old ⟨fun s hfx hrcx hr11 h8 => ?_⟩
  refine ne_parse1 s (by rw [hfx.dmem]; exact hm0) hbl hlc hrcx h8 _
    ⟨fun s1 hk1 => go_old.out s1 (Fix.keep hfx hk1)⟩
    ⟨fun s1 i V hk1 hi2 hi7 hsp hacc hnd hV hrcx1 hrax1 => ?_⟩
  have hx0 : 0 < xs.length := by have := hc.xl; have := hc.hk; omega
  obtain ⟨x0, xs', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hx0)
  cases hR with
  | cons hR1 hR2 =>
  obtain ⟨hx', hmid⟩ := fast_reads (by rw [hbl]; exact hlc) (by omega : pos + i < len) hi2 hview
    hR1 (getElem_of_bang (i := pos) (P := IsSpace) (by omega) hsp) hacc
    (getElem_of_bang (i := pos + i) (P := fun b => ¬ IsDigit b) (by omega) hnd)
  subst hmid
  have hd1 : s1.dmem = t.dmem := hk1.dmem.trans hfx.dmem
  have hck := hc.hk
  have hcpe := hc.hpe
  have hr1 : s1.regs.rsp = t.regs.rsp := hk1.rsp.trans hfx.rsp
  refine ne_l73 s1 k pe nde (by omega) (by omega) (by omega) (by omega)
    (by rw [hk1.saved.2.2.2.2.1, hfx.saved.2.2.2.2.1]; exact hr14)
    (by rw [hd1, hr1]; exact lm_k hm0) (by rw [hd1, hr1]; exact lm_pe hm0) _
    ⟨fun s2 hb2 hrax2 hrcx2 hr112 hr82 hr92 hr102 => ?_⟩
  refine ne_loop hc tgt _ 0 (pos + i) V s2 rfl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr82, hr92, hr102,
    ?_, by omega, hV, by rw [hx']; rfl, by have := hc.hk; omega, ReadsN.single hR1, hR2⟩
  · exact hb2.rsp.trans hr1
  · exact hb2.df.trans (hk1.df.trans (hfx.df.trans hin.df))
  · exact saved_trans' hfx.saved (saved_trans' hk1.saved hb2.saved)
  · exact hb2.rom.trans (hk1.rom.trans hfx.rom)
  · rw [hb2.dmem, hd1]; exact sameKeys_refl _
  · rw [List.take_zero, fillE_nil, hb2.dmem, hd1]; exact hm0
  · rw [hrcx2]; exact hrcx1
  · rw [hrax2]; exact hrax1
  · rw [hr112, hk1.r11]; exact hr11

end

end Track3.SpNvReadE
