import Track4.Sp.Fn.T3NvReadE.Body

/-!
# `t3s_nv_read_e` (0x40eb80): the contract

`t3s_nv_read_e` is the callee of `main`'s edge loop (`.L13`, `call` at 0x40119d). Called at the
loop's iteration `k` (slot `16(S) = k`, `S` the caller's `rsp`), it behaves as `m ≥ 0` further
iterations of the loop followed by the `call nv_read` of iteration `k + m`:

* it reads exactly `m + 1` numbers, by `m + 1` successive `nv_read` readings (`ReadsN`, a chain
  of `ReadsAs`, each leaving the input the next one starts from, `inpos` moving as `nv_read`'s);
* `k + (m + 1) ≤ nde`: it never reads beyond what the loop (`nde` iterations in all) would read;
* it stores the first `m` of them in `e[k..k+m)` (`fillE`), sets the slot to `k + m` and returns
  the last one in `rax`, as `nv_read` would at iteration `k + m`.

Its footprint is `InState` (`inpos`, `inlen`, the buffer; through the old `nv_read` on the
fallback, `nv_read`'s), the caller's slots `16(S)` and `96(S)` and the cells of `e` (`EFr`); the
rest of memory (`R`) and the callee-saved registers are kept, nothing is written to the output.
It clobbers `rax`, `rcx`, `rdx`, `rsi`, `r8`..`r11` and the flags (all caller-saved, `SysV.Ret`).
-/

namespace Track3.SpNvReadE

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (ProcSpec cell OS)
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn
open Track3.SpNvRead (In Fix Old nvread_addr old_post)

/-- The precondition: `SysV.Call` with the input state (`I` left) and the caller's loop state
`EFr` (iteration `k`, `S = rsp + 8`) in memory; the remaining `nde - k` numbers `xs` of the loop
readable in order by `nv_read` (`ReadsN I xs J`); `r14 = nde`. -/
def NvReadEPre (I J : List UInt8) (xs : List Int) (pe nde k : Nat) (ev : Nat → Int)
    (R : Mem 64 → Prop) (ra : Int64) (os : OS) (t : MachineData) : Prop :=
  SysV.Call 0 (InState os.stdin I ⋆ (EFr (t.regs.rsp.toBitVec + 8) pe nde k ev ⋆ R)) ra t ∧
    ReadsN I xs J ∧ xs.length = nde - k ∧ k < nde ∧ nde ≤ 2 ^ 32 ∧ pe + 4 * nde ≤ 2 ^ 47 ∧
    t.regs.r14.toBitVec = BitVec.ofNat 64 nde

/-- The postcondition: for some `m` with `k + (m + 1) ≤ nde` (requirement (a)), the input went
through exactly the `m + 1` readings `xs[0..m]` (`ReadsN`, requirement (b)), leaving `I'`; no
output; `e[k..k+m) = xs[0..m)`, slot `16(S) = k + m`; `rax = xs[m]`; `SysV.Ret` (callee-saved
registers, `rsp`, `df`, the rest `R`); read-only memory and the address set unchanged. -/
def NvReadEPost (I : List UInt8) (xs : List Int) (pe nde k : Nat) (ev : Nat → Int)
    (R : Mem 64 → Prop) (ra : Int64) (os : OS) (t : MachineData) (os' : OS) (s : MachineData) :
    Prop :=
  ∃ m I', k + (m + 1) ≤ nde ∧ ReadsN I (xs.take (m + 1)) I' ∧ os'.out = os.out ∧
    SysV.Ret 0 (InState os'.stdin I' ⋆
      (EFr (t.regs.rsp.toBitVec + 8) pe nde (k + m) (fillE ev k (xs.take m)) ⋆ R)) ra t s ∧
    s.regs.rax.toBitVec = BitVec.ofInt 64 (xs.getD m 0) ∧ s.rom = t.rom ∧ SameKeys t.dmem s.dmem

theorem chunk088_eq : chunk088 = neProg := by decide

theorem ne_entry_addr : (letI := chunk088_layout; chunk088.toExecutable.addrOf 0) =
    Int64.ofInt 0x40eb80 := by
  letI := chunk088_layout; decide

theorem ne_old_addr : (letI := chunk088_layout; chunk088.toExecutable.addrOf 162 + -54990) =
    Int64.ofInt 0x4016c0 := by
  letI := chunk088_layout; decide +kernel

theorem body_of_eq : ∀ (q : Program), q = neProg → ∀ [WellFormedLayout q] {t : MachineData}
    {ra : Int64} {R : Mem 64 → Prop} {stdin I J : List UInt8} {xs : List Int} {pe nde k : Nat}
    {ev : Nat → Int} {pos len eof : Nat} {buf : List UInt8},
    In t ra (EFr (t.regs.rsp.toBitVec + 8) pe nde k ev ⋆ R) pos len eof buf →
    Ctx stdin xs pe nde k pos len eof buf → View buf pos len stdin = I → ReadsN I xs J →
    t.regs.r14.toBitVec = BitVec.ofNat 64 nde →
    Eventually (step1 q.toExecutable)
      (GoalE t ra R stdin I xs pe nde k ev len eof buf (q.toExecutable.addrOf 162 + -54990))
      ⟨t, q.toExecutable.addrOf 0⟩ := by
  intro q hq
  subst hq
  intro _ t ra R stdin I J xs pe nde k ev pos len eof buf hin hc hv hR h14
  exact ne_body hin hc hv hR h14 _ rfl

/-- The body in the sparse image, from 0x40eb80. -/
theorem ne_image {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {stdin I J : List UInt8}
    {xs : List Int} {pe nde k : Nat} {ev : Nat → Int} {pos len eof : Nat} {buf : List UInt8}
    (hin : In t ra (EFr (t.regs.rsp.toBitVec + 8) pe nde k ev ⋆ R) pos len eof buf)
    (hc : Ctx stdin xs pe nde k pos len eof buf) (hv : View buf pos len stdin = I)
    (hR : ReadsN I xs J) (h14 : t.regs.r14.toBitVec = BitVec.ofNat 64 nde) :
    Eventually (step1 sparseImage.exe)
      (GoalE t ra R stdin I xs pe nde k ev len eof buf sparseNvRead)
      ⟨t, Int64.ofInt 0x40eb80⟩ := by
  have h := @body_of_eq chunk088 chunk088_eq chunk088_layout t ra R stdin I J xs pe nde k ev pos
    len eof buf hin hc hv hR h14
  rw [ne_entry_addr, ne_old_addr, nvread_addr] at h
  rw [sparseImage_exe]
  exact chunk088_eventually' h

theorem exit_mem {t : MachineData} {R : Mem 64 → Prop} {pe nde c p len eof : Nat}
    {ev : Nat → Int} {buf : List UInt8} {stdin I : List UInt8} {m : Mem 64}
    (hbl : buf.length = bufCap) (hp : p ≤ len) (hlc : len ≤ bufCap) (he1 : eof ≤ 1)
    (hee : eof ≠ 0 → stdin = []) (hv : View buf p len stdin = I)
    (h : m =⋆ IMem (Owned 8 t.regs.rsp.toBitVec ⋆ (cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆
      LG t R pe nde ev)) p len eof buf) :
    m =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆
      (InState stdin I ⋆ (EFr (t.regs.rsp.toBitVec + 8) pe nde c ev ⋆ R))) := by
  have h1 : m =⋆ InState stdin I ⋆ (Owned 8 t.regs.rsp.toBitVec ⋆
      (cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆ LG t R pe nde ev)) := by
    refine InState.intro p len eof buf hbl hp hlc he1 hee hv ?_
    unfold IMem at h; ecancel
  have e : (Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆
      (InState stdin I ⋆ (EFr (t.regs.rsp.toBitVec + 8) pe nde c ev ⋆ R)))) =
      (InState stdin I ⋆ (Owned 8 t.regs.rsp.toBitVec ⋆
        (cell 8 (t.regs.rsp.toBitVec + 24) (c : Int) ⋆ LG t R pe nde ev))) := by
    unfold EFr LG; rw [a8_16, a8_96]; ac_rfl
  rw [e]; exact h1

/-- **`t3s_nv_read_e`'s contract** at 0x40eb80. -/
theorem t3s_nv_read_e_spec (I J : List UInt8) (xs : List Int) (pe nde k : Nat) (ev : Nat → Int)
    (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage (Int64.ofInt 0x40eb80) ra (NvReadEPre I J xs pe nde k ev R ra)
      (NvReadEPost I xs pe nde k ev R ra) := by
  rintro os t ⟨⟨hal, hdf, hm⟩, hR, hxl, hk, hnde, hpe, hr14⟩
  have h1 : t.dmem =⋆ InState os.stdin I ⋆
      RdG ra (EFr (t.regs.rsp.toBitVec + 8) pe nde k ev ⋆ R) t := by unfold RdG; ecancel
  obtain ⟨pos, len, eof, buf, hbl, hpl, hlc, he1, hee, hview, h2⟩ := InState.elim h1
  have h3 : t.dmem =⋆ IMem (RdG ra (EFr (t.regs.rsp.toBitVec + 8) pe nde k ev ⋆ R) t) pos len eof
      buf := by unfold IMem; ecancel
  have hin : In t ra (EFr (t.regs.rsp.toBitVec + 8) pe nde k ev ⋆ R) pos len eof buf :=
    ⟨hdf, h3, hbl, hpl, hlc⟩
  have hc : Ctx os.stdin xs pe nde k pos len eof buf :=
    ⟨hbl, hpl, hlc, he1, hee, hnde, hpe, hk, hxl⟩
  refine Track4.lift (ne_image hin hc hview hR hr14) fun st hst => ?_
  rcases hst with ⟨m, p, V, r, hkm, hp, hV, -, hrd, hr, hpc, hrsp, hdf', hsv, hrom, hrax, hmem,
    hkeys⟩ | ⟨hpc, hfx⟩
  · refine .done _ ⟨rfl, hpc, m, View buf p len os.stdin, hkm, hrd, rfl,
      ⟨hrsp, hdf', hsv, exit_mem hbl hp hlc he1 hee rfl hmem⟩, ?_, hrom, hkeys⟩
    rw [hrax, hr, ← hV, BitVec.ofInt_natCast]
  · obtain ⟨d, pc⟩ := st
    simp only at hpc hfx
    subst hpc
    have hx0 : 0 < xs.length := by omega
    obtain ⟨x0, xs', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hx0)
    cases hR with
    | cons hR1 hR2 =>
    refine Track4.ProcSpec.call (sparse_nv_read_spec I _ x0
        (EFr (t.regs.rsp.toBitVec + 8) pe nde k ev ⋆ R) ra)
      ⟨⟨?_, hfx.df.trans hdf, by rw [hfx.dmem, hfx.rsp]; exact hm⟩, hR1⟩ ?_
    · show d.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hfx.rsp]; exact hal
    · intro os' s hpost
      obtain ⟨hout, hret, hrax, hrom, hkeys⟩ := old_post hfx hpost
      refine .done _ ⟨rfl, rfl, 0, _, by omega, ReadsN.single hR1, hout, ?_, hrax, hrom, hkeys⟩
      rw [List.take_zero, fillE_nil]; exact hret

end Track3.SpNvReadE
