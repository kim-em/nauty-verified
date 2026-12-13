import Track4.Sp.Fn.RefineSg.DistCMinE

/-!
# `TailSeg` (1371-1525): the model side and the program points

The tail of a distance split with more than two fragments (`Count.tail … true σ v2 v3`,
`last ≠ v3`): `lab[v3..last)` sorted by `HITS` (`sortindirect`, 1382), `v2` queued, `big`
(1399-1405, 1520-1522), the later fragments (`fragStep`, the loop `L40bfee` 1411-1473 with the
run loop `L40c085` 1452-1456/1445-1451), `replace` (1474-1506, 1517-1519).

Program points: `DK` (`sortindirect`'s entry), `DR` (1383, back from it), `DtFH` (1411, the loop
head: `DQ` is `DM` but slot `0x24`, which holds `-1`/`nactive` on the first entry), `DtRH` (1452,
the run loop at `k`), `DtRE` (1457, the run ended at `k`), `S1507` (a singleton fragment), `FJ`
(1470), `DtFX` (1474, the loop's exit).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (install2 tail big fragStep runStep fragLit replace
  fragLit_eq)
open NautyVerified.Spec.SortC (iterF)

set_option linter.unusedSimpArgs false

/-! ## The model -/

section Model
variable {n : Nat}

/-- The sorted `lab`. -/
abbrev dtL (σ : RefineSt n) (v3 last : Nat) : Array Nat :=
  Hex.GraphIso.Nauty.Sparse.Sort.indirect σ.lab σ.hits v3 (last - v3)

/-- After the sort, `v2` queued. -/
abbrev dtS (σ : RefineSt n) (v2 v3 last : Nat) : RefineSt n :=
  ({ σ with lab := dtL σ v3 last }).push v2

/-- The loop's start `(s, bigpos, bigsize, k)`. -/
abbrev dtB (first : Nat) (σ : RefineSt n) (v2 v3 last : Nat) :
    RefineSt n × Option Nat × Nat × Nat :=
  ((big first true (dtS σ v2 v3 last) v2 v3).1, (big first true (dtS σ v2 v3 last) v2 v3).2.1,
    (big first true (dtS σ v2 v3 last) v2 v3).2.2, v3 - 1)

/-- The loop's result. -/
abbrev dtR (level first : Nat) (σ : RefineSt n) (v2 v3 last : Nat) :
    RefineSt n × Option Nat × Nat × Nat :=
  iterF (fragStep level last true) (last - v3) (dtB first σ v2 v3 last)

theorem dt_tail_eq (level first last : Nat) (σ : RefineSt n) (v2 v3 : Nat) (h : last ≠ v3) :
    tail level first last true σ v2 v3 =
      replace first true (dtR level first σ v2 v3 last).1 (dtR level first σ v2 v3 last).2.1 := by
  have hb : (last == v3) = false := by simp [h]
  unfold tail
  rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, fragLit_eq]

/-- The fragment at `k + 1` before its run: `ptn[k]` closed, counted, hashed, `k + 1` queued. -/
abbrev dtPre (level : Nat) (s : RefineSt n) (k : Nat) : RefineSt n :=
  (({ s with ptn := s.ptn.set! k level, numcells := s.numcells + 1 }).hash k).push (k + 1)

/-- The fragment from `l` after its run ended at `r.2`. -/
def dtPost (l : Nat) (bp : Option Nat) (bs : Nat) (r : RefineSt n × Nat) :
    RefineSt n × Option Nat × Nat × Nat :=
  let s := { r.1 with cellend := r.1.cellend.set! l r.2 }
  if r.2 - l + 1 == 1 then ({ s with cellstart := s.cellstart.set! s.lab[l]! n }, bp, bs, r.2)
  else
    let s := { s with cellstart := s.cellstart.set! s.lab[l]! l }
    if r.2 - l + 1 > bs then (s, some (s.queue.size - 1), r.2 - l + 1, r.2)
    else (s, bp, bs, r.2)

theorem dt_fragStep (level last : Nat) (s : RefineSt n) (bp : Option Nat) (bs k : Nat)
    (hk : ¬ k ≥ last - 1) :
    fragStep level last true (s, bp, bs, k) =
      .yield (dtPost (k + 1) bp bs
          (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!) (last - 1 - (k + 1))
            (dtPre level s k, k + 1))) := by
  simp only [fragStep, dtPost, hk, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  rw [apply_ite (f := ForInStep.yield), apply_ite (f := ForInStep.yield)]
  rfl

theorem dt_frag_next (level last : Nat) (s : RefineSt n) (bp : Option Nat) (bs k : Nat)
    (hk : ¬ k ≥ last - 1) (F : Nat) :
    iterF (fragStep level last true) (F + 1) (s, bp, bs, k) =
      iterF (fragStep level last true) F
        (dtPost (k + 1) bp bs
          (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!) (last - 1 - (k + 1))
            (dtPre level s k, k + 1))) := by
  simp only [iterF]
  rw [dt_fragStep level last s bp bs k hk]

theorem dt_frag_done (level last : Nat) (st : RefineSt n × Option Nat × Nat × Nat)
    (h : st.2.2.2 ≥ last - 1) : ∀ F, iterF (fragStep level last true) F st = st
  | 0 => rfl
  | F + 1 => by
    obtain ⟨s, bp, bs, k⟩ := st
    simp only at h
    simp only [iterF, fragStep, h, ↓reduceIte]

theorem dt_run_stop (l w : Nat) (s : RefineSt n) (k F : Nat)
    (h : s.hits[s.lab[k + 1]!]! ≠ w) : iterF (runStep l w) (F + 1) (s, k) = (s, k) := by
  simp only [iterF, runStep, bne_iff_ne, ne_eq, h, not_false_eq_true, ↓reduceIte]

theorem dt_run_go (l w : Nat) (s : RefineSt n) (k F : Nat)
    (h : s.hits[s.lab[k + 1]!]! = w) : iterF (runStep l w) (F + 1) (s, k) =
      iterF (runStep l w) F ({ s with cellstart := s.cellstart.set! s.lab[k + 1]! l }, k + 1) := by
  simp only [iterF, runStep, h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- The run loop keeps everything but the cell starts. -/
theorem dt_run_fields (l w : Nat) : ∀ (F : Nat) (s : RefineSt n) (k : Nat),
    ∃ cs, (iterF (runStep l w) F (s, k)).1 = { s with cellstart := cs } ∧
      cs.size = s.cellstart.size ∧ k ≤ (iterF (runStep l w) F (s, k)).2 ∧
      (iterF (runStep l w) F (s, k)).2 ≤ k + F
  | 0, s, k => ⟨s.cellstart, rfl, rfl, Nat.le_refl _, show k ≤ k + 0 by omega⟩
  | F + 1, s, k => by
    by_cases hc : s.hits[s.lab[k + 1]!]! = w
    · rw [dt_run_go l w s k F hc]
      obtain ⟨cs, h1, h2, h3, h4⟩ := dt_run_fields l w F
        { s with cellstart := s.cellstart.set! s.lab[k + 1]! l } (k + 1)
      exact ⟨cs, h1, by rw [h2]; simp, by omega, by omega⟩
    · rw [dt_run_stop l w s k F hc]
      exact ⟨s.cellstart, rfl, rfl, Nat.le_refl _, by omega⟩

/-- The queue only grows in the loop. -/
theorem dt_frag_qmono (level last : Nat) : ∀ (F : Nat) (st : RefineSt n × Option Nat × Nat × Nat),
    st.1.queue.size ≤ (iterF (fragStep level last true) F st).1.queue.size
  | 0, _ => Nat.le_refl _
  | F + 1, ⟨s, bp, bs, k⟩ => by
    by_cases hk : k ≥ last - 1
    · rw [dt_frag_done level last _ hk]; exact Nat.le_refl _
    · rw [dt_frag_next level last s bp bs k hk F]
      refine Nat.le_trans ?_ (dt_frag_qmono level last F _)
      obtain ⟨cs, h1, -, -, -⟩ := dt_run_fields (k + 1) s.hits[s.lab[k + 1]!]! (last - 1 - (k + 1))
        (dtPre level s k) (k + 1)
      unfold dtPost
      simp only [h1]
      split
      · simp [RefineSt.push, RefineSt.hash]
      · split <;> simp [RefineSt.push, RefineSt.hash]

/-- `bigpos` as the C's `int` (`-1` for none). -/
def bpI : Option Nat → Int
  | none => -1
  | some p => (p : Int)

/-- The model facts the fragment loop keeps (`L`, `H`: the sorted `lab`, the keys). -/
structure FI (n : Nat) (L H : Array Nat) (st : RefineSt n × Option Nat × Nat × Nat) : Prop where
  lab : st.1.lab = L
  hits : st.1.hits = H
  cs : st.1.cellstart.size = n
  ps : st.1.ptn.size = n
  qe : ∀ i < st.1.queue.size, st.1.queue[i]! < n
  bp : ∀ p, st.2.1 = some p → p < st.1.queue.size
  bs : st.2.2.1 ≤ n

theorem push_get! (q : Array Nat) (v i : Nat) (hi : i < q.size + 1) :
    (q.push v)[i]! = if i < q.size then q[i]! else v := by
  by_cases h : i < q.size
  · rw [if_pos h, getElem!_pos (q.push v) i (by simp; omega), getElem!_pos q i h,
      Array.getElem_push_lt]
  · rw [if_neg h, getElem!_pos (q.push v) i (by simp; omega)]
    have : i = q.size := by omega
    subst this; simp

end Model

/-! ## The program points -/

/-- `DM` but slot `0x24` (`nactive`): the rest of `Rep` as for `nactive = queue.size`. -/
structure DQ (t : MachineData) (P : RP) (s : RefineSt P.n) (V : BV) (m : MachineData) :
    Prop where
  at_ : At t P V m
  rep : Rep P { V with fr := setF V.fr .s24 (s.queue.size : Int) } s
  hits : ∀ v < P.n, V.w3 v = (s.hits[v]! : Int)
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 s.longcode
  lc : s.longcode < 2 ^ 31
  lab : m.regs.r12.toBitVec = P.pl
  act : m.regs.r15.toBitVec = P.pact
  level : m.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  hitsp : m.regs.rcx.toBitVec = P.p3
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.pp
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.p2

/-- A `Rep` with another slot `0x24`. -/
theorem rep_s24 {P : RP} {V V' : BV} {s : RefineSt P.n} (h : Rep P V s)
    (e : V' = { V with fr := V'.fr }) (h24 : BitVec.ofInt 32 (V'.fr .s24) = BitVec.ofNat 32 s.queue.size) :
    Rep P V' s := by
  rw [e]
  exact ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h24,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

theorem DM.toDQ {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DM t P s V m) : DQ t P s V m :=
  ⟨h.at_, rep_s24 h.rep rfl (by simp only [setF, ↓reduceIte, pk_ofInt32_nat]), h.hits, h.code,
    h.lc, h.lab, h.act, h.level, h.hitsp, h.s18, h.s30⟩

theorem DQ.toDM {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DQ t P s V m) (h24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 s.queue.size) :
    DM t P s V m :=
  ⟨h.at_, rep_s24 h.rep rfl h24, h.hits, h.code, h.lc, h.lab, h.act, h.level, h.hitsp, h.s18,
    h.s30⟩

/-- The registers and slots of the fragment loop: `ebp = bigpos`, slot `0x28` (low half) =
`bigsize`, slot `0x38` = `CELLSTART`, slot `0x10` (low half) = `last - 1`, `r13d = first`,
`r14d = last`. -/
structure FRegs (P : RP) (first last : Nat) (bp : Option Nat) (bs : Nat) (V : BV)
    (m : MachineData) : Prop where
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofInt 32 (bpI bp)
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 bs
  s38 : BitVec.ofInt 64 (V.fr .s38) = P.p1
  s10 : BitVec.ofInt 32 (V.fr .s10) = BitVec.ofNat 32 (last - 1)
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last

/-- **The fragment loop's head `L40bfee` (1411)** at `st = (s, bigpos, bigsize, k)`:
`ebx = k`, `rsi = queue.size`. -/
structure DtFH (t : MachineData) (P : RP) (first last : Nat)
    (st : RefineSt P.n × Option Nat × Nat × Nat) (V : BV) (m : MachineData) : Prop where
  dq : DQ t P st.1 V m
  fr : FRegs P first last st.2.1 st.2.2.1 V m
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.2.2.2
  rsi : m.regs.rsi.toBitVec = BitVec.ofNat 64 st.1.queue.size

/-- **The run loop `L40c085` (1452)** of the fragment from `l` with key `w`, at `k`:
`rdx = k`, `eax = l`, `r10d = w`, `r9 = &lab[l]`, `rsi = r11d = ` its queue place. -/
structure DtRH (t : MachineData) (P : RP) (first last : Nat) (bp : Option Nat) (bs l w k : Nat)
    (s : RefineSt P.n) (V : BV) (m : MachineData) : Prop where
  dm : DM t P s V m
  fr : FRegs P first last bp bs V m
  rdx : m.regs.rdx.toBitVec = BitVec.ofNat 64 k
  rax : m.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 l
  r10 : m.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 w
  r9 : m.regs.r9.toBitVec = P.pl + BitVec.ofNat 64 (4 * l)
  rsi : m.regs.rsi.toBitVec = BitVec.ofNat 64 (s.queue.size - 1)
  r11 : m.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (s.queue.size - 1)

/-- **The run's end `L40c092` (1457)**, the run `[l, k]`: `ebx = k`. -/
structure DtRE (t : MachineData) (P : RP) (first last : Nat) (bp : Option Nat) (bs l k : Nat)
    (s : RefineSt P.n) (V : BV) (m : MachineData) : Prop where
  dm : DM t P s V m
  fr : FRegs P first last bp bs V m
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 k
  rax : m.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 l
  r9 : m.regs.r9.toBitVec = P.pl + BitVec.ofNat 64 (4 * l)
  rsi : m.regs.rsi.toBitVec = BitVec.ofNat 64 (s.queue.size - 1)
  r11 : m.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (s.queue.size - 1)

/-- **A singleton fragment `L40c14c` (1507)** at `l` (`ebx = l`, `rdi = 4 lab[l]`). -/
structure S1507 (t : MachineData) (P : RP) (first last : Nat) (bp : Option Nat) (bs l : Nat)
    (s : RefineSt P.n) (V : BV) (m : MachineData) : Prop where
  dm : DM t P s V m
  fr : FRegs P first last bp bs V m
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 l
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * s.lab[l]!)
  rsi : m.regs.rsi.toBitVec = BitVec.ofNat 64 (s.queue.size - 1)

/-- **After a fragment, `L40c0c3` (1470)**, at `st = (s, bigpos, bigsize, k)`: `ebx = k`,
`rsi = queue.size - 1`. -/
structure FJ (t : MachineData) (P : RP) (first last : Nat)
    (st : RefineSt P.n × Option Nat × Nat × Nat) (V : BV) (m : MachineData) : Prop where
  dm : DM t P st.1 V m
  fr : FRegs P first last st.2.1 st.2.2.1 V m
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.2.2.2
  rsi : m.regs.rsi.toBitVec = BitVec.ofNat 64 (st.1.queue.size - 1)

/-- **The loop's exit (1474)**: `ebp = bigpos`. -/
structure DtFX (t : MachineData) (P : RP) (first last : Nat) (s : RefineSt P.n) (bp : Option Nat)
    (V : BV) (m : MachineData) : Prop where
  dm : DM t P s V m
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofInt 32 (bpI bp)
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last

/-- The spilled values across the `sortindirect` call: slot `0x70` = `level`, `0x48` (low
half) = `nactive + 1`, `0x40` (low half) = `v2 - first`, `0x28` = `&ACTIVE[nactive]`, `0x38` =
`HITS`, `0x10` (low half) = `last - 1`; `ebx = v3`, `ebp = v2`, `r13d = first`, `r14d = last`,
`r12 = lab`, `r15 = active`. -/
structure Spill (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV) (m : MachineData) :
    Prop where
  s70 : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 P.level
  s48 : BitVec.ofInt 32 (V.fr .s48) = BitVec.ofNat 32 (σ.queue.size + 1)
  s40 : BitVec.ofInt 32 (V.fr .s40) = BitVec.ofNat 32 (v2 - first)
  s28 : BitVec.ofInt 64 (V.fr .s28) = P.p2 + BitVec.ofNat 64 (4 * σ.queue.size)
  s38 : BitVec.ofInt 64 (V.fr .s38) = P.p3
  s10 : BitVec.ofInt 32 (V.fr .s10) = BitVec.ofNat 32 (last - 1)
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.pp
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.p2
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 σ.longcode
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 v3
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last
  lab : m.regs.r12.toBitVec = P.pl
  act : m.regs.r15.toBitVec = P.pact

/-- The body but item 0's top 8 bytes (the return-address slot `r - 192`). -/
def DSB (P : RP) (V : BV) : Mem 64 → Prop := Owned 720 (P.r - 912#64) ⋆ rest P V 0

theorem dsb_body_eq (P : RP) (V : BV) : Body P V = Owned 8 (P.r - 192#64) ⋆ DSB P V := by
  rw [body_focus P V 0 (by decide)]
  have e0 : (items P V)[0]'(by simp [items]) = Owned 728 (P.r - 912#64) := rfl
  rw [e0, show (728 : Nat) = 720 + 8 from rfl, Owned.split 720 8 _ (by omega),
    show P.r - 912#64 + BitVec.ofNat 64 720 = P.r - 192#64 by bv_omega]
  unfold DSB; ac_rfl

/-- **At `sortindirect`'s entry** (from 1382, back to `ret`). -/
structure DK (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV)
    (ret : Int64) (m : MachineData) : Prop where
  rsp : m.regs.rsp.toBitVec = P.r - 192#64
  df : m.df = false
  fr : FrOk t P V.fr
  mem : m.dmem =⋆ RetCell ret (P.r - 192#64) ⋆ DSB P V
  rep : Rep P V σ
  hits : ∀ v < P.n, V.w3 v = (σ.hits[v]! : Int)
  lc : σ.longcode < 2 ^ 31
  sp : Spill P σ first v2 v3 last V m
  rdi : m.regs.rdi.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3)
  rsi : m.regs.rsi.toBitVec = P.p3
  rdx : m.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (last - v3)

/-- **Back from `sortindirect` (1383)**: `lab` sorted. -/
structure DR (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV)
    (m : MachineData) : Prop where
  at_ : At t P V m
  rep : Rep P V { σ with lab := dtL σ v3 last }
  hits : ∀ v < P.n, V.w3 v = (σ.hits[v]! : Int)
  lc : σ.longcode < 2 ^ 31
  sp : Spill P σ first v2 v3 last V m

end Track4.Sp.Fn.RefineSg
