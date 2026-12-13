import Track4.Sp.Fn.Distvals.Entry
import Track4.Sp.Fn.Distvals.Quad

/-!
# `distvals`: `dist[i] = n` for `i < n`, `work4[0] = v0`, `dist[v0] = 0`

From index 31 (after the prologue) to the BFS loop head (index 71, `r10 = 1`, `edi = 1`) or,
for `n = 1`, to the exit (index 106). `n ≤ 3` takes the scalar tail only (index 132); otherwise
the SSE loop (`qstep`, `qloop`: `movups` of four copies of `n`, `splat_bytes`) fills
`4 * (n / 4)` cells and the tail (`t52`, `t57`) the rest. `fill_spec` is the composite.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

attribute [local instance] chunk059_layout

theorem u64_ofNat' (x : UInt64) (k : Nat) : BitVec.ofNat k x.toNat = x.toBitVec.setWidth k := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

/-- Normalise a value. -/
macro "vnorm" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero,
  BitVec.ofNat_toNat, BitVec.setWidth_eq, u64_ofNat', ofInt_ofBytes_toBytes 32 4 rfl,
  ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, BitVec.setWidth_setWidth_of_le,
  Nat.le_refl])

theorem dv_lea (x : BitVec 64) (n : Nat) (hx : x.setWidth 32 = BitVec.ofNat 32 n) (hn0 : 0 < n) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (x + BitVec.ofInt 64 (-1 : Int64).toInt))) =
      BitVec.ofNat 32 (n - 1) := by
  have e1 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := rfl
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), e1, BitVec.setWidth_add _ _ (by omega), hx,
    show BitVec.setWidth 32 (-1#64) = -1#32 from rfl,
    show n = (n - 1) + 1 by omega, BitVec.ofNat_add, show n - 1 + 1 - 1 = n - 1 by omega,
    BitVec.add_assoc, show (BitVec.ofNat 32 1) + -1#32 = 0#32 from rfl, BitVec.add_zero,
    BitVec.setWidth_eq]

set_option maxHeartbeats 1000000 in
/-- Index 31: `lea -1(%rbp), %eax` (the post names the new state). -/
theorem f31 (s : MachineData) (n : Nat) (hr : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn0 : 0 < n) :
    Eventually (step1 chunk059.toExecutable) (fun st => st.pc = chunk059.toExecutable.addrOf 32 ∧
      ∃ v : UInt64, st.data = { s with regs := { s.regs with rax := v } } ∧
        v.toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1)) ⟨s, chunk059.toExecutable.addrOf 31⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  exact .done _ ⟨rfl, _, rfl, dv_lea _ n hr hn0⟩

/-- `cmp b, a; jbe` (32-bit): `a ≤ b` unsigned. -/
theorem be_cond32 (a b : BitVec 32) :
    ((a - b).unsigned != a.unsigned - b.unsigned || a - b == BitVec.zero 32) =
      decide (a.toNat ≤ b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat ≤ b.toNat
  · simp only [h, decide_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    by_cases he : a.toNat = b.toNat
    · right; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    · left; simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
  · simp only [h, decide_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
      ne_eq]
    refine ⟨?_, ?_⟩
    · simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    · intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub] at this; omega

set_option maxHeartbeats 2000000 in
/-- Index 32: `cmp $2, %eax; jbe` (`n ≤ 3` to index 132). -/
theorem f32 (s : MachineData) (n : Nat) (hr : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1))
    (hn0 : 0 < n) (hn : n < 2 ^ 30) :
    Eventually (step1 chunk059.toExecutable) (fun st =>
      st.pc = chunk059.toExecutable.addrOf (if n ≤ 3 then 132 else 34) ∧
      ∃ f : StatusFlags, st.data = { s with status := f }) ⟨s, chunk059.toExecutable.addrOf 32⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 (n - 1) - BitVec.ofNat 32 2 := by
    vnorm <;> (try rw [hr]) <;> rfl
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  rw [u64_ofNat', hr, show (2#32) = BitVec.ofNat 32 2 from rfl, be_cond32]
  have e2 : (BitVec.ofNat 32 (n - 1)).toNat = n - 1 := by simp; omega
  rw [e2, show (BitVec.ofNat 32 2).toNat = 2 from rfl]
  by_cases h3 : n ≤ 3
  · simp only [decide_eq_true (show n - 1 ≤ 2 by omega), ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by rw [if_pos h3], _, rfl⟩
  · simp only [decide_eq_false (show ¬ n - 1 ≤ 2 by omega), Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by rw [if_neg h3], _, rfl⟩
theorem ckpt' {exe : Kraken.Executable Instr ConstExpr} {P : MachineState → Prop} {d : MachineData}
    {pc : Int64} (h : ∀ s', s' = d → Eventually (step1 exe) P ⟨s', pc⟩) :
    Eventually (step1 exe) P ⟨d, pc⟩ := h d rfl

/-- An opaque continuation (so that `kstep` leaves it alone). -/
def Hd (p : Prop) : Prop := p

theorem S31.of_regs {r sg pd : BitVec 64} {L : SgLoc} {n v0 : Nat} {q : Int} {s s' : MachineData}
    (h : S31 r sg pd L n v0 q s) (e1 : s'.regs = s.regs) (e2 : s'.df = s.df) :
    S31 r sg pd L n v0 q s' :=
  ⟨e2 ▸ h.df, e1 ▸ h.rsp, e1 ▸ h.rbp, e1 ▸ h.rbx, e1 ▸ h.r15, e1 ▸ h.r13, e1 ▸ h.r14, e1 ▸ h.r12,
    e1 ▸ h.r9⟩

theorem S31.of_regs' {r sg pd : BitVec 64} {L : SgLoc} {n v0 : Nat} {q : Int} {s s' : MachineData}
    (h : S31 r sg pd L n v0 q s) (e1 : s'.regs.rbx = s.regs.rbx) (e2 : s'.regs.rbp = s.regs.rbp)
    (e3 : s'.regs.rsp = s.regs.rsp) (e4 : s'.regs.r15 = s.regs.r15) (e5 : s'.regs.r13 = s.regs.r13)
    (e6 : s'.regs.r14 = s.regs.r14) (e7 : s'.regs.r12 = s.regs.r12) (e8 : s'.regs.r9 = s.regs.r9)
    (e9 : s'.df = s.df) : S31 r sg pd L n v0 q s' :=
  ⟨e9 ▸ h.df, e3 ▸ h.rsp, e2 ▸ h.rbp, e1 ▸ h.rbx, e4 ▸ h.r15, e5 ▸ h.r13, e6 ▸ h.r14, e7 ▸ h.r12,
    e8 ▸ h.r9⟩

theorem dsp16 : BitVec.ofInt 64 (Int64.toInt 16) = 16#64 := by decide

set_option maxHeartbeats 1000000 in
/-- Index 132: `xor %eax, %eax; jmp` to index 52. -/
theorem f132 (s : MachineData) :
    Eventually (step1 chunk059.toExecutable) (fun st => st.pc = chunk059.toExecutable.addrOf 52 ∧
      ∃ (v : UInt64) (f : StatusFlags), st.data = { s with regs := { s.regs with rax := v }, status := f } ∧
        v.toBitVec.setWidth 32 = BitVec.ofNat 32 0) ⟨s, chunk059.toExecutable.addrOf 132⟩ := by
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, _, _, rfl, ?_⟩
  vnorm
  simp

/-- The SSE loop head (index 43) after `j` blocks of four. -/
structure QL (r sg pd : BitVec 64) (L : SgLoc) (n v0 : Nat) (q : Int) (j : Nat) (s : MachineData) :
    Prop where
  base : S31 r sg pd L n v0 q s
  rax : s.regs.rax.toBitVec = pd + BitVec.ofNat 64 (16 * j)
  rdx : s.regs.rdx.toBitVec = pd + BitVec.ofNat 64 (16 * (n / 4))
  xmm : Int.toBytes 16 (BitVec.ofNat 128 s.zmms.zmm0.toNat).toInt = quadB (fun _ => (n : Int)) 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 34 to 42: the splat of `n` into `xmm0` and the loop bounds. -/
theorem f34 (r sg pd : BitVec 64) (L : SgLoc) {n : Nat} (v0 : Nat) (q : Int)
    (Q : MachineState → Prop) (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hn : n < 2 ^ 30) (hn4 : 4 ≤ n)
    (K : ∀ s', QL r sg pd L n v0 q 0 s' → s'.dmem = s.dmem →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 43⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 34⟩ := by
  have hrbp := hS.rbp
  sym =>
  kstep 4
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 2
  tactic =>
  refine K _ ⟨⟨hS.df, hS.rsp, hS.rbp, hS.rbx, hS.r15, hS.r13, hS.r14, hS.r12, hS.r9⟩, ?_, ?_, ?_⟩ rfl
  · vnorm
    rw [hS.rbx]; simp
  · vnorm
    have h1 : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
        ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec))).ushiftRight
          2)) - 1#32) <<< 4 = BitVec.ofNat 64 (16 * (n / 4 - 1)) := by
      have hb : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n))) =
          BitVec.ofNat 32 n := by
        apply BitVec.eq_of_toNat_eq; simp <;> omega
      rw [hrbp, hb, BitVec.ushiftRight_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      omega
    rw [h1, toInt_ofNat64 (by omega)]
    simp only [Int.natCast_one, Int.mul_one]
    rw [BitVec.ofInt_natCast, hS.rbx, dsp16, BitVec.add_assoc, show (16#64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add]
    congr 2; omega
  · vnorm
    rw [setWidth_replaceLow (w := 512) (n := 128) s.zmms.zmm0 _ (by decide)]
    refine splat_bytes _ n (by omega) ?_
    rw [setWidth_replaceLow (w := 512) (n := 128) s.zmms.zmm1 _ (by decide), hrbp]
    apply BitVec.eq_of_toNat_eq
    simp

/-- `dist` with its first `k` cells `n`. -/
def fillD (n k : Nat) (D : Nat → Int) : Nat → Int := fun i => if i < k then (n : Int) else D i

theorem fillD_zero (n : Nat) (D : Nat → Int) : fillD n 0 D = D := by
  funext i; simp [fillD]

theorem fillD_quad (n j : Nat) (D : Nat → Int) :
    (fun q => if 4 * j ≤ q ∧ q < 4 * j + 4 then (n : Int) else fillD n (4 * j) D q) =
      fillD n (4 * (j + 1)) D := by
  funext q; simp only [fillD]
  by_cases h1 : 4 * j ≤ q ∧ q < 4 * j + 4
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : q < 4 * j
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem fillD_succ (n k : Nat) (D : Nat → Int) : upd (fillD n k D) k n = fillD n (k + 1) D := by
  funext q; simp only [upd, fillD]
  by_cases h : q = k
  · subst h; simp
  · rw [if_neg h]
    by_cases h2 : q < k
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

section Mem16
variable {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {n : Nat}
  {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {pd : BitVec 64} {Dm : Nat → Int}
  {dcap : Nat} {qSz q : Int} {Qm : Nat → Int} {R : Mem 64 → Prop}

theorem dist_load16 (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) {i : Nat}
    (hi : i + 4 ≤ dcap) : ∃ F, m =⋆ Eq ((quadB Dm i).At (cellAddr 4 pd i)) ⋆ F := by
  have hF := rest_load (P := CellsAt 4 pd Dm dcap) (by unfold DX at h; exact h)
  rw [cells_quad pd Dm hi, sep_assoc] at hF
  exact ⟨_, hF⟩

theorem dist_store16 (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) {i : Nat}
    (hi : i + 4 ≤ dcap) (wF : Nat → Int) {a : BitVec 64} (ha : a = cellAddr 4 pd i) {k : Nat}
    (hk : k = 16) (v : Int) (hv : Int.toBytes 16 v = quadB wF i) :
    m.storeInt a k v =⋆ BodyMem r vs ra
      (DX G sg L pd (fun q => if i ≤ q ∧ q < i + 4 then wF q else Dm q) dcap qSz q Qm R) := by
  subst ha hk
  unfold DX at h ⊢
  exact rest_store h fun _ hg => store_quad hg hi wF v hv

theorem dist_store' (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) {i : Nat}
    (hi : i < dcap) {a : BitVec 64} {v w : Int} (ha : a = cellAddr 4 pd i) (hv : v = w) :
    m.storeInt a 4 v =⋆ BodyMem r vs ra (DX G sg L pd (upd Dm i w) dcap qSz q Qm R) := by
  subst hv; exact dist_store h hi ha v

theorem q_store' (h : m =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) {i : Nat}
    (hi : i < qSz.toNat) {a : BitVec 64} {v w : Int} (ha : a = cellAddr 4 (BitVec.ofInt 64 q) i)
    (hv : v = w) :
    m.storeInt a 4 v =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q (upd Qm i w) R) := by
  subst hv; exact q_store h hi ha v

end Mem16

theorem quadB_const (k : Int) (i : Nat) : quadB (fun _ => k) i = quadB (fun _ => k) 0 := rfl

theorem pd16 (pd : BitVec 64) (j : Nat) : pd + BitVec.ofNat 64 (16 * j) = cellAddr 4 pd (4 * j) := by
  rw [cellAddr]; congr 2; omega

theorem addNat_inj {pd : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (pd + BitVec.ofNat 64 a = pd + BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [decide_eq_decide, BitVec.add_right_inj]
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact this
  · intro h; rw [h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One iteration of the SSE loop (index 43): `movups %xmm0, (%rax); add $16, %rax; cmp; jne`. -/
theorem qstep (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)
    (j : Nat) (hj : j < n / 4) (hnd : n ≤ dcap) (hpd : pd.toNat + 4 * dcap ≤ 2 ^ 47)
    (s : MachineData) (hQ : QL r sg pd L n v0 q j s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * j) D) dcap qSz q Qm R))
    (K : ∀ s', QL r sg pd L n v0 q (j + 1) s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * (j + 1)) D) dcap qSz q Qm R)) →
      Eventually (step1 chunk059.toExecutable) Q
        ⟨s', chunk059.toExecutable.addrOf (if j + 1 < n / 4 then 43 else 48)⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 43⟩ := by
  have hi : 4 * j + 4 ≤ dcap := by omega
  obtain ⟨F, hF⟩ := dist_load16 hm hi
  have hrax := hQ.rax
  have hrdx := hQ.rdx
  have hxmm := hQ.xmm
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr; rw [hrax, pd16]
  case h_len => exact quadB_length _ _
  kstep 0
  tactic =>
  refine ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * (j + 1)) D) dcap qSz q Qm R) := by
    subst hs
    rw [← fillD_quad]
    refine dist_store16 hm hi (fun _ => (n : Int)) ?_ rfl _ ?_
    · kaddr; rw [hrax, pd16]
    · rw [hxmm]; rfl
  have hS' : S31 r sg pd L n v0 q s' := by
    subst hs; have b := hQ.base; exact ⟨b.df, b.rsp, b.rbp, b.rbx, b.r15, b.r13, b.r14, b.r12, b.r9⟩
  have hra : s'.regs.rax.toBitVec = pd + BitVec.ofNat 64 (16 * j) := by subst hs; exact hrax
  have hrd : s'.regs.rdx.toBitVec = pd + BitVec.ofNat 64 (16 * (n / 4)) := by subst hs; exact hrdx
  have hx : Int.toBytes 16 (BitVec.ofNat 128 s'.zmms.zmm0.toNat).toInt = quadB (fun _ => (n : Int)) 0 := by
    subst hs; exact hxmm
  clear hs hm hF
  sym =>
  kstep 3
  tactic =>
  rename_i x _ v _
  have hx' : x = pd + BitVec.ofNat 64 (16 * (j + 1)) := by
    vnorm
    rw [hra, show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add, BitVec.add_comm,
      BitVec.add_assoc]
  clear_value x; subst hx'
  have hv : v = pd + BitVec.ofNat 64 (16 * (n / 4)) - (pd + BitVec.ofNat 64 (16 * (j + 1))) := by
    vnorm; rw [hrd]
  clear_value v; subst hv
  simp only [cond_z64, addNat_inj (show 16 * (n / 4) < 2 ^ 64 by omega)
    (show 16 * (j + 1) < 2 ^ 64 by omega)]
  have hQ' : ∀ s3 : MachineData, S31 r sg pd L n v0 q s3 →
      s3.regs.rax.toBitVec = pd + BitVec.ofNat 64 (16 * (j + 1)) → s3.regs.rdx = s'.regs.rdx →
      s3.zmms.zmm0 = s'.zmms.zmm0 → QL r sg pd L n v0 q (j + 1) s3 := by
    intro s3 e1 e2 e3 e4
    exact ⟨e1, e2, by rw [e3]; exact hrd, by rw [e4]; exact hx⟩
  have hK : Hd _ := K
  clear K
  by_cases hlt : j + 1 < n / 4
  · simp only [decide_eq_false (show ¬16 * (n / 4) = 16 * (j + 1) by omega),
      Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (43 : Nat) = if j + 1 < n / 4 then 43 else 48 from (if_pos hlt).symm]
    exact hK _ (hQ' _ ⟨hS'.df, hS'.rsp, hS'.rbp, hS'.rbx, hS'.r15, hS'.r13, hS'.r14, hS'.r12,
      hS'.r9⟩ rfl rfl rfl) hm1
  · simp only [decide_eq_true (show 16 * (n / 4) = 16 * (j + 1) by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (48 : Nat) = if j + 1 < n / 4 then 43 else 48 from (if_neg hlt).symm]
    exact hK _ (hQ' _ ⟨hS'.df, hS'.rsp, hS'.rbp, hS'.rbx, hS'.r15, hS'.r13, hS'.r14, hS'.r12,
      hS'.r9⟩ rfl rfl rfl) hm1

theorem qloop (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)
    (hnd : n ≤ dcap) (hpd : pd.toNat + 4 * dcap ≤ 2 ^ 47)
    (K : ∀ s', QL r sg pd L n v0 q (n / 4) s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * (n / 4)) D) dcap qSz q Qm R)) →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 48⟩) :
    ∀ k j, n / 4 - j = k → j < n / 4 → ∀ s, QL r sg pd L n v0 q j s →
      (s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * j) D) dcap qSz q Qm R)) →
      Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 43⟩ := by
  intro k
  induction k with
  | zero => intro j hk hj; omega
  | succ k ih =>
    intro j hk hj s h hm
    refine qstep r ra G sg L v0 pd D dcap qSz q Qm R Q vs j hj hnd hpd s h hm fun s' h' hm' => ?_
    by_cases hlt : j + 1 < n / 4
    · rw [if_pos hlt]; exact ih (j + 1) (by omega) hlt s' h' hm'
    · rw [if_neg hlt]
      have e : j + 1 = n / 4 := by omega
      rw [e] at h' hm'; exact K s' h' hm'

theorem and_mask (n : Nat) (hn : n < 2 ^ 32) : n &&& 4294967292 = 4 * (n / 4) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  have e : 4 * (n / 4) = (n >>> 2) <<< 2 := by
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [e, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 32
  · have hM : ∀ i < 32, Nat.testBit 4294967292 i = decide (2 ≤ i) := by decide
    rw [hM i hi]
    by_cases h2 : 2 ≤ i
    · simp [h2, show 2 + (i - 2) = i by omega]
    · simp [h2]
  · have h1 : n.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : n.testBit (2 + (i - 2)) = false := by rw [show 2 + (i - 2) = i by omega]; exact h1
    simp [h1, h2]

theorem and3 (n : Nat) : n &&& 3 = n % 4 := Nat.and_two_pow_sub_one_eq_mod n 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 48 to 51: `eax = n & ~3`; `test $3, %bpl; je` (`n % 4 = 0` to index 64). -/
theorem f48 (r sg pd : BitVec 64) (L : SgLoc) {n : Nat} (v0 : Nat) (q : Int)
    (Q : MachineState → Prop) (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hn : n < 2 ^ 30)
    (K : ∀ s', S31 r sg pd L n v0 q s' → s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (n / 4)) →
      s'.dmem = s.dmem →
      Eventually (step1 chunk059.toExecutable) Q
        ⟨s', chunk059.toExecutable.addrOf (if n % 4 = 0 then 64 else 52)⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 48⟩ := by
  have hrbp := hS.rbp
  sym =>
  kstep 3
  tactic =>
  rename_i va _ vt _
  have hva : va = BitVec.ofNat 32 (4 * (n / 4)) := by
    vnorm
    rw [hrbp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
    rw [and_mask n (by omega), Nat.mod_eq_of_lt (by omega)]
  have hvt : vt = BitVec.ofNat 8 (n % 4) := by
    vnorm
    rw [hrbp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    rw [and3]; omega
  clear_value va vt; subst hva hvt
  have hz : (BitVec.ofNat 8 (n % 4) == BitVec.zero 8) = decide (n % 4 = 0) := by
    by_cases h : n % 4 = 0
    · rw [h]; rfl
    · rw [decide_eq_false h]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro he; have := congrArg BitVec.toNat he; simp at this; omega
  simp only [hz]
  have hK : Hd _ := K
  clear K
  have hS' : ∀ s3 : MachineData, s3.regs.rbx = s.regs.rbx → s3.regs.rbp = s.regs.rbp →
      s3.regs.rsp = s.regs.rsp → s3.regs.r15 = s.regs.r15 → s3.regs.r13 = s.regs.r13 →
      s3.regs.r14 = s.regs.r14 → s3.regs.r12 = s.regs.r12 → s3.regs.r9 = s.regs.r9 →
      s3.df = s.df → S31 r sg pd L n v0 q s3 := by
    intro s3 e1 e2 e3 e4 e5 e6 e7 e8 e9
    exact ⟨e9 ▸ hS.df, e3 ▸ hS.rsp, e2 ▸ hS.rbp, e1 ▸ hS.rbx, e4 ▸ hS.r15, e5 ▸ hS.r13,
      e6 ▸ hS.r14, e7 ▸ hS.r12, e8 ▸ hS.r9⟩
  sym =>
  kstep 1
  tactic =>
  by_cases h4 : n % 4 = 0
  · simp only [decide_eq_true h4, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hS' _ (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl))
      (by subst hs; simp) (by subst hs; rfl)
    rw [if_pos h4] at this; exact this
  · simp only [decide_eq_false h4, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hS' _ (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl))
      (by subst hs; simp) (by subst hs; rfl)
    rw [if_neg h4] at this; exact this

theorem dsp4 : BitVec.ofInt 64 (Int64.toInt 4) = 4#64 := by decide
theorem dsp8' : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide

theorem addr_k (pd : BitVec 64) (k d : Nat) (hd : d < 4) :
    pd + BitVec.ofNat 64 (4 * k) * BitVec.ofInt 64 ((1 : Nat) : Int) + BitVec.ofNat 64 (4 * d) =
      cellAddr 4 pd (k + d) := by
  rw [cellAddr, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

theorem sw32 {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp <;> omega

theorem idx4 (pd : BitVec 64) (k : Nat) :
    pd + BitVec.ofNat 64 k * BitVec.ofInt 64 ((4 : Nat) : Int) = cellAddr 4 pd k := by
  rw [cellAddr, BitVec.ofInt_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 52 to 55: `dist[k] = n`, `rcx = 4k`. -/
theorem t52 (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)
    (k : Nat) (hk : k < n) (hn : n < 2 ^ 30) (hnd : n ≤ dcap)
    (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n k D) dcap qSz q Qm R))
    (K : ∀ s', S31 r sg pd L n v0 q s' → s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 k →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * k) →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (k + 1) D) dcap qSz q Qm R)) →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 56⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 52⟩ := by
  obtain ⟨F, hF⟩ := dist_load hm (i := k) (by omega)
  have hrbx := hS.rbx
  have hrbp := hS.rbp
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [u64_ofNat', hrax, signExtend_ofNat32' (by omega), hrbx, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hm3 : Mem.storeInt _ _ _ _ = m3
  have hm3' : m3 =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (k + 1) D) dcap qSz q Qm R) := by
    rw [← hm3, ← fillD_succ]
    refine dist_store' hm (by omega) ?_ ?_
    · kaddr; rw [u64_ofNat', hrax, signExtend_ofNat32' (by omega), hrbx, idx4]
    · vnorm; rw [hrbp, sw32 (by omega), toInt_ofNat32 (by omega)]
  clear hm3
  sym =>
  kstep 1
  tactic =>
  refine K _ ⟨hS.df, hS.rsp, hS.rbp, hS.rbx, hS.r15, hS.r13, hS.r14, hS.r12, hS.r9⟩ hrax ?_ hm3'
  vnorm
  rw [hrax, signExtend_ofNat32' (by omega), idx_addrK 4 k (by omega)]
  simp

theorem dv_lea1 (x : BitVec 64) (t : Nat) (hx : x.setWidth 32 = BitVec.ofNat 32 t) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (x + BitVec.ofInt 64 (1 : Int64).toInt))) =
      BitVec.ofNat 32 (t + 1) := by
  have e1 : BitVec.ofInt 64 (Int64.toInt 1) = 1#64 := rfl
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), e1, BitVec.setWidth_add _ _ (by omega), hx,
    show BitVec.setWidth 32 (1#64) = 1#32 from rfl, BitVec.ofNat_add, BitVec.setWidth_eq]

set_option maxHeartbeats 1000000 in
/-- Index 56: `lea 1(%rax), %edx` (the post names the new state). -/
theorem t56 (s : MachineData) (k : Nat) (hr : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 k) :
    Eventually (step1 chunk059.toExecutable) (fun st => st.pc = chunk059.toExecutable.addrOf 57 ∧
      ∃ v : UInt64, st.data = { s with regs := { s.regs with rdx := v } } ∧
        v.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1)) ⟨s, chunk059.toExecutable.addrOf 56⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  exact .done _ ⟨rfl, _, rfl, dv_lea1 _ k hr⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 57 to 63: `n ≤ k + 1` to index 135; else `dist[k+1] = n` and, if `n > k + 2`,
`dist[k+2] = n`, to index 64. -/
theorem t57 (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)
    (k : Nat) (hk : k < n) (hk3 : n ≤ k + 3) (hn : n < 2 ^ 30) (hnd : n ≤ dcap)
    (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * k))
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1))
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (k + 1) D) dcap qSz q Qm R))
    (K : ∀ s', S31 r sg pd L n v0 q s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n n D) dcap qSz q Qm R)) →
      Eventually (step1 chunk059.toExecutable) Q
        ⟨s', chunk059.toExecutable.addrOf (if n = k + 1 then 135 else 64)⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 57⟩ := by
  have hrbx := hS.rbx
  have hrbp := hS.rbp
  have hK : Hd _ := K
  clear K
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n - BitVec.ofNat 32 (k + 1) := by
    vnorm; rw [hrbp, hrdx, sw32 (by omega)]
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  rw [u64_ofNat', u64_ofNat', hrbp, sw32 (by omega), hrdx, cond_le32,
    toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
  by_cases h1 : n = k + 1
  · simp only [decide_eq_true (show (n : Int) ≤ ((k + 1 : Nat) : Int) by omega), ↓reduceIte]
    sym => kstep 0; tactic =>
    have e : fillD n (k + 1) D = fillD n n D := by rw [← h1]
    rw [e] at hm
    refine ckpt' fun s' hs => ?_
    have := hK s' (hS.of_regs (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; exact hm)
    rw [if_pos h1] at this; exact this
  · simp only [decide_eq_false (show ¬ (n : Int) ≤ ((k + 1 : Nat) : Int) by omega),
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i va _
    have hva : va = BitVec.ofNat 32 (k + 2) := by
      vnorm; rw [hrax, BitVec.add_comm, show (2#32) = BitVec.ofNat 32 2 from rfl, ← BitVec.ofNat_add]
    clear_value va; subst hva
    obtain ⟨F, hF⟩ := dist_load hm (i := k + 1) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF ?_
      kaddr
      rw [hrbx, hrcx, dsp4, addr_k pd k 1 (by omega)]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hm3 : Mem.storeInt _ _ _ _ = m3
    have hm3' : m3 =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (k + 2) D) dcap qSz q Qm R) := by
      rw [← hm3, ← fillD_succ]
      refine dist_store' hm (by omega) ?_ ?_
      · kaddr; rw [hrbx, hrcx, dsp4, addr_k pd k 1 (by omega)]
      · vnorm; rw [hrbp, sw32 (by omega), toInt_ofNat32 (by omega)]
    clear hm3 hF F
    sym =>
    kstep 1
    tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 32 n - BitVec.ofNat 32 (k + 2) := by
      vnorm; rw [hrbp, sw32 (by omega), setWidth_setWidth32]
    clear_value vt; subst hvt
    sym =>
    kstep 1
    tactic =>
    simp only [u64_ofNat', hrbp, sw32 (show n < 2 ^ 32 by omega), BitVec.ofNat_toNat,
      BitVec.setWidth_eq, setWidth_setWidth32]
    rw [cond_le32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    by_cases h2 : n = k + 2
    · simp only [decide_eq_true (show (n : Int) ≤ ((k + 2 : Nat) : Int) by omega), ↓reduceIte]
      sym => kstep 0; tactic =>
      have e : fillD n (k + 2) D = fillD n n D := by rw [← h2]
      rw [e] at hm3'
      refine ckpt' fun s' hs => ?_
      have := hK s' (hS.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
        (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
        (by subst hs; rfl)) (by subst hs; exact hm3')
      rw [if_neg h1] at this; exact this
    · simp only [decide_eq_false (show ¬ (n : Int) ≤ ((k + 2 : Nat) : Int) by omega),
        Bool.false_eq_true, ↓reduceIte]
      obtain ⟨F, hF⟩ := dist_load hm3' (i := k + 2) (by omega)
      sym =>
      kstep 0
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq hF ?_
        kaddr
        rw [hrbx, hrcx, dsp8', addr_k pd k 2 (by omega)]
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      generalize hm4 : Mem.storeInt _ _ _ _ = m4
      have hm4' : m4 =⋆ BodyMem r vs ra (DX G sg L pd (fillD n n D) dcap qSz q Qm R) := by
        have e : fillD n n D = fillD n ((k + 2) + 1) D := by rw [show (k + 2) + 1 = n by omega]
        rw [← hm4, e, ← fillD_succ]
        refine dist_store' hm3' (by omega) ?_ ?_
        · kaddr; rw [hrbx, hrcx, dsp8', addr_k pd k 2 (by omega)]
        · vnorm; rw [hrbp, sw32 (by omega), toInt_ofNat32 (by omega)]
      clear hm4 hF F
      sym =>
      kstep 1
      tactic =>
      refine ckpt' fun s' hs => ?_
      have := hK s' (hS.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
        (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
        (by subst hs; rfl)) (by subst hs; exact hm4')
      rw [if_neg h1] at this; exact this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 64 to 66: `work4[0] = v0`, `dist[v0] = 0`. -/
theorem i64 (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (Dm : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)
    (hv0 : v0 < n) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hnq : n ≤ qSz.toNat)
    (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R))
    (K : ∀ s', S31 r sg pd L n v0 q s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (upd Dm v0 0) dcap qSz q (upd Qm 0 v0) R)) →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 67⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 64⟩ := by
  have hr9 := hS.r9
  have hrbx := hS.rbx
  have hr15 := hS.r15
  have hK : Hd _ := K
  clear K
  obtain ⟨F, hF⟩ := q_load hm (i := 0) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr; rw [hr9]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hm3 : Mem.storeInt _ _ _ _ = m3
  have hm3' : m3 =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q (upd Qm 0 v0) R) := by
    rw [← hm3]
    refine q_store' hm (by omega) ?_ ?_
    · kaddr; rw [hr9]; simp [cellAddr]
    · vnorm; rw [hr15, sw32 (by omega), toInt_ofNat32 (by omega)]
  clear hm3 hF F
  obtain ⟨F, hF⟩ := dist_load hm3' (i := v0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr; rw [hrbx, hr15, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hm4 : Mem.storeInt _ _ _ _ = m4
  have hm4' : m4 =⋆ BodyMem r vs ra (DX G sg L pd (upd Dm v0 0) dcap qSz q (upd Qm 0 v0) R) := by
    rw [← hm4]
    refine dist_store' hm3' (by omega) ?_ ?_
    · kaddr; rw [hrbx, hr15, idx4]
    · first | rfl | simp | vnorm
  clear hm4 hF F
  refine ckpt' fun s' hs => ?_
  exact hK s' (hS.of_regs (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; exact hm4')

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 135 to 137: `work4[0] = v0`, `dist[v0] = 0`. -/
theorem i135 (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (Dm : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)
    (hv0 : v0 < n) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hnq : n ≤ qSz.toNat)
    (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R))
    (K : ∀ s', S31 r sg pd L n v0 q s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (upd Dm v0 0) dcap qSz q (upd Qm 0 v0) R)) →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 138⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 135⟩ := by
  have hr9 := hS.r9
  have hrbx := hS.rbx
  have hr15 := hS.r15
  have hK : Hd _ := K
  clear K
  obtain ⟨F, hF⟩ := q_load hm (i := 0) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr; rw [hr9]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hm3 : Mem.storeInt _ _ _ _ = m3
  have hm3' : m3 =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q (upd Qm 0 v0) R) := by
    rw [← hm3]
    refine q_store' hm (by omega) ?_ ?_
    · kaddr; rw [hr9]; simp [cellAddr]
    · vnorm; rw [hr15, sw32 (by omega), toInt_ofNat32 (by omega)]
  clear hm3 hF F
  obtain ⟨F, hF⟩ := dist_load hm3' (i := v0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr; rw [hrbx, hr15, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hm4 : Mem.storeInt _ _ _ _ = m4
  have hm4' : m4 =⋆ BodyMem r vs ra (DX G sg L pd (upd Dm v0 0) dcap qSz q (upd Qm 0 v0) R) := by
    rw [← hm4]
    refine dist_store' hm3' (by omega) ?_ ?_
    · kaddr; rw [hrbx, hr15, idx4]
    · first | rfl | simp | vnorm
  clear hm4 hF F
  refine ckpt' fun s' hs => ?_
  exact hK s' (hS.of_regs (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; exact hm4')

set_option maxHeartbeats 1000000 in
/-- Indices 67 to 70: `r10 = 1` (head + 1), `edi = 1` (tail). -/
theorem i67 (r sg pd : BitVec 64) (L : SgLoc) {n : Nat} (v0 : Nat) (q : Int)
    (Q : MachineState → Prop) (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (K : ∀ s', S31 r sg pd L n v0 q s' → s'.regs.r10.toBitVec = BitVec.ofNat 64 1 →
      s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 1 → s'.dmem = s.dmem →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 71⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 67⟩ := by
  have hK : Hd _ := K
  clear K
  sym =>
  kstep 4
  tactic =>
  refine ckpt' fun s' hs => ?_
  exact hK s' (hS.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
    (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
    (by subst hs; rfl)) (by subst hs; vnorm <;> rfl) (by subst hs; vnorm <;> rfl) (by subst hs; rfl)

set_option maxHeartbeats 2000000 in
/-- Indices 138 to 140: `cmp $1, %ebp; jg` to index 67, else to the exit at index 106. -/
theorem i138 (r sg pd : BitVec 64) (L : SgLoc) {n : Nat} (v0 : Nat) (q : Int)
    (Q : MachineState → Prop) (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hn0 : 0 < n) (hn : n < 2 ^ 30)
    (K : ∀ s', S31 r sg pd L n v0 q s' → s'.dmem = s.dmem →
      Eventually (step1 chunk059.toExecutable) Q
        ⟨s', chunk059.toExecutable.addrOf (if n = 1 then 106 else 67)⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 138⟩ := by
  have hrbp := hS.rbp
  have hK : Hd _ := K
  clear K
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n - BitVec.ofNat 32 1 := by
    vnorm; rw [hrbp, sw32 (by omega)]
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  simp only [u64_ofNat', hrbp, sw32 (show n < 2 ^ 32 by omega)]
  have hg := cond_g32 (BitVec.ofNat 32 n) 1#32
  simp only [show (1#32).toInt = 1 from rfl] at hg
  rw [show BitVec.ofNat 32 n - BitVec.ofNat 32 1 = BitVec.ofNat 32 n - 1#32 from rfl, hg,
    toInt_ofNat32 (by omega)]
  by_cases h1 : n = 1
  · simp only [decide_eq_false (show ¬ (1 : Int) < (n : Int) by omega),
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hS.of_regs (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; rfl)
    rw [if_pos h1] at this; exact this
  · simp only [decide_eq_true (show (1 : Int) < (n : Int) by omega), ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hS.of_regs (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; rfl)
    rw [if_neg h1] at this; exact this

section Compose
variable (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
  (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)

/-- What the fill and the queue's start leave in memory. -/
abbrev DX0 : Mem 64 → Prop :=
  BodyMem r vs ra (DX G sg L pd (upd (fillD n n D) v0 0) dcap qSz q (upd Qm 0 v0) R)

/-- The continuation at the loop head (index 71). -/
abbrev K71 : Prop := ∀ s', S31 r sg pd L n v0 q s' → s'.regs.r10.toBitVec = BitVec.ofNat 64 1 →
  s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 1 → 2 ≤ n →
  (s'.dmem =⋆ DX0 r ra G sg L v0 pd D dcap qSz q Qm R vs) →
  Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 71⟩

/-- The continuation at the exit (index 106), for `n = 1`. -/
abbrev K106 : Prop := ∀ s', S31 r sg pd L n v0 q s' → n = 1 →
  (s'.dmem =⋆ DX0 r ra G sg L v0 pd D dcap qSz q Qm R vs) →
  Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 106⟩

variable {r ra G sg L v0 pd D dcap qSz q Qm R Q vs}

theorem seg64 (hv0 : v0 < n) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hnq : n ≤ qSz.toNat) (h2 : 2 ≤ n)
    (k71 : K71 r ra G sg L v0 pd D dcap qSz q Qm R Q vs)
    (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n n D) dcap qSz q Qm R)) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 64⟩ :=
  i64 r ra G sg L v0 pd _ dcap qSz q Qm R Q vs hv0 hn hnd hnq s hS hm fun s1 h1 hm1 =>
    i67 r sg pd L v0 q Q s1 h1 fun s2 h2' e1 e2 e3 => k71 s2 h2' e1 e2 h2 (e3 ▸ hm1)

theorem seg135 (hv0 : v0 < n) (hn : n < 2 ^ 30) (hn0 : 0 < n) (hnd : n ≤ dcap) (hnq : n ≤ qSz.toNat)
    (k71 : K71 r ra G sg L v0 pd D dcap qSz q Qm R Q vs)
    (k106 : K106 r ra G sg L v0 pd D dcap qSz q Qm R Q vs)
    (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n n D) dcap qSz q Qm R)) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 135⟩ :=
  i135 r ra G sg L v0 pd _ dcap qSz q Qm R Q vs hv0 hn hnd hnq s hS hm fun s1 h1 hm1 =>
    i138 r sg pd L v0 q Q s1 h1 hn0 hn fun s2 h2 e2 => by
      by_cases h : n = 1
      · rw [if_pos h]; exact k106 s2 h2 h (e2 ▸ hm1)
      · rw [if_neg h]
        exact i67 r sg pd L v0 q Q s2 h2 fun s3 h3 e1 e3 e4 =>
          k71 s3 h3 e1 e3 (by omega) (e4 ▸ e2 ▸ hm1)

theorem tail_spec (hv0 : v0 < n) (hn : n < 2 ^ 30) (hn0 : 0 < n) (hnd : n ≤ dcap)
    (hnq : n ≤ qSz.toNat)
    (k71 : K71 r ra G sg L v0 pd D dcap qSz q Qm R Q vs)
    (k106 : K106 r ra G sg L v0 pd D dcap qSz q Qm R Q vs)
    (k : Nat) (hk : k < n) (hk3 : n ≤ k + 3)
    (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n k D) dcap qSz q Qm R)) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 52⟩ := by
  refine t52 r ra G sg L v0 pd D dcap qSz q Qm R Q vs k hk hn hnd s hS hrax hm fun s1 h1 hr1 hc1 hm1 => ?_
  refine eventually_trans _ _ _ _ (t56 s1 k hr1) fun σ ⟨hpc, v, hd, hv⟩ => ?_
  obtain ⟨s2, pc2⟩ := σ
  simp only at hpc hd
  subst hpc hd
  refine t57 r ra G sg L v0 pd D dcap qSz q Qm R Q vs k hk hk3 hn hnd _
    (h1.of_regs' rfl rfl rfl rfl rfl rfl rfl rfl rfl) hr1 hc1 hv hm1 fun s3 h3 hm3 => ?_
  by_cases h : n = k + 1
  · rw [if_pos h]; exact seg135 hv0 hn hn0 hnd hnq k71 k106 s3 h3 hm3
  · rw [if_neg h]; exact seg64 hv0 hn hnd hnq (by omega) k71 s3 h3 hm3

theorem fill_spec (hv0 : v0 < n) (hn : n < 2 ^ 30) (hn0 : 0 < n) (hnd : n ≤ dcap)
    (hnq : n ≤ qSz.toNat) (hpd : pd.toNat + 4 * dcap ≤ 2 ^ 47)
    (k71 : K71 r ra G sg L v0 pd D dcap qSz q Qm R Q vs)
    (k106 : K106 r ra G sg L v0 pd D dcap qSz q Qm R Q vs)
    (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd D dcap qSz q Qm R)) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 31⟩ := by
  refine eventually_trans _ _ _ _ (f31 s n (by rw [hS.rbp, sw32 (by omega)]) hn0)
    fun σ ⟨hpc, v, hd, hv⟩ => ?_
  obtain ⟨s1, pc1⟩ := σ
  simp only at hpc hd
  subst hpc hd
  refine eventually_trans _ _ _ _ (f32 _ n hv hn0 hn) fun σ ⟨hpc, f, hd⟩ => ?_
  obtain ⟨s2, pc2⟩ := σ
  simp only at hpc hd
  subst hpc hd
  have hS2 : S31 r sg pd L n v0 q { { s with regs := { s.regs with rax := v } } with status := f } :=
    hS.of_regs' rfl rfl rfl rfl rfl rfl rfl rfl rfl
  by_cases h3 : n ≤ 3
  · rw [if_pos h3]
    refine eventually_trans _ _ _ _ (f132 _) fun σ ⟨hpc, v', f', hd, hv'⟩ => ?_
    obtain ⟨s3, pc3⟩ := σ
    simp only at hpc hd
    subst hpc hd
    exact tail_spec hv0 hn hn0 hnd hnq k71 k106 0 hn0 (by omega) _
      (hS2.of_regs' rfl rfl rfl rfl rfl rfl rfl rfl rfl) hv' (by rw [fillD_zero]; exact hm)
  · rw [if_neg h3]
    refine f34 r sg pd L v0 q Q _ hS2 hn (by omega) fun s3 h3' e3 => ?_
    refine qloop r ra G sg L v0 pd D dcap qSz q Qm R Q vs hnd hpd (fun s4 h4 hm4 => ?_) (n / 4) 0
      (by omega) (by omega) s3 h3' (by rw [e3, Nat.mul_zero, fillD_zero]; exact hm)
    refine f48 r sg pd L v0 q Q s4 h4.base hn fun s5 h5 hr5 e5 => ?_
    rw [← e5] at hm4
    by_cases h0 : n % 4 = 0
    · rw [if_pos h0]
      have e : fillD n (4 * (n / 4)) D = fillD n n D := by rw [show 4 * (n / 4) = n by omega]
      rw [e] at hm4
      exact seg64 hv0 hn hnd hnq (by omega) k71 s5 h5 hm4
    · rw [if_neg h0]
      exact tail_spec hv0 hn hn0 hnd hnq k71 k106 (4 * (n / 4)) (by omega) (by omega) s5 h5 hr5 hm4

end Compose

end Track4.Sp.Fn.Distvals
