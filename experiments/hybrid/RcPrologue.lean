import RcLoopsA
import RcBlocksA2

/-!
# `refine_core` from its entry to the main loop

Instructions 0-161 composed (`rc_prologue`): the save area (`saveMem`), the zeroing
(`phase_zero`), `count[0] = n` and the cell scan (`phase_scan`), the inner structs' constant
fields (`blk_inner`); the run continues at `.Lloop` (162). Each phase's hypotheses are stated
on the memory it starts from (`pMem1` .. `pMem4`).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false

/-- The memory after the zeroing (instructions 15-63; `zero_blocks`). -/
def pMem2 (m1 : DataMem) (CNT WP BK : BitVec 64) (n : Nat) : DataMem :=
  zw1 BK (oddMem (zw2 CNT WP m1 0 (n / 2)) CNT WP n) 0 (n + 1)

/-- The memory after the cell scan (instructions 64-91). -/
def pMem3 (m2 : DataMem) (CNT BK : BitVec 64) (ptn : Nat → Int) (lv : Int) (n : Nat) : DataMem :=
  scanMem CNT (BK + BitVec.ofNat 64 (4 * (n + 2))) ptn lv n n 0 0 (Mem.storeInt m2 CNT 4 (BitVec.ofNat 32 n).toInt)

variable [Kraken.WellFormedLayout rc]

/-- Instructions 0-161, from the entry to `.Lloop`. -/
theorem rc_prologue (s : MachineData) (P : MachineState → Prop)
    (A ra G LAB PT NC CNT ACT WS BK WP : BitVec 64) (mm nc : BitVec 32) (ptn : Nat → Int) (lv : Int) (n : Nat)
    (hn0 : 0 < n) (hn : n < 2 ^ 31) (hlv : NautyVerified.Word.InInt lv)
    (hptn : ∀ i, NautyVerified.Word.InInt (ptn i)) (hlast : ptn (n - 1) ≤ lv)
    -- entry (`s.dmem`)
    (hA : s.regs.rdi.toBitVec = A)
    (hra : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toNat : Int))
    (h88 : (Mem.loadInt s.dmem (A + 88#64) 8).isSome) (h96 : (Mem.loadInt s.dmem (A + 96#64) 8).isSome)
    (h104 : (Mem.loadInt s.dmem (A + 104#64) 8).isSome) (h112 : (Mem.loadInt s.dmem (A + 112#64) 8).isSome)
    (h120 : (Mem.loadInt s.dmem (A + 120#64) 8).isSome) (h128 : (Mem.loadInt s.dmem (A + 128#64) 8).isSome)
    (h136 : (Mem.loadInt s.dmem (A + 136#64) 8).isSome)
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (CNT.toNat : Int))
    (h64 : Mem.loadInt s.dmem (A + 64#64) 8 = some (WP.toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (BK.toNat : Int))
    -- zeroing (`saveMem`)
    (hmc : ∀ i < n / 2, (Mem.loadInt (saveMem s.dmem A ra s.regs) (CNT + BitVec.ofNat 64 (8 * i)) 8).isSome ∧
      (Mem.loadInt (saveMem s.dmem A ra s.regs) (WP + BitVec.ofNat 64 (8 * i)) 8).isSome)
    (hml : n % 2 = 1 → (Mem.loadInt (saveMem s.dmem A ra s.regs) (CNT + BitVec.ofNat 64 (4 * (n - 1))) 4).isSome ∧
      (Mem.loadInt (saveMem s.dmem A ra s.regs) (WP + BitVec.ofNat 64 (4 * (n - 1))) 4).isSome)
    (hmb : ∀ i < n + 1, (Mem.loadInt (saveMem s.dmem A ra s.regs) (BK + BitVec.ofNat 64 (8 * i)) 8).isSome)
    -- the cell scan (`pMem2`)
    (hs16 : Mem.loadInt (Mem.storeInt (pMem2 (saveMem s.dmem A ra s.regs) CNT WP BK n) CNT 4 (BitVec.ofNat 32 n).toInt)
      (A + 16#64) 8 = some (PT.toNat : Int))
    (hs72 : Mem.loadInt (Mem.storeInt (pMem2 (saveMem s.dmem A ra s.regs) CNT WP BK n) CNT 4 (BitVec.ofNat 32 n).toInt)
      (A + 72#64) 4 = some ((BitVec.ofInt 32 lv).toNat : Int))
    (ok : ScanOk (pMem2 (saveMem s.dmem A ra s.regs) CNT WP BK n) CNT (BK + BitVec.ofNat 64 (4 * (n + 2))) PT ptn n)
    -- the inner fields (`pMem3`)
    (hscr : (Mem.loadInt (pMem3 (pMem2 (saveMem s.dmem A ra s.regs) CNT WP BK n) CNT BK ptn lv n)
      (A + BitVec.ofNat 64 88) 328).isSome)
    (hi : ∀ (o : BitVec 64) (k : Nat), o.toNat + k ≤ 84 →
      Mem.loadInt (pMem3 (pMem2 (saveMem s.dmem A ra s.regs) CNT WP BK n) CNT BK ptn lv n) (A + o) k =
        Mem.loadInt s.dmem (A + o) k)
    (h0 : Mem.loadInt s.dmem A 8 = some (G.toNat : Int))
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (LAB.toNat : Int))
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (PT.toNat : Int))
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (NC.toNat : Int))
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (ACT.toNat : Int))
    (h48 : Mem.loadInt s.dmem (A + 48#64) 8 = some (WS.toNat : Int))
    (h72 : Mem.loadInt s.dmem (A + 72#64) 4 = some ((BitVec.ofInt 32 lv).toNat : Int))
    (h76 : Mem.loadInt s.dmem (A + 76#64) 4 = some (mm.toNat : Int))
    (hnc : Mem.loadInt (innerMem (pMem3 (pMem2 (saveMem s.dmem A ra s.regs) CNT WP BK n) CNT BK ptn lv n)
      A G LAB PT NC CNT ACT WS BK WP (BitVec.ofInt 32 lv) mm n) NC 4 = some (nc.toNat : Int))
    (hK : ∀ d : MachineData, (∃ c p : UInt64, d.regs = { s.regs with
        rbx := .ofBitVec A, rdx := .ofBitVec BK, rdi := .ofBitVec CNT, r15 := .ofBitVec (BitVec.ofNat 64 n),
        rsi := .ofBitVec (BK + BitVec.ofNat 64 (4 * (n + 2))), r8 := .ofBitVec PT,
        r9 := .ofBitVec ((BitVec.ofInt 32 lv).setWidth 64), rcx := c, r10 := p,
        r11 := .ofBitVec (BitVec.ofInt 64 ((n : Int) - 3)),
        rax := .ofBitVec NC, rbp := .ofBitVec (nc.signExtend 64), r12 := .ofBitVec 0, r13 := .ofBitVec 0,
        r14 := .ofBitVec ACT }) →
      d.zmms = { s.zmms with zmm0 := 0#512 } →
      d.dmem = innerMem (pMem3 (pMem2 (saveMem s.dmem A ra s.regs) CNT WP BK n) CNT BK ptn lv n)
        A G LAB PT NC CNT ACT WS BK WP (BitVec.ofInt 32 lv) mm n →
      d.df = s.df → At 162 d P) :
    At 0 s P := by
  refine At.seq (blk_entry s A ra CNT WP BK n hn hA hra h88 h96 h104 h112 h120 h128 h136 h80 h32 h64 h56)
    fun d1 r1 z1 m1 f1 => ?_
  refine At.seq (phase_zero d1 CNT WP BK n hn0 hn (by rw [r1]) (by rw [r1]) (by rw [r1]) (by rw [r1]) (by rw [r1])
    (by rw [r1]) (by rw [r1]) (by rw [z1]) (by rw [m1]; exact hmc) (by rw [m1]; exact hml) (by rw [m1]; exact hmb))
    fun d2 r2 z2 m2 f2 => ?_
  have e2 : d2.dmem = pMem2 (saveMem s.dmem A ra s.regs) CNT WP BK n := by rw [m2, m1]; rfl
  refine phase_scan d2 A CNT BK PT ptn lv n hn0 hlv hptn hlast P (by rw [r2, r1]) (by rw [r2, r1])
    (by rw [r2, r1]) (by rw [r2, r1]) (by rw [e2]; exact hs16) (by rw [e2]; exact hs72) (by rw [e2]; exact ok) ?_
  rintro d3 ⟨a, c, p, r3⟩ z3 m3 f3
  have e3 : d3.dmem = pMem3 (pMem2 (saveMem s.dmem A ra s.regs) CNT WP BK n) CNT BK ptn lv n := by
    rw [m3, e2]; rfl
  have l : ∀ (o : BitVec 64) (k : Nat), o.toNat + k ≤ 84 → Mem.loadInt d3.dmem (A + o) k = Mem.loadInt s.dmem (A + o) k :=
    fun o k hk => by rw [e3]; exact hi o k hk
  refine At.seq (blk_inner d3 A G LAB PT NC CNT ACT WS BK WP (BitVec.ofInt 32 lv) mm nc n hn
    (by rw [r3, r2, r1]) (by rw [r3, r2, r1]) (by rw [e3]; exact hscr)
    (by have := l (0#64) 8 (by decide); rw [show A + 0#64 = A from BitVec.add_zero A] at this; rw [this]; exact h0)
    (by rw [l _ _ (by decide)]; exact h8) (by rw [l _ _ (by decide)]; exact h16)
    (by rw [l _ _ (by decide)]; exact h24) (by rw [l _ _ (by decide)]; exact h32)
    (by rw [l _ _ (by decide)]; exact h40) (by rw [l _ _ (by decide)]; exact h48)
    (by rw [l _ _ (by decide)]; exact h56) (by rw [l _ _ (by decide)]; exact h64)
    (by rw [l _ _ (by decide)]; exact h72) (by rw [l _ _ (by decide)]; exact h76)
    (by rw [e3]; exact hnc)) fun d4 r4 z4 m4 f4 => ?_
  exact hK d4 ⟨c, p, by rw [r4, r3, r2, r1]⟩ (by rw [z4, z3, z2, z1]) (by rw [m4, e3])
    (by rw [f4, f3, f2, f1])

end NautyVerified.Hybrid.RcAsm
