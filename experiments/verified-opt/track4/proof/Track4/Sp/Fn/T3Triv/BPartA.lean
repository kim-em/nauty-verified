import Track4.Sp.Fn.T3Triv.BPure

/-!
# TPMC half B: the partition, definitions and the load-test blocks (113-116, 122-125, 131-134)

`TPL k`: `k` positions of the cell done, `rax = first + k`, before the next `lab` load.
`bpa_lt i` (`i` = 113, 122, 131): `rdx = lab[first + k]`, `rax += 1`, `cmpw` of `MARK2[rdx]`:
to `i + 3` (the `jcc`) in `TPP k` with `zf` = the model's hit test (`MkRelNT`, `bp_part_ne`).
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

/-- Same fixed registers. -/
structure BS (s' s : MachineData) : Prop where
  rsp : s'.regs.rsp = s.regs.rsp
  df : s'.df = s.df
  rom : s'.rom = s.rom
  r15 : s'.regs.r15 = s.regs.r15
  r12 : s'.regs.r12 = s.regs.r12
  r11 : s'.regs.r11 = s.regs.r11
  r9 : s'.regs.r9 = s.regs.r9
  rsi : s'.regs.rsi = s.regs.rsi
  r13 : s'.regs.r13 = s.regs.r13
  r14 : s'.regs.r14 = s.regs.r14
  rbp : s'.regs.rbp = s.regs.rbp

theorem BS.tr {a b c : MachineData} (h1 : BS a b) (h2 : BS b c) : BS a c :=
  ⟨h1.rsp.trans h2.rsp, h1.df.trans h2.df, h1.rom.trans h2.rom, h1.r15.trans h2.r15,
    h1.r12.trans h2.r12, h1.r11.trans h2.r11, h1.r9.trans h2.r9, h1.rsi.trans h2.rsi,
    h1.r13.trans h2.r13, h1.r14.trans h2.r14, h1.rbp.trans h2.rbp⟩

theorem TPC.cs {t : MachineData} {P : RP} {st : RefineSt P.n} {L : Array Nat} {w : RefineSt P.n}
    {V : BV} {s s' : MachineData} (h : TPC t P st L w V s) (hmem : s'.dmem = s.dmem)
    (e : BS s' s) : TPC t P st L w V s' :=
  h.mv hmem e.rom e.df e.rsp e.r15 e.r12 e.r11 e.r9 e.rsi e.r13 e.r14 e.rbp

/-- `TPC` after stores: new values `V'`, model `w'`. -/
theorem TPC.re {t : MachineData} {P : RP} {st : RefineSt P.n} {L : Array Nat} {w : RefineSt P.n}
    {V : BV} {s : MachineData} (h : TPC t P st L w V s) {w' : RefineSt P.n} {V' : BV}
    {s' : MachineData} (hmem : s'.dmem =⋆ Body P V') (hab : Absent sparseBit 512 s'.dmem)
    (e : BS s' s) (hfr : FrOk t P V'.fr) (hrep : Rep P V' w') (h40 : V'.fr .s40 = V.fr .s40)
    (hst2 : V'.st2 = V.st2) (hmk2 : V'.mk2 = V.mk2) (hvm : w'.vmarks = w.vmarks)
    (hw4 : V'.w4 = V.w4) : TPC t P st L w' V' s' :=
  ⟨⟨⟨by rw [e.rsp]; exact h.at_.mach.rsp, by rw [e.df]; exact h.at_.mach.df,
      ⟨by rw [e.rom]; exact h.at_.mach.rom.1, hab⟩⟩, hfr, hmem⟩, hrep,
    ⟨by rw [e.r15]; exact h.regs.lab, by rw [e.r12]; exact h.regs.ptn,
      by rw [e.r11]; exact h.regs.level⟩,
    by rw [h40]; exact h.s40, by rw [e.r9]; exact h.r9, by rw [e.rsi]; exact h.rsi,
    by rw [e.r13, hst2]; exact h.r13, by rw [e.r14]; exact h.r14, by rw [e.rbp]; exact h.rbp,
    by rw [hmk2, hst2, hvm]; exact h.mk2, by rw [hw4]; exact h.w4⟩

theorem TPC.wlab {t : MachineData} {P : RP} {st : RefineSt P.n} {L : Array Nat} {w : RefineSt P.n}
    {V : BV} {s : MachineData} {A B : Array Nat} (h : TPC t P st L { w with lab := A } V s)
    (e : B = A) : TPC t P st L { w with lab := B } V s := e ▸ h

theorem TPK.mv {P : RP} {u : RefineSt P.n} {q first : Nat} {s s' : MachineData}
    (h : TPK P u q first s) (hbx : s'.regs.rbx = s.regs.rbx) (hdi : s'.regs.rdi = s.regs.rdi)
    (h10 : s'.regs.r10 = s.regs.r10) : TPK P u q first s' :=
  ⟨by rw [hbx]; exact h.rbx, by rw [hdi]; exact h.rdi, by rw [h10]; exact h.r10⟩

/-- `MkRelNT` decides the mark of a vertex of a nontrivial cell. -/
theorem bk_hit {mc n : Nat} {mk : Nat → Int} {stv : Int} {a cs : Array Nat}
    (h : MkRelNT mc n mk stv a cs) (hn : n ≤ mc) {x : Nat} (hx : x < n) (hcs : cs[x]! ≠ n) :
    (mk x = stv ↔ a[x]! = 1) :=
  ⟨fun e => ((h x (by omega)).1 e).2, fun e => (h x (by omega)).2 hx hcs e⟩

/-- **`TPL k`**: `k` positions of the cell done, `rax = first + k` (before the next load). -/
structure TPL (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (q : Nat) (k : Nat) (V : BV) (s : MachineData) : Prop where
  c : TPC t P st (tlL P st split)
    { tlu P st split W q with lab := (tlpa (tlu P st split W q) (tlL P st split)[q]! k).1 } V s
  w3 : TLW3 V.w3 (tlpa (tlu P st split W q) (tlL P st split)[q]! k).2.2
  pk : TPK P (tlu P st split W q) q (tlL P st split)[q]! s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 ((tlL P st split)[q]! + k)
  rcx : s.regs.rcx.toBitVec =
    BitVec.ofNat 64 (tlpa (tlu P st split W q) (tlL P st split)[q]! k).2.1
  r8 : s.regs.r8.toBitVec =
    BitVec.ofNat 64 (tlpa (tlu P st split W q) (tlL P st split)[q]! k).2.2.size
  hq : q < (tlL P st split).size
  hk : k < tlln (tlu P st split W q) (tlL P st split)[q]!

/-- `lea`-free index arithmetic: `r + 4 * j` as `cellAddr`. -/
theorem bk_ca4 (r : BitVec 64) (j : Nat) :
    r + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 0) =
      cellAddr 4 r j := by
  rw [bb_mul4, show Int64.toInt 0 = 0 from rfl, cellAddr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_mul]
  omega

end Track4.Sp.Fn.T3Triv
