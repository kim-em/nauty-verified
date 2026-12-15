import Track4.Sp.Fn.T3Sortints.Small2

/-!
# `t3s_sortints`: the states at the block boundaries of the `k ≥ 3` path (any layout)

`x P q = X[start + q]` is the segment. The states (all with `Fix`):
* `SOld`: at `.Lsi_old` (76): `rsi` and the memory as at entry, up to the bitmap words;
* `SM i lo hi`: at `.Lsi_mm` (16) and after it (25): `r8 = n`, `rcx = i`, `rax = lo`, `rdx = hi`,
  every `x q` for `q < i` in `[lo, hi]`;
* `SZ base W c`: at `.Lsi_z` (32): `rax = base`, `r10 = W`, `rcx = c`, words `< c` zero;
* `SS base W B i`: at `.Lsi_s` (38): `r11 = i`, words `< W` are `B`, `Rep base W B (xs.take i)`;
* `SX base W B d i xv`: the extraction (`.Lsi_w` 56, `.Lsi_wn` 70), ascending: `rdx = d`,
  `r11 = i`, `r8 = W`, `rsi = base + 64 d - 1`, the array `xv` holds `base + (offs B (64 W))[q]` at
  `start + q` for `q < i`;
* `SB … c word`: at `.Lsi_b` (60): also `r9 = word` (the bits of `B d` from `c` on).
-/

namespace Track3.SpSortints

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr arrInt)
open Track4.SparseDispatch (sortD)
open Hex.GraphIso.Nauty.Sparse (sortCells)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- A hypothesis `kstep` does not look into. -/
structure Hid (p : Prop) : Prop where
  out : p

/-- The segment's entries. -/
abbrev x (P : Par) (q : Nat) : Nat := P.X[P.start + q]!

/-- The segment as a list. -/
def xs (P : Par) : List Nat := (List.range P.len).map (x P)

/-- Common facts: the precondition's bounds, the entry's `rsi`, the bitmap frame. -/
structure Base (P : Par) : Prop where
  hb : P.start + P.len ≤ P.X.size
  hl : P.len < 2 ^ 31
  hx : ∀ q, q < P.len → x P q < 2 ^ 31
  hp4 : 4 ≤ P.p.toNat
  hp : P.p.toNat + 4 * P.X.size ≤ 2 ^ 47
  hrdi : P.t.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start)
  hrsi : P.t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.len

/-- At `.Lsi_old`. -/
structure SOld (P : Par) (s : MachineData) : Prop where
  fix : Fix P s
  rsi : s.regs.rsi = P.t.regs.rsi
  mem : ∃ Bv, s.dmem =⋆ Body P Bv (arrInt P.X)

/-- The min/max loop. -/
structure SM (P : Par) (i lo hi : Nat) (s : MachineData) : Prop where
  fix : Fix P s
  rsi : s.regs.rsi = P.t.regs.rsi
  mem : ∃ Bv, s.dmem =⋆ Body P Bv (arrInt P.X)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 P.len
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 lo
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 hi
  i1 : 1 ≤ i
  il : i ≤ P.len
  bnd : ∀ q, q < i → lo ≤ x P q ∧ x P q ≤ hi
  lo31 : lo < 2 ^ 31
  hi31 : hi < 2 ^ 31

/-- The window: every entry in `[base, base + 64 W)`. -/
structure Win (P : Par) (base W : Nat) : Prop where
  b64 : base % 64 = 0
  w1 : 1 ≤ W
  w64 : W ≤ 64
  inw : ∀ q, q < P.len → base ≤ x P q ∧ x P q < base + 64 * W
  b31 : base < 2 ^ 31
  l3 : 3 ≤ P.len

/-- The zero loop. -/
structure SZ (P : Par) (base W c : Nat) (Bv : Nat → Int) (s : MachineData) : Prop where
  fix : Fix P s
  rsi : s.regs.rsi = P.t.regs.rsi
  mem : s.dmem =⋆ Body P Bv (arrInt P.X)
  zero : ∀ j, j < c → Bv j = 0
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 P.len
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 base
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 W
  cw : c < W

/-- The set loop. -/
structure SS (P : Par) (base W : Nat) (B : Nat → BitVec 64) (i : Nat) (Bv : Nat → Int)
    (s : MachineData) : Prop where
  fix : Fix P s
  rsi : s.regs.rsi = P.t.regs.rsi
  mem : s.dmem =⋆ Body P Bv (arrInt P.X)
  words : ∀ j, j < W → Bv j = (B j).toInt
  rep : Rep base W B ((xs P).take i)
  nd : ((xs P).take i).Nodup
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 P.len
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 i
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 base
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 W
  il : i < P.len

/-- What the extraction has written: `xv` is `X` outside the segment, and `base + O[q]` at
`start + q` for `q < i`, `O = offs B (64 W)`. -/
structure Wr (P : Par) (base W : Nat) (B : Nat → BitVec 64) (i : Nat) (xv : Nat → Int) : Prop where
  out : ∀ q, q < P.start ∨ P.start + P.len ≤ q → xv q = arrInt P.X q
  seg : ∀ q, q < i → xv (P.start + q) = ((base + (offs B (64 * W))[q]! : Nat) : Int)

/-- The bitmap is final: `B` represents the whole segment, which is duplicate-free. -/
structure Final (P : Par) (base W : Nat) (B : Nat → BitVec 64) : Prop where
  rep : Rep base W B (xs P)
  nd : (xs P).Nodup

/-- The word loop (`.Lsi_w` (56) with `i = |offs B (64 d)|`, and `.Lsi_wn` (70) with
`i = |offs B (64 (d + 1))|`; `i` is given separately): `rsi = base + 64 d - 1`. -/
structure SX (P : Par) (base W : Nat) (B : Nat → BitVec 64) (d i : Nat) (Bv xv : Nat → Int)
    (s : MachineData) : Prop where
  fix : Fix P s
  mem : s.dmem =⋆ Body P Bv xv
  words : ∀ j, j < W → Bv j = (B j).toInt
  wr : Wr P base W B i xv
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 base
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 d
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 i
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 W
  rsi : s.regs.rsi.toBitVec + 1#64 = BitVec.ofNat 64 (base + 64 * d)
  dw : d < W

/-- The bit loop (`.Lsi_b`, 60): `r9 = word`, the bits of `B d` from `c` on. -/
structure SB (P : Par) (base W : Nat) (B : Nat → BitVec 64) (d i c : Nat) (word : BitVec 64)
    (Bv xv : Nat → Int) (s : MachineData) : Prop where
  fix : Fix P s
  mem : s.dmem =⋆ Body P Bv xv
  words : ∀ j, j < W → Bv j = (B j).toInt
  wr : Wr P base W B i xv
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 base
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 d
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 i
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 W
  rsi : s.regs.rsi.toBitVec + 1#64 = BitVec.ofNat 64 (base + 64 * d)
  r9 : s.regs.r9.toBitVec = word
  dw : d < W
  c64 : c ≤ 64
  hw : ∀ r < 64, word.getLsbD r = (decide (c ≤ r) && (B d).getLsbD r)
  hi : i = (offs B (64 * d + c)).length

/-! ## Memory helpers -/

theorem body_rot {P : Par} {Bv xv : Nat → Int} {m : Mem 64} (h : m =⋆ Body P Bv xv) :
    m =⋆ CellsAt 4 P.p xv P.X.size ⋆ (CellsAt 8 (P.r - 512#64) Bv 64 ⋆
      (RetCell P.ra P.r ⋆ (Owned 208 (P.r - 720#64) ⋆ P.R))) := by
  unfold Body at h
  have e : (CellsAt 8 (P.r - 512#64) Bv 64 ⋆ (CellsAt 4 P.p xv P.X.size ⋆
      (RetCell P.ra P.r ⋆ (Owned 208 (P.r - 720#64) ⋆ P.R)))) =
      CellsAt 4 P.p xv P.X.size ⋆ (CellsAt 8 (P.r - 512#64) Bv 64 ⋆
      (RetCell P.ra P.r ⋆ (Owned 208 (P.r - 720#64) ⋆ P.R))) := by ac_rfl
  rw [e] at h; exact h

theorem body_unrot {P : Par} {Bv xv : Nat → Int} {m : Mem 64}
    (h : m =⋆ CellsAt 4 P.p xv P.X.size ⋆ (CellsAt 8 (P.r - 512#64) Bv 64 ⋆
      (RetCell P.ra P.r ⋆ (Owned 208 (P.r - 720#64) ⋆ P.R)))) : m =⋆ Body P Bv xv := by
  unfold Body
  have e : (CellsAt 8 (P.r - 512#64) Bv 64 ⋆ (CellsAt 4 P.p xv P.X.size ⋆
      (RetCell P.ra P.r ⋆ (Owned 208 (P.r - 720#64) ⋆ P.R)))) =
      CellsAt 4 P.p xv P.X.size ⋆ (CellsAt 8 (P.r - 512#64) Bv 64 ⋆
      (RetCell P.ra P.r ⋆ (Owned 208 (P.r - 720#64) ⋆ P.R))) := by ac_rfl
  rw [e]; exact h

/-- An array cell of the body. -/
theorem ld_x {P : Par} {Bv xv : Nat → Int} {m : Mem 64} (h : m =⋆ Body P Bv xv) {i : Nat}
    (hi : i < P.X.size) : ∃ F, m =⋆ Eq ((Int.toBytes 4 (xv i)).At (cellAddr 4 P.p i)) ⋆ F :=
  Track4.CellsAt.load (body_rot h) hi

/-- A bitmap word of the body. -/
theorem ld_w {P : Par} {Bv xv : Nat → Int} {m : Mem 64} (h : m =⋆ Body P Bv xv) {j : Nat}
    (hj : j < 64) : ∃ F, m =⋆ Eq ((Int.toBytes 8 (Bv j)).At (cellAddr 8 (P.r - 512#64) j)) ⋆ F := by
  unfold Body at h; exact Track4.CellsAt.load h hj

theorem st_x {P : Par} {Bv xv : Nat → Int} {m : Mem 64} (h : m =⋆ Body P Bv xv) {i : Nat}
    (hi : i < P.X.size) (v : Int) :
    m.storeInt (cellAddr 4 P.p i) 4 v =⋆ Body P Bv (Track4.upd xv i v) :=
  body_unrot (Track4.CellsAt.store (body_rot h) hi v)

theorem st_w {P : Par} {Bv xv : Nat → Int} {m : Mem 64} (h : m =⋆ Body P Bv xv) {j : Nat}
    (hj : j < 64) (v : Int) :
    m.storeInt (cellAddr 8 (P.r - 512#64) j) 8 v =⋆ Body P (Track4.upd Bv j v) xv := by
  unfold Body at h ⊢; exact Track4.CellsAt.store h hj v

theorem x_lt (P : Par) (hb : P.start + P.len ≤ P.X.size) {q : Nat} (hq : q < P.len) :
    P.start + q < P.X.size := by omega

end Track3.SpSortints
