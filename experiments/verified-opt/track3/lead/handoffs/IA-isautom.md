# IA: `t3_isautom` (assembly, model, pure layer) — handoff

Status: asm FINAL (build-1, commit `8af66391` on branch `t3/ia` in `~/track3-scratch/wt-ia`);
model FROZEN (0 trace mismatches); pure layer DONE (`run_isautom` proved, standard axioms).

Source: `T3/asm/t3.s` (header comment before `t3_isautom` is the authoritative register map);
`T3/asm/naugraph.s` `dispatch_graph`: `.quad isautom` -> `.quad t3_isautom` (first slot,
.data 0x410080). t3_refine unchanged (bytes 0x4098c0..0x409ffc identical to `dd34893a`).

## 1. Label / loop structure (C = iter2-design.md §3)

| Label | addr (build-1) | C | What |
|---|---|---|---|
| `t3_pad0` | 0x409ffc | — | 4-byte nopl, own chunk (.globl @function), so chunk054 stays t3_refine |
| `t3_isautom` | 0x40a000 | entry | push rbx, rbp, r12; r9d = ecx (m), r8d = r8d (n), r10 = 0 (i), r11 = rdi (pg) |
| `.Lia_row` (head) | 0x40a010 | `for (i..)` test, row setup | `i >= n` (unsigned 64) -> `.Lia_true`; rbx = g + 8*(m*perm[i]) (movslq, imul r9, lea); rbp = i >> 6; rcx = i; r12 = (0x7fff... >> cl) & pg[w] |
| `.Lia_bits` (head) | 0x40a040 | `while (x != 0)` | x == 0 -> `.Lia_word`; rcx = bsr x; x ^= 1 << cl; rax = 64w + 63 - rcx; rcx = perm[rax] (movslq); rdx = pgp[rcx >> 6]; rax = MIN >> cl; `test rax, rdx`; zero -> `.Lia_false`; `jmp .Lia_bits` |
| `.Lia_word` | 0x40a085 | `if (++w == m) break; x = pg[w]` | inc rbp; rbp == r9 -> `.Lia_next`; r12 = pg[w]; `jmp .Lia_bits` |
| `.Lia_next` | 0x40a093 | `++i` | inc r10; r11 += 8*m (lea (r11,r9,8)); `jmp .Lia_row` |
| `.Lia_true` | 0x40a09f | `return TRUE` | eax = 1; pop r12, rbp, rbx; ret |
| `.Lia_false` | 0x40a0a9 | `return FALSE` | eax = 0 (xorl); pop r12, rbp, rbx; ret |
| `t3_free` | 0x40a0b0 | — | filler (unchanged definition) |

t3_isautom is 0x40a000..0x40a0b0 (176 bytes). Two loop heads; `.Lia_row` is top-tested
(`cmp; jae out`), `.Lia_bits` is top-tested (`test; je .Lia_word`), and the word step
`.Lia_word` jumps back to the same head `.Lia_bits` (one loop, one head, as the C's
`for (;;) { while (x) ...; if (++w == m) break; x = pg[w]; }`). Every jcc targets a label inside
t3_isautom; no absolute addresses of own code, no statics, no calls (layout-independent).
Encodings used: push/pop, mov r32/r64, movslq, imul Gv,Ev, lea, cmp, jcc rel8/rel32, jmp
rel8/rel32, test r,r, and r,m, shr/shl imm8, shr/shl cl, bsr, xor, inc, movabs, ret.

## 2. Register / stack map

Map R (`.Lia_row` head): rdi g, rsi perm, r8 n (zero-extended from r8d), r9 m (zero-extended
from ecx), r10 i, r11 pg = g + 8*m*i. rbx, rbp, r12 hold the saved caller values below rsp at
the first entry, scratch afterwards.
Map B (`.Lia_bits` head): Map R plus rbx pgp = g + 8*m*perm[i], rbp w (word index, i>>6 <= w < m),
r12 x (pending bits); rax, rcx, rdx scratch.
Exit: eax = 1 (`.Lia_true`) or 0 (`.Lia_false`); rbx, rbp, r12 restored; rsp = entry rsp + 8
after ret. Written: rax, rcx, rdx, r8..r11 (caller-saved), flags.
bsr: Kraken writes `63 - clz x` (x != 0); so b = clz x and the vertex is 64w + 63 - rcx = 64w + clz x.
`shlq %cl, %rax` and `shrq %cl, ...` use cl & 63; no flags are read after them (the next flag
reader follows an xor / test). All arithmetic 64-bit; indices < 2^37 (m < 2^25, n < 2^31).
perm entries are read with movslq (they are in [0, n), so sign extension = zero extension).

## 3. Deviations from the C

1. `x ^= 1 << bsr(x)` before the perm load (the C's order); `b` is not formed: the index is
   `64*w + 63 - bsr(x)` (= 64w + b).
2. `pg` is kept as a pointer advanced by 8m per row (`.Lia_next`) instead of `g + m*i`.
3. `pgp` by `movslq; imul m; lea (g, ., 8)` (64-bit, m * perm[i] < 2^56).
No other deviation; loop structure as the C.

## 4. Stack

3 pushes = 24 bytes below the return address (budget 96). No calls.

## 5. Tests

- Build `bash T3/build.sh ~/track3-scratch/ia/build-1`: layout.txt vs `T3/layout-iter1.txt`:
  the only change is in the .data line: 0x410080..0x410082 (the isautom slot) joins iteration 1's
  0x410098 refine slot; F differs (448 ranges instead of 477); the .eh_frame tail and ELF header
  lines are identical to iteration 1's. t3_refine bytes identical to `dd34893a`.
- Decoder: `check_decoder_to.sh ~/track3-scratch/ia/build-1/dense ~/track3-scratch/ia/dc-1`:
  10281 instructions, 58 regions, 0 disagreements.
- `outcheck.py`: OK 149/149.
- randtest (`~/track3-scratch/a1/randtest.py` vs `dd34893a`): seeds 1, 2, 3 x 120: 120/120
  identical each (`~/track3-scratch/ia/rt-1-s{1,2,3}.log`).

## 6. Result

- ELF `~/track3-scratch/ia/build-1/dense`, sha256
  `c1fab3a700742602611eb87a93982aecdfdf1fb93bded2b14b74a3c2082e3fc8`.
- Commit `8af66391` on `t3/ia` (t3.s + naugraph.s slot).
- counts (`~/track3-scratch/ia/counts-1.json`, base `dd34893a`, base/cand): instructions total
  1.036, paired geomean 1.046; cycles total 1.024 (31.28 G -> 30.54 G), paired geomean 1.029.
- perf (cycles:u, 149 inputs, build-1, `~/track3-scratch/ia/perf-1.data`): t3_refine 56.7%,
  targetcell 29.7%, t3_isautom 7.6%, cheapautom 1.0%, old refine 1.0%; nextelement (2.6%
  before, called by gcc's isautom) is gone. In absolute cycles t3_isautom ~2.32 G vs gcc
  isautom + nextelement ~3.1 G. t3_isautom is load-latency bound: 46% of its samples on the
  instruction after `pgp[pj >> 6]`, 17% after `perm[64w+b]` (random rows of g; inherent to
  the C's algorithm).

## 7. Model (`P/Track4/Fn/T3Isautom/Model.lean`, namespace `Track3.Isautom`, no imports)

| model | asm | signature |
|---|---|---|
| `Par {n m : Nat, g : Nat → BitVec 64, perm : Nat → Int}` | rdi/rsi/ecx/r8d + memory | row v = words `g (m*v + k)` |
| `bit c = (1#64 <<< 63) >>> (c % 64)` | `movabs MIN; shr cl` | |
| `after i = 0x7fffffffffffffff#64 >>> (i % 64)` | `movabs; shr cl` in row setup | |
| `maps P i q : Bool` | `test rax, rdx` | `g (m*(perm i).toNat + (perm q).toNat/64) &&& bit (perm q).toNat != 0` |
| `bits P i w x : Nat → Option Bool` (fuel) | `.Lia_bits` head (bit step and `.Lia_word`) | `some false` = return 0, `some true` = row done; bit b = `x.clz.toNat`, clear `x ^^^ (1#64 <<< (63 - b))`, vertex `64*w + b`; word step: `w + 1 = m` -> `some true`, else `x := g (m*i + (w+1))` |
| `first P i = g (m*i + i/64) &&& after i` | row setup | |
| `rows P i : Nat → Option Bool` (fuel) | `.Lia_row` head | `n ≤ i` -> `some true`; else `bits P i (i/64) (first P i) (65*m)`, `some true` -> `rows P (i+1)` |
| `run P = rows P 0 (n + 1)` | whole routine | eax = 1 iff `run P = some true` |

Step lemmas: Lean's equation lemmas (`rw [bits]`, `rw [rows]`).

## 8. Trace results

Tracer `~/track3-scratch/ia/iatrace` (source `iatrace.c`, adapted from p1/rtrace.c): breakpoint
at the entry, records rdi rows (`graph n m` + `row` lines, re-emitted when the graph content,
n or m change), `call idx m M n N digraph D`, `perm <n ints>`, `out <eax>`, `end`; calls 1..50,
then every 20th, at most 2000 per input. Driver `~/track3-scratch/ia/runtrace.sh ELF ENTRY DIR`.
- old isautom 0x4078a0 on `dd34893a`: `~/track3-scratch/ia/tr-old/` (149 files, 8321 calls,
  3561 records, 536 with result 0).
- t3_isautom 0x40a000 on build-1: `~/track3-scratch/ia/tr-new/` (record bodies identical to
  tr-old).
- Checker `~/track3-scratch/ialean/IA/Checker.lean` (`lake build iacheck`;
  `.lake/build/bin/iacheck FILES`): model `run` and HexGraphIso `isautom ⟨rows⟩ perm` vs the
  recorded eax. tr-old: 3561 records, 0 hex mismatches, 0 model mismatches
  (`~/track3-scratch/ia/chk-old.log`). tr-new: 3561 records (536 false), 0 hex mismatches, 0 model mismatches (`~/track3-scratch/ia/chk-new-2.log`).

## 9. Pure layer (published statements)

Files (namespace `Track3.Isautom`; imports only the model, `NautyVerified.Spec.Setwords`,
`HexGraphIso.Nauty.Cert.Translator`; all build in `~/track3-scratch/ialean`, no sorry, no
native_decide, `#print axioms` = propext, Classical.choice, Quot.sound; please add the files to
the lead's build):
- `P/Track4/Fn/T3Isautom/PureBits.lean`: `getMsbD_bit`, `and_bit_ne : (w &&& bit c != 0#64) =
  w.getMsbD (c % 64)`, `getMsbD_after`, `clz_toNat_lt (x ≠ 0)`, `clz_toNat_le`, `clz_zero`,
  `getMsbD_clz`, `getMsbD_lt_clz`, `getMsbD_clear`, `clz_lt_clz_clear` (the bit-loop measure),
  and `bsr_toNat (hx : x ≠ 0#64) : (BitVec.ofNat 64 63 - x.clz).toNat = 63 - x.clz.toNat`
  (Kraken's `bsr` result vs the model's `b = clz x`).
- `P/Track4/Fn/T3Isautom/PureMain.lean`:

```lean
theorem run_isautom {n : Nat} (rows : Array (VSet n)) (perm : Array Nat) (M : Nat)
    (gw : Nat → BitVec 64) (pv : Nat → Int)
    (hrep : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hperm : ∀ x < n, perm[x]! < n) (hnm : n ≤ 64 * M) (_h31 : 64 * M < 2 ^ 31)
    (hpv : ∀ x < n, pv x = (perm[x]! : Int)) :
    run { n := n, m := M, g := gw, perm := pv } = some (Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm)
```
  Per-loop facts: `bits_spec` (with `w < m` and fuel `> (64 - clz x) + 65 (m - w - 1)` the bit
  loop returns `some b`, `b ↔ Pending`), `first_pending`, `rows_spec`; for the Kraken side the
  invariant `Sub P v w x` (the pending bits are row members) with `sub_first`, `sub_word`,
  `sub_clear`, and
  `idx_lt (hrep : SetRep (fun k => P.g (P.m * v + k)) P.m rows[v]!) (hw : w < P.m) (hs : Sub P v w x)
  (hx : x ≠ 0#64) : 64 * w + x.clz.toNat < n` (the `perm[64w+b]` load is in bounds; then
  `pj < n` from `hperm`, so `pj / 64 < M`) and `load_lt (ha : a < n) (hb : b < M) : M * a + b < M * n`
  (every `g` load is inside `CellsAt 8 g … (M * n)`).
  Suggested Kraken invariant at `.Lia_bits`: Map B, `i < n`, `i / 64 ≤ w < M`, `Sub P i w x`, and
  the remaining run equals `bits P i w x fuel` for the fuel given by `bits_spec`.

What remains (not IA's task): the Kraken proof of t3_isautom against the model (Seg lemmas per
block), `IsautomC (Int64.ofInt <entry>)` from it with `run_isautom`, and the rule-2 edits
(`isautomA`, the bundle's `isautom` field, direct users of `Fn.dense_isautom_spec`, e.g.
`Fn/Search/Othernode/AutoProcL.lean`). In the final ELF t3_isautom sits after t3_targetcell
(lead: probably 0x40a300); the asm is layout-independent, so only addresses change.
