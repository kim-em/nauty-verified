# Sparse iteration 3: `t3s_nv_read` and `t3s_nv_write` (design, binding for the model and proof)

Written by agent SN (track 3, sparse) on 2026-12-14. Read `lead/BRIEF.md`, ARCHITECTURE.md §3
(amendment 2a) and `lead/sp-iter2-design.md` first.
`T3` = `experiments/verified-opt/track3`, `P` = `experiments/verified-opt/track4/proof`.
Branch `t3/sn` (worktree `~/track3-scratch/wt-sn`), scratch `~/track3-scratch/sn`.
Base: sparse iteration 2 (`t3/ss` abe66fd6, sparse ELF `350e707b`).
Result: sparse ELF `d2100100bcff40340c5a3dc954150597fbbcdf983e0cb32452ca8ecdf116ff5a`; the dense ELF
is unchanged (`ef354d36…fb80`).

> **Iteration 3 as built (seventh lead, IO1, 2026-12-14).** This note was written for SN's ELF
> d2100100. The ELF now being proved is **699e780f** (t3/io1 925f1f8f, ported to t3/io):
> - `t3s_nv_read` at 0x40dac0 (315 bytes) is IO1's unrolled routine. It has no loop. The fast
>   path needs p + 8 <= inlen, c0 whitespace, c1..c(i-1) digits and c_i a non-digit, for i in
>   2..7. It then sets inpos = p + i and rax = the digits' value (Horner with lea; 6 digits at
>   most). Every other case jumps to 0x4016c0 before writing anything.
>   The asm comments in `asm/t3s.s` are the reference; §3's nv_read C and §6's loop heads are
>   superseded.
> - `t3s_pad2` is at 0x40dbfb.
> - `t3s_nv_write` is at **0x40dc00**: SN's SWAR routine, byte for byte, at a new address. §3
>   and §4 still hold for it.
> - `t3s_free` covers [0x40dce0, 0x410c85).
> - The 23 rel32 values in §2's table for nv_write are stale: they now resolve to 0x40dc00.
>   The authoritative list is `layout-sparse-iter3.txt`, regenerated from 699e780f.
> - Counts vs 350e707b: cycles 1.038 / 1.035, instructions 1.099 / 1.124
>   (`~/track3-scratch/io1/counts-U*.json`).

## 0. Why, and what was measured first

In iteration 2's profile, nv_read takes 9.2% and nv_write 6.7%. Both are called directly from
`main`, and nv_write also from `emit_generator`. Over the 149 inputs, the program makes 23.13 M
`nv_read` calls (97.1 MB of input, 3.20 digits per number on average) and 27.41 M `nv_write`
calls (115.3 MB of output, 3.21 digits per number).

How the old nv_read's samples split by block (perf annotate of `sp/perf-s2.data`):

| block | addresses | share of nv_read |
|---|---|---:|
| entry (load inpos, inlen, the read arguments) | 0x4016c0..0x4016e0 | 9.4% |
| whitespace loop (`.L113`, stores inpos for every byte) | 0x4016e0..0x401711 | 27.1% |
| sign test and dispatch, then the reload of inpos just stored (`.L74`) | 0x401711..0x401750 | 21.4% |
| digit loop (`.L81`/`.L92`/`.L121`, a store of inpos and a load of inlen for every digit) | 0x401750..0x40177e | 33.1% |
| refill (`read`) and its EINTR retry | 0x40177e..0x4017c3, 0x4017d8.. | 0.0% |
| return (negation) | 0x4017c3..0x4017d8 | 9.0% |

For the old nv_write, about 45% of the samples are in the digit loop (0x401480..0x4014b4: a
`mul` by 1/10 and a byte store to the red zone per digit). Another 30% are in the unrolled
reversed copy (0x4014ef..), whose exit depends on the digit count. The flush (`write`) is
negligible.

## 1. What the contracts fix (`P/Track4/Sp/Fn/NvRead.lean`, `NvWrite.lean`, `Sp/Lib/IO.lean`)

- **nv_read**, `sparse_nv_read_spec`:
  - pre: `SysV.Call 0 (InState os.stdin I ⋆ R) ra t ∧ ReadsAs I x rest`.
  - post: `NvReadPost`, that is: `os'.out = os.out`; `SysV.Ret 0 (InState os'.stdin rest ⋆ R)`; `rax = ofInt x`;
    `rom` is unchanged; `SameKeys`.
  - The stack budget is **0** (`Reserve 0`): no push and no red-zone use.
  - `InState stdin I` is *existential* in `pos len eof buf`. It fixes only `buf.length = 65536`,
    `pos ≤ len ≤ 65536`, `eof ≤ 1`, `eof ≠ 0 → stdin = []`, and the view
    `(buf.drop pos).take (len - pos) ++ stdin = I`.
  - So the contract does **not** fix inpos, inlen, ineof or the buffer bytes, only the logical
    unread input. The new routine nevertheless leaves exactly the old one's values (§3).
- **nv_write**, `sparse_nv_write_spec`:
  - pre: `SysV.Call 40 (OutState os.out O ⋆ R) ra t ∧ RomOk t ∧ rdi = ofInt x ∧ x in long range`.
  - post: `os'.stdin = os.stdin`; `SysV.Ret 40 (OutState os'.out (O ++ decimal x ++ [10]) ⋆ R)`; `rom` is unchanged;
    `SameKeys`.
  - The stack budget is **40** bytes (`Reserve 40`, the red zone the old routine uses for its
    digits).
  - `OutState out O` is existential in `len buf`. It fixes `buf.length = 65536`, `len ≤ 65536`,
    all writes on fd 1, and `out.flatMap (·.2) ++ buf.take len = O`.
  - The bytes of `outbuf` at and beyond `outlen` are not fixed. The new routine stores 8 bytes
    at `outbuf + outlen`, then `'\n'`. Bytes `[outlen' , outlen + 8)` can therefore differ from
    the old routine's stale contents: they are zeros. They are never written out, and the
    contract does not fix them.
- The error paths (`end_of_input`: a flush, then `write(2, msg)` and `exit(2)`; nv_write's
  `exit(1)` on a failed `write`) are unreachable under these preconditions. The new routines
  keep them by **tail-jumping to the old routine**, so its error paths stay byte for byte the
  same.

## 2. Placement and redirect

- In `T3/asm/t3s.s`, after `t3s_sortints`:
  - `t3s_pad1` [0x40daa7, 0x40dac0): `.nops` up to a 64-byte boundary. It uses the same
    expression as `t3s_pad0`, `(0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f`.
  - `t3s_nv_read` [0x40dac0, 0x40db65), 165 bytes.
  - `t3s_pad2` [0x40db65, 0x40db80).
  - `t3s_nv_write` [0x40db80, 0x40dc60), 224 bytes.
  - `t3s_free` [0x40dc60, 0x410c85): the unchanged filler expression. It still ends at
    0x410c85, and the code segment's filesz is 0xfc85.
- Both routines are sparse-only. The dense build does not assemble `t3s.s` or `sparse_main.s`, so
  the dense ELF stays at `ef354d36…`.
- In `T3/asm/sparse_main.s`, all 23 `call nv_read`/`call nv_write` become
  `call t3s_nv_read`/`call t3s_nv_write`. Each stays `e8 rel32` (5 bytes) at the same
  address. That is 4 nv_read sites in `main`, 17 nv_write sites in `main` and 2 in
  `emit_generator`.
- No other unit calls either routine. The old `nv_read` (0x4016c0) and `nv_write` (0x401410)
  stay in place as the fallback targets.
- **Layout diff against iteration 2** (`350e707b` → `d2100100`, over the loaded file bytes
  0..0x14120):
  - F;
  - the ELF header's `e_shoff` (file offsets 0x28..0x29, `88 5d → 00 5e`: `.symtab` grows by
    four symbols);
  - exactly these 23 × 4 displacement bytes (also in `T3/layout-sparse-iter3.txt`):

| call at | in | old rel32 | new rel32 | old target | new target |
|---|---|---|---|---|---|
| 0x401011 | main | `aa 06 00 00` | `aa ca 00 00` | 0x4016c0 nv_read | 0x40dac0 |
| 0x401090 | main | `2b 06 00 00` | `2b ca 00 00` | 0x4016c0 nv_read | 0x40dac0 |
| 0x401145 | main | `76 05 00 00` | `76 c9 00 00` | 0x4016c0 nv_read | 0x40dac0 |
| 0x40119d | main | `1e 05 00 00` | `1e c9 00 00` | 0x4016c0 nv_read | 0x40dac0 |
| 0x40128c | main | `7f 01 00 00` | `ef c8 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x4012a7 | main | `64 01 00 00` | `d4 c8 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x4012b6 | main | `55 01 00 00` | `c5 c8 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x4012d7 | main | `34 01 00 00` | `a4 c8 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x4012e8 | main | `23 01 00 00` | `93 c8 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x4012fc | main | `0f 01 00 00` | `7f c8 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x40133f | main | `cc 00 00 00` | `3c c8 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x401361 | main | `aa 00 00 00` | `1a c8 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x40136e | main | `9d 00 00 00` | `0d c8 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x40137b | main | `90 00 00 00` | `00 c8 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x401388 | main | `83 00 00 00` | `f3 c7 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x401395 | main | `76 00 00 00` | `e6 c7 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x4013a2 | main | `69 00 00 00` | `d9 c7 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x4013af | main | `5c 00 00 00` | `cc c7 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x4013bc | main | `4f 00 00 00` | `bf c7 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x4013c9 | main | `42 00 00 00` | `b2 c7 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x4013e6 | main | `25 00 00 00` | `95 c7 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x402041 | emit_generator | `ca f3 ff ff` | `3a bb 00 00` | 0x401410 nv_write | 0x40db80 |
| 0x40205f | emit_generator | `ac f3 ff ff` | `1c bb 00 00` | 0x401410 nv_write | 0x40db80 |

(The displacement field is at call + 1 .. call + 5.) For the proof:
- the callers' proofs (`Sp/Fn/Harness/Main*.lean`, `Sp/Fn/EmitGenerator.lean`) are
  re-elaborated with the new target constants;
- `t3s_nv_read_spec` and `t3s_nv_write_spec` have exactly the statements of
  `sparse_nv_read_spec` and `sparse_nv_write_spec`, at 0x40dac0 and 0x40db80.

Label addresses (from `objdump` of `d2100100`):

| label | addr | label | addr |
|---|---|---|---|
| `t3s_nv_read` | 0x40dac0 | `t3s_nv_write` | 0x40db80 |
| `.Lr_ws` (whitespace loop head) | 0x40dad3 | `.Lw_old` (`jmp 0x401410`) | 0x40dc5b |
| `.Lr_dig` (first digit) | 0x40db23 | | |
| `.Lr_dl` (digit accumulate) | 0x40db28 | | |
| `.Lr_dn` (digit loop head) | 0x40db30 | | |
| `.Lr_end` | 0x40db4a | | |
| `.Lr_old` (`jmp 0x4016c0`) | 0x40db60 | | |

## 3. Reference C (the asm implements exactly this, loop by loop)

All variables are `uint64` held in 64-bit registers. Bytes are loaded with `movzbl`
(zero-extension). Every compare is a 64-bit unsigned `cmpq` (`jae/jbe/ja/je/jne`).

### t3s_nv_read

```c
long t3s_nv_read(void)
{
    uint64 p = inpos, len = inlen, sign = 0;      /* rcx, rsi, r9 */
    uint64 c, d, V;                               /* rax, rdx, rax */
    for (;;) {                                    /* .Lr_ws: head */
        if (p >= len) return nv_read();           /* tail jump, nothing written */
        c = inbuf[p];
        d = c - 48;
        if (d <= 9) goto dig;                     /* a digit at p */
        ++p;
        if (c == 32) continue;
        if (c - 9 <= 4) continue;                 /* '\t'..'\r' */
        if (c != 45) return nv_read();            /* '+' or a bad byte */
        break;                                    /* '-' at p-1 */
    }
    if (p >= len) return nv_read();
    d = inbuf[p] - 48;
    if (d > 9) return nv_read();                  /* '-' and then a non-digit */
    sign = 1;
dig:                                              /* .Lr_dig: d = inbuf[p] - 48 <= 9 */
    V = d;
    for (;;) {                                    /* .Lr_dn: head */
        ++p;
        if (p >= len) return nv_read();           /* the number reaches the end of the buffer */
        d = inbuf[p] - 48;
        if (d > 9) break;                         /* .Lr_end */
        V = 10 * V + d;                           /* .Lr_dl: lea (V,V,4); lea (d,V,2), mod 2^64 */
    }
    inpos = p;                                    /* the terminator, as in nv_read */
    return sign ? -V : V;                         /* neg + cmovne, mod 2^64 */
}
```

The tail jump `return nv_read()` is `jmp 0x4016c0` at the entry `rsp`. At every one of the five
jump points, memory is exactly as at entry: the only store is `inpos = p` at `.Lr_end`, after
the last jump. Only `rax rcx rdx rsi r9` and the flags have changed, and those are
caller-saved. So the old routine's precondition `SysV.Call 0 (InState os.stdin I ⋆ R) ra t ∧ ReadsAs I x rest`
holds unchanged, and `sparse_nv_read_spec` gives the post directly.

### t3s_nv_write

```c
void t3s_nv_write(long x)                          /* rdi */
{
    uint64 L = outlen;                             /* r8 */
    if (L > 65512) { nv_write(x); return; }        /* a flush is due: tail jump, nothing written */
    if ((uint64)x > 99999999) { nv_write(x); return; }   /* x < 0 or x >= 10^8: tail jump */
    uint64 hi = ((uint64)x * 0xd1b71759) >> 45;    /* x / 10000 (exact for x < 2^32) */
    uint64 lo = x - 10000 * hi;
    uint64 m  = hi | (lo << 32);                   /* rsi: lanes [hi, lo], each < 10^4 */
    uint64 h  = ((m * 10486) >> 20) & 0x0000007f0000007f;   /* per 32-bit lane: lane / 100 */
    uint64 m2 = h | ((m - 100 * h) << 16);         /* 16-bit lanes, each < 100 */
    uint64 t  = ((m2 * 103) >> 10) & 0x000f000f000f000f;    /* per 16-bit lane: lane / 10 */
    uint64 dg = t | ((m2 - 10 * t) << 8);          /* 8 digit bytes; byte 0 = the most significant */
    uint64 y  = dg | (1UL << 60);                  /* bts $60: y != 0 */
    y &= -y;                                       /* the lowest set bit */
    uint64 s  = bsr(y) & 56;                       /* rcx: 8 z, z = the number of leading zero digits, z <= 7 */
    uint64 a  = (dg + 0x3030303030303030) >> s;    /* the 8 - z digits in ASCII, then z zero bytes */
    *(uint64 *)(outbuf + L) = a;                   /* outbuf[L .. L+8) */
    uint64 e  = L + 8 - (s >> 3);                  /* L + ndig, ndig = 8 - z */
    outbuf[e] = '\n';
    outlen = e + 1;
}
```

The tail jumps happen before any store, with `rdi`, `rsp`, memory and the red zone as at entry.
So `sparse_nv_write_spec`'s precondition holds as given (`RomOk` too, since `rom` and `dmem` are
unchanged), and its post is the post.

## 4. Why the contract holds on the fast paths

**nv_read.** From `InState` we get `pos len eof buf` with `view ++ stdin = I`, where
`view = (buf.drop pos).take (len - pos)`. From `ReadsAs` we get `I = ws ++ decimal x ++ rest`,
with `rest.head?` not a digit.
- **Whitespace loop**, invariant at `.Lr_ws`: `pos ≤ p ≤ len`, `buf[pos..p)` are all `IsSpace`,
  and `I = buf[pos..p) ++ I'`, where `I' = (buf.drop p).take (len - p) ++ stdin`.
  - A byte that is neither a space nor `'-'` nor a digit cannot occur in `ws ++ decimal x`
    before the first digit. This is `rdp_ws`'s case analysis. The jump to the old routine
    covers it anyway, so no proof that it is unreachable is needed.
  - On leaving the loop at a digit or at `'-'`, the bytes skipped are exactly `ws`, because
    `decimal x` starts with `'-'` or a digit and neither is `IsSpace` (`not_space_45`,
    `not_space_of_digit`). So the remaining input is `decimal x ++ rest`.
- **`'-'`**: `decimal x` starts with `'-'` iff `x < 0` (`decimal_eq`). The digits then follow, and
  `digitsOf` is nonempty (`digitsOf_ne_nil`).
- **Digit loop**, invariant at `.Lr_dn`: `q0 ≤ p < len`, `buf[q0..p]` are digits, and
  `V = digVal 0 buf[q0..p] mod 2^64`, where `q0` is the index of the first digit.
  - When the loop leaves at `.Lr_end`, `buf[p]` is not a digit and `p < len`. By `dig_stop`,
    `buf[q0..p) = digitsOf |x|`, and `rest = (buf.drop p).take (len - p) ++ stdin`, which
    starts with `buf[p]`.
  - `V = |x| ≤ 2^63` (no wrap, by `digitsOf_spec`), so `sign ? -V : V = ofInt x` (`neg_result`).
- **Post**:
  - the new state is `InState stdin rest` with `pos' = p` and the same `len eof buf`;
  - `os` is unchanged: no syscall, no output;
  - `rom` is unchanged and `SameKeys` holds (one store into an existing `inpos` cell);
  - `rsp` and the callee-saved registers are untouched, and there is no stack use, which meets `Reserve 0`.
- **Same as the old routine**: when the number lies inside the buffer, the old nv_read does not
  refill. It leaves `inpos = p` at the terminator (`L92` reads `inbuf[inpos]` without consuming
  it), and the same `inlen`, `ineof` and buffer. So the whole data segment is bit-identical
  after either routine (checked by the in-situ test, §8).

**nv_write.** From `OutState` we get `L buf` with `out.flatMap ++ buf.take L = O`, and `L ≤ 65512` on the fast
path.
- The value: for `0 ≤ x < 10^8`, `dg`'s byte `i` is the digit of weight `10^(7-i)` of `x`, written
  with 8 digits and leading zeros. Each magic division is exact on its range:
  - `x * 0xd1b71759 >> 45 = x / 10^4` for `x < 2^32`;
  - `(v * 10486) >> 20 = v / 100` for `v < 10^4`;
  - `(v * 103) >> 10 = v / 10` for `v < 100`.
  All three were checked exhaustively; a Lean proof can use `decide` on the 10^4 / 100 ranges,
  or the `div10_magic` pattern.
- No lane carries into its neighbour:
  - a 32-bit lane times 10486 is below 2^28;
  - a 16-bit lane times 103 is below 2^14;
  - each mask keeps only the bits of one lane's quotient.
  The 64-bit products do not overflow (`lo << 32` times 10486 is below 2^60).
- `z` = the number of leading zero digits = the number of low zero bytes of `dg`. For `x = 0`,
  `dg = 0`; bit 60 makes `bsr` return 60, and `60 & 56 = 56`, so `z = 7`. The shift count is
  `8z ∈ {0, 8, …, 56}`, and no flags are read after the shift.
- `ndig = 8 - z` is the length of `digitsOf x`, and `a`'s first `ndig` bytes are
  `digitsOf x` (`decimal x` for `x ≥ 0`).
- The new buffer is `buf'`: `buf` with `[L, L+8)` replaced by `a`'s bytes, then `buf'[L+ndig] = 10`.
  So `buf'.take (L + ndig + 1) = buf.take L ++ decimal x ++ [10]`, and `outlen' = L + ndig + 1 ≤ 65521`.
  The highest byte written is `L + 8 ≤ 65520 < 65536`.
- **Post**: `OutState out (O ++ decimal x ++ [10])` with the same `out`; `stdin` is unchanged; the red zone
  is untouched (Reserve 40 is returned as it was); `rom` is unchanged and `SameKeys` holds (stores
  into existing `outbuf` and `outlen` cells).
- **Same as the old routine**: the old nv_write would not flush either, since its test is
  `outlen > 65512`. It writes the same `ndig + 1` bytes at `L` and sets the same `outlen`. Only the
  bytes in `[L + ndig + 1, L + 8)`, which lie past the new `outlen`, differ (zeros instead of
  stale bytes).

## 5. Register and frame map, and stack use

| routine | register | role |
|---|---|---|
| t3s_nv_read | rcx | p (inpos while scanning) |
| | rsi | len (inlen) |
| | rax | the byte c, then V |
| | rdx | c − 48 (the digit), and −V at the end |
| | r9 | sign (0/1) |
| t3s_nv_write | rdi | x (read only) |
| | r8 | L (outlen) |
| | rsi | m, m2, dg, then the ASCII word a |
| | rax | the quotient lanes hi, h, t, then y, then e |
| | rdx | the products and masks, then −y |
| | rcx | bsr, s, z |

No callee-saved register is written, nor rsp, and there is no push or call. The direction flag
is untouched. Neither routine uses xmm registers.
- Stack use is 0 bytes against `Reserve 0` (nv_read) and `Reserve 40` (nv_write).
- The fallbacks are tail jumps at the entry `rsp`, so the old routines get their whole budgets:
  0 bytes for nv_read, and the 40-byte red zone for nv_write.

Encodings used are all in `Decode.lean`'s table:
- `mov` (load and store, absolute `disp32` and `disp32(%reg)`), `movzbl`, `movabs`, `movl $imm`;
- `lea`, `add`, `sub`, `and`, `or`, `neg`, `cmp`, `test`;
- `imul` (`0F AF` and `69 imm32`/`6B imm8`), `shl/shr $imm`, `shr %cl`;
- `bts $imm`, `bsr` (source nonzero), `cmovne`, `jcc`, `jmp rel8/rel32`, `ret`.

There is no read-modify-write memory operand, no flags read after a shift by `cl`, and no 32-bit
`lea`. `movl $1, %r9d` and `movl $0xd1b71759, %eax` are the only 32-bit writes, both of
constants.

## 6. Loop heads (for the Kraken proof: one invariant per head)

- `.Lr_ws` (0x40dad3), nv_read's whitespace loop:
  - `rsi = len`, `r9 = 0`, `pos ≤ rcx ≤ len`, `buf[pos..rcx)` all `IsSpace`;
  - memory and stdin as at entry.
  - Induction on `rcx - pos` (that is, on `ws`), as `rdp_ws`.
- `.Lr_dn` (0x40db30), the digit loop, entered from `.Lr_dig` by `jmp`:
  - `rcx = p < len`, `buf[q0..p]` all digits, `rax = digVal 0 buf[q0..p] mod 2^64`;
  - `r9` = whether `'-'` came before;
  - memory as at entry.
  - Induction on the digits left, as `rdp_digits`.
- `t3s_nv_write` is straight-line: two exit tests, then 46 instructions with no branch.

## 7. Correctness checks run

All on `d2100100`:
- `build.sh` exits 0. Dense is `ef354d36…fb80`, unchanged. `t3s_free` ends at 0x410c85.
- Decoder check (`check_decoder_to.sh`): 14256 instructions, whole ELF and 78 chunks,
  **0 disagreements**.
- `outcheck.py --sparse`: **OK 149/149**.
- `randtest_sp.py` against `350e707b`: seeds 11 (on the first build, `1f31622a`, which differs
  only in the digit loop's shape) and 12, **400/400 identical** each.
- Whole-program edge cases (`~/track3-scratch/sn/edge.py`, seed 2): **300/300 identical**
  (stdout, stderr and exit code). The cases cover:
  - random whitespace among `' ' \t \n \v \f \r` between numbers, and leading whitespace;
  - leading zeros, `'+'` signs, `'-'` / `"- 1"` / `"-0"` / `"--1"` / `"+-3"`, and bad bytes
    (`x / : , NUL`);
  - truncated inputs (end of input in the whitespace, after the sign, or inside the number);
  - empty input, and `n ≤ 0` (the `nv_write(-1)` path);
  - 64-bit overflow numbers, and inputs larger than 64 KiB (graphs up to n = 1500, with
    whitespace runs of 5000 and 70000 bytes, so numbers straddle every buffer refill);
  - both a file and a pipe on stdin. The pipe is written in chunks of 1..65537 bytes, so
    `read` returns short counts.
- In-situ differential test (`~/track3-scratch/sn/c/diff.c`): the ELF's code, rodata and data
  segments are mapped at their addresses, and old and new are called on the same state.
  - For nv_read: random `inpos`/`inlen`/`ineof` and buffer text, with the number near the
    buffer's end, stdin a file at a random offset, and each call in a child process so that
    the error exits compare too. After each call it compares the return value, the exit
    status, the stdin offset and **the whole data segment** (0x414000..0x4344c0).
  - For nv_write: random `outlen` (including 65510..65536), and `x` in
    `[0, 10^5)`, `[0, 2·10^8)`, random 64-bit values, negatives and the boundaries. After each
    call it compares the bytes written to fd 1, `outlen`, and the data segment except
    `outbuf[L, L+8)`.
  - Results: seeds 21–24 on `d2100100`, 156,210 compared calls, **0 differences** (and seeds
    1, 3–5 on `1f31622a`). A deliberate mismatch, with the two routines swapped, is detected.
- The conversion arithmetic was checked exhaustively in C for all `x < 10^8`, and the `/10^4`
  magic for all `x < 2^32` (`~/track3-scratch/sn/c/wref.c`).

## 8. Measured gains

All over the 149 sparse inputs, on the shared host (cycle noise is about ±2–4%).

`counts.py sparse 350e707b d2100100 --rounds 3`, run twice:

| | total ratio, run 1 | total ratio, run 2 | paired geomean, run 1 | paired geomean, run 2 |
|---|---:|---:|---:|---:|
| user instructions | **1.0734** | 1.0734 | 1.0894 | 1.0894 |
| user cycles | **1.0193** | 1.0176 | 1.0142 | 1.0138 |
| user time | 1.0295 | 1.0372 | 1.0062 | 1.0548 |

Instructions go from 26,161.7 M to 24,371.9 M per round (−1,789.8 M, which is deterministic).

Split between the routines:
- **Instructions.** Per call, with one whitespace byte and `d` digits, nv_read goes from
  `43 + 11d` to `27 + 9d`. At `d = 3.20` and 23.13 M calls, that is about −0.52 G. nv_write
  goes from about `22 + 21d` (plus the copy) to a constant 47. The remaining −1.27 G over
  27.41 M calls is about −46 per call.
- **Cycles.** From perf with a fixed period (`perf record -c 200000 -e cycles:u`, both ELFs
  back to back; `~/track3-scratch/sn/perf-{base,cand}.data`), scaled to `perf stat` totals
  (7.19 G → 7.11 G):
  - nv_read: 10.72% → 10.88% (663 → 650 samples), about 33 cycles per call both times. **No
    measurable gain**: the change is within the sampling noise.
  - nv_write: 6.34% → 5.74% (392 → 343 samples), 16.6 → 14.9 cycles per call: **−10 to −12%**.
  - Total: −1.2% (perf stat) to −1.8% (counts).

**Why nv_read barely moved.** It retires about 56 instructions per call in about 33 cycles.
The cost is not the instruction count, which fell by 28%. It is about one branch mispredict per
number, at the end of the digit run (lengths 1–4 vary at random in the edge lists), plus the
store-to-load latency of `inpos` from one call to the next.

**A branch-free variant was tried and rejected.** It loads 8 bytes, classifies them with
SWAR, takes the length from `bsr(nd & -nd)`, and combines the digits by three multiply-add
steps (`~/track3-scratch/sn/t3s-swar.s`, ELF `bea9f141`, passes outcheck and the in-situ test).
It measured *worse*:

| ELF | instructions | cycles |
|---|---:|---:|
| scalar (`d2100100`) | 24.38 G | 7.11 G |
| SWAR (`bea9f141`) | 24.78 G | 7.29 G |
| base (`350e707b`) | — | 7.19 G |

The likely reason: the SWAR variant makes the next position a data dependency
(load → classify → bsr → store → reload, about 20 cycles serial per number). The scalar loop's
position is predicted, so that chain does not form.

What remains in I/O is the mispredict and the `inpos` round trip. Removing the round trip
needs `inpos` kept in a register across calls, which changes `main`'s interface (ARCHITECTURE
§3, deferred).
