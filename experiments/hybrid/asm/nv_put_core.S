/* nv_put_core: the decimal text of a run of small numbers, into a private buffer.

   long nv_put_core(int *a, long n, long j, long pos, unsigned char *buf)
   System V: rdi = a, rsi = n, rdx = j, rcx = pos, r8 = buf; result in rax.
   The C definition is nv_put_core in c/opt/nv_io.c (c_source.nv_io_put_core); nv_put_ints
   calls it with buf = nv_pis.

   text(x), for 0 <= x <= 9999, is the decimal digits of x without leading zeros, then '\n'.
   It has L(x) = 2..5 bytes.

   Pre:  0 <= j < n; a[j .. n) readable (4n bytes from a); 0 <= a[j] <= 9999;
         0 <= pos <= NV_CAP - 24 = 32744; buf[0 .. NV_CAP) writable, disjoint from a[j .. n).
   Stop: the numbers a[j], a[j+1], ..., a[j+k-1] are converted, where k >= 1 is the least
         count such that j + k = n, or a[j+k] is not in [0, 9999], or
         pos + len > NV_CAP - 24 with len = L(a[j]) + ... + L(a[j+k-1]).
   Post: rax = (k << 32) | len (k <= len/2 and len < NV_CAP, so both fields are below 2^15);
         buf[0 .. len) = text(a[j]) ++ ... ++ text(a[j+k-1]).
         Each converted number is one 8-byte store at buf + (offset of its text): its text,
         then 8 - L zero bytes. So buf[len .. e) = 0 with e = (offset of the last text) + 8 <=
         len + 6, and e <= NV_CAP - 16 (the last offset is <= NV_CAP - 24 - pos). Nothing in
         buf at or past e is written; no other memory is written.
         Memory read: a[j .. j+k] (a[j+k] only if j + k < n).
   Registers: rbx, r12, r13, r14 are kept in xmm0..xmm3 (no stack memory) and restored; rsp,
         rbp, r15 are not touched. rcx, rdx, rsi, rdi, r8 to r11, xmm0 to xmm3 and the flags
         are clobbered.
   Per number x (the C checks the first, the loop rechecks each with an unsigned compare):
         hi = (x * 5243) >> 19                                 = x / 100
         m  = (x << 16) + hi * (1 - 100 * 2^16)  (mod 2^64)    = hi + (x mod 100) << 16
         t  = ((m * 103) >> 10) & 0x000f000f                   = tens digit of each 16-bit lane
         d  = (m << 8) + t * (1 - 10 * 2^8)      (mod 2^64)    bytes 0..3: the digits of x, most significant first
         z8 = tzcnt(d + 2^24) & 56                             = 8 * (leading zero digits, 0..3)
         v  = (d + 0x0A30303030) >> z8                         text(x), then zero bytes
   Wrap-freedom (the Abi may place a, buf anywhere mod 2^64): no exit compares pointers by
         order. The limit exit tests the sign of limit - dst, whose true value
         NV_CAP - 24 - pos - len lies in [-5, NV_CAP - 24] (len <= NV_CAP - 24 - pos before each
         number, L <= 5), so the 64-bit difference has the true sign. The loop exit tests
         p != &a[n]: p = &a[j + k] steps by 4 from &a[j] (j < n) and is compared after each
         step, so it meets &a[n] exactly when j + k = n (4n < 2^64) and is never compared past it.
         k = (p - &a[j]) / 4 is exact since 4k < 2^64.
         There is no entry guard: a[j] is loaded and converted unconditionally, and the first
         loop test is at p = &a[j+1]. So j < n is required (Pre); with j >= n, p would never
         equal &a[n] and the loop would run past the array.
   Instruction forms: only those already in track 2's asm. */
.text
.globl nv_put_core
.type nv_put_core,@function
nv_put_core:
    vmovq %rbx, %xmm0
    vmovq %r12, %xmm1
    vmovq %r13, %xmm2
    vmovq %r14, %xmm3
    leaq (%rdi,%rsi,4), %rsi            /* end = &a[n] */
    leaq (%rdi,%rdx,4), %rdi            /* start = &a[j] */
    movq %rdi, %r9                      /* p = &a[j] */
    movq $32744, %r10
    subq %rcx, %r10
    addq %r8, %r10                      /* limit = buf + NV_CAP - 24 - pos */
    movq %r8, %r14                      /* buf; r8 = dst */
    movq $5243, %rdx
    movq $-6553599, %r11                /* 1 - 100 * 2^16 */
    movq $103, %rbx
    movq $-2559, %r12                   /* 1 - 10 * 2^8 */
    movabsq $0x0A30303030, %r13         /* "0000\n" */
.Lnum:
    movslq (%r9), %rax                  /* x */
    cmpq $9999, %rax
    ja .Ldone                           /* x < 0 or x > 9999: back to C */
    movq %rax, %rcx
    imulq %rdx, %rcx
    shrq $19, %rcx                      /* hi */
    shlq $16, %rax
    imulq %r11, %rcx
    addq %rcx, %rax                     /* m */
    movq %rax, %rcx
    imulq %rbx, %rcx
    shrq $10, %rcx
    andl $0x000f000f, %ecx              /* t */
    imulq %r12, %rcx
    shlq $8, %rax
    addq %rcx, %rax                     /* d */
    leaq 0x1000000(%rax), %rcx
    tzcntq %rcx, %rcx
    andl $56, %ecx                      /* z8 */
    addq %r13, %rax
    shrq %cl, %rax                      /* v */
    movq %rax, (%r8)
    shrl $3, %ecx
    subq %rcx, %r8
    addq $5, %r8                        /* dst += L(x) */
    addq $4, %r9
    cmpq %r8, %r10
    js .Ldone                           /* limit - dst = NV_CAP - 24 - pos - len < 0 */
    cmpq %rsi, %r9
    jne .Lnum                           /* p != &a[n], i.e. j + k < n */
.Ldone:
    movq %r9, %rax
    subq %rdi, %rax
    shrq $2, %rax                       /* k */
    shlq $32, %rax
    subq %r14, %r8                      /* len */
    addq %r8, %rax                      /* (k << 32) | len */
    vmovq %xmm3, %r14
    vmovq %xmm2, %r13
    vmovq %xmm1, %r12
    vmovq %xmm0, %rbx
    ret
.size nv_put_core, . - nv_put_core
.section .note.GNU-stack,"",%progbits
