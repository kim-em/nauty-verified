/* The freestanding runtime of track 1's static gcc build (scripts/build_gcc.py,
   milestone G1). It is trusted and is not part of the verified program. In
   the static ELF it replaces glibc and the shim c/harness/io_stdio.c, which
   the dynamic ELF links instead. It is based on track 4's freestanding.c
   (experiments/verified-opt/track4 on opt/track4).

   The program makes exactly five kinds of system call: read (fd 0), write
   (fd 1, and fd 2 for diagnostics), mmap (anonymous private memory) and
   exit_group. This file supplies what the verified objects reference:

   1. The I/O shim (nv_sys.h): nv_inbuf, nv_outbuf, nv_sysread, nv_syswrite
      and nv_fail, with io_stdio.c's contract, using raw syscalls in place of
      read(2), write(2) and _exit(2):
        - nv_sysread(buf, cap) requires buf == nv_inbuf and
          0 <= cap <= NV_CAP (otherwise exit 4). It returns read(0, buf, cap),
          retried on EINTR; on any other error it exits with status 3.
        - nv_syswrite(buf, len) requires buf == nv_outbuf and
          0 <= len <= NV_CAP (otherwise exit 4). It writes buf[0..len) to
          fd 1, continuing after short writes and EINTR; on error (or a write
          of 0 bytes) it exits with status 3.
        - nv_fail writes "nv_read: malformed input\n" to fd 2 and exits
          with status 2.
   2. malloc and free (CompCert's EF_malloc and EF_free). malloc is a bump
      allocator over anonymous mmap chunks, and it never returns NULL: when
      it cannot allocate, it exits with status 2. See the comment at malloc.
   3. memset and memcpy, which gcc emits for recognised loops (zalloc.c's
      zero fill, for example). They are plain loops.
   4. exit, and traps for the stdio entry points that nauty references only
      on its error, diagnostic and random-number paths (fprintf, fwrite,
      putc, fputc, gettimeofday, and the streams stdin, stdout and stderr).
      A trap exits with status 127 and writes nothing. The theorems' runs
      reach none of them. Because malloc never returns NULL, this includes
      nauty's alloc_error.

   Compile with -ffreestanding -fno-builtin -fno-tree-loop-distribute-patterns
   -fno-stack-protector, so that gcc turns none of these loops back into
   calls to memset or memcpy, and nothing references TLS (the static ELF has
   no TLS set up). */
#include <stddef.h>
#include "nv_sys.h"

/* ---- system calls ---- */

static long sys3(long nr, long a, long b, long c) {
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "a"(nr), "D"(a), "S"(b), "d"(c)
                   : "rcx", "r11", "memory");
  return r;
}

static long sys6(long nr, long a, long b, long c, long d, long e, long f) {
  long r;
  register long r10 __asm__("r10") = d;
  register long r8 __asm__("r8") = e;
  register long r9 __asm__("r9") = f;
  __asm__ volatile("syscall" : "=a"(r)
                   : "a"(nr), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                   : "rcx", "r11", "memory");
  return r;
}

#define SYS_read 0
#define SYS_write 1
#define SYS_mmap 9
#define SYS_exit_group 231
#define NV_EINTR 4

__attribute__((noreturn)) static void sys_exit(int status) {
  for (;;) sys3(SYS_exit_group, status, 0, 0);
}

/* write(fd, p, n) in full. Returns 0 on success, -1 on an error other than
   EINTR, or on a write of 0 bytes. */
static int put_all(int fd, const unsigned char *p, size_t n) {
  while (n > 0) {
    long w = sys3(SYS_write, fd, (long)p, (long)n);
    if (w == -NV_EINTR) continue;
    if (w <= 0) return -1;
    p += w;
    n -= (size_t)w;
  }
  return 0;
}

/* ---- 1. the I/O shim ---- */

volatile unsigned char nv_inbuf[NV_CAP];
volatile unsigned char nv_outbuf[NV_CAP];

long nv_sysread(volatile unsigned char *buf, long cap) {
  long r;
  if (buf != nv_inbuf || cap < 0 || cap > NV_CAP) sys_exit(4);
  do r = sys3(SYS_read, 0, (long)nv_inbuf, cap); while (r == -NV_EINTR);
  if (r < 0) sys_exit(3);
  return r;
}

void nv_syswrite(volatile unsigned char *buf, long len) {
  if (buf != nv_outbuf || len < 0 || len > NV_CAP) sys_exit(4);
  if (put_all(1, (const unsigned char *)nv_outbuf, (size_t)len)) sys_exit(3);
}

void nv_fail(void) {
  static const unsigned char m[] = "nv_read: malformed input\n";
  if (put_all(2, m, sizeof m - 1)) sys_exit(3);
  sys_exit(2);
}

/* ---- 2. malloc and free ----

   CompCert's EF_malloc gives a new block of exactly sz bytes. It never fails,
   and the block overlaps no other block. EF_free makes the block invalid.
   This malloc gives, for every call that returns:
     - fresh, non-overlapping memory. Each result is [arena, arena + sz') for
       the current bump pointer, which then advances by sz' >= sz. Memory is
       never reused, because free does nothing. The arena chunks come from
       mmap without MAP_FIXED, and the kernel places such a mapping where it
       overlaps no existing mapping: the ELF's segments, the stack, or an
       earlier chunk.
     - at least sz bytes. sz' is sz rounded up to a multiple of 16, and 16
       when sz is 0, so malloc(0) also gives a distinct pointer.
     - a 16-byte-aligned result. Chunks are page-aligned and every sz' is a
       multiple of 16. This is glibc's alignment on x86-64, which is at
       least what gcc assumes of malloc.
   The memory is not zeroed here. zalloc.c (nauty_zalloc), through which
   every allocation of the program goes, zero-fills it.

   Failure: when the current chunk lacks sz' bytes, malloc maps a new chunk
   of max(4 MiB, sz' rounded up to a page). The rest of the old chunk is
   abandoned. If mmap fails, or sz is above 2^46 bytes (more than any
   mapping can be), malloc writes "nv_rt: allocation failed\n" to stderr
   and exits with status 2. It never returns NULL. This matters because the
   harness (dense_main.c, sparse_main.c) does not check its malloc results:
   CompCert's malloc cannot fail. With glibc, a NULL there crashes or
   reaches one of nauty's error messages. Here, every allocation failure
   ends the run with status 2, which is outside the theorems, whose model
   never fails an allocation. Capacity is the kernel's: the address space,
   RLIMIT_AS and overcommit. There is no fixed arena size.

   free does nothing, so freed memory is never handed out again, and the
   memory in use only grows over a run. In CompCert's semantics a freed block
   is never accessed again by a run the theorems cover, so not reusing it
   refines EF_free. nauty allocates its work arrays once per size
   (DYNALLOC), so the growth is small in practice. */
#define CHUNK (1UL << 22)
#define MAX_REQUEST (1UL << 46)
static unsigned char *arena, *arena_end;

__attribute__((noreturn)) static void alloc_failed(void) {
  static const unsigned char m[] = "nv_rt: allocation failed\n";
  put_all(2, m, sizeof m - 1);
  sys_exit(2);
}

void *malloc(size_t sz) {
  unsigned char *p;
  if (sz > MAX_REQUEST) alloc_failed();
  sz = (sz + 15) & ~(size_t)15;
  if (sz == 0) sz = 16;
  if ((size_t)(arena_end - arena) < sz) {
    size_t len = sz > CHUNK ? (sz + 4095) & ~(size_t)4095 : CHUNK;
    long r = sys6(SYS_mmap, 0, (long)len, 3 /* PROT_READ|PROT_WRITE */,
                  0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0);
    if (r < 0 && r > -4096) alloc_failed();
    arena = (unsigned char *)r;
    arena_end = arena + len;
  }
  p = arena;
  arena += sz;
  return p;
}

void free(void *p) { (void)p; }

/* ---- 3. memset and memcpy ----

   memset stores the byte c to d[0..n): byte stores up to an 8-byte
   boundary, then 8-byte stores of c repeated, then byte stores for the
   rest. memcpy copies s[0..n) to d[0..n) with 8-byte loads and stores, then
   bytes. It requires the two ranges not to overlap, which is the C contract
   and holds wherever gcc emits a call. The source is compiled with
   -fno-strict-aliasing, so the word accesses may alias the bytes. */
void *memset(void *d, int c, size_t n) {
  unsigned char *p = d;
  unsigned long w = (unsigned char)c * 0x0101010101010101UL;
  while (n > 0 && ((unsigned long)p & 7)) { *p++ = (unsigned char)c; --n; }
  for (; n >= 8; n -= 8, p += 8) *(unsigned long *)p = w;
  while (n > 0) { *p++ = (unsigned char)c; --n; }
  return d;
}

void *memcpy(void *d, const void *s, size_t n) {
  unsigned char *p = d;
  const unsigned char *q = s;
  for (; n >= 8; n -= 8, p += 8, q += 8) *(unsigned long *)p = *(const unsigned long *)q;
  while (n > 0) { *p++ = *q++; --n; }
  return d;
}

/* ---- 4. exit and stdio ---- */

typedef struct nv_file { int unused; } FILE;
FILE *stdin, *stdout, *stderr;

__attribute__((noreturn)) void exit(int status) { sys_exit(status); }

__attribute__((noreturn)) static void unreachable_libc(void) { sys_exit(127); }

int fprintf(FILE *f, const char *fmt, ...) { (void)f; (void)fmt; unreachable_libc(); }
size_t fwrite(const void *p, size_t s, size_t n, FILE *f) {
  (void)p; (void)s; (void)n; (void)f; unreachable_libc();
}
int putc(int c, FILE *f) { (void)c; (void)f; unreachable_libc(); }
int fputc(int c, FILE *f) { (void)c; (void)f; unreachable_libc(); }
struct timeval;
int gettimeofday(struct timeval *tv, void *tz) { (void)tv; (void)tz; unreachable_libc(); }

/* ---- entry (from start.S) ---- */

int main(void);

__attribute__((noreturn)) void nv_start(void) { sys_exit(main()); }
