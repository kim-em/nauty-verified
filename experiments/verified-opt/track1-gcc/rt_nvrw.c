/* Trusted I/O for track 1 commits before opt/track1 7028b25, whose verified
   program calls nv_read() and nv_write(long) as external functions
   (c/harness/nv_io.h). Used only by build_any.sh, which links it with G1's
   freestanding runtime (opt/track1-g1 38e4a8fd c/harness/nv_rt.c, compiled
   with -Dexit=nv_rt_exit -Dnv_start=nv_rt_start) and start.S, so that every
   track 1 version is linked the same static, libc-free way as G1.

   This is a freestanding port of the buffered provider of opt/track1
   2ff48d2 c/harness/io_stdio.c (frame 15, "io_fast"), with raw syscalls in
   place of read(2), write(2) and _exit(2), and an explicit flush at the end
   of main and in exit in place of atexit. Behaviour on well-formed input is
   that of scanf("%ld") and printf("%ld\n"). Commits before 2ff48d2 used
   scanf/printf from glibc, which a -nostdlib link cannot provide, so the
   gcc curve gives them this provider too: the trusted I/O is held fixed and
   only the verified C varies. */
#include <stddef.h>

static long sys3(long nr, long a, long b, long c) {
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "a"(nr), "D"(a), "S"(b), "d"(c)
                   : "rcx", "r11", "memory");
  return r;
}
#define SYS_read 0
#define SYS_write 1
#define NV_EINTR 4
#define LONG_MAX_ 0x7fffffffffffffffL

__attribute__((noreturn)) void nv_rt_exit(int status);  /* nv_rt.c's exit */
int main(void);

#define NV_BUF (1 << 16)
static unsigned char inbuf[NV_BUF];
static size_t inlen, inpos;
static int ineof;
static char outbuf[NV_BUF];
static size_t outlen;

static void put_all(int fd, const char *p, size_t n, int fail_status) {
  while (n > 0) {
    long w = sys3(SYS_write, fd, (long)p, (long)n);
    if (w == -NV_EINTR) continue;
    if (w <= 0) nv_rt_exit(fail_status);
    p += w;
    n -= (size_t)w;
  }
}

static void flush_out(void) {
  size_t n = outlen;
  outlen = 0;
  put_all(1, outbuf, n, 3);
}

__attribute__((noreturn)) void exit(int status) { flush_out(); nv_rt_exit(status); }

/* calloc: gcc -O4 turns the byte-loop zalloc.c of commits before d6e28e9
   (malloc, then zero every byte) into a call to calloc. nv_rt.c's malloc
   does not zero, so zero here with nv_rt.c's memset. */
void *malloc(size_t sz);
void *memset(void *d, int c, size_t n);
void *calloc(size_t n, size_t sz) {
  size_t t;
  if (__builtin_mul_overflow(n, sz, &t)) t = (size_t)-1;  /* malloc then fails, exit 2 */
  return memset(malloc(t), 0, t);
}

__attribute__((noreturn)) void nv_start(void) { int r = main(); exit(r); }

static int peek(void) {
  if (inpos == inlen) {
    long r;
    if (ineof) return -1;
    do r = sys3(SYS_read, 0, (long)inbuf, sizeof inbuf); while (r == -NV_EINTR);
    if (r <= 0) { ineof = 1; return -1; }
    inlen = (size_t)r;
    inpos = 0;
  }
  return inbuf[inpos];
}

static void fail_input(const char *msg, size_t len) {
  flush_out();
  put_all(2, msg, len, 2);
  exit(2);
}

long nv_read(void) {
  int c, neg = 0, any = 0;
  unsigned long v = 0, limit;
  while ((c = peek()) == ' ' || (c >= '\t' && c <= '\r')) inpos++;
  if (c == '-' || c == '+') { neg = c == '-'; inpos++; c = peek(); }
  limit = neg ? (unsigned long)LONG_MAX_ + 1UL : (unsigned long)LONG_MAX_;
  while (c >= '0' && c <= '9') {
    unsigned long d = (unsigned long)(c - '0');
    if (v > (limit - d) / 10) {
      static const char m[] = "nv_read: value out of range\n";
      fail_input(m, sizeof m - 1);
    }
    v = v * 10 + d;
    any = 1;
    inpos++;
    c = peek();
  }
  if (!any) {
    static const char m[] = "nv_read: end of input\n";
    fail_input(m, sizeof m - 1);
  }
  return neg ? (long)(0UL - v) : (long)v;
}

void nv_write(long x) {
  char t[24];
  int k = 0;
  unsigned long u;
  if (outlen > sizeof outbuf - 24) flush_out();
  if (x < 0) { outbuf[outlen++] = '-'; u = 0UL - (unsigned long)x; } else u = (unsigned long)x;
  do t[k++] = (char)('0' + u % 10); while ((u /= 10) != 0);
  while (k) outbuf[outlen++] = t[--k];
  outbuf[outlen++] = '\n';
}
