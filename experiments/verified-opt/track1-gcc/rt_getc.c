/* Trusted byte shim for track 1 commits 7028b25 .. ecf5808, whose verified
   program (nv_io.c) calls nv_getc(), nv_putc(int) and nv_fail() (that
   commit range's c/harness/nv_sys.h). Used only by build_any.sh, which links
   it with G1's freestanding runtime (opt/track1-g1 38e4a8fd
   c/harness/nv_rt.c, compiled with -Dexit=nv_rt_exit -Dnv_start=nv_rt_start)
   and start.S.

   A freestanding port of opt/track1 7028b25 c/harness/io_stdio.c: 64 KiB
   input and output buffers over raw read/write syscalls, the output flushed
   at the end of main and in exit (in place of atexit). nv_fail writes
   "nv_read: malformed input" to stderr and exits with status 2. */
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

__attribute__((noreturn)) void nv_rt_exit(int status);  /* nv_rt.c's exit */
int main(void);

#define NV_BUF (1 << 16)
static unsigned char inbuf[NV_BUF];
static size_t inlen, inpos;
static int ineof;
static unsigned char outbuf[NV_BUF];
static size_t outlen;

static void put_all(int fd, const unsigned char *p, size_t n, int fail_status) {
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

__attribute__((noreturn)) void nv_start(void) { int r = main(); exit(r); }

int nv_getc(void) {
  if (inpos == inlen) {
    long r;
    if (ineof) return -1;
    do r = sys3(SYS_read, 0, (long)inbuf, sizeof inbuf); while (r == -NV_EINTR);
    if (r <= 0) { ineof = 1; return -1; }
    inlen = (size_t)r;
    inpos = 0;
  }
  return inbuf[inpos++];
}

void nv_putc(int c) {
  if (outlen == sizeof outbuf) flush_out();
  outbuf[outlen++] = (unsigned char)c;
}

void nv_fail(void) {
  static const unsigned char m[] = "nv_read: malformed input\n";
  flush_out();
  put_all(2, m, sizeof m - 1, 2);
  exit(2);
}
