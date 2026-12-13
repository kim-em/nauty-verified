/* The trusted I/O shim: nv_getc, nv_putc and nv_fail (nv_sys.h) over read(2)
   and write(2). Not part of the verified program; the verified nv_read and
   nv_write (c/harness/nv_io.c) parse and format the numbers.

   nv_getc returns the next byte of standard input, or -1 once read(2) reports
   end of file (or an error other than EINTR); after that it keeps returning -1.
   Input is read in 64 KiB pieces, so its length is not limited.

   nv_putc appends one byte to a 64 KiB buffer, which is written to standard
   output with write(2) when full and at exit (atexit), continuing after short
   writes and EINTR; a failed write ends the program with status 3. So when the
   program ends by returning from main or calling exit, standard output is
   exactly the bytes passed to nv_putc, in order.

   nv_fail writes "nv_read: malformed input" to standard error and exits with
   status 2, after the output so far. It inspects no byte; nothing here
   parses or formats. */
#include <errno.h>
#include <stdlib.h>
#include <unistd.h>
#include "nv_sys.h"

#define NV_BUF (1 << 16)

static unsigned char inbuf[NV_BUF];
static size_t inlen, inpos;
static int ineof;

static unsigned char outbuf[NV_BUF];
static size_t outlen;
static int registered;

static void put_all(int fd, const unsigned char *p, size_t n, int fail_status) {
  while (n > 0) {
    ssize_t w = write(fd, p, n);
    if (w < 0 && errno == EINTR) continue;
    if (w <= 0) _exit(fail_status);
    p += w;
    n -= (size_t)w;
  }
}

static void flush_out(void) {
  size_t n = outlen;
  outlen = 0;
  put_all(1, outbuf, n, 3);
}

int nv_getc(void) {
  if (inpos == inlen) {
    ssize_t r;
    if (ineof) return -1;
    do r = read(0, inbuf, sizeof inbuf); while (r < 0 && errno == EINTR);
    if (r <= 0) { ineof = 1; return -1; }
    inlen = (size_t)r;
    inpos = 0;
  }
  return inbuf[inpos++];
}

void nv_putc(int c) {
  if (!registered) {
    registered = 1;
    if (atexit(flush_out) != 0) _exit(3);
  }
  if (outlen == sizeof outbuf) flush_out();
  outbuf[outlen++] = (unsigned char)c;
}

void nv_fail(void) {
  static const unsigned char m[] = "nv_read: malformed input\n";
  flush_out();
  put_all(2, m, sizeof m - 1, 2);
  exit(2);
}
