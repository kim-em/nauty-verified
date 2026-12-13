/* nv_read and nv_write over standard input and output: the trusted I/O
   provider linked into the native builds. Not part of the verified program.

   The end-to-end theorems are about the trace of nv_read and nv_write calls
   (NautyVerified/Statement/Harness.lean): nv_read returns some long, and
   nv_write records its argument. This file is trusted to turn that trace into
   bytes as follows.

   Input. Standard input is decimal integers separated by whitespace (space,
   \t, \n, \v, \f, \r). Each nv_read skips whitespace and reads an optional
   sign and one or more decimal digits; the value must lie in the range of
   long. It returns that value. If the next token is missing (end of input) or
   is not an integer, or the integer does not fit in a long, nv_read writes a
   message to standard error and exits with status 2, after flushing the
   output written so far. On every well-formed input this agrees with
   scanf("%ld") (which saturates out-of-range values instead of rejecting
   them).

   Output. nv_write(x) appends the decimal form of x and a newline, as
   printf("%ld\n", x) does. Output is buffered and written with write(2)
   when the buffer fills and at exit (atexit), so it reaches standard output
   whenever the program ends by returning from main or calling exit. If a
   write fails, the program exits with status 3.

   Reads and writes retry on EINTR and continue after short counts. The input
   is read in 64 KiB chunks, so its length is not limited. */
#include <errno.h>
#include <limits.h>
#include <stdlib.h>
#include <unistd.h>
#include "nv_io.h"

#define NV_BUF (1 << 16)

static unsigned char inbuf[NV_BUF];
static size_t inlen, inpos;
static int ineof;

static char outbuf[NV_BUF];
static size_t outlen;
static int registered;

static void put_all(int fd, const char *p, size_t n, int fail_status) {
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

static void register_flush(void) {
  if (!registered) {
    registered = 1;
    if (atexit(flush_out) != 0) _exit(3);
  }
}

/* The next input byte, or -1 at end of input. */
static int peek(void) {
  if (inpos == inlen) {
    ssize_t r;
    if (ineof) return -1;
    do r = read(0, inbuf, sizeof inbuf); while (r < 0 && errno == EINTR);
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
  /* The magnitude is accumulated as unsigned long, which holds -LONG_MIN. */
  unsigned long v = 0, limit;
  register_flush();
  while ((c = peek()) == ' ' || (c >= '\t' && c <= '\r')) inpos++;
  if (c == '-' || c == '+') { neg = c == '-'; inpos++; c = peek(); }
  limit = neg ? (unsigned long)LONG_MAX + 1UL : (unsigned long)LONG_MAX;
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
  register_flush();
  if (outlen > sizeof outbuf - 24) flush_out();
  if (x < 0) { outbuf[outlen++] = '-'; u = 0UL - (unsigned long)x; } else u = (unsigned long)x;
  do t[k++] = (char)('0' + u % 10); while ((u /= 10) != 0);
  while (k) outbuf[outlen++] = t[--k];
  outbuf[outlen++] = '\n';
}
