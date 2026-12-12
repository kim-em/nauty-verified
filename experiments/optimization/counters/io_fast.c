/* Buffered nv_read/nv_write with io_stdio.c's text format, over read(2)/write(2). A
   measurement aid only (TRACK1.md, "The gap to gcc"): it shows how much of the CompCert ELFs'
   time is glibc scanf/printf. Like io_stdio.c it is not part of the verified program. Link:
   cc -c X.s; cc -O2 -I c/harness -c io_fast.c; cc -no-pie X.o io_fast.o libcompcert.a */
#include <stdlib.h>
#include <unistd.h>
#include "nv_io.h"
static char inbuf[1 << 16]; static size_t inlen, inpos; static int eof;
static char outbuf[1 << 16]; static size_t outlen;
static void flush_out(void) { size_t o = 0; while (o < outlen) { ssize_t w = write(1, outbuf + o, outlen - o); if (w <= 0) exit(3); o += w; } outlen = 0; }
static int peek(void) { if (inpos == inlen) { if (eof) return -1; ssize_t r = read(0, inbuf, sizeof inbuf); if (r <= 0) { eof = 1; return -1; } inlen = r; inpos = 0; } return (unsigned char)inbuf[inpos]; }
static void fin(void) { flush_out(); }
long nv_read(void) {
  static int reg; if (!reg) { reg = 1; atexit(fin); }
  int c, neg = 0; unsigned long v = 0;
  while ((c = peek()) == ' ' || (c >= '\t' && c <= '\r')) inpos++;
  if (c == '-' || c == '+') { neg = c == '-'; inpos++; c = peek(); }
  if (c < '0' || c > '9') { flush_out(); write(2, "nv_read: end of input\n", 22); exit(2); }
  while (c >= '0' && c <= '9') { v = v * 10 + (c - '0'); inpos++; c = peek(); }
  return neg ? -(long)v : (long)v;
}
void nv_write(long x) {
  char t[24]; int k = 0; unsigned long u;
  static int reg; if (!reg) { reg = 1; atexit(fin); }
  if (outlen > sizeof outbuf - 24) flush_out();
  if (x < 0) { outbuf[outlen++] = '-'; u = 0UL - (unsigned long)x; } else u = x;
  do t[k++] = '0' + u % 10; while (u /= 10);
  while (k) outbuf[outlen++] = t[--k];
  outbuf[outlen++] = '\n';
}
