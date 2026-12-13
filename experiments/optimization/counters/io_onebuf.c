/* Buffered nv_read and nv_write, for measurement only (decision 6).
   Not verified, not the default, and not linked by any guard. Reads all of
   standard input with read(), parses decimal integers by hand, and formats
   output into a buffer that is written with write() when full and at exit.
   Accepts the same input as scanf("%ld") on the corpus (optional sign, digits,
   whitespace-separated) and prints the same "%ld\n" lines. */
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include "nv_io.h"

static char *in_buf;
static size_t in_len, in_pos;
static int in_loaded;

static void load_input(void) {
  size_t cap = 1 << 16;
  in_buf = malloc(cap);
  if (!in_buf) exit(3);
  for (;;) {
    ssize_t k;
    if (in_len == cap) {
      cap *= 2;
      in_buf = realloc(in_buf, cap);
      if (!in_buf) exit(3);
    }
    k = read(0, in_buf + in_len, cap - in_len);
    if (k < 0) exit(3);
    if (k == 0) break;
    in_len += (size_t)k;
  }
  in_loaded = 1;
}

static void end_of_input(void) {
  fprintf(stderr, "nv_read: end of input\n");
  exit(2);
}

long nv_read(void) {
  unsigned long x = 0;
  int neg = 0;
  char c;
  if (!in_loaded) load_input();
  while (in_pos < in_len) {
    c = in_buf[in_pos];
    if (c == ' ' || c == '\n' || c == '\t' || c == '\r' || c == '\v' || c == '\f') ++in_pos;
    else break;
  }
  if (in_pos < in_len && (in_buf[in_pos] == '-' || in_buf[in_pos] == '+')) {
    neg = in_buf[in_pos] == '-';
    ++in_pos;
  }
  if (in_pos >= in_len || in_buf[in_pos] < '0' || in_buf[in_pos] > '9') end_of_input();
  while (in_pos < in_len && in_buf[in_pos] >= '0' && in_buf[in_pos] <= '9')
    x = x * 10 + (unsigned long)(in_buf[in_pos++] - '0');
  return neg ? -(long)x : (long)x;
}

#define OUT_CAP (1 << 16)
static char out_buf[OUT_CAP];
static size_t out_len;
static int out_registered;

static void flush_out(void) {
  size_t off = 0;
  while (off < out_len) {
    ssize_t k = write(1, out_buf + off, out_len - off);
    if (k <= 0) break;
    off += (size_t)k;
  }
  out_len = 0;
}

void nv_write(long x) {
  char tmp[24];
  int t = 0;
  unsigned long u = x < 0 ? -(unsigned long)x : (unsigned long)x;
  if (!out_registered) { atexit(flush_out); out_registered = 1; }
  if (out_len + 24 > OUT_CAP) flush_out();
  if (x < 0) out_buf[out_len++] = '-';
  do { tmp[t++] = (char)('0' + u % 10); u /= 10; } while (u);
  while (t) out_buf[out_len++] = tmp[--t];
  out_buf[out_len++] = '\n';
}
