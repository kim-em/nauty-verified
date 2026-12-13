/* Prototype of the verified layer for option c (compiled by CompCert here, for timing). */
#include <stdlib.h>
long nv_in(void);
void nv_out(long w);
static unsigned long inw; static int inc; static int la = -2;   /* lookahead byte, -2 = none */
static int next_byte(void) {
  int b;
  if (inc == 0) {
    long w = nv_in();
    inc = (int)(w & 0xff);
    inw = (unsigned long)w >> 8;
    if (inc == 0) return -1;
  }
  b = (int)(inw & 0xff); inw >>= 8; inc--;
  return b;
}
static int peek(void) { if (la == -2) la = next_byte(); return la; }
long nv_read(void) {
  int c, neg = 0;
  unsigned long v = 0;
  while ((c = peek()) == ' ' || (c >= 9 && c <= 13)) la = -2;
  if (c == '-' || c == '+') { neg = c == '-'; la = -2; c = peek(); }
  if (c < '0' || c > '9') exit(2);
  while (c >= '0' && c <= '9') { v = v * 10 + (unsigned long)(c - '0'); la = -2; c = peek(); }
  return neg ? (long)(0UL - v) : (long)v;
}
void nv_flush(void) {}
/* Stateless: format into a local buffer, then hand over complete chunks of at most 7 bytes. */
void nv_write(long x) {
  char t[24]; int k = 0, i, j; unsigned long u, w;
  if (x < 0) u = 0UL - (unsigned long)x; else u = (unsigned long)x;
  t[k++] = '\n';
  do { t[k++] = (char)('0' + u % 10); u /= 10; } while (u != 0);
  if (x < 0) t[k++] = '-';
  /* t holds the text reversed; emit from the end */
  i = k;
  while (i > 0) {
    int c = i < 7 ? i : 7;
    w = (unsigned long)c;
    for (j = 0; j < c; j++) w |= (unsigned long)(unsigned char)t[i - 1 - j] << (8 + 8 * j);
    nv_out((long)w);
    i -= c;
  }
}
