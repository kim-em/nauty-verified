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
static unsigned long outw; static int outc;
static void put_byte(int b) {
  outw |= (unsigned long)(b & 0xff) << (8 + 8 * outc);
  if (++outc == 7) { nv_out((long)(outw | 7UL)); outw = 0; outc = 0; }
}
void nv_flush(void) { if (outc) { nv_out((long)(outw | (unsigned long)outc)); outw = 0; outc = 0; } }
void nv_write(long x) {
  char t[24]; int k = 0; unsigned long u;
  if (x < 0) { put_byte('-'); u = 0UL - (unsigned long)x; } else u = (unsigned long)x;
  do { t[k++] = (char)('0' + u % 10); u /= 10; } while (u != 0);
  while (k) put_byte(t[--k]);
  put_byte('\n');
}
