/* Prototype verified layer: no memory state, no stack arrays. */
#include <stdlib.h>
int nv_getc(void);
void nv_out(long w);
long nv_read(void) {
  int c, neg = 0;
  unsigned long v = 0;
  c = nv_getc();
  while (c == ' ' || (c >= 9 && c <= 13)) c = nv_getc();
  if (c == '-' || c == '+') { neg = c == '-'; c = nv_getc(); }
  if (c < '0' || c > '9') exit(2);
  while (c >= '0' && c <= '9') { v = v * 10 + (unsigned long)(c - '0'); c = nv_getc(); }
  return neg ? (long)(0UL - v) : (long)v;
}
void nv_write(long x) {
  unsigned long u, r, w;
  int nd, k;
  if (x < 0) u = 0UL - (unsigned long)x; else u = (unsigned long)x;
  r = 0; nd = 0;
  do { r = r * 10 + u % 10; u = u / 10; nd++; } while (u != 0);
  w = 0; k = 0;
  if (x < 0) { w = (unsigned long)'-' << 8; k = 1; }
  while (nd > 0) {
    w |= (unsigned long)('0' + r % 10) << (8 + 8 * k);
    r = r / 10; nd--; k++;
    if (k == 7) { nv_out((long)(w | 7UL)); w = 0; k = 0; }
  }
  w |= (unsigned long)'\n' << (8 + 8 * k); k++;
  if (k == 7) { nv_out((long)(w | 7UL)); } else nv_out((long)(w | (unsigned long)k));
}
