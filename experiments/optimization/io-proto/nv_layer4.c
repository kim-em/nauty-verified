/* Prototype verified layer: byte calls both ways, no memory state, no stack arrays. */
#include <stdlib.h>
int nv_getc(void);
void nv_putc(int c);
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
  unsigned long u, r;
  int nd;
  if (x < 0) { nv_putc('-'); u = 0UL - (unsigned long)x; } else u = (unsigned long)x;
  r = 0; nd = 0;
  do { r = r * 10 + u % 10; u = u / 10; nd++; } while (u != 0);
  while (nd > 0) { nv_putc((int)('0' + r % 10)); r = r / 10; nd--; }
  nv_putc('\n');
}
