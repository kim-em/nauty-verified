/* nv_read and nv_write in the verified program, over the shim's byte calls
   (nv_sys.h). Neither function keeps state or uses memory: everything is in
   temporaries, so their only effect is the trace of nv_getc and nv_putc
   calls. The locals reuse names the stock program already has (see
   NautyVerified/Source/DenseKeys.lean), so that this unit's only new
   identifiers are the shim's three functions. */
#include "nv_io.h"
#include "nv_sys.h"

/* Skip whitespace, read an optional sign and decimal digits, and consume the
   one byte after the number. */
long nv_read(void) {
  int c, k;
  unsigned long v;
  k = 0;
  v = 0;
  c = nv_getc();
  while (c == ' ' || (c >= 9 && c <= 13)) c = nv_getc();
  if (c == '-' || c == '+') {
    k = c == '-';
    c = nv_getc();
  }
  if (c < '0' || c > '9') nv_fail();
  while (c >= '0' && c <= '9') {
    v = v * 10 + (unsigned long)(c - '0');
    c = nv_getc();
  }
  if (k) return (long)(0UL - v);
  return (long)v;
}

/* The decimal form of x and a newline. The magnitude's digits are first
   collected in reverse in v (cnt of them; v < 10^19 fits), then written. */
void nv_write(long x) {
  unsigned long w, v;
  int cnt;
  if (x < 0) {
    nv_putc('-');
    w = 0UL - (unsigned long)x;
  } else {
    w = (unsigned long)x;
  }
  v = 0;
  cnt = 0;
  do {
    v = v * 10 + w % 10;
    w = w / 10;
    cnt++;
  } while (w != 0);
  while (cnt > 0) {
    nv_putc((int)('0' + v % 10));
    v = v / 10;
    cnt--;
  }
  nv_putc('\n');
}
