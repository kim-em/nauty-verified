/* Zero-filling allocator, used for every allocation in nauty and the
   harness (they are compiled with -Dmalloc=nauty_zalloc; this file is not).

   nauty copies firstcode[0], which it never writes (nauty.c:884). With plain
   malloc that is a read of an undefined value, which CompCert's semantics
   treats as undefined behaviour. Zero-filling makes the value 0.

   The block is zeroed eight bytes at a time (malloc's result is aligned to
   8), then byte by byte for the remaining sz % 8 bytes. */
#include <stdlib.h>

void *nauty_zalloc(size_t sz) {
  unsigned char *p = malloc(sz);
  unsigned long long *pw;
  size_t i, w;
  if (p) {
    pw = (unsigned long long *)p;
    w = sz >> 3;
    for (i = 0; i < w; ++i) pw[i] = 0;
    for (i = 8 * w; i < sz; ++i) p[i] = 0;
  }
  return p;
}
