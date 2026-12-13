/* Prototype trusted provider for option c: byte chunks only, no parsing.
   nv_in(): next up-to-7 input bytes, packed (bits 0-7 count, 0 = end of input; byte i at 8+8i).
   nv_out(w): write the packed bytes of w. */
#include <errno.h>
#include <stdlib.h>
#include <unistd.h>
static unsigned char ib[1 << 16]; static size_t il, ip; static int ie;
static unsigned char ob[1 << 16]; static size_t ol;
static void fl(void) { size_t o = 0; while (o < ol) { ssize_t w = write(1, ob + o, ol - o); if (w < 0 && errno == EINTR) continue; if (w <= 0) _exit(3); o += w; } ol = 0; }
long nv_in(void) {
  unsigned long w = 0; int k = 0;
  while (k < 7) {
    if (ip == il) { ssize_t r; if (ie) break; do r = read(0, ib, sizeof ib); while (r < 0 && errno == EINTR); if (r <= 0) { ie = 1; break; } il = r; ip = 0; }
    w |= (unsigned long)ib[ip++] << (8 + 8 * k); k++;
  }
  return (long)(w | (unsigned long)k);
}
void nv_out(long x) {
  unsigned long w = (unsigned long)x; int k = (int)(w & 0xff), i;
  if (ol + 8 > sizeof ob) fl();
  for (i = 0; i < k; i++) ob[ol++] = (unsigned char)(w >> (8 + 8 * i));
}
void nv_flush(void);
__attribute__((constructor)) static void reg(void) { atexit(fl); atexit(nv_flush); }
