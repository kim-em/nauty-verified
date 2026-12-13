/* Prototype trusted shim: nv_getc (next stdin byte, -1 at end) and nv_out (packed <= 7 bytes). */
#include <errno.h>
#include <stdlib.h>
#include <unistd.h>
static unsigned char ib[1 << 16]; static size_t il, ip; static int ie;
static unsigned char ob[1 << 16]; static size_t ol;
static void fl(void) { size_t o = 0; while (o < ol) { ssize_t w = write(1, ob + o, ol - o); if (w < 0 && errno == EINTR) continue; if (w <= 0) _exit(3); o += w; } ol = 0; }
int nv_getc(void) {
  if (ip == il) { ssize_t r; if (ie) return -1; do r = read(0, ib, sizeof ib); while (r < 0 && errno == EINTR); if (r <= 0) { ie = 1; return -1; } il = r; ip = 0; }
  return ib[ip++];
}
void nv_out(long x) {
  unsigned long w = (unsigned long)x; int k = (int)(w & 0xff), i;
  if (ol + 8 > sizeof ob) fl();
  for (i = 0; i < k; i++) ob[ol++] = (unsigned char)(w >> (8 + 8 * i));
}
__attribute__((constructor)) static void reg(void) { atexit(fl); }
