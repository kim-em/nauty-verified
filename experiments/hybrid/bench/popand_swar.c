/* Exploration stand-ins for a hand-written nv_popand (never a frame). */
#include <stdint.h>
typedef uint64_t setword;
#ifdef HW
#define POP(x) __builtin_popcountll(x)
#else
static inline int POP(setword x) {
  x = x - ((x >> 1) & 0x5555555555555555ULL);
  x = (x & 0x3333333333333333ULL) + ((x >> 2) & 0x3333333333333333ULL);
  x = (x + (x >> 4)) & 0x0F0F0F0F0F0F0F0FULL;
  return (int)((x * 0x0101010101010101ULL) >> 56);
}
#endif
int nv_popand(const setword *s1, const setword *s2, int n) {
  int cnt = 0;
  for (int i = 0; i < n; ++i) { setword x = s1[i] & s2[i]; if (x) cnt += POP(x); }
  return cnt;
}
