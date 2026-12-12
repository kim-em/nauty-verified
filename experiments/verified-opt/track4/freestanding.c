/* Freestanding runtime of the track-4 ELF, in place of libc.

   The program talks to the kernel through exactly four system calls:
   read (fd 0), write (fd 1, and fd 2 for the diagnostic on malformed
   input), mmap (anonymous private memory) and exit.

   It supplies what the unmodified nauty sources and the harness
   (dense_main.c / sparse_main.c / zalloc.c) reference:
     - nv_read / nv_write with the same text format as io_stdio.c
       (scanf "%ld" and printf "%ld\n"), buffered;
     - calloc (gcc compiles zalloc.c's malloc-and-zero loop into a calloc
       call), malloc, free: a bump allocator over mmap'd chunks that never
       reuses memory and explicitly zero-fills every calloc block, so the
       zero-fill does not rely on the kernel;
     - memset and memcpy, which gcc emits for nauty's loops and copies;
     - exit, and traps for the libc entry points nauty only reaches on its
       error, diagnostic or random-number paths (fprintf, fwrite, putc,
       fputc, gettimeofday, the stdio streams). The verified configuration
       never takes those paths; reaching one exits with status 127 without
       writing anything further.

   Compiled with nauty's configure flags plus -ffreestanding
   -fno-builtin -fno-tree-loop-distribute-patterns, so the loops below
   are not turned back into calls to themselves. */
#include <stddef.h>

typedef struct nv_file { int unused; } FILE;
FILE *stdin, *stdout, *stderr;

static long sys3(long nr, long a, long b, long c) {
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "a"(nr), "D"(a), "S"(b), "d"(c)
                   : "rcx", "r11", "memory");
  return r;
}

static long sys6(long nr, long a, long b, long c, long d, long e, long f) {
  long r;
  register long r10 __asm__("r10") = d;
  register long r8 __asm__("r8") = e;
  register long r9 __asm__("r9") = f;
  __asm__ volatile("syscall" : "=a"(r)
                   : "a"(nr), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                   : "rcx", "r11", "memory");
  return r;
}

#define SYS_read 0
#define SYS_write 1
#define SYS_mmap 9
#define SYS_exit 60

__attribute__((noreturn)) static void sys_exit(int status) {
  for (;;) sys3(SYS_exit, status, 0, 0);
}

static void write_all(int fd, const char *p, size_t len) {
  while (len > 0) {
    long r = sys3(SYS_write, fd, (long)p, (long)len);
    if (r == -4) continue;          /* EINTR */
    if (r <= 0) sys_exit(1);
    p += r;
    len -= (size_t)r;
  }
}

/* ---- output ---- */

#define OUTCAP 65536
static char outbuf[OUTCAP];
static size_t outlen;

static void flush_out(void) {
  write_all(1, outbuf, outlen);
  outlen = 0;
}

void nv_write(long x) {
  char tmp[24];
  int k = 0;
  unsigned long u;
  if (outlen > OUTCAP - 24) flush_out();
  if (x < 0) { outbuf[outlen++] = '-'; u = 0UL - (unsigned long)x; }
  else u = (unsigned long)x;
  do { tmp[k++] = (char)('0' + u % 10); u /= 10; } while (u != 0);
  while (k > 0) outbuf[outlen++] = tmp[--k];
  outbuf[outlen++] = '\n';
}

/* ---- input ---- */

#define INCAP 65536
static char inbuf[INCAP];
static size_t inpos, inlen;
static int ineof;

static int next_char(void) {
  if (inpos == inlen) {
    long r;
    if (ineof) return -1;
    do r = sys3(SYS_read, 0, (long)inbuf, INCAP); while (r == -4);
    if (r <= 0) { ineof = 1; return -1; }
    inpos = 0;
    inlen = (size_t)r;
  }
  return (unsigned char)inbuf[inpos++];
}

static int peek_char(void) {
  int c = next_char();
  if (c >= 0) --inpos;
  return c;
}

__attribute__((noreturn)) static void end_of_input(void) {
  static const char msg[] = "nv_read: end of input\n";
  flush_out();
  write_all(2, msg, sizeof msg - 1);
  sys_exit(2);
}

long nv_read(void) {
  int c, neg = 0;
  unsigned long v = 0;
  do c = next_char(); while (c == ' ' || (c >= '\t' && c <= '\r'));
  if (c == '-' || c == '+') { neg = c == '-'; c = next_char(); }
  if (c < '0' || c > '9') end_of_input();
  for (;;) {
    v = v * 10 + (unsigned long)(c - '0');
    c = peek_char();
    if (c < '0' || c > '9') break;
    ++inpos;
  }
  return neg ? (long)(0UL - v) : (long)v;
}

/* ---- memory ---- */

void *memset(void *d, int c, size_t n) {
  unsigned char *p = d;
  unsigned long w = (unsigned char)c * 0x0101010101010101UL;
  while (n > 0 && ((unsigned long)p & 7)) { *p++ = (unsigned char)c; --n; }
  for (; n >= 8; n -= 8, p += 8) *(unsigned long *)p = w;
  while (n > 0) { *p++ = (unsigned char)c; --n; }
  return d;
}

void *memcpy(void *d, const void *s, size_t n) {
  unsigned char *p = d;
  const unsigned char *q = s;
  for (; n >= 8; n -= 8, p += 8, q += 8) *(unsigned long *)p = *(const unsigned long *)q;
  while (n > 0) { *p++ = *q++; --n; }
  return d;
}

#define CHUNK (1UL << 22)
static unsigned char *arena, *arena_end;

void *malloc(size_t sz) {
  unsigned char *p;
  sz = (sz + 15) & ~(size_t)15;
  if (sz == 0) sz = 16;
  if ((size_t)(arena_end - arena) < sz) {
    size_t len = sz > CHUNK ? (sz + 4095) & ~(size_t)4095 : CHUNK;
    long r = sys6(SYS_mmap, 0, (long)len, 3 /* PROT_READ|PROT_WRITE */,
                  0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0);
    if (r < 0 && r > -4096) return NULL;
    arena = (unsigned char *)r;
    arena_end = arena + len;
  }
  p = arena;
  arena += sz;
  return p;
}

void *calloc(size_t count, size_t size) {
  size_t sz;
  void *p;
  if (size != 0 && count > (size_t)-1 / size) return NULL;
  sz = count * size;
  p = malloc(sz);
  if (p) memset(p, 0, sz);
  return p;
}

void free(void *p) { (void)p; }

/* ---- unreachable libc entry points ---- */

__attribute__((noreturn)) void exit(int status) {
  flush_out();
  sys_exit(status);
}

__attribute__((noreturn)) static void unreachable_libc(void) { sys_exit(127); }

int fprintf(FILE *f, const char *fmt, ...) { (void)f; (void)fmt; unreachable_libc(); }
size_t fwrite(const void *p, size_t s, size_t n, FILE *f) {
  (void)p; (void)s; (void)n; (void)f; unreachable_libc();
}
int putc(int c, FILE *f) { (void)c; (void)f; unreachable_libc(); }
int fputc(int c, FILE *f) { (void)c; (void)f; unreachable_libc(); }
struct timeval;
int gettimeofday(struct timeval *tv, void *tz) { (void)tv; (void)tz; unreachable_libc(); }

/* ---- entry ---- */

int main(void);

__attribute__((noreturn)) void nv_start(void) {
  int status = main();
  flush_out();
  sys_exit(status);
}
