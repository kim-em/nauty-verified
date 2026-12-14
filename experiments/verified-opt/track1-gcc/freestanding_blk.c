/* Runtime layer of the track 1 gcc builds (frame 40): track 4's freestanding.c
   (opt/track4 experiments/verified-opt/track4/freestanding.c) with its
   nv_read/nv_write buffered I/O (and write_all/flush_out) removed, since
   track 1's verified nv_io.c does the I/O, and with read/write/_exit/errno
   added for track 1's block shim io_stdio.c. Allocator, memset/memcpy,
   exit, traps and entry are track 4's, unchanged. */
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


/* ---- the block shim's system calls (in place of libc's) ---- */

/* io_stdio.c (track 1's trusted block shim) calls read, write and _exit and
   reads errno; these forward to the kernel with libc's conventions. */
static int nv_errno;
int *__errno_location(void) { return &nv_errno; }
long read(int fd, void *buf, size_t n) {
  long r = sys3(SYS_read, fd, (long)buf, (long)n);
  if (r < 0 && r > -4096) { nv_errno = (int)-r; return -1; }
  return r;
}
long write(int fd, const void *buf, size_t n) {
  long r = sys3(SYS_write, fd, (long)buf, (long)n);
  if (r < 0 && r > -4096) { nv_errno = (int)-r; return -1; }
  return r;
}
__attribute__((noreturn)) void _exit(int status) { sys_exit(status); }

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
  sys_exit(status);
}
