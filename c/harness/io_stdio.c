/* The trusted I/O shim: nv_sysread, nv_syswrite and nv_fail (nv_sys.h), and
   the two buffers they use. Not part of the verified program. The verified
   nv_io.c does all the buffering, parsing and formatting; the shim inspects
   no byte.

   nv_inbuf and nv_outbuf are NV_CAP bytes each. The verified program declares
   them extern volatile and accesses them only by byte loads and stores
   (CompCert volatile events). The trust assumption is that they behave as
   ordinary memory shared between the program and read(2)/write(2).

   nv_sysread(buf, cap) requires buf == nv_inbuf and 0 <= cap <= NV_CAP
   (otherwise _exit(4)). It returns read(0, buf, cap), retried on EINTR; on
   any other error it exits with status 3.

   nv_syswrite(buf, len) requires buf == nv_outbuf and 0 <= len <= NV_CAP
   (otherwise _exit(4)). It writes buf[0..len) to standard output with
   write(2), continuing after short writes and EINTR; on error it exits with
   status 3.

   nv_fail writes "nv_read: malformed input" to standard error and exits with
   status 2. */
#include <errno.h>
#include <unistd.h>
#include "nv_sys.h"

volatile unsigned char nv_inbuf[NV_CAP];
volatile unsigned char nv_outbuf[NV_CAP];

static void put_all(int fd, const unsigned char *p, size_t n) {
  while (n > 0) {
    ssize_t w = write(fd, p, n);
    if (w < 0 && errno == EINTR) continue;
    if (w <= 0) _exit(3);
    p += w;
    n -= (size_t)w;
  }
}

long nv_sysread(volatile unsigned char *buf, long cap) {
  ssize_t r;
  if (buf != nv_inbuf || cap < 0 || cap > NV_CAP) _exit(4);
  do r = read(0, (unsigned char *)nv_inbuf, (size_t)cap); while (r < 0 && errno == EINTR);
  if (r < 0) _exit(3);
  return (long)r;
}

void nv_syswrite(volatile unsigned char *buf, long len) {
  if (buf != nv_outbuf || len < 0 || len > NV_CAP) _exit(4);
  put_all(1, (const unsigned char *)nv_outbuf, (size_t)len);
}

void nv_fail(void) {
  static const unsigned char m[] = "nv_read: malformed input\n";
  put_all(2, m, sizeof m - 1);
  _exit(2);
}
