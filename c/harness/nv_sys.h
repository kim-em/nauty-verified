/* The trusted I/O shim (c/harness/io_stdio.c): the verified program's only
   external calls besides CompCert's malloc and free.

   The shim owns two buffers of NV_CAP bytes, nv_inbuf and nv_outbuf. The
   verified program reads and writes them only through volatile byte
   accesses, which CompCert's semantics records as events.

   nv_sysread(buf, cap) is read(0, buf, cap): it returns the number of bytes
   read (0 at end of input). nv_syswrite(buf, len) writes the len bytes at
   buf to standard output (write(2), continuing after short writes). Their
   models are in NautyVerified/Statement/IOModel.lean. nv_fail() reports
   malformed input and ends the program. It has no model, so the theorems
   show it is never called on valid input. */
#ifndef NV_SYS_H
#define NV_SYS_H
#define NV_CAP 32768
extern volatile unsigned char nv_inbuf[NV_CAP];
extern volatile unsigned char nv_outbuf[NV_CAP];
long nv_sysread(volatile unsigned char *buf, long cap);
void nv_syswrite(volatile unsigned char *buf, long len);
void nv_fail(void);
#endif
